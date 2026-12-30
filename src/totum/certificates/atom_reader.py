"""Reading atoms from a proof file, including integrals, motions, and fields.

Each atom is read from its written form, and refused if it is not well formed: a root that is not
between its bounds, a quotient by something that may vanish, an integral with ends that are not
shown to be ordered, a motion whose rates do not close, and so on. Integrals of waves are checked
for the sign of their integrand. This is where a file first meets the checker, and what it reads
is only used after the rules have shown it. A look through the atoms for the waves of an integral,
and each number of the slope of its tail, is charged before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction

from .atoms import (
    _ANALYTIC,
    _COMPLEX_COMPONENTS,
    _COMPLEX_GAMMA,
    _FIELD_NAME_TAKEN,
    _FUNCTION_WORDS,
    _GAMMA_INTEGRALS,
    Atom,
    Bound,
    Follow,
    Jet,
    _at_least,
    _atoms_in,
)
from .box_roots import _check_krawczyk_certificate
from .core import Json, Polynomial, _ask, _only, _read_number
from .formulas import _at, _change, _unknowns, _vanishes
from .names import _plain_name
from .polynomials import (
    _add,
    _ask_unknowns,
    _atom,
    _made_of,
    _number,
    _polynomial,
    _put_atoms,
    _times,
)
from .wave_integrals import (
    _MOST_QUARTERS,
    _abs_atoms_ok,
    _end_wave_magnitude,
    _pi_units,
    _put_wave_end,
    _quarter_sign,
    _quarter_wave,
    _vanishing_part,
    _wave_atom,
)
from .work import _TERM, _add_numbers, _multiply_numbers, _spend

_HIGHEST_ORDER = 32
"""The highest order of a field that a jet is of, and the highest index of a jet of any field.

The checker differentiates an example or a witness as often as the index of each jet asks: its
loops run through the index, which the file writes, and never through the order, which each rule
asks only as "at least so much" (`atoms._at_least`). So a field of every order (ADR 160) is held by
the cap on the index alone. The highest order in the proofs of the library and the examples is 3
(ADR 127)."""


_TOO_HIGH_ORDER = f"a field has order at most {_HIGHEST_ORDER}"


def _declarable(order: int | None) -> bool:
    """Whether a field may be declared of this order: at most `_HIGHEST_ORDER`, or of every order
    (None, ADR 160), which the cap on each index holds instead. With `atoms._at_least`, the one
    other comparison of a field's order."""
    return order is None or order <= _HIGHEST_ORDER


_EVERY_ORDER_INDEX = (
    f"a jet of a field of every order has an index of at most {_HIGHEST_ORDER}, so far"
)


_DEEPEST_ATOMS = 4096
"""The most atoms in a chain of a statement's atoms, each made of the one before.

Each walk over atoms goes down such chains. The deepest chain in the proofs of the library and the
examples has 5 atoms, and a test of the words prints sines nested 1,980 deep. Past this the atoms
are refused as they are read, so that no walk ever meets a deeper chain (ADR 127)."""


_ATOMS_TOO_DEEP = f"atoms nest at most {_DEEPEST_ATOMS:,} deep"


def _parts(atom: Atom) -> set[int]:
    """The atoms that an atom is made of, one level down: those of its formulas, of its rates and
    ends and the atoms they are for, of its members, its parameter, the open integral that it
    closes, and the coordinates of a jet."""
    formulas = [atom.of, atom.value, atom.antiderivative, atom.factor, *atom.members]
    if atom.bound is not None:
        formulas += atom.bound.formulas
    found = {part for one in formulas for part in _atoms_in(one)}
    for ends in (atom.rates, atom.at_from, atom.at_to):
        found.update(ends)
        found.update(part for one in ends.values() for part in _atoms_in(one))
    found.update(part for part in (atom.by, atom.against) if part is not None)
    if atom.jet is not None:
        found.update(axis for axis, _ in atom.jet.coordinates)
    return found


def _depths(atoms: Sequence[Atom]) -> list[int]:
    """How deep each atom nests: 1 for one made of no atom, and else 1 more than the deepest that
    it is made of. Each atom is made only of earlier ones, so one pass in order finds all."""
    found: list[int] = []
    for atom in atoms:
        found.append(1 + max((found[part] for part in _parts(atom)), default=0))
    return found


def _read_jet(data: Json, atoms: Sequence[Atom]) -> Atom:
    """Read a field application and check its slots, order and derivative dimension."""
    _ask(
        isinstance(data, dict)
        and set(data)
        == {"name", "coordinates", "dimension", "order", "arguments", "index", "result_dimension"},
        "a jet needs a field declaration, its arguments and its derivative index",
    )
    name, slots, order, arguments, index = (
        data["name"],
        data["coordinates"],
        data["order"],
        data["arguments"],
        data["index"],
    )

    def dimension(raw: Json) -> tuple[int, ...]:
        _ask(
            isinstance(raw, list) and len(raw) == 7 and all(type(n) is int for n in raw),
            "a field dimension needs seven integer powers of the SI base units",
        )
        return tuple(raw)

    unit = dimension(data["dimension"])
    result = dimension(data["result_dimension"])
    _ask(_plain_name(name), "a field has a plain name")
    _ask(
        name not in _FUNCTION_WORDS,
        "the name of a field reads as a word of a formula; rename the field",
    )
    # None, written null, is a field of every order (ADR 160).
    _ask(
        order is None or (type(order) is int and order >= 0),
        "a field needs a nonnegative integer order",
    )
    assert order is None or isinstance(order, int)
    _ask(_declarable(order), _TOO_HIGH_ORDER)
    _ask(
        all(isinstance(row, list) for row in (slots, arguments, index))
        and len(slots) == len(arguments) == len(index) > 0,
        "a jet has one argument and index count for each coordinate",
    )
    counts = all(type(n) is int and n >= 0 for n in index)
    _ask(not counts or order is not None or sum(index) <= _HIGHEST_ORDER, _EVERY_ORDER_INDEX)
    _ask(
        counts and _at_least(order, sum(index)),
        "a jet index exceeds the field's declared order or has an invalid count",
    )
    coordinates: list[tuple[int, tuple[int, ...]]] = []
    members = []
    seen: set[int] = set()
    for slot, argument in zip(slots, arguments, strict=True):
        _ask(
            isinstance(slot, list)
            and len(slot) == 2
            and isinstance(argument, list)
            and len(argument) == 2,
            "a field slot and its argument both need a dimension",
        )
        axis, raw_unit = slot
        _ask_unknowns(atoms, [axis])
        coord = atoms[axis]
        _ask(
            axis not in seen
            and coord.above is None
            and coord.below is None
            and coord.range is None,
            "field coordinates must be distinct unbounded real unknowns",
        )
        seen.add(axis)
        axis_unit = dimension(raw_unit)
        _ask(dimension(argument[0]) == axis_unit, "a field argument has the wrong dimension")
        coordinates.append((axis, axis_unit))
        members.append(_polynomial(argument[1], len(atoms)))
    expected = tuple(
        power - sum(n * axis_unit[i] for n, (_, axis_unit) in zip(index, coordinates, strict=True))
        for i, power in enumerate(unit)
    )
    _ask(result == expected, "a field derivative has the wrong dimension")
    return Atom(
        "jet",
        name,
        members=tuple(members),
        jet=Jet(tuple(coordinates), unit, order, tuple(index), result),
    )


def _read_atoms(data: Json) -> list[Atom]:
    """Read the atoms of a statement in order, each made only of the ones before it.

    Each atom is refused if it nests deeper than `_DEEPEST_ATOMS`, as soon as it is read.
    """
    atoms: list[Atom] = []
    depths: list[int] = []
    names: set[str] = set()
    fields: dict[str, tuple[object, ...]] = {}
    entries: set[tuple[object, ...]] = set()
    coordinate_units: dict[int, tuple[int, ...]] = {}
    for one in data:
        # An atom is one kind, and an unknown may have a bound. Nothing else in it is read.
        _ask(isinstance(one, dict), "an atom is not written as its kind")
        # A whole unknown and a floor say why, below, if they have more.
        _ask(
            len(one) == 1
            or set(one) <= {"name", "above", "below", "between"}
            or {"whole", "floor"} & one.keys(),
            "an atom has a field that is not read",
        )
        if "name" in one:
            _ask(
                set(one) <= {"name", "above", "below", "between"},
                "an atom has a field that is not read",
            )
            name, above, below, between = (
                one["name"],
                one.get("above"),
                one.get("below"),
                one.get("between"),
            )
            _ask(_plain_name(name), "the name of an unknown is a plain word")
            _ask(name not in names, "two unknowns have the same name")
            _ask(name not in fields, _FIELD_NAME_TAKEN)
            _ask(above is None or isinstance(above, str), "a bound is inexact")
            _ask(below is None or isinstance(below, str), "a bound is inexact")
            _ask(
                between is None
                or (
                    isinstance(between, list)
                    and len(between) == 2
                    and all(isinstance(n, str) for n in between)
                ),
                "a range is inexact",
            )
            names.add(name)
            interval = (
                None if between is None else (_read_number(between[0]), _read_number(between[1]))
            )
            _ask(interval is None or interval[0] <= interval[1], "an unknown has an empty range")
            least = None if above is None else _read_number(above)
            most = None if below is None else _read_number(below)
            lower = None if least is None else (least, False)
            upper = None if most is None else (most, False)
            if interval is not None:
                low, high = interval
                lower = (low, True) if lower is None or low > lower[0] else lower
                upper = (high, True) if upper is None or high < upper[0] else upper
            _ask(
                lower is None
                or upper is None
                or lower[0] < upper[0]
                or (lower[0] == upper[0] and lower[1] and upper[1]),
                "an unknown has an empty range",
            )
            atoms.append(Atom("unknown", name, above=least, below=most, range=interval))
        elif "jet" in one:
            atom = _read_jet(one["jet"], atoms)
            jet = atom.jet
            assert jet is not None
            _ask(atom.name not in names, _FIELD_NAME_TAKEN)
            declaration = (jet.coordinates, jet.dimension, jet.order)
            _ask(
                fields.setdefault(atom.name, declaration) == declaration,
                "a field must keep the same declaration throughout a statement",
            )
            for axis, unit in jet.coordinates:
                _ask(
                    coordinate_units.setdefault(axis, unit) == unit,
                    "a field coordinate must keep the same dimension",
                )
            key = (atom.name, jet.index, *(frozenset(arg.items()) for arg in atom.members))
            _ask(key not in entries, "a field jet entry is written twice")
            entries.add(key)
            atoms.append(atom)
        elif "follow" in one:
            atoms.append(_read_follow(one["follow"], atoms))
        elif "partials" in one:
            atoms.append(_read_bound(one["partials"], atoms))
        elif "box_root" in one:
            root = _read_box_root(one["box_root"], atoms)
            _ask(root.name not in names, "two atoms have the same name")
            _ask(root.name not in fields, _FIELD_NAME_TAKEN)
            names.add(root.name)
            atoms.append(root)
        elif "integral" in one:
            atoms.append(_read_integral(one["integral"], atoms))
        elif "open_integral" in one:
            atoms.append(_read_open_integral(one["open_integral"], atoms))
        elif "least" in one:
            atoms.append(_read_least(one["least"], atoms))
        elif "whole" in one:
            _ask(len(one) == 1, "a whole unknown has only a name")
            name = one["whole"]
            _ask(_plain_name(name), "the name of an unknown is a plain word")
            _ask(name not in names, "two unknowns have the same name")
            _ask(name not in fields, _FIELD_NAME_TAKEN)
            names.add(name)
            atoms.append(Atom("whole", name))
        elif "floor" in one:
            _ask(len(one) == 1, "a floor has only what it is the floor of")
            atoms.append(Atom("floor", of=_polynomial(one["floor"], len(atoms))))
        else:
            [(kind, of)] = one.items()
            _ask(
                kind
                in (
                    "root",
                    "inverse",
                    "exp",
                    "log",
                    "pi",
                    "whole_turn",
                    "sin",
                    "cos",
                    *_ANALYTIC,
                    *_COMPLEX_GAMMA,
                ),
                f"nothing is known of atoms of the kind {kind!r}",
            )
            if kind in _COMPLEX_GAMMA:
                atoms.append(_read_complex_gamma(kind, of, len(atoms)))
            elif kind == "pi":
                _ask(not any(atom.kind == "pi" for atom in atoms), "there are two angles pi")
                _ask(not _polynomial(of, len(atoms)), "the angle pi is not a formula")
                atoms.append(Atom("pi"))
            elif kind in ("sin", "cos"):
                atoms.append(Atom(kind, of=_polynomial(of, len(atoms))))
            elif kind == "whole_turn":
                count = _polynomial(of, len(atoms))
                _ask(
                    all(atoms[atom].kind == "whole" for atom in _atoms_in(count))
                    and all(number.denominator == 1 for number in count.values()),
                    "a whole turn is not a whole number of turns",
                )
                atoms.append(Atom(kind, of=count))
            else:
                atoms.append(Atom(kind, of=_polynomial(of, len(atoms))))
        depths.append(1 + max((depths[part] for part in _parts(atoms[-1])), default=0))
        _ask(depths[-1] <= _DEEPEST_ATOMS, _ATOMS_TOO_DEEP)
    return atoms


def _read_follow(data: Json, atoms: Sequence[Atom]) -> Atom:
    """A number that a motion of the statement defines: `[definition, unknown, arguments, by]`.

    Only the places are read here. `_read_definitions` reads the definitions, and asks that each
    place is one, and that there is one argument for each of the definition's (ADR 119). `by` is
    null, the place of the argument of a first derivative, or a list of counts, one for each
    argument, of 2 or more in all, for a derivative of a higher order (ADR 149), held as a tuple.
    A least or greatest over a window is `[definition, null, arguments, null, extreme]` (ADR 148):
    it has no unknown at the end and no derivative, and a file with either is refused, so that no
    reader takes it for an end number. A fifth part after an unknown is refused in a number's
    words, which say that only a least has one (review N1).
    """
    if isinstance(data, list) and len(data) == 5:
        _ask(
            type(data[1]) is not int,
            _NUMBER_WRITTEN + ": a fifth part is only the place of a least or greatest over a "
            "window, which has no unknown",
        )
        _ask(
            type(data[0]) is int
            and data[1] is None
            and isinstance(data[2], list)
            and data[3] is None
            and type(data[4]) is int,
            "a least or greatest over a window names its motion, null, its arguments, null, and "
            "its place among the motion's least and greatest numbers: it has no unknown at the end "
            "and no derivative",
        )
        definition, _, arguments, _, extreme = data
        _ask(definition >= 0 and extreme >= 0, "there is no such place")
        members = tuple(_polynomial(argument, len(atoms)) for argument in arguments)
        return Atom(
            "follow", members=members, follow=Follow(definition, None, None, extreme=extreme)
        )
    _ask(
        isinstance(data, list)
        and len(data) == 4
        and type(data[0]) is int
        and type(data[1]) is int
        and isinstance(data[2], list)
        and (data[3] is None or type(data[3]) is int or isinstance(data[3], list)),
        _NUMBER_WRITTEN,
    )
    definition, unknown, arguments, by = data
    if isinstance(by, list):
        _ask(
            all(type(count) is int and count >= 0 for count in by) and sum(by) >= 2,
            _COUNTS,
        )
        by = tuple(by)
    _ask(
        definition >= 0 and unknown >= 0 and (by is None or isinstance(by, tuple) or by >= 0),
        "there is no such place",
    )
    members = tuple(_polynomial(argument, len(atoms)) for argument in arguments)
    return Atom("follow", members=members, follow=Follow(definition, unknown, by))


_NUMBER_WRITTEN = (
    "a number that a motion defines names its motion, its unknown, its arguments, and the "
    "argument of its derivative, a list of counts, or null"
)
"""How a number that a motion defines is written (ADR 119, ADR 149)."""


_COUNTS = (
    "a derivative of order 2 or more of a number that a motion defines is a list of counts, one "
    "for each argument, of 2 or more in all: one of order 1 is the place of its argument"
)
"""Why a list `by` is refused (ADR 149): each count is a whole number, not below 0, and they are
2 or more in all, so that a first derivative has one form only, the place of its argument."""


def _read_bound(data: Json, atoms: Sequence[Atom]) -> Atom:
    """The largest size of some partial derivatives of formulas of fresh slots (ADR 147).

    `{"slots": [...], "of": [...], "orders": [a, b], "formulas": [...], "at": [...]}`: the slots are
    distinct unknowns before it, `of` names the places of those that are differentiated, and `at`
    has a formula for each slot. Only the shape is read here; `bounded_partials` asks the rest of
    the statement.
    """
    _only(data, ("slots", "of", "orders", "formulas", "at"), _BOUND_SHAPE)
    _ask(isinstance(data, dict), _BOUND_SHAPE)
    slots, of, orders = data.get("slots"), data.get("of"), data.get("orders")
    formulas, at = data.get("formulas"), data.get("at")
    n = len(atoms)
    _ask(
        isinstance(slots, list)
        and isinstance(of, list)
        and isinstance(orders, list)
        and isinstance(formulas, list)
        and isinstance(at, list)
        and all(type(one) is int for one in (*slots, *of, *orders))
        and len(orders) == 2,
        _BOUND_SHAPE,
    )
    _ask(
        bool(slots)
        and len(set(slots)) == len(slots)
        and all(0 <= one < n and atoms[one].kind == "unknown" for one in slots),
        "the slots of a bound on partial derivatives are distinct unknowns",
    )
    _ask(
        bool(of) and len(set(of)) == len(of) and all(0 <= one < len(slots) for one in of),
        "a bound on partial derivatives is in some of its slots, each once",
    )
    least, most = orders
    _ask(0 <= least <= most <= _HIGHEST_ORDER, _BOUND_ORDERS)
    _ask(bool(formulas) and len(at) == len(slots), _BOUND_SHAPE)
    read = tuple(_polynomial(one, n) for one in formulas)
    members = tuple(_polynomial(one, n) for one in at)
    own = set(slots)

    def plain(formula: Polynomial) -> bool:
        return _atoms_in(formula) <= own

    total = all(
        atom in own or (atoms[atom].jet is not None and all(map(plain, atoms[atom].members)))
        for formula in read
        for atom in _atoms_in(formula)
    )
    bound = Bound(tuple(slots), tuple(of), least, most, read, total)
    return Atom("partials", members=members, bound=bound)


_BOUND_SHAPE = (
    "a bound on partial derivatives has its slots, the places of those it is in, its orders, its "
    "formulas, and a formula for each slot"
)


_BOUND_ORDERS = (
    f"a bound on partial derivatives is of orders a to b, with 0 <= a <= b <= {_HIGHEST_ORDER}"
)


def _read_complex_gamma(kind: str, data: Json, count: int) -> Atom:
    """Read the arguments of a complex Gamma rule, with the side of an integral's contour."""
    side, abel = 0, False
    if kind in _GAMMA_INTEGRALS:
        _ask(
            type(data) is list and len(data) == 3, "a Gamma integral needs arguments, side and mode"
        )
        data, side, abel = data
        _ask(type(side) is int and side in (-1, 0, 1), "invalid principal branch of log(b)")
        _ask(type(abel) is bool, "a Gamma integral must specify its Abel mode")
        arity = 4
    else:
        arity = 2 if kind in _COMPLEX_COMPONENTS else 1
    _ask(type(data) is list and len(data) == arity, "wrong number of complex Gamma arguments")
    return Atom(kind, members=tuple(_polynomial(arg, count) for arg in data), side=side, abel=abel)


def _read_box_root(data: Json, atoms: Sequence[Atom]) -> Atom:
    """Read a root coordinate and check its system, or refer to an earlier checked system."""
    _ask(isinstance(data, list) and len(data) == 3, "a box root has a name, system and coordinate")
    name, source, coordinate = data
    _ask(_plain_name(name), "a box root has a plain name")
    if type(source) is int:
        _ask(0 <= source < len(atoms), "the box root system must come first")
        root = atoms[source].box_root
        _ask(root is not None and atoms[source].coordinate == 0, "expected the first coordinate")
        assert root is not None
        _ask(type(coordinate) is int and coordinate > 0, "expected a later box coordinate")
    else:
        root = _check_krawczyk_certificate(source)
        _ask(type(coordinate) is int and coordinate == 0, "expected the first box coordinate")
    _ask(coordinate < len(root.bounds), "no such box coordinate")
    return Atom("box_root", name, box_root=root, coordinate=coordinate)


def _read_ends(data: Json, atoms: Sequence[Atom]) -> dict[int, Polynomial]:
    """The value of each named atom at one end of an integral."""
    _ask(isinstance(data, list), "the ends of an integral are not a list")
    found: dict[int, Polynomial] = {}
    for atom, of in data:
        _ask(type(atom) is int and 0 <= atom < len(atoms), "an end is at no such atom")
        _ask(atoms[atom].kind == "unknown", "an end names the value of something else")
        _ask(atom not in found, "an atom has two values at one end")
        found[atom] = _polynomial(of, len(atoms))
    return found


def _is_wave_integral_atom(atoms: Sequence[Atom], atom: int, by: int) -> bool:
    """Whether an atom is t, sin(t), cos(t), or a fixed ordinary unknown coefficient."""
    one = atoms[atom]
    if one.kind == "unknown":
        return True
    return one.kind in ("sin", "cos") and one.of == _atom(by)


def _is_exp_wave_integral_atom(atoms: Sequence[Atom], atom: int, by: int) -> bool:
    """Whether an atom is allowed in waves times e to a polynomial in the parameter."""
    one = atoms[atom]
    if _is_wave_integral_atom(atoms, atom, by):
        return True
    return one.kind == "exp" and all(atoms[inner].kind == "unknown" for inner in _atoms_in(one.of))


def _is_wave_integral_end(atoms: Sequence[Atom], end: Polynomial, by: int) -> bool:
    """Whether an end is zero, one fixed ordinary angle, or a direct whole_turn(k)."""
    if not end:
        return True
    if len(end) != 1:
        return False
    [(monomial, number)] = end.items()
    if number != 1 or len(monomial) != 1:
        return False
    ((atom, power),) = monomial
    if power != 1 or atom == by:
        return False
    one = atoms[atom]
    if one.kind == "unknown":
        return True
    if one.kind != "whole_turn":
        return False
    count = one.of
    if not count:
        return True
    if set(count) == {()}:
        return next(iter(count.values())).denominator == 1
    if len(count) != 1:
        return False
    [(count_monomial, count_number)] = count.items()
    return (
        count_number == 1
        and len(count_monomial) == 1
        and count_monomial[0][1] == 1
        and atoms[count_monomial[0][0]].kind == "whole"
    )


def _tail_limit(atoms: Sequence[Atom], formula: Polynomial, by: int) -> Polynomial:
    """Verify the limit at positive infinity using an inverse-linear bound per term.

    For t >= 1 and degree d, the polynomial and wave factors grow at most as C*t**d.
    For a negative net slope -c, exp(c*t) >= (c*t)**(d+1)/(d+1)!.
    """
    limit: Polynomial = {}
    for term, coefficient in formula.items():
        if by not in _unknowns(atoms, {term: coefficient}):
            limit[term] = coefficient
            continue
        slope = Fraction(0)
        for atom, power in term:
            one = atoms[atom]
            if one.kind != "exp":
                continue
            for monomial, factor in one.of.items():
                if monomial == ((by, 1),):
                    slope = _add_numbers(slope, _multiply_numbers(power, factor))
                else:
                    _ask(
                        by not in _unknowns(atoms, {monomial: factor}),
                        "an integral to infinity has no decaying exponential tail",
                    )
        _ask(slope < 0, "an integral to infinity has no decaying exponential tail")
    return limit


def _read_integral(data: Json, atoms: Sequence[Atom]) -> Atom:
    """Read a definite integral, and check that it is one by the fundamental theorem.

    The original path accepts polynomials in the parameter and fixed ordinary unknowns. It also
    takes e to a power of these, with exactly the rate map t' = 1: e to a polynomial has a value
    and a rate at every number, as a polynomial has, so the theorem holds on every interval. A
    separate path accepts polynomials in t, sin(t), cos(t), and fixed ordinary coefficients, also
    multiplied by exponentials of polynomials in t and fixed ordinary names. It has exactly the
    rate map t' = 1 and zero, fixed ordinary-angle, or direct whole-turn ends. Neither takes a
    root, inverse, nested integral, or nested wave. The only end values in the
    certificate are the parameter's. The rate of the antiderivative is checked against the
    integrand, and the value is recomputed as `F(end) - F(start)`, including semantic endpoint
    waves and e to a power at each end (FTC part 2).
    """
    n = len(atoms)
    _ask(isinstance(data, dict), "an integral is not written as a list of its parts")
    infinite = data["at_to"] is None
    if data.get("against") is not None:
        _ask(not infinite, "integration by parts needs finite ends")
        _ask("wave" not in data, "an integral by parts is not of the size of a wave")
        return _read_closing_integral(data, atoms)
    of = _polynomial(data["of"], n)
    antiderivative = _polynomial(data["antiderivative"], n)
    by = data["by"]
    _ask(type(by) is int and 0 <= by < n, "an integral is over no such atom")
    _ask(atoms[by].kind == "unknown", "an integral is only over an unknown")
    rates: dict[int, Polynomial] = {}
    for atom, rate in data["rates"]:
        _ask(type(atom) is int and 0 <= atom < n, "a rate is for no such atom")
        _ask(atoms[atom].kind == "unknown", "only an unknown changes at a rate")
        _ask(atom not in rates, "an unknown has two rates")
        rates[atom] = _polynomial(rate, n)
    at_from = _read_ends(data["at_from"], atoms)
    at_to = {} if infinite else _read_ends(data["at_to"], atoms)
    _ask(
        rates.get(by, {}) == _number(1),
        "an integral is over a parameter that changes at the rate 1",
    )
    changing = {atom for atom, rate in rates.items() if rate}
    _ask(set(at_from) == {by}, "an integral has only the parameter's value at the start")
    _ask(infinite or set(at_to) == {by}, "an integral has only the parameter's value at the end")
    if "wave" in data:
        _ask(not infinite, "an absolute wave integral needs finite ends")
        return _read_abs_integral(data, atoms, of, antiderivative, by, rates, at_from, at_to)
    wave_aware = any(atoms[atom].kind in ("sin", "cos") for atom in _atoms_in(antiderivative))
    exp_wave = wave_aware and any(atoms[atom].kind == "exp" for atom in _atoms_in(antiderivative))
    with_e = False
    if wave_aware:
        _ask(set(rates) == {by}, "a wave integral has exactly the rate of its parameter")
        for one in (of, antiderivative):
            _ask(
                all(
                    (
                        _is_exp_wave_integral_atom(atoms, atom, by)
                        if exp_wave
                        else _is_wave_integral_atom(atoms, atom, by)
                    )
                    for atom in _atoms_in(one)
                ),
                "a wave integral is only a polynomial in t, sin(t), cos(t), allowed e powers, "
                "and fixed unknowns",
            )
        for one in (*at_from.values(), *at_to.values()):
            _ask(
                _is_wave_integral_end(atoms, one, by),
                "a wave integral end is only 0, one fixed ordinary angle, or whole_turn(k)",
            )
        with_e = exp_wave
    else:
        for one in rates.values():
            _ask(
                all(atoms[atom].kind == "unknown" for atom in _atoms_in(one)),
                "an integral is only of polynomials in unknowns",
            )
        for one in (*at_from.values(), *at_to.values()):
            _ask(
                all(atoms[atom].kind == "unknown" for atom in _atoms_in(one)),
                "the ends of an integral are polynomials in unknowns",
            )
        made_of = _made_of(atoms, of, antiderivative)
        if any(atoms[atom].kind in ("log", "inverse", "root") for atom in made_of):
            _ask(not infinite, "an integral to infinity needs an entire exponential antiderivative")
            return _read_integral_between(atoms, of, antiderivative, by, rates, at_from, at_to)
        _ask(
            all(atoms[atom].kind in ("unknown", "exp") for atom in made_of),
            "an integral is only of polynomials in unknowns and in e to a power of these",
        )
        with_e = any(atoms[atom].kind == "exp" for atom in made_of)
        if with_e:
            # Then a name could change inside a power, so nothing but the parameter may change.
            _ask(
                set(rates) == {by},
                "an integral with e to a power has exactly the rate of its parameter",
            )
        for atom in _atoms_in(antiderivative):
            _ask(
                atom == by or atom not in changing,
                "the antiderivative may depend only on the parameter and names fixed along it",
            )
        for one in (*at_from.values(), *at_to.values()):
            _ask(
                _atoms_in(one).isdisjoint(changing),
                "the ends of an integral are values of names that do not change",
            )
    needed: set[int] = set()
    change = _change(atoms, antiderivative, rates, needed)
    _ask(
        _vanishes(atoms, _add(change, of, -1)),
        "the antiderivative does not change at the integrand",
    )
    if infinite:
        _ask(with_e, "an integral to infinity needs an entire exponential antiderivative")
        at_end = _tail_limit(atoms, antiderivative, by)
        at_start = _at(atoms, antiderivative, by, at_from[by])
    elif wave_aware and not with_e:
        at_end = _put_wave_end(atoms, antiderivative, by, at_to[by])
        at_start = _put_wave_end(atoms, antiderivative, by, at_from[by])
    elif wave_aware:
        at_end = _at(atoms, antiderivative, by, at_to[by])
        at_start = _at(atoms, antiderivative, by, at_from[by])
    elif with_e:
        # e to a power is made again at each end, from an atom that is in the list before this one.
        at_end = _at(atoms, antiderivative, by, at_to[by])
        at_start = _at(atoms, antiderivative, by, at_from[by])
    else:
        at_end = _put_atoms(antiderivative, at_to, keep=True)
        at_start = _put_atoms(antiderivative, at_from, keep=True)
    value = _add(at_end, at_start, -1)
    return Atom(
        "integral",
        of=of,
        value=value,
        by=by,
        antiderivative=antiderivative,
        rates=rates,
        at_from=at_from,
        at_to=at_to,
    )


_BETWEEN = ("unknown", "exp", "log", "inverse", "root")
"""The kinds of atom in an integral that has its value by a proof between its ends."""


def _read_integral_between(
    atoms: Sequence[Atom],
    of: Polynomial,
    antiderivative: Polynomial,
    by: int,
    rates: dict[int, Polynomial],
    at_from: dict[int, Polynomial],
    at_to: dict[int, Polynomial],
) -> Atom:
    """Read an integral with a log, a root, or one over something in it.

    These have no value at some numbers, and a root has no rate where it is zero. So the
    fundamental theorem holds only on an interval that stays away from those, and that cannot be
    asked here, where no fact is known yet. This reads what can be: the kinds of atom, that only
    the parameter changes and that it has no bound, that the ends are polynomials in other
    unknowns, and that the antiderivative changes at the integrand wherever both have a value. The
    value is the antiderivative at the end less it at the start, with each atom made again there,
    from an atom that is in the list before this one.

    The atom is marked `between`. Nothing is known of it until its `integral` step, which asks
    for the order of the ends and for a proof that all of this has a value between them.
    """
    made_of = _made_of(atoms, of, antiderivative)
    _ask(
        all(atoms[atom].kind in _BETWEEN for atom in made_of),
        "an integral with a log, a root, or one over something is only of unknowns, e to a power, "
        "logs, roots, and one over these",
    )
    _ask(
        set(rates) == {by},
        "an integral with a log, a root, or one over something has exactly the rate of its "
        "parameter",
    )
    _ask(
        atoms[by].above is None,
        "the parameter of an integral with a log, a root, or one over something has no bound",
    )
    for one in (*at_from.values(), *at_to.values()):
        _ask(by not in _atoms_in(one), "the ends of an integral are values that do not change")
    needed: set[int] = set()
    change = _change(atoms, antiderivative, rates, needed)
    _ask(
        _vanishes(atoms, _add(change, of, -1)),
        "the antiderivative does not change at the integrand",
    )
    value = _add(
        _at(atoms, antiderivative, by, at_to[by]), _at(atoms, antiderivative, by, at_from[by]), -1
    )
    return Atom(
        "integral",
        of=of,
        value=value,
        by=by,
        antiderivative=antiderivative,
        rates=rates,
        at_from=at_from,
        at_to=at_to,
        between=True,
    )


def _read_motion(
    data: Json, atoms: Sequence[Atom]
) -> tuple[int, dict[int, Polynomial], dict[int, Polynomial], dict[int, Polynomial]]:
    """The parameter, rates and ends of an open integral, and of the one that closes it."""
    n = len(atoms)
    _ask(isinstance(data, dict), "an integral is not written as a list of its parts")
    by = data["by"]
    _ask(type(by) is int and 0 <= by < n, "an integral is over no such atom")
    _ask(atoms[by].kind == "unknown", "an integral is only over an unknown")
    rates: dict[int, Polynomial] = {}
    for atom, rate in data["rates"]:
        _ask(type(atom) is int and 0 <= atom < n, "a rate is for no such atom")
        _ask(atoms[atom].kind == "unknown", "only an unknown changes at a rate")
        _ask(atom not in rates, "an unknown has two rates")
        rates[atom] = _polynomial(rate, n)
    return by, rates, _read_ends(data["at_from"], atoms), _read_ends(data["at_to"], atoms)


def _check_motion(
    atoms: Sequence[Atom],
    by: int,
    rates: dict[int, Polynomial],
    at_from: dict[int, Polynomial],
    at_to: dict[int, Polynomial],
    inside: Sequence[Polynomial],
    waves: bool,
) -> tuple[set[int], set[int]]:
    """Check what makes an open integral one that a real motion has. Give what moves, and rates.

    Each unknown that changes along the integral is any C^1 function. Its rate is one other
    unknown that nothing else here is, so the rate is a free continuous function and is never
    itself differentiated. Any end values are then reached by some such function, if the ends of
    the parameter differ, and the closing step asks for that. The ends are values of unknowns that
    do not change along the integral. The parameter has the rate 1, and a sine or cosine is only
    of the parameter itself.
    """
    _ask(rates.get(by) == _number(1), "an integral is over a parameter that changes at the rate 1")
    moving = {atom for atom in rates if atom != by}
    drivers: list[int] = []
    for atom in sorted(moving):
        rate = rates[atom]
        _ask(
            len(rate) == 1 and next(iter(rate.values())) == 1 and len(next(iter(rate))) == 1,
            "an unknown that changes along an open integral changes at one other unknown",
        )
        [(driver, power)] = next(iter(rate))
        _ask(power == 1 and atoms[driver].kind == "unknown", "a rate is one other unknown")
        drivers.append(driver)
    bound = {by, *moving, *drivers}
    _ask(
        len(bound) == 1 + 2 * len(moving),
        "an unknown is the parameter, or changes, or is the rate of one change, and is only one",
    )
    _ask(set(at_from) == {by, *moving}, "an open integral has the start of each unknown that moves")
    _ask(set(at_to) == {by, *moving}, "an open integral has the end of each unknown that moves")
    for one in inside:
        for atom in _atoms_in(one):
            _ask(
                atoms[atom].kind == "unknown"
                or (atoms[atom].kind in ("sin", "cos") and atoms[atom].of == _atom(by)),
                "an open integral is only of polynomials in unknowns, sin(t), and cos(t)",
            )
    for ends in (at_from, at_to):
        for atom, end in ends.items():
            wave_end = atom == by and waves
            _ask(
                all(
                    atoms[a].kind == "unknown" or (wave_end and atoms[a].kind == "whole_turn")
                    for a in _atoms_in(end)
                ),
                "the end of an open integral is a polynomial in unknowns",
            )
            _ask(_atoms_in(end).isdisjoint(bound), "an end is a value that does not change")
            if wave_end:
                _ask(
                    _is_wave_integral_end(atoms, end, by),
                    "a wave integral end is only 0, one fixed ordinary angle, or whole_turn(k)",
                )
    return moving, set(drivers)


def _has_waves(atoms: Sequence[Atom], *formulas: Polynomial) -> bool:
    return any(atoms[atom].kind in ("sin", "cos") for one in formulas for atom in _atoms_in(one))


def _read_open_integral(data: Json, atoms: Sequence[Atom]) -> Atom:
    """An integral that is left open: a number that is not worked out, and has a value.

    Nothing says what it is. It is the integral of a continuous function, so it is a real number.
    Only a closing integral over the same motion and ends relates it to anything.
    """
    by, rates, at_from, at_to = _read_motion(data, atoms)
    of = _polynomial(data["of"], len(atoms))
    _check_motion(atoms, by, rates, at_from, at_to, [of], _has_waves(atoms, of))
    return Atom("open", of=of, by=by, rates=rates, at_from=at_from, at_to=at_to)


def _read_closing_integral(data: Json, atoms: Sequence[Atom]) -> Atom:
    """An integral whose value is `F(end) - F(start)` less an open integral, by the rule of parts.

    If F changes at A + B along the motion, then B is F at the ends less A. For F = u v, A is the
    integral of u v' and B that of u' v. The value is recomputed here from the rates of the motion,
    the ends are evaluated exactly, and the open integral has to be over the same motion and ends.
    """
    n = len(atoms)
    of = _polynomial(data["of"], n)
    antiderivative = _polynomial(data["antiderivative"], n)
    against = data["against"]
    _ask(type(against) is int and 0 <= against < n, "an integral closes no such atom")
    other = atoms[against]
    _ask(other.kind == "open", "only an open integral may be closed")
    by, rates, at_from, at_to = _read_motion(data, atoms)
    _ask(
        (by, rates, at_from, at_to) == (other.by, other.rates, other.at_from, other.at_to),
        "an integral has to be over the same motion and ends as the open one that it closes",
    )
    waves = _has_waves(atoms, of, antiderivative, other.of)
    _, drivers = _check_motion(atoms, by, rates, at_from, at_to, [of, antiderivative], waves)
    _ask(
        _atoms_in(antiderivative).isdisjoint(drivers),
        "the antiderivative may not be made of a rate, as a rate is never differentiated",
    )
    needed: set[int] = set()
    change = _change(atoms, antiderivative, rates, needed)
    _ask(
        _vanishes(atoms, _add(_add(change, other.of, -1), of, -1)),
        "the antiderivative does not change at the sum of the two integrands",
    )
    if waves:
        at_end = _put_wave_end(atoms, antiderivative, by, at_to[by], at_to)
        at_start = _put_wave_end(atoms, antiderivative, by, at_from[by], at_from)
    else:
        at_end = _put_atoms(antiderivative, at_to, keep=True)
        at_start = _put_atoms(antiderivative, at_from, keep=True)
    value = _add(_add(at_end, at_start, -1), _atom(against), -1)
    return Atom(
        "integral",
        of=of,
        value=value,
        by=by,
        antiderivative=antiderivative,
        rates=rates,
        at_from=at_from,
        at_to=at_to,
        against=against,
    )


def _read_abs_integral(
    data: Json,
    atoms: Sequence[Atom],
    of: Polynomial,
    antiderivative: Polynomial,
    by: int,
    rates: dict[int, Polynomial],
    at_from: dict[int, Polynomial],
    at_to: dict[int, Polynomial],
) -> Atom:
    """Read the integral of `factor * |wave|`, and work out its value from its parts.

    The wave is the sine or cosine of the parameter. On a stretch where it has one sign, the
    integrand is that sign times `factor * wave`, whose antiderivative F is shown to change at
    exactly `of = factor * wave`. With both ends a half number of pi, the stretches are the quarters
    of a half turn, and the sign of each is read off the exact values at its two ends. With other
    ends, F is zero where the wave is, so that the sign times F does not jump there, and the value
    is the magnitude of the wave times R at the ends, for F = wave R. With no antiderivative, this
    is a window, which has no value. Every sine and cosine here is of the parameter alone.
    """
    kind, opaque = data["wave"], data.get("opaque", False)
    _ask(kind in ("sin", "cos"), "a sign-split integral is of a sine or a cosine")
    _ask(type(opaque) is bool, "a window is yes or no")
    factor = _polynomial(data["factor"], len(atoms))
    _ask(set(rates) == {by}, "a sign-split integral has exactly the rate of its parameter")
    wave = _wave_atom(atoms, kind, _atom(by))
    _ask(wave is not None, "a sign-split integral has no wave of its parameter")
    assert wave is not None
    _ask(
        _abs_atoms_ok(atoms, factor, by) and _abs_atoms_ok(atoms, antiderivative, by),
        "a sign-split integral is only of sin(t), cos(t), and fixed unknowns",
    )
    _ask(
        _vanishes(atoms, _add(of, _times(factor, _atom(wave)), -1)),
        "the integrand of a sign-split integral is not its factor times its wave",
    )
    ends = (at_from[by], at_to[by])
    for end in ends:
        _ask(
            _pi_units(atoms, end) is not None or _is_wave_integral_end(atoms, end, by),
            "the end of a sign-split integral is only 0, one fixed angle, whole_turn(k), or a "
            "half number of pi",
        )
    plain = Atom(
        "integral",
        of=of,
        by=by,
        antiderivative=antiderivative,
        rates=rates,
        at_from=at_from,
        at_to=at_to,
        wave=kind,
        factor=factor,
        opaque=opaque,
    )
    if opaque:
        _ask(not antiderivative, "a window has no antiderivative")
        return plain
    needed: set[int] = set()
    change = _change(atoms, antiderivative, rates, needed)
    _ask(
        _vanishes(atoms, _add(change, of, -1)),
        "the antiderivative does not change at the integrand",
    )
    low, high = (_pi_units(atoms, end) for end in ends)
    value: Polynomial = {}
    if low is not None and high is not None:
        first, last = int(2 * low), int(2 * high)
        _ask(first <= last, "a sign-split integral runs from the lower end to the higher one")
        _ask(last - first <= _MOST_QUARTERS, "a sign-split integral crosses too many quarter turns")
        _spend(_TERM * len(atoms))
        waves = {
            n: a.kind for n, a in enumerate(atoms) if a.kind in ("sin", "cos") and a.of == _atom(by)
        }

        def at(quarter: int) -> Polynomial:
            return _put_atoms(
                antiderivative,
                {n: _number(_quarter_wave(kind_, quarter)) for n, kind_ in waves.items()},
                keep=True,
            )

        before = at(first)
        for quarter in range(first, last):
            after = at(quarter + 1)
            gain = _add(after, before, -1)
            value = _add(value, gain, _quarter_sign(kind, quarter))
            before = after
    else:
        part = _vanishing_part(atoms, antiderivative, by, kind)
        _ask(part is not None, "the antiderivative is not zero where the wave is, for these ends")
        assert part is not None
        for end, sign in ((ends[1], 1), (ends[0], -1)):
            size = _end_wave_magnitude(atoms, kind, end)
            value = _add(value, _times(size, _put_wave_end(atoms, part, by, end)), sign)
    return Atom(
        "integral",
        of=of,
        value=value,
        by=by,
        antiderivative=antiderivative,
        rates=rates,
        at_from=at_from,
        at_to=at_to,
        wave=kind,
        factor=factor,
    )


def _read_least(data: Json, atoms: Sequence[Atom]) -> Atom:
    """Read the least of finitely many polynomials in unknowns.

    There is at least one member, so that the set is not empty and has a least. Each member is a
    polynomial in unknowns, so that it has a value in every state and there is nothing to ask of
    it: finitely many numbers have a least, and it is one of them. A member may not be another
    least, a root, one over something, or an integral.
    """
    _ask(isinstance(data, list) and bool(data), "a least is of at least one formula")
    n = len(atoms)
    members = tuple(_polynomial(one, n) for one in data)
    for one in members:
        _ask(
            all(atoms[atom].kind == "unknown" for atom in _atoms_in(one)),
            "a least is only of polynomials in unknowns",
        )
    return Atom("least", members=members)
