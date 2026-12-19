"""Writing down the proofs that the prover found, for `certificates.py` to check.

Nothing here is trusted. If it writes something wrong, the checker refuses it. It can only lose a
proof, and then says so.

The prover has formulas of one polynomial over a product of others, and the checker has polynomials
in atoms. `_Table` turns one into the other. `_Writer` goes through a proof from its end, and writes
each fact before whatever uses it.
"""

from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from totum.language import Law

from totum.certificates import (
    FORMAT,
    Atom,
    Interval,
    Tube,
    _add,
    _atoms_in,
    _change,
    _has_a_value,
    _made_of,
    _power,
    _times,
    _total_integral,
    _vanishes,
    _window_parts,
)
from totum.errors import ChemError
from totum.intervals import Increase
from totum.methods import Asked, Method, Place, Went, WentBy
from totum.prover import (
    _PLAIN,
    ByLeast,
    ByRates,
    ByRoot,
    Claim,
    FromCircle,
    FromClaim,
    FromLaw,
    FromName,
    FromWindow,
    InProportion,
    Kept,
    NotZero,
    PolynomialProof,
    Proof,
    Shown,
    Sum,
    Unknown,
    Usable,
    Use,
    _a_case,
    _all_names_in,
    _Below,
    _between_given,
    _ends_gap,
    _Fact,
    _forgotten,
    _is_met,
    _is_unknown,
    _itself,
    _key,
    _mentions,
    _Name,
    _names,
    _names_in,
    _not_zero,
    _now,
    _one_put_in,
    _ordered_ends,
    _Part,
    _put_in,
    _replaced,
    _shown,
    _unknowns_in,
    _written_out,
)
from totum.prover import (
    _alone as _alone_in,
)

Polynomial = dict[tuple[tuple[int, int], ...], Fraction]
Step = list[Any]
_Place = tuple[Any, ...]
"""What a name is sorted by, so that its number does not depend on when it was made."""
_ONE: Polynomial = {(): Fraction(1)}


class NotWritten(ChemError):
    """A proof that could not be written down. It may still be right."""


def _names_in_waves(*formulas: Mapping[Any, Fraction]) -> list[_Name]:
    """Every sine and cosine in some polynomials of names."""
    found = {x for a in formulas for m in a for x, _ in m if _names[x].trig is not None}
    return [_names[x] for x in sorted(found)]


def _data(a: Polynomial) -> list[Any]:
    """A polynomial as `json` can write it."""
    return [[str(number), [list(pair) for pair in m]] for m, number in sorted(a.items())]


def _alone(atom: int) -> Polynomial:
    return {((atom, 1),): Fraction(1)}


class _Table:
    """The atoms of one statement, and how the formulas of the prover are written in them.

    The checker prints the terms of a formula in the order of the atoms. So that order may depend on
    what is written alone, and not on how it was found or on who wrote it first. The atoms of a
    formula that are not here yet get their numbers as `_place` sorts them, and `Book.number` writes
    what a statement says before why it is so.
    """

    def __init__(self) -> None:
        self.atoms: list[Atom] = []
        self.made_of: list[Any] = []
        """What the prover has for each: a name, or the polynomial that it is one over."""
        self._names: dict[object, int] = {}
        self._inverses: dict[Any, int] = {}
        self._places: dict[int, _Place] = {}
        self._here: set[int] = set()

    def _place(self, name: _Name) -> _Place:
        """Where a name goes among others: unknowns as they were made, then what is made of them.

        A root, say, is kept as the first formula that had it wrote it, perhaps in another theorem,
        and numbered as it was made. So its place comes from what it is of, and from neither.
        """
        if name.number not in self._places:
            self._places[name.number] = self._made(name)
        return self._places[name.number]

    def _made(self, name: _Name) -> _Place:
        if _is_unknown(name):
            return (0, name.number)
        if name.trig is not None:
            assert name.wave_angle is not None
            return (1, name.trig, self._formula_place(name.wave_angle))
        one = name.integral or name.opened
        if one is not None:
            ends = [
                tuple((n, self._formula_place(at)) for n, at in sorted(end.items()))
                for end in (one.at_from, one.at_to)
            ]
            return (1, "integral", self._place(one.by), self._polynomial_place(one.of), *ends)
        if name.least is not None:
            return (1, "least", *(self._polynomial_place(one) for one in name.least))
        kinds = {
            "exp": name.exp,
            "inverse": name.inverse,
            "log": name.log,
            "root": name.square,
            "whole turn": name.whole_turn_of,
        }
        for kind, of in kinds.items():
            if of is not None:
                return (1, kind, self._polynomial_place(of))
        return (1, "pi")

    def _polynomial_place(self, a: Mapping[Any, Fraction]) -> _Place:
        return tuple(
            sorted(
                (tuple(sorted((self._place(_names[x]), n) for x, n in monomial)), number)
                for monomial, number in a.items()
            )
        )

    def _formula_place(self, one: Unknown) -> _Place:
        below = sorted(
            (self._polynomial_place(key.base), power) for key, power in one.below.items()
        )
        return (self._polynomial_place(one.top), tuple(below))

    def _names_first(self, *polynomials: Mapping[Any, Fraction]) -> None:
        """Give each name in these that is not here yet its number, in the order of `_place`."""
        new = {x for a in polynomials for monomial in a for x, _ in monomial} - self._here
        for name in sorted((_names[x] for x in new), key=self._place):
            self.name(name)
        self._here |= new

    def _bases(self, keys: Iterable[_Below]) -> None:
        """Number one over each of these, if it has no number, in the order of what it is over."""
        new = (key.base for key in keys if _key(key.base) not in self._inverses)
        for base in sorted(new, key=self._polynomial_place):
            self.inverse(base)

    def _new(self, atom: Atom, made_of: Any) -> int:
        self.atoms.append(atom)
        self.made_of.append(made_of)
        return len(self.atoms) - 1

    def name(self, name: _Name) -> int:
        """The atom for a name: an unknown, a root, one over something, or an integral."""
        if name.integral is not None:
            return self.integral(name)
        if name.opened is not None:
            return self.opened(name)
        if name.least is not None:
            return self.least(name)
        if name.inverse is not None:
            return self.inverse(name.inverse, name.squared)
        if name.exp is not None or name.log is not None:
            if name.number not in self._names:
                # What it is made of comes first, as the checker reads the atoms in order.
                inside = self.polynomial(name.exp if name.exp is not None else name.log or {})
                kind = "exp" if name.exp is not None else "log"
                self._names[name.number] = self._new(Atom(kind, of=inside), name)
            return self._names[name.number]
        if name.trig is not None:
            key: object = name.number
            if key not in self._names:
                wave_angle = name.wave_angle
                assert wave_angle is not None
                angle = self.formula(wave_angle)
                atom = self._new(Atom(name.trig, of=angle), name)
                self._names[key] = atom
            return self._names[key]
        if name.pi_symbol:
            if "pi" not in self._names:
                self._names["pi"] = self._new(Atom("pi"), name)
            return self._names["pi"]
        if name.whole:
            key = ("whole", name.number)
            if key not in self._names:
                taken = {one.name for one in self.atoms}
                text, again = name.text, 1
                while text in taken:
                    again += 1
                    text = f"{name.text} #{again}"
                atom = self._new(Atom("whole", name=text), name)
                self._names[key] = atom
            return self._names[key]
        if name.whole_turn:
            key = ("whole_turn", name.number)
            if key not in self._names:
                of = self.polynomial(name.whole_turn_of or {})
                atom = self._new(Atom("whole_turn", of=of), name)
                self._names[key] = atom
            return self._names[key]
        if name.number not in self._names:
            if name.square is not None:
                atom = self._new(Atom("root", of=self.polynomial(name.square)), name)
            else:
                # The first free name: the display name itself, or one with a number no other has.
                taken = {one.name for one in self.atoms}
                text, again = name.text, 1
                while text in taken:
                    again += 1
                    text = f"{name.text} #{again}"
                atom = self._new(
                    Atom("unknown", text, above=name.above, below=name.below, range=name.between),
                    name,
                )
            self._names[name.number] = atom
        return self._names[name.number]

    def least(self, name: _Name) -> int:
        """The atom for the least of some polynomials, with the unknowns in them before it."""
        if name.number not in self._names:
            assert name.least is not None
            members = tuple(self.polynomial(member) for member in name.least)
            self._names[name.number] = self._new(Atom("least", members=members), name)
        return self._names[name.number]

    def integral(self, name: _Name) -> int:
        """The atom for a definite integral, with every atom that it is made of before it."""
        if name.number in self._names:
            return self._names[name.number]
        one = name.integral
        assert one is not None
        # Each atom that the integral is made of comes first, as the checker reads them in order.
        by = self.name(one.by)
        against = None if one.against is None else self.name(one.against)
        of = self.polynomial(one.of)
        antiderivative = self.polynomial(one.antiderivative)
        rates = {
            self.name(_names[number]): self.polynomial(rate.top)
            for number, rate in sorted(one.rates.items())
        }
        at_from = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_from.items())
        }
        at_to = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_to.items())
        }
        # The checker rebuilds each wave of the antiderivative at both ends from atoms that are
        # there already. They are written even where they cancel in the value, as at `start == end`.
        # So it does each e to a power, which may be inside another.
        with_e = any(name.exp is not None for name in _all_names_in(one.antiderivative))
        if with_e or any(name.trig is not None for name in _names_in(one.antiderivative)):
            wide = Unknown(one.antiderivative, {}, _PLAIN)
            for ends in (one.at_from, one.at_to):
                if ends:
                    self.polynomial(_replaced(wide, ends, with_e).top)
        for at_end in one.at_ends:
            # Each log, root, and division at an end, also where they cancel in the value.
            self.polynomial(at_end)
        if one.between:
            # The second checker's rate of a log is over what it is the log of, and its rate of a
            # root is over the root. It looks for those atoms, however the integrand was written.
            for part in _all_names_in(one.antiderivative, one.of):
                if part.log is not None:
                    self.inverse(part.log)
                elif part.square is not None:
                    self.inverse({((part.number, 1),): Fraction(1)})
        value = self.polynomial(one.value)
        for wave in _names_in_waves(one.antiderivative, one.of):
            # The rate of a wave needs the other wave of its angle, and it has to come before.
            if wave.partner is not None:
                self.name(_names[wave.partner])
        factor = self.polynomial(one.factor or {})
        atom = self._new(
            Atom(
                "integral",
                of=of,
                value=value,
                by=by,
                antiderivative=antiderivative,
                rates=rates,
                at_from=at_from,
                at_to=at_to,
                against=against,
                wave=one.wave,
                factor=factor,
                opaque=one.opaque,
                between=one.between,
            ),
            name,
        )
        self._names[name.number] = atom
        return atom

    def opened(self, name: _Name) -> int:
        """The atom for an open integral, with every atom that it is made of before it."""
        if name.number in self._names:
            return self._names[name.number]
        one = name.opened
        assert one is not None
        by = self.name(one.by)
        of = self.polynomial(one.of)
        rates = {
            self.name(_names[number]): self.polynomial(rate.top)
            for number, rate in sorted(one.rates.items())
        }
        at_from = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_from.items())
        }
        at_to = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_to.items())
        }
        atom = self._new(
            Atom("open", of=of, by=by, rates=rates, at_from=at_from, at_to=at_to), name
        )
        self._names[name.number] = atom
        return atom

    def inverse(self, base: Mapping[Any, Fraction], squared: Any = None) -> int:
        """The atom for one over a polynomial of the prover."""
        key = _key(base)
        if key not in self._inverses:
            of = self.polynomial(base)
            self._inverses[key] = self._new(Atom("inverse", of=of), (dict(base), squared))
        return self._inverses[key]

    def polynomial(self, a: Mapping[Any, Fraction]) -> Polynomial:
        """A polynomial in names, as one in atoms."""
        self._names_first(a)
        total: Polynomial = {}
        for monomial, number in a.items():
            pairs = sorted((self.name(_names[x]), n) for x, n in monomial)
            total[tuple(pairs)] = total.get(tuple(pairs), Fraction(0)) + number
        return total

    def formula(self, one: Unknown) -> Polynomial:
        """A formula as a polynomial: what it is divided by becomes a product of atoms."""
        total = self.polynomial(one.top)
        self._bases(one.below)
        for key, power in one.below.items():
            total = _times(total, _power(_alone(self.inverse(key.base)), power))
        return total

    def sum(self, one: Unknown) -> Polynomial:
        """A formula as the sum that it was written as, which has smaller terms than one fraction.

        It falls back on the fraction if the two are not seen to be the same.
        """
        self._names_first(*one.pieces.values())
        self._bases(key for below in one.pieces for key, _ in below)
        total: Polynomial = {}
        for below, top in one.pieces.items():
            part = self.polynomial(top)
            for key, power in below:
                part = _times(part, _power(_alone(self.inverse(key.base)), power))
            total = _add(total, part)
        whole = self.formula(one)
        return total if _vanishes(self.atoms, _add(total, whole, -1)) else whole

    def claim(self, claim: Claim) -> list[Any]:
        """A claim as `json` can write it."""
        return [claim.kind, _data(self.formula(claim.of))]

    def construction(
        self, formula: Unknown, *, new_atoms: bool, variable_inverses: bool
    ) -> list[list[Any]]:
        """Write the arithmetic operations retained from the construction of a polynomial."""
        nodes: list[list[Any]] = []
        known: dict[int, int] = {}
        covers: dict[int, set[int]] = {}

        def partial_atom(one: Unknown, kind: str) -> _Name | None:
            names = _names_in(one.top)
            if (
                len(names) == 1
                and one.top == {((names[0].number, 1),): Fraction(1)}
                and not one.below
                and (names[0].square is not None if kind == "sqrt" else names[0].log is not None)
            ):
                return names[0]
            return None

        def positive_unknown(one: Unknown) -> _Name | None:
            name = _alone_in(one)
            return name if name is not None and name.above is not None and name.above >= 0 else None

        def visit(one: Unknown) -> int:
            if id(one) in known:
                return known[id(one)]
            if one.below and not variable_inverses:
                raise NotWritten("this construction has no positive bound for a divisor")
            step: list[Any]
            included: set[int] = set()

            def child(value: Unknown) -> int:
                index = visit(value)
                included.update(covers[id(value)])
                return index

            def entries(values: tuple[object, ...]) -> list[int]:
                written = []
                for value in values:
                    if not isinstance(value, Unknown):
                        raise NotWritten("a construction entry must have an exact formula")
                    written.append(child(value))
                return written

            match one._construction or one.shape:
                case (("+" | "*") as op, Unknown() as a, Unknown() as b):
                    step = [op, child(a), child(b)]
                case ("neg", Unknown() as a):
                    step = ["neg", child(a)]
                case ("^", Unknown() as a, int() as power) if power >= 0:
                    step = ["^", child(a), power]
                case ("inv", Unknown() as a) if set(a.top) <= {()}:
                    step = ["inv", child(a)]
                case ("inv", Unknown() as a) if (
                    variable_inverses and positive_unknown(a) is not None
                ):
                    step = ["inv", child(a), self.inverse(a.top)]
                case (("sqrt" | "log") as op, Unknown() as a):
                    atom = partial_atom(one, op)
                    step = [op, child(a), atom]
                    if atom is not None:
                        included.add(atom.number)
                case ("exp", Unknown() as a):
                    step = ["exp", child(a), _alone_in(one)]
                case ("cross", axis, tuple() as left, tuple() as right):
                    step = ["cross", axis, entries(left), entries(right)]
                case ("det", tuple() as rows):
                    step = ["det", [entries(row) for row in rows]]
                case None if not one.top or set(one.top) == {()}:
                    step = ["number", str(one.top.get((), Fraction(0)))]
                case None if (name := _alone_in(one)) is not None and _is_unknown(name):
                    step = ["atom", name]
                case _:
                    raise NotWritten("this formula has no recorded polynomial construction")
            if not one.needs <= included:
                raise NotWritten(
                    "this construction does not record every root or logarithm it uses"
                )
            index = len(nodes)
            nodes.append(step)
            known[id(one)] = index
            covers[id(one)] = included
            return index

        if formula.shape is None and formula._construction is None:
            return []
        try:
            visit(formula)
        except NotWritten:
            return []
        references = [(step, 1) for step in nodes if step[0] == "atom"]
        references.extend(
            (step, 2) for step in nodes if step[0] in ("exp", "sqrt", "log") and step[2] is not None
        )
        if not new_atoms and any(
            step[index].number not in self._names for step, index in references
        ):
            return []
        for step, index in references:
            step[index] = self.name(step[index])
        return nodes

    def data(self) -> list[Any]:
        """All atoms as `json` can write them."""
        found: list[Any] = []
        for atom in self.atoms:
            if atom.kind == "unknown":
                fields: dict[str, Any] = {"name": atom.name}
                if atom.above is not None:
                    fields["above"] = str(atom.above)
                if atom.below is not None:
                    fields["below"] = str(atom.below)
                if atom.range is not None:
                    fields["between"] = [str(bound) for bound in atom.range]
                found.append(fields)
            elif atom.kind == "least":
                found.append({"least": [_data(member) for member in atom.members]})
            elif atom.kind == "integral":
                written: dict[str, Any] = {
                    "of": _data(atom.of),
                    "by": atom.by,
                    "antiderivative": _data(atom.antiderivative),
                    "rates": [[n, _data(of)] for n, of in sorted(atom.rates.items())],
                    "at_from": [[n, _data(of)] for n, of in sorted(atom.at_from.items())],
                    "at_to": (
                        [[n, _data(of)] for n, of in sorted(atom.at_to.items())]
                        if atom.at_to
                        else None
                    ),
                }
                if atom.against is not None:
                    written["against"] = atom.against
                if atom.wave:
                    written |= {
                        "wave": atom.wave,
                        "factor": _data(atom.factor),
                        "opaque": atom.opaque,
                    }
                found.append({"integral": written})
            elif atom.kind == "open":
                found.append(
                    {
                        "open_integral": {
                            "of": _data(atom.of),
                            "by": atom.by,
                            "rates": [[n, _data(of)] for n, of in sorted(atom.rates.items())],
                            "at_from": [[n, _data(of)] for n, of in sorted(atom.at_from.items())],
                            "at_to": [[n, _data(of)] for n, of in sorted(atom.at_to.items())],
                        }
                    }
                )
            elif atom.kind in ("pi", "whole", "whole_turn", "sin", "cos"):
                if atom.kind == "whole":
                    found.append({"whole": atom.name})
                else:
                    found.append({atom.kind: _data(atom.of)})
            else:
                found.append({atom.kind: _data(atom.of)})
        return found


class _Writer:
    """The steps of one proof, at one moment. `whole` says which claims may be taken as they are."""

    def __init__(
        self,
        book: Book,
        table: _Table,
        whole: Callable[[Claim], bool],
        moving: frozenset[int] = frozenset(),
        moves: set[int] | None = None,
    ) -> None:
        self.book, self.table, self.whole, self.moving = book, table, whole, moving
        self.moves = moves or set()
        self.steps: list[Step] = []
        self.count = 0
        self.exist: set[int] = set()
        self.claims: dict[int, int] = {}
        self.proofs: dict[int, int] = {}
        self.signs: dict[tuple[int, str], int] = {}
        self.keep: list[object] = []
        """What the numbers in the tables above are the `id` of, so that none is used again."""

    def add(self, *step: Any) -> int:
        """Write a step that adds one fact, and give the number of that fact."""
        self.steps.append(list(step))
        self.count += 1
        return self.count - 1

    @contextmanager
    def within(self, given: Sequence[Claim]) -> Iterator[None]:
        """Ask the prover with this much given."""
        before, moving = _now.given[:], _now.moving
        _now.given[:], _now.moving = given, self.moving
        try:
            yield
        finally:
            _now.given[:], _now.moving = before, moving

    # --- What has a value. ---

    def let_exist(self, atoms: set[int], given: Sequence[Claim]) -> None:
        """Show that each of these atoms has a value."""
        for atom in sorted(atoms):
            if not self.make_exist(atom, given):
                raise NotWritten("no proof was found that a part of a formula has a value")

    def make_exist(self, atom: int, given: Sequence[Claim]) -> bool:
        """Show that one atom has a value, if that can be done."""
        one = self.table.atoms[atom]
        if one.kind in ("unknown", "open") or atom in self.exist:
            return True
        if one.kind == "integral" and one.opaque:
            self.let_exist(set(_window_parts(one)), given)
            self.exist.add(atom)
            return True
        if one.kind == "integral":
            self.integral_step(atom, given)
            return True
        if one.kind == "least":
            self.least_step(atom, 0, given)
            return True
        if one.kind in ("pi", "whole", "whole_turn"):
            self.exist.add(atom)
            return True
        if one.kind in ("sin", "cos"):
            if not all(self.make_exist(part, given) for part in sorted(_atoms_in(one.of))):
                return False
            self.exist.add(atom)
            return True
        if not all(self.make_exist(part, given) for part in sorted(_atoms_in(one.of))):
            return False
        if one.kind == "exp":
            # e to a power has a value wherever the power does, and is above zero there.
            self.signs[atom, "exp"] = self.add("exp", atom)
            self.exist.add(atom)
            return True
        moves = atom in self._closed(self.moves)
        # In a motion, all that is in the rates has a value. So a long search for why is only for
        # what they do not have, and for what is given just so, which says more.
        why = self.why_it_exists(atom, given) if not moves or self._is_given(atom, given) else None
        if why is None and moves:
            self.steps.append(["moving"])
            self.exist |= self._closed(self.moves)
            return True
        if why is None:
            return False
        fact = self.add("exists", atom, why)
        self.exist.add(atom)
        if one.kind == "root":
            self.signs[atom, "root"] = fact
        if one.kind == "log":
            self.signs[atom, "log"] = fact
        return True

    def _is_given(self, atom: int, given: Sequence[Claim]) -> bool:
        """Whether a claim is about just what an atom is a root of, or one over, up to a number."""
        of = self.table.atoms[atom].of
        for claim in given:
            one = self.table.formula(claim.of)
            if one.keys() == of.keys() and len({one[m] / of[m] for m in of}) == 1:
                return True
        return False

    def _closed(self, atoms: set[int]) -> set[int]:
        found, waiting = set(), list(atoms)
        while waiting:
            atom = waiting.pop()
            if atom not in found:
                found.add(atom)
                one = self.table.atoms[atom]
                if one.kind == "integral":
                    waiting += [*_atoms_in(one.value), *(_window_parts(one) if one.opaque else [])]
                else:
                    waiting += _atoms_in(one.of)
        return found

    def why_it_exists(self, atom: int, given: Sequence[Claim]) -> int | None:
        """A fact that gives an atom its value: what is under a root, or is divided by."""
        given = self.without(atom, given)
        made_of = self.table.made_of[atom]
        if self.table.atoms[atom].kind == "log":
            # A log has a value where what it is the log of is above zero.
            with self.within(given):
                found = _shown(made_of.log, True)
            return self.polynomial_proof(found, given) if found else None
        if self.table.atoms[atom].kind == "root":
            with self.within(given):
                found = _shown(made_of.square, False, made_of.squares)
            return self.polynomial_proof(found, given) if found else None
        base, squared = made_of
        if squared is not None:
            return self.positive(atom, given)
        with self.within(given):
            why = _not_zero(base)
        return self.not_zero(why, given) if why else None

    def without(self, atom: int, given: Sequence[Claim]) -> list[Claim]:
        """The claims that have a value whether an atom has one or not. Only those can show that."""
        return [
            claim
            for claim in given
            if atom not in self._closed(_atoms_in(self.table.formula(claim.of)))
        ]

    def positive(self, atom: int, given: Sequence[Claim]) -> int | None:
        """That what an atom is one over is above zero."""
        if (atom, "base") not in self.signs:
            given = self.without(atom, given)
            base, squared = self.table.made_of[atom]
            with self.within(given):
                found = _shown(base, True)
                why = _not_zero(squared) if not found and squared is not None else None
            if found:
                fact = self.polynomial_proof(found, given)
            elif why:
                fact = self.add("square", self.not_zero(why, given))
            else:
                return None
            self.signs[atom, "base"] = fact
        return self.signs[atom, "base"]

    def above_zero(self, atom: int, power: int, given: Sequence[Claim]) -> list[int]:
        """Facts whose product is a power of one over something, and that are all above zero."""
        self.let_exist(_atoms_in(_alone(atom)), given)
        base = self.positive(atom, given)
        if base is not None:
            if (atom, "inverse") not in self.signs:
                parts = [["1", [-1, base], []], ["1", [], []]]
                self.signs[atom, "inverse"] = self.add("absurd", ">", _data(_alone(atom)), parts)
            return [self.signs[atom, "inverse"]] * power
        if power % 2:
            raise NotWritten("no proof was found of the sign of what a formula is divided by")
        if (atom, "inverse square") not in self.signs:
            self.signs[atom, "inverse square"] = self.add("square", self.inverse_not_zero(atom))
        return [self.signs[atom, "inverse square"]] * (power // 2)

    def inverse_not_zero(self, atom: int) -> int:
        """That one over something is not zero, as the product of the two is 1."""
        one = self.add("sum", ">", _data(_ONE), [["1", [], []]])
        return self.add("nonzero", _data(_alone(atom)), _data(self.table.atoms[atom].of), one)

    def integral_step(self, atom: int, given: Sequence[Claim]) -> int:
        """The fundamental theorem for one integral: it is its antiderivative at the ends."""
        if (atom, "integral") not in self.signs:
            one = self.table.atoms[atom]
            needed = _atoms_in(one.value)
            if not one.between:
                # With a log, a root, or a division, these have a value only between the ends.
                needed |= _atoms_in(one.of) | _atoms_in(one.antiderivative)
            for poly in (*one.rates.values(), *one.at_from.values(), *one.at_to.values()):
                needed |= _atoms_in(poly)
            self.let_exist(needed, given)
            made = self.table.made_of[atom]
            if one.against is not None and set(one.rates) != {one.by}:
                # An unknown changes along it, so its two ends have to be shown to differ.
                gap = _ends_gap(made.integral)
                with self.within(given):
                    found = _shown(gap, True) or _shown({m: -c for m, c in gap.items()}, True)
                if not found:
                    raise NotWritten("no proof was found that the ends of an integral differ")
                apart = self.polynomial_proof(found, given)
                self.signs[atom, "integral"] = self.add("integral", atom, apart)
            elif one.between:
                self.signs[atom, "integral"] = self.add(
                    "integral", atom, *self.between_ends(atom, given)
                )
            else:
                self.signs[atom, "integral"] = self.add("integral", atom)
            self.exist.add(atom)
        return self.signs[atom, "integral"]

    def between_ends(self, atom: int, given: Sequence[Claim]) -> tuple[int, list[Step]]:
        """For an integral with a log, a root, or a division: that its ends are in order, and a
        proof that all of it has a value for any one number of its parameter between them.

        That proof is written apart, as the one inside `increases` is. It begins with where the
        parameter is, and takes from the facts around it only what says nothing of the parameter.
        """
        one, made = self.table.atoms[atom], self.table.made_of[atom].integral
        with self.within(given):
            ends = _ordered_ends(made)
            if ends is None:
                raise NotWritten("no proof was found that the ends of an integral are in order")
            low, high = ends
            way = 1 if low is made.at_from[made.by.number] else -1
            gap = {m: way * c for m, c in _ends_gap(made).items()}
            found = _shown(gap, False, quick=True)
            assert found is not None
            between = _between_given(made, low, high)
        ordered = self.polynomial_proof(found, given)
        inside = _Inside(self, made.by.number, (between[0], between[1]), between[2:], given)
        needed: set[int] = set()
        _change(self.table.atoms, one.antiderivative, one.rates, needed)
        needed |= _made_of(self.table.atoms, one.of, one.antiderivative)
        inside.let_exist(needed, between)
        return ordered, inside.steps

    def least_step(self, atom: int, which: int, given: Sequence[Claim]) -> int:
        """What a least is, as one fact: not above one member, or the product of the gaps is 0."""
        if (atom, f"least {which}") not in self.signs:
            one = self.table.atoms[atom]
            self.let_exist({a for member in one.members for a in _atoms_in(member)}, given)
            self.signs[atom, f"least {which}"] = self.add("least", atom, which)
            self.exist.add(atom)
        return self.signs[atom, f"least {which}"]

    def base_above_zero(self, atom: int, power: int, given: Sequence[Claim]) -> list[int]:
        """Facts whose product is a power of what an atom is one over, all above zero."""
        base = self.positive(atom, given)
        if base is not None:
            return [base] * power
        if power % 2:
            raise NotWritten("no proof was found of the sign of what a formula is divided by")
        if (atom, "base square") not in self.signs:
            with self.within(given):
                why = _not_zero(self.table.made_of[atom][0])
            if why is None:
                raise NotWritten("no proof was found that a formula does not divide by zero")
            self.signs[atom, "base square"] = self.add("square", self.not_zero(why, given))
        return [self.signs[atom, "base square"]] * (power // 2)

    # --- Claims. ---

    def claim(self, claim: Claim, given: Sequence[Claim]) -> int:
        """The fact that a claim among those given is true."""
        if id(claim) in self.claims:
            return self.claims[id(claim)]
        if isinstance(claim.shown_by, Proof):
            fact = self.proof(claim.shown_by)
        elif isinstance(claim.shown_by, Use):
            fact = self.use(claim.shown_by, self._before(claim, given))
        elif isinstance(claim.shown_by, Kept):
            fact = self.kept(claim, claim.shown_by, given)
        elif isinstance(claim.shown_by, ByRates):
            fact = self.by_rates(claim)
        else:
            fact = self._taken(claim, self._before(claim, given))
        self.claims[id(claim)] = fact
        self.keep.append(claim)
        return fact

    def by_rates(self, claim: Claim) -> int:
        """That something is not zero, as it times one over it is 1, and a rate has the latter."""
        base = self.table.inverse(claim.of.top)
        if base not in self.exist:
            self.steps.append(["moving"])
            self.exist |= self._closed(self.moves)
        one = self.add("sum", ">", _data(_ONE), [["1", [], []]])
        return self.add("nonzero", _data(self.table.formula(claim.of)), _data(_alone(base)), one)

    def _before(self, claim: Claim, given: Sequence[Claim]) -> list[Claim]:
        """What was given before a claim. Only that may show that the claim has a value."""
        for n, one in enumerate(given):
            if one is claim:
                return list(given[:n])
        raise NotWritten(f"'{claim}' is used and was never given")

    def _taken(self, claim: Claim, before: Sequence[Claim]) -> int:
        formula = self.table.formula(claim.of)
        whole = not all(self.make_exist(atom, before) for atom in sorted(_atoms_in(formula)))
        if whole and not self.whole(claim):
            raise NotWritten(f"no proof was found that '{claim}' has a value")
        fact = self.add("given", claim.kind, _data(formula), whole)
        if whole:
            self.exist |= self._closed(_atoms_in(formula))
        return fact

    def fact(self, fact: _Fact, given: Sequence[Claim]) -> int:
        """One of the facts that a sum is made of."""
        if id(fact) in self.proofs:
            return self.proofs[id(fact)]
        why = fact.why
        if isinstance(why, Sum):
            found = self.polynomial_proof(why, given)
        elif isinstance(why, FromCircle):
            # The checker knows the circle itself, so no parts are needed.
            formula = self.table.polynomial(fact.of)
            self.let_exist(_atoms_in(formula), given)
            found = self.add("sum", "==", _data(formula), [])
        elif isinstance(why, FromClaim):
            found = self._from_claim(fact, why, given)
        elif isinstance(why, FromName):
            found = self._from_name(fact, why, given)
        elif isinstance(why, FromWindow):
            found = self._from_window(fact, why, given)
        elif isinstance(why, FromLaw):
            found = self._from_law(fact, why, given)
        else:
            raise NotWritten("a fact does not say where it is from")
        self.proofs[id(fact)] = found
        self.keep.append(fact)
        return found

    def _from_claim(self, fact: _Fact, why: FromClaim, given: Sequence[Claim]) -> int:
        known = self.claim(why.claim, given)
        twice = 1
        if why.claim.kind == "!=":  # The fact is about its square, which is above zero.
            known, twice = self.add("square", known), 2
        facts = [known]
        if not why.split:
            for key, power in why.claim.of.below.items():
                facts += self.base_above_zero(self.table.inverse(key.base), twice * power, given)
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        kind = ">" if fact.strict else ">="
        return self.add("sum", kind, _data(formula), [["-1" if why.turned else "1", facts, []]])

    def _from_window(self, fact: _Fact, why: FromWindow, given: Sequence[Claim]) -> int:
        """The window rule: the three orders of the ends are facts, or the same formula twice."""
        inner, outer = self.table.name(why.inner), self.table.name(why.outer)
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        orders = []
        for premise in why.premises:
            if premise is None:
                orders.append(self.add("sum", ">=", _data({}), []))
            else:
                orders.append(self.fact(premise, given))
        return self.add("window", inner, outer, *orders)

    def _from_law(self, fact: _Fact, why: FromLaw, given: Sequence[Claim]) -> int:
        """A law of e and log. Each has a step in the checker, which works out what it says."""
        atoms = [self.table.name(one) for one in why.names]
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        steps = {
            "exp add": "exp_add",
            "exp zero": "exp_zero",
            "exp log": "exp_log",
            "log exp": "log_exp",
        }
        if why.says in ("exp mono", "log mono"):
            assert why.fact is not None
            return self.add(why.says.replace(" ", "_"), *atoms, self.fact(why.fact, given))
        same = self.add(steps[why.says], *atoms)
        return self.add("sum", ">=", _data(formula), [["-1" if why.turned else "1", [same], []]])

    def _from_name(self, fact: _Fact, why: FromName, given: Sequence[Claim]) -> int:
        atom = self.table.name(why.name)
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        if why.says in ("integral", "integral turned"):
            same = self.integral_step(atom, given)
            number = "1" if why.says == "integral" else "-1"
            return self.add("sum", ">=", _data(formula), [[number, [same], []]])
        if why.says in ("least", "least turned"):
            same = self.least_step(atom, why.index, given)
            number = "1" if why.says == "least" else "-1"
            return self.add("sum", ">=", _data(formula), [[number, [same], []]])
        if why.says in ("one", "one turned"):
            return self.add("sum", ">=", _data(formula), [])
        if why.name.exp is not None:
            if why.says == "sign":
                if (atom, "exp") not in self.signs:
                    # It has a value as the motion gives it one, and is above zero for all that.
                    self.signs[atom, "exp"] = self.add("exp", atom)
                return self.signs[atom, "exp"]
            return self.add("exp_bound", atom)
        if why.name.log is not None:
            return self.add("log_bound", atom)
        if why.name.inverse is not None:
            [found] = self.above_zero(atom, 1, given)
            return found
        if why.name.square is not None:
            if (atom, "root") not in self.signs:
                # It was taken to have a value. Then what it is the root of is its square.
                of = self.table.atoms[atom].of
                square = self.add("sum", ">=", _data(of), [["1", [], [_data(_alone(atom))]]])
                self.signs[atom, "root"] = self.add("exists", atom, square)
            return self.signs[atom, "root"]
        if why.says == "below bound":
            return self.add("below", atom)
        if why.says.startswith("between"):
            return self.add("between_bound", atom, 0 if why.says.endswith("lower") else 1)
        bound = self.add("above", atom)
        if why.says == "bound":
            return bound
        parts = [["1", [bound], []], [str(why.name.above), [], []]]
        return self.add("sum", ">", _data(formula), parts)

    # --- Proofs. ---

    def polynomial_proof(self, proof: PolynomialProof, given: Sequence[Claim]) -> int:
        """That a polynomial is above zero, or not below it."""
        if id(proof) in self.proofs:
            return self.proofs[id(proof)]
        goal, kind = self.table.polynomial(proof.goal), ">" if proof.strict else ">="
        self.let_exist(_atoms_in(goal), given)
        if isinstance(proof, ByLeast):
            members = [self.polynomial_proof(one, given) for one in proof.members]
            atom = self.table.name(proof.name)
            self.let_exist({atom}, given)
            found = self.add("lower", kind, _data(goal), atom, members)
        elif isinstance(proof, ByRoot):
            larger = self.polynomial_proof(proof.larger, given)
            gap = self.polynomial_proof(proof.gap, given)
            # With goal = a + b, t = -goal, and a the larger: t^2 + 2 t a + (a^2 - b^2) is 0.
            parts = [["1", [-1, -1], []], ["2", [-1, larger], []], ["1", [gap], []]]
            found = self.add("absurd", kind, _data(goal), parts)
        else:
            written = [self._part(part, proof.against, given) for part in proof.parts]
            word = "sum" if proof.against is None else "absurd"
            found = self.add(word, kind, _data(goal), written)
        self.proofs[id(proof)] = found
        self.keep.append(proof)
        return found

    def _part(self, part: _Part, against: _Fact | None, given: Sequence[Claim]) -> list[Any]:
        number, facts, squares = part
        roots = [self.table.polynomial(one) for one in squares]
        for one in roots:
            self.let_exist(_atoms_in(one), given)
        known = [
            -1 if one is against else self.fact(one, given)
            for one in self._unpacked(facts, against)
        ]
        return [str(number), known, [_data(one) for one in roots]]

    def _unpacked(self, facts: Sequence[_Fact], against: _Fact | None) -> list[_Fact]:
        """The facts of a part, where a product that has `against` in it is put as its factors.

        `against` is only a fact in the proof that it is not so. A product of it with others is
        a part in that proof, and its factors are what the checker takes, so a product that has
        it is not a fact of its own.
        """
        found: list[_Fact] = []
        for one in facts:
            why = one.why
            if (
                against is not None
                and isinstance(why, Sum)
                and why.against is None
                and len(why.parts) == 1
                and why.parts[0][0] == 1
                and not why.parts[0][2]
                and self._has(why.parts[0][1], against)
            ):
                found += self._unpacked(why.parts[0][1], against)
            else:
                found.append(one)
        return found

    def _has(self, facts: Sequence[_Fact], against: _Fact) -> bool:
        """Whether `against` is one of these facts, or a factor of a product among them."""
        for one in facts:
            why = one.why
            if one is against:
                return True
            if (
                isinstance(why, Sum)
                and len(why.parts) == 1
                and not why.parts[0][2]
                and self._has(why.parts[0][1], against)
            ):
                return True
        return False

    def not_zero(self, why: NotZero, given: Sequence[Claim]) -> int:
        """That a polynomial is not zero."""
        goal = self.table.polynomial(why.of)
        self.let_exist(_atoms_in(goal), given)
        if why.by is not None:
            shown = self.polynomial_proof(why.by, given)
            return self.add("nonzero", _data(goal), _data({(): Fraction(why.sign)}), shown)
        if why.claim is not None:
            known = self.claim(why.claim, given)
            monomial = next(iter(goal))
            # The claim is a multiple of it, over what the claim is divided by.
            times = self.table.polynomial(_written_out(why.claim.of.top))
            part: Polynomial = {(): times[monomial] / goal[monomial]}
            for key, power in why.claim.of.below.items():
                part = _times(part, _power(_alone(self.table.inverse(key.base)), power))
            return self.add("nonzero", _data(goal), _data(part), known)
        if why.root_of is not None:
            inside = self.not_zero(why.root_of, given)
            # With a goal of c r, for a root r, that is c r times r / c.
            [(monomial, number)] = goal.items()
            return self.add("nonzero", _data(goal), _data({monomial: 1 / number}), inside)
        [(monomial, number)] = why.of.items()
        one = self.add("sum", ">", _data(_ONE), [["1", [], []]])
        known_numbers = [self.add("nonzero", _data({(): number}), _data({(): 1 / number}), one)]
        for factor, (_, power) in zip(why.factors, monomial, strict=True):
            known_numbers += [self.not_zero(factor, given)] * power
        return self.add("factors", _data(goal), known_numbers)

    def increase(self, proof: Increase) -> int:
        """That a polynomial does not fall between two ends, as its rate does not fall below zero.

        The proof of the rate is written apart, in a run that begins with two facts: that the
        runner is not below the start and not above the end. Of the facts around it, it takes only
        those that say nothing of the runner, with the step `import`.
        """
        assert proof.variable is not None and proof.start is not None and proof.end is not None
        assert proof.of is not None and proof.ordered is not None and proof.inner is not None
        assert proof.seeds is not None
        ordered = self.proof(proof.ordered)
        assert proof.seeds is not None
        runner_name = _runner_number(proof.variable)
        inside = _Inside(self, runner_name, proof.seeds, proof.outside, proof.given)
        steps = inside.end(proof.inner, self._valued_inside(proof))
        runner = self.table.name(_names[_runner_number(proof.variable)])
        # A wave at an end may be made from the two waves of another angle, and the circle can
        # leave only one of them in what is claimed. The second checker needs both in the list.
        for name in _all_names_in(proof.claim.of.top):
            if name.trig is not None and name.partner is not None:
                self.table.name(_names[name.partner])
        return self.add(
            "increases",
            runner,
            _data(self.table.formula(proof.start)),
            _data(self.table.formula(proof.end)),
            _data(self.table.formula(proof.of)),
            ordered,
            steps,
            proof.strict,
        )

    def _valued_inside(self, proof: Increase) -> set[int]:
        """The atoms that the proof of a rate gives a value, though the rate may not name them.

        The second checker asks that every atom of the formula has a value at each point between
        the ends. A root and one over something are in their own rates, so the proof of the rate
        gives them one. e to a power and a log may not be: the rate of `log(u b) - log(u)` is zero.
        And the rate of a log that changes is over what it is the log of, so the checker looks for
        the atom of one over that, whether the prover wrote the rate with it or not.
        """
        assert proof.of is not None
        runner = _runner_number(proof.variable)
        names = _all_names_in(proof.of.top, *(key.base for key in proof.of.below))
        if not any(name.exp is not None or name.log is not None for name in names):
            return set()
        needed = set(_atoms_in(self.table.formula(proof.of)))
        for name in names:
            if name.log is not None and name.arg is not None and _mentions(name.arg, {runner}):
                needed.add(self.table.inverse(name.log))
        return needed

    def proof(self, proof: Proof) -> int:
        """A whole proof of a claim, whose formula is its top times one over what is below."""
        if id(proof) in self.proofs:
            return self.proofs[id(proof)]
        given, claim = proof.given, proof.claim
        formula = self.table.formula(claim.of)
        self.let_exist(_atoms_in(formula), given)
        below = [(self.table.inverse(key.base), power) for key, power in claim.of.below.items()]
        if isinstance(proof, Increase):
            found = self.increase(proof)
        elif isinstance(proof.by, NotZero):
            factors = [self.not_zero(proof.by, given)]
            for atom, power in below:
                factors += [self.inverse_not_zero(atom)] * power
            found = self.add("factors", _data(formula), factors)
        elif not proof.by:
            found = self.add("sum", "==", _data(formula), [])
        else:
            facts = [self.polynomial_proof(one, given) for one in proof.by]
            if claim.kind == "==":
                goal = self.table.polynomial(proof.by[0].goal)
                facts = [self.add("equal", _data(goal), *facts)]
            if not proof.split:
                for atom, power in below:
                    facts += self.above_zero(atom, power, given)
            found = self.add("sum", claim.kind, _data(formula), [["1", facts, []]])
        self.proofs[id(proof)] = found
        self.keep.append(proof)
        return found

    def end(self, proof: Proof, needed: set[int] | None = None) -> list[Step]:
        """All steps of a proof that ends with its claim, in which these atoms too have a value."""
        self.let_exist(needed or set(), proof.given)
        fact = self.proof(proof)
        if fact != self.count - 1:
            formula = _data(self.table.formula(proof.claim.of))
            if proof.claim.kind == "!=":
                self.add("nonzero", formula, _data(_ONE), fact)
            else:
                self.add("sum", proof.claim.kind, formula, [["1", [fact], []]])
        return self.steps

    # --- Other statements. ---

    def use(self, use: Use, given: Sequence[Claim]) -> int:
        """What a theorem about numbers says here."""
        number = self.book.number(use.shown)
        table = self.book.tables[number]
        needs = [self.proof(one) for one in use.needs]
        needed = [
            table.formula(claim.of) for claim in (*use.shown.given, use.shown.always[use.which])
        ]
        into = self.into(table, needed, use.by, given)
        return self.add("use", number, use.which, into, needs, self.bounds(table, use.bounds))

    def kept(self, claim: Claim, kept: Kept, given: Sequence[Claim]) -> int:
        """What an earlier induction over the same steps keeps, at the start, now, or next."""
        # The checker takes what they need only from before the first fact that one keeps.
        for one in given:
            if isinstance(one.shown_by, Kept):
                for need in one.shown_by.needs:
                    self.proof(need)
        number = self.book.number(kept.shown)
        table = self.book.tables[number]
        names = [
            self.table.name(made_of) if table.atoms[atom].kind == "unknown" else None
            for atom, made_of in enumerate(table.made_of)
        ]
        self.let_exist(_atoms_in(self.table.formula(claim.of)), self._before(claim, given))
        needs = [self.proof(one) for one in kept.needs]
        half = len(kept.shown.given)
        return self.add("kept", number, kept.which, kept.at, names, needs[:half], needs[half:])

    def bounds(self, table: _Table, shown: Mapping[int, Proof]) -> list[list[int]]:
        """That each unknown with a bound there is above it here, where it has one."""
        found = []
        for atom, made_of in enumerate(table.made_of):
            if table.atoms[atom].kind == "unknown" and table.atoms[atom].above is not None:
                if made_of.number in shown:
                    found.append([atom, self.proof(shown[made_of.number])])
                elif made_of.number not in self.moving:
                    found.append([atom, self.add("above", self.table.name(made_of))])
        return found

    def into(
        self,
        table: _Table,
        needed: Sequence[Polynomial],
        by: Mapping[int, Unknown],
        given: Sequence[Claim],
    ) -> list[Any]:
        """For each atom there, what stands for it here."""
        wanted: set[int] = set()
        waiting = [atom for one in needed for atom in _atoms_in(one)]
        waiting.extend(n for n, atom in enumerate(table.atoms) if atom.above is not None)
        while waiting:
            atom = waiting.pop()
            if atom in wanted:
                continue
            wanted.add(atom)
            one = table.atoms[atom]
            parts = one.value if one.kind == "integral" and _total_integral(one) else one.of
            waiting.extend(_atoms_in(parts))
        found: list[Any] = []
        for atom, made_of in enumerate(table.made_of):
            if atom not in wanted:
                found.append(None)
                continue
            kind = table.atoms[atom].kind
            of = Unknown(made_of[0], {}, ()) if kind == "inverse" else _itself(made_of)
            with self.within(given):
                if not _mentions(of, by):
                    value = of  # It is the same here, also where only the motion gives it a value.
                elif kind == "inverse":
                    value = 1 / _put_in(made_of[0], by)
                else:
                    value = _one_put_in(made_of, by, True)
            if kind == "inverse" and value is of:
                formula = _alone(self.table.inverse(*made_of))
            else:
                formula = self.table.formula(value)
            self.let_exist(_atoms_in(formula), given)
            if kind == "root":
                with self.within(given):
                    sign = Claim(value, ">=").proof()
                if sign is None:
                    raise NotWritten("no proof was found of the sign of a root")
                found.append([_data(formula), self.proof(sign)])
            else:
                found.append(_data(formula))
        return found


class _Inside(_Writer):
    """A proof for any point between two ends: a run of its own, with two facts to begin with.

    It is the proof of the rate in `increases`, and the proof that an integral with a log, a
    root, or a division has a value between its ends. `seeds` are the two facts of where the
    runner is, `outside` is what is given around it, and `given` is what the proof around it has.
    """

    def __init__(
        self,
        outer: _Writer,
        runner: int,
        seeds: Sequence[Claim],
        outside: Sequence[Claim],
        given: Sequence[Claim],
    ) -> None:
        super().__init__(outer.book, outer.table, lambda claim: False, outer.moving, outer.moves)
        self.outer, self.runner = outer, runner
        self.outside, self.given_outside = tuple(outside), given
        for claim in seeds:
            self.claims[id(claim)] = self.count
            self.count += 1
            self.keep.append(claim)

    def claim(self, claim: Claim, given: Sequence[Claim]) -> int:
        """A seed, or a fact from outside that says nothing of the runner, or what was shown."""
        if id(claim) in self.claims:
            return self.claims[id(claim)]
        if any(claim is one for one in self.outside):
            if _mentions(claim.of, {self.runner}):
                raise NotWritten(
                    f"'{claim}' is about what runs, so it cannot be taken from outside"
                )
            fact = self.outer.claim(claim, self.given_outside)
            found = self.add("import", fact)
            self.claims[id(claim)] = found
            self.keep.append(claim)
            return found
        if claim.shown_by is None:
            raise NotWritten(f"'{claim}' is taken for true inside an interval")
        return super().claim(claim, given)


def _witness_names(claims: Sequence[Claim]) -> list[_Name]:
    """The free unknowns in the claims to be checked against a witness."""
    return [
        name
        for name in _all_names_in(
            *(
                formula
                for claim in claims
                for formula in (claim.of.top, *(key.base for key in claim.of.below))
            )
        )
        if _is_unknown(name)
    ]


def _write_witness(
    table: _Table, names: Iterable[_Name], witness: Mapping[int, Fraction]
) -> list[list[int | str]]:
    """The exact value for each unknown, in the statement's atom numbers."""
    result: list[list[int | str]] = []
    for name in names:
        if name.number not in witness:
            raise NotWritten(f"the exact witness has no value for {name.text}")
        result.append([table.name(name), str(witness[name.number])])
    return result


class Book:
    """Statements with their proofs, each after those that it builds on."""

    def __init__(self) -> None:
        """Begin with none."""
        self.statements: list[dict[str, Any]] = []
        self.theorems: list[dict[str, Any]] = []
        self.tables: list[_Table] = []
        self._numbers: dict[int, int] = {}
        self._keep: list[Shown] = []
        self.laws: list[dict[str, Any]] = []
        self._law_numbers: dict[int, int] = {}
        self._kept_laws: list[Law] = []

    def data(self) -> dict[str, Any]:
        """All of it, as `json` can write it."""
        result = {"format": FORMAT, "theorems": self.theorems, "statements": self.statements}
        if self.laws:
            result["laws"] = self.laws
        return result

    def add_law(self, law: Law, place: str = "") -> int:
        """Write a classified law and its dependencies before it."""
        if id(law) in self._law_numbers:
            return self._law_numbers[id(law)]
        if law.standing not in ("core", "empirical", "derived"):
            raise NotWritten("law has no standing")
        declaration = law.declaration
        file = place or getattr(getattr(law.test, "__code__", None), "co_filename", "")
        if declaration is None:
            return self._remember_law(
                law,
                {
                    "name": law.name,
                    "file": file,
                    "standing": law.standing,
                    "source": law.source,
                    "atoms": [],
                    "parameters": [],
                    "range": [],
                    "claim": None,
                    "uses": [],
                    "ranges": [],
                    "proof": [],
                },
            )
        table = _Table()
        parameters = [table.name(_names[_runner_number(value)]) for value in declaration.parameters]
        valid = [table.claim(claim) for claim in declaration.range]
        claim = table.claim(declaration.claim)
        uses = [
            [
                self.add_law(application.law),
                [_data(table.formula(argument)) for argument in application.arguments],
            ]
            for application in declaration.applications
        ]
        ranges = [
            _Writer(self, table, _one_of(declaration.range)).end(proof)
            for proof in declaration.range_proofs
        ]
        givens = [*declaration.range, *(one.claim for one in declaration.applications)]
        proof = (
            _Writer(self, table, _one_of(givens)).end(declaration.proof)
            if declaration.proof is not None
            else []
        )
        return self._remember_law(
            law,
            {
                "name": law.name,
                "file": file,
                "standing": law.standing,
                "source": law.source,
                "atoms": table.data(),
                "parameters": parameters,
                "arguments": declaration.argument_count,
                "caller_ranges": declaration.caller_ranges,
                "range": valid,
                "claim": claim,
                "uses": uses,
                "ranges": ranges,
                "proof": proof,
            },
        )

    def _remember_law(self, law: Law, record: dict[str, Any]) -> int:
        number = len(self.laws)
        self.laws.append(record)
        self._law_numbers[id(law)] = number
        self._kept_laws.append(law)
        return number

    def add(self, theorem: Usable, place: str = "") -> bool:
        """Write down what a theorem showed. Gives whether it showed anything for every case."""
        shown = [one for one in theorem.shown if isinstance(one, Shown)]
        if shown:
            numbers = [self.number(one) for one in shown]
            self.theorems.append({"name": theorem.name, "file": place, "shows": numbers})
        return bool(shown)

    def number(self, shown: Shown) -> int:
        """The number of a statement, which is written down if it was not."""
        if id(shown) not in self._numbers:
            table = _Table()
            of = self.number(shown.refuted) if shown.refuted is not None else None
            _say(table, shown)
            if shown.open:
                statement = {"rule": shown.rule, "open": shown.open, **_stated(table, shown)}
            else:
                statement = {
                    "rule": shown.rule,
                    **({"of": of} if of is not None else {}),
                    **_WRITE[shown.rule](self, table, shown),
                }
            words: tuple[str, ...] = ("given", "always", "start", "throughout", "goal")
            for word in words:
                statement[word] = [table.claim(claim) for claim in getattr(shown, word)]
            if shown.rule == "each_n":
                words += ("each", "large")
            construction = [
                [word, index, steps]
                for word in words
                for index, claim in enumerate(getattr(shown, word))
                if (
                    steps := table.construction(
                        claim.of,
                        new_atoms=shown.rule in ("numbers", "cases"),
                        variable_inverses=shown.rule == "numbers",
                    )
                )
            ]
            if construction:
                statement["construction"] = construction
            if shown.witness_case is not None:
                statement["witness"] = [
                    [table.name(_names[n]), str(value)]
                    for n, value in sorted(shown.witness_case.items())
                ]
            else:
                given_names = _witness_names(shown.given)
                witness = shown.given_case
                required = {name.number for name in given_names}
                if (
                    witness is None
                    or not required <= witness.keys()
                    or not _is_met(shown.given, witness)
                ):
                    witness = _a_case(shown.given, 5000) if shown.given else {}
                if witness is None:
                    raise NotWritten("no exact case meets all the given claims")
                statement["witness"] = _write_witness(table, given_names, witness)
            if shown.limits:
                statement["limits"] = [
                    [table.name(_names[n]), _data(table.formula(of))]
                    for n, of in shown.limits.items()
                ]
            statement["atoms"] = table.data()
            # Atoms that were found later have no entry there.
            placed = statement["proofs"] if shown.rule == "repeats" else []
            if shown.rule == "tells" and not shown.open:
                placed = _placed_in(statement["method"])
            placed += [one for jump in statement.get("events", []) for one in jump["proofs"]]
            for proof in placed:
                proof["into"] += [None] * (len(table.atoms) - len(proof["into"]))
            self.statements.append(statement)
            self.tables.append(table)
            self._numbers[id(shown)] = len(self.statements) - 1
            self._keep.append(shown)
        return self._numbers[id(shown)]


def _say(table: _Table, shown: Shown) -> None:
    """Give all that a statement says its atoms, before its proofs bring in what they need.

    Two proofs of one statement then number them alike, so the checker prints one text for both.
    """
    if shown.rule == "reaches":
        return  # `atoms_to_follow` does this, in the order in which the motion was followed.
    if shown.rates is not None:
        _motion(table, shown)
    if shown.weight is not None:
        table.formula(shown.weight)
    for formula in (shown.limits or {}).values():
        table.formula(formula)
    if shown.root is not None:
        table.name(_names[_runner_number(shown.root.runner)])
        table.name(_names[_runner_number(shown.root.at)])
        for formula in (shown.root.of, shown.root.start, shown.root.end, shown.root.rise):
            table.formula(formula)
    for values in (shown.steps.first, shown.steps.after) if shown.steps is not None else ():
        for number, formula in values.items():
            table.name(_names[number])
            table.formula(formula)
    for jump in shown.events:
        for formula in jump.steps.values():
            table.formula(formula)
    said = [*shown.given, *shown.each, *shown.large, *(one for j in shown.events for one in j.when)]
    said += [*shown.throughout, *shown.start, *shown.goal, *shown.always]
    for one in shown.endings:
        said += [claim for part in one.parts for claim in (*part.once, *part.always)]
    for claim in said if shown.on is None else [*said, shown.on]:
        table.claim(claim)


def _runner_number(variable: object) -> int:
    """The number of the name of an unknown that runs."""
    assert isinstance(variable, Unknown)
    [(monomial, _)] = variable.top.items()
    [(number, _)] = monomial
    return int(number)


def _one_of(claims: Sequence[Claim]) -> Callable[[Claim], bool]:
    return lambda claim: any(claim is one for one in claims)


def _proofs(shown: Shown) -> list[Proof]:
    """The proofs of a statement whose rule has only proofs at one moment."""
    found = [one for one in shown.proofs if isinstance(one, Proof)]
    if len(found) != len(shown.proofs):
        raise NotWritten(f"a proof is of a kind that `{shown.rule}` does not have")
    return found


def _write_numbers(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    whole = _one_of(shown.given)
    proofs = _proofs(shown)
    rank = shown.matrix_rank
    if rank is None:
        return {"proofs": [_Writer(book, table, whole).end(proof) for proof in proofs]}

    needed: set[int] = set()

    def matrix(rows: tuple[tuple[Unknown, ...], ...]) -> list[list[Any]]:
        written = []
        for row in rows:
            formulas = [table.formula(entry) for entry in row]
            needed.update(atom for formula in formulas for atom in _atoms_in(formula))
            written.append([_data(formula) for formula in formulas])
        return written

    record = {
        "matrix": matrix(rank.matrix),
        "pivots": list(rank.pivots),
        "left_inverse": matrix(rank.left_inverse),
        "null_vectors": matrix(rank.null_vectors),
    }
    return {
        "matrix_rank": record,
        "proofs": [
            _Writer(book, table, whole).end(proof, needed if i == 0 else None)
            for i, proof in enumerate(proofs)
        ],
    }


def _write_witness_terms(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the substitutions and the proofs of their obligations."""
    terms = [
        [table.name(_names[number]), _data(table.polynomial(term.top))]
        for number, term in shown.witness_terms.items()
    ]
    return {"terms": terms, **_write_numbers(book, table, shown)}


def _write_point(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """A point witness is checked by evaluating its givens and goal again."""
    if shown.proofs:
        raise NotWritten(f"a point witness for `{shown.rule}` has no polynomial proof steps")
    if shown.rule == "refutes" and shown.refuted is None:
        raise NotWritten("a refutation does not name the statement it refutes")
    return {}


def _write_each_n(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """What holds for each n, how large n has to be, and which numbers change with n."""
    if shown.grows is None:
        raise NotWritten("a proof for each n does not say which number grows")
    whole = _one_of([*shown.given, *shown.each, *shown.large])
    proofs = [_Writer(book, table, whole).end(proof) for proof in _proofs(shown)]
    return {
        "proofs": proofs,
        "each": [table.claim(claim) for claim in shown.each],
        "large": [table.claim(claim) for claim in shown.large],
        "varies": sorted(table.name(_names[number]) for number in shown.varies),
        "grows": table.name(_names[shown.grows]),
    }


def _write_cases(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Each side is given after the rest, so it is written as what must have a value by then."""
    if shown.on is None:
        raise NotWritten("a proof by cases does not say which comparison it is about")
    whole = _one_of(shown.given)
    proofs = [_Writer(book, table, whole).end(proof) for proof in _proofs(shown)]
    return {"on": table.claim(shown.on), "proofs": proofs}


def _motion(table: _Table, shown: Shown) -> tuple[dict[int, Polynomial], dict[str, Any]]:
    """The rates as polynomials in atoms, and as `json` can write them, with what is fixed."""
    written = table.sum if shown.rule == "reaches" else table.formula
    rates = {
        table.name(_names[number]): written(rate) for number, rate in (shown.rates or {}).items()
    }
    fixed = sorted(table.name(_names[number]) for number in sorted(shown.fixed))
    return rates, {"rates": [[n, _data(rate)] for n, rate in rates.items()], "fixed": fixed}


def _rate_of(
    table: _Table, formula: Polynomial, rates: dict[int, Polynomial]
) -> tuple[Polynomial, set[int]]:
    """How fast a formula changes, as the checker works it out, and which atoms that needs."""
    waiting, seen = list(_atoms_in(formula)), set()
    while waiting:
        atom = waiting.pop()
        if atom not in seen:
            seen.add(atom)
            one = table.atoms[atom]
            if one.kind == "integral":
                waiting += [*_atoms_in(one.value), *(_window_parts(one) if one.opaque else [])]
            else:
                waiting += _atoms_in(one.of)
            if one.kind in ("sin", "cos"):
                # The rate of a wave needs the other wave of its angle, which may not be used
                # anywhere else in this statement. Put it in the table before the rate is read.
                made = table.made_of[atom]
                assert isinstance(made, _Name) and made.partner is not None
                table.name(_names[made.partner])
            if table.atoms[atom].kind == "root":
                # What the change of a root is divided by.
                table.inverse({((table.made_of[atom].number, 1),): Fraction(1)})
            if one.kind == "log":
                # What the change of a log is divided by.
                table.inverse(table.made_of[atom].log)
    needed: set[int] = set()
    return _change(table.atoms, formula, rates, needed), needed


def _asked(shown: Shown, rates: dict[int, Polynomial]) -> set[int]:
    """The atoms of the rates, if a proof was asked to lean on their values, and else none."""
    proofs = [one.rest if isinstance(one, InProportion) else one for one in shown.proofs]
    used = any(isinstance(claim.shown_by, ByRates) for one in proofs for claim in one.given)
    return {atom for rate in rates.values() for atom in _atoms_in(rate)} if used else set()


def _write_lasts(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """The proofs of what does not fall, of what lasts, of what follows, and for each event."""
    rates, data = _motion(table, shown)
    moving = frozenset(shown.rates or {})
    lasting = shown.start
    weak = [claim for claim in lasting if claim.kind == ">="]
    asked = _asked(shown, rates)
    proofs: list[Any] = []
    for n, proof in enumerate(shown.proofs):
        if isinstance(proof, InProportion):
            proofs.append(_in_proportion(book, table, shown, proof, rates))
        elif n < len(weak):
            goal = table.formula(weak[n].of)
            whole = _one_of([*shown.given, *shown.throughout, *lasting])
            writer = _Writer(book, table, whole, moving, asked)
            proofs.append(writer.end(proof, _rate_of(table, goal, rates)[1]))
        elif n < len(lasting):
            whole = _one_of([*shown.given, *shown.throughout])
            proofs.append(_Writer(book, table, whole, moving, asked).end(proof))
        else:
            whole = _one_of([*shown.given, *shown.throughout, *lasting])
            proofs.append(_Writer(book, table, whole, moving).end(proof))
    values = _values(book, table, shown)
    events = []
    for jump in shown.events:
        whole = _one_of([*shown.given, *shown.throughout, *lasting, *jump.when])
        steps = {table.name(_names[n]): table.formula(one) for n, one in jump.steps.items()}
        needed = {atom for one in steps.values() for atom in _atoms_in(one)}
        written = []
        for claim, proof in zip(lasting, jump.proofs, strict=True):
            writer = _Writer(book, table, whole, moving)
            into = writer.into(table, [table.formula(claim.of)], jump.steps, proof.given)
            written.append({"into": into, "steps": writer.end(proof, needed)})
        events.append(
            {
                "steps": [[atom, _data(one)] for atom, one in steps.items()],
                "when": [table.claim(claim) for claim in jump.when],
                "proofs": written,
                "witness": _write_witness(
                    table,
                    _witness_names([*shown.given, *shown.throughout, *lasting, *jump.when]),
                    jump.case,
                ),
            }
        )
    return {
        **data,
        "proofs": proofs,
        "events": events,
        **({"values": values} if any(values) else {}),
    }


def _values(book: Book, table: _Table, shown: Shown) -> list[list[Step]]:
    """For each claim with > that lasts, in its order, why it has a value at every moment.

    That is from `given`, `throughout`, and the claims with > before it, taken as they are. A claim
    whose atoms have a value whatever is true has no steps, so that a file of polynomials is as it
    was. An earlier claim with an atom of this one is taken first, as it gives that atom its value.
    """
    moving = frozenset(shown.rates or {})
    strict = [claim for claim in shown.start if claim.kind == ">"]
    found: list[list[Step]] = []
    for n, claim in enumerate(strict):
        before = [*shown.given, *shown.throughout, *strict[:n]]
        writer = _Writer(book, table, _one_of(before), moving)
        atoms = _atoms_in(table.formula(claim.of))
        if not all(_has_a_value(table.atoms, atom) for atom in atoms):
            mine = writer._closed(atoms)
            for one in strict[:n]:
                theirs = writer._closed(_atoms_in(table.formula(one.of)))
                if any(not _has_a_value(table.atoms, atom) for atom in mine & theirs):
                    writer.claim(one, before)
            writer.let_exist(atoms, before)
        found.append(writer.steps)
    return found


def _in_proportion(
    book: Book, table: _Table, shown: Shown, proof: InProportion, rates: dict[int, Polynomial]
) -> dict[str, Any]:
    """That `p > 0` lasts as it changes in proportion to itself: the share, and why it may be used.

    The rest is shown while all that lasts is true. That the share has a value is shown from what
    is true where those are only just true, which the checker allows as `then`.
    """
    moving = frozenset(shown.rates or {})
    share = table.formula(proof.share)
    _, needed = _rate_of(table, table.formula(proof.claim.of), rates)
    whole = _one_of([*shown.given, *shown.throughout, *shown.start])
    asked = _asked(shown, rates)
    rest = _Writer(book, table, whole, moving, asked).end(proof.rest, needed | _atoms_in(share))
    value = _Writer(book, table, _one_of([*shown.given, *shown.throughout]), moving, asked)
    value.let_exist(_atoms_in(share), proof.given)
    return {
        "lasts": table.claim(proof.claim),
        "share": _data(share),
        "rest": rest,
        "value": value.steps,
    }


def _write_eventually(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """That the distance to the goal falls at a fixed rate, so the goal is reached and stays."""
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    gap, rate = (table.formula(one) for one in shown.counts)
    _, needed = _rate_of(table, gap, rates)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(_proofs(shown), (set(), needed), strict=True)
    ]
    return {**data, "counts": [_data(gap), _data(rate)], "proofs": proofs}


def _write_happens(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    count, rate = (table.formula(one) for one in shown.counts)
    _, needed = _rate_of(table, count, rates)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    # The checker asks in each proof that what counts down has a value, so each one shows it.
    valued = _atoms_in(count)
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(_proofs(shown), (valued, valued, needed), strict=True)
    ]
    return {**data, "counts": [_data(count), _data(rate)], "proofs": proofs}


def _write_returns(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    cycle, by = (table.formula(one) for one in shown.counts)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    # The one proof is that the net change over the cycle is zero. The checker works that
    # integral out again from the rates, so it needs the cycle variable and its length.
    _, goal = shown.goal
    rate, needed = _rate_of(table, table.formula(goal.of), rates)
    proofs = [
        _Writer(book, table, whole, moving).end(proof, needed | _atoms_in(rate))
        for proof in _proofs(shown)
    ]
    return {**data, "counts": [_data(cycle), _data(by)], "proofs": proofs}


def _write_hits(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """That the rise is above zero, that the level rises that fast, and that it has a value."""
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    level, rise = (table.formula(one) for one in shown.counts)
    _, needed = _rate_of(table, level, rates)
    clocked = None
    deadline: Polynomial = {}
    if shown.clocked is not None:
        clock, deadline = (table.formula(one) for one in shown.clocked)
        clocked = [_data(clock), _data(deadline)]
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(
            _proofs(shown),
            (set(), needed, _atoms_in(level) | _atoms_in(deadline)),
            strict=True,
        )
    ]
    return {**data, "counts": [_data(level), _data(rise)], "clocked": clocked, "proofs": proofs}


def _write_root(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """What the root is of, where it runs, the ends and the rise, and the five proofs."""
    told = shown.root
    if told is None:
        raise NotWritten("a root does not say what it is the root of")
    whole = _one_of(shown.given)
    proofs = [_Writer(book, table, whole).end(proof) for proof in _proofs(shown)]
    return {
        "by": table.name(_names[_runner_number(told.runner)]),
        "at": table.name(_names[_runner_number(told.at)]),
        "of": _data(table.formula(told.of)),
        "low": _data(table.formula(told.start)),
        "high": _data(table.formula(told.end)),
        "rise": _data(table.formula(told.rise)),
        "proofs": proofs,
    }


def _write_settles(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """That the formula never passes its bound, and that it never turns back."""
    rates, data = _motion(table, shown)
    told = shown.settling
    assert told is not None
    [formula] = shown.limits.values()
    of, bound = table.formula(formula), table.formula(told.bound)
    _, needed = _rate_of(table, of, rates)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(
            _proofs(shown), (_atoms_in(of) | _atoms_in(bound), needed), strict=True
        )
    ]
    margin = table.name(_names[told.margin])
    return {**data, "margin": margin, "bound": _data(bound), "falls": told.falls, "proofs": proofs}


def _write_settles_at(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the closed-box invariant and the Lyapunov arguments in the same atom table."""
    told = shown.convergence
    assert told is not None
    _, data = _motion(table, shown)
    invariant = _write_lasts(book, table, told.invariant)
    whole = _one_of(shown.given)
    return {
        **data,
        "box": [
            [table.name(_names[n]), _data(table.formula(low)), _data(table.formula(high))]
            for n, (low, high) in told.box.items()
        ],
        "point": [
            [table.name(_names[n]), _data(table.formula(value))] for n, value in told.point.items()
        ],
        "formula": _data(table.formula(told.formula)),
        "margin": table.name(_names[told.margin]),
        "lyapunov": _data(table.formula(told.lyapunov)),
        "order": told.order,
        "at_limit": [table.claim(claim) for claim in told.at_limit],
        "invariant": invariant["proofs"],
        "proofs": [
            _Writer(book, table, whole, frozenset(shown.rates or {})).end(proof)
            for proof in _proofs(shown)
        ],
    }


def _write_repeats(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    steps = shown.steps
    assert steps is not None
    begins, half = _one_of(shown.given), len(shown.always)
    whole = _one_of([*shown.given, *shown.always, *shown.throughout])
    proofs = []
    for n, proof in enumerate(_proofs(shown)):
        by = steps.first if n < half else steps.after
        writer = _Writer(book, table, begins if n < half else whole, frozenset(steps.after))
        claim = shown.always[n % half]
        into = writer.into(table, [table.formula(claim.of)], by, proof.given)
        needed = {atom for one in by.values() for atom in _atoms_in(table.formula(one))}
        proofs.append({"into": into, "steps": writer.end(proof, needed)})

    def pairs(values: Mapping[int, Unknown]) -> list[Any]:
        return [[table.name(_names[n]), _data(table.formula(one))] for n, one in values.items()]

    first, after = pairs(steps.first), pairs(steps.after)
    new = [table.name(_names[number]) for number in sorted(steps.fresh)]
    return {"first": first, "after": after, "new": new, "proofs": proofs}


def _write_no_closed_orbit(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """The rates and the weight, and the proof that the divergence keeps its sign in the region.

    The checker works the divergence out itself, so the proof is written to end with it.
    """
    if shown.weight is None:
        raise NotWritten("a proof that there is no closed orbit does not say its weight")
    rates, data = _motion(table, shown)
    weight = table.formula(shown.weight)
    (x, p), (y, q) = sorted(rates.items())
    needed: set[int] = {atom for formula in (weight, p, q) for atom in _atoms_in(formula)}
    for place, rate in ((x, p), (y, q)):
        needed |= _rate_of(table, _times(weight, rate), {place: _ONE})[1]
    whole = _one_of([*shown.given, *shown.throughout])
    [proof] = _proofs(shown)
    writer = _Writer(book, table, whole, frozenset(rates))
    return {**data, "weight": _data(weight), "proofs": [writer.end(proof, needed)]}


def _write_joined(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    rates, data = _motion(table, shown)
    moving = frozenset(shown.rates or {})
    moves = {atom for rate in rates.values() for atom in _atoms_in(rate)}

    def writer(moment: bool) -> _Writer:
        whole = [*shown.given, *shown.throughout, *(shown.start if moment else ())]
        return _Writer(book, table, _one_of(whole), moving, moves)

    links = []
    for link in shown.links:
        number = book.number(link.shown)
        there, other, fits = book.tables[number], link.shown, writer(False)
        # All these proofs have the same given, up to what was shown on the way.
        proofs = [*link.given, *link.throughout, *link.rates.values(), *link.bounds.values()]
        given = max((proof.given for proof in proofs), key=len, default=link.known)
        claims = (*other.given, *other.throughout, *other.start, *other.always, *other.goal)
        followed = [_names[n] for n in (*(other.rates or {}), *sorted(other.fixed))]
        needed = [
            *(there.formula(claim.of) for claim in claims),
            *(there.formula(rate) for rate in (other.rates or {}).values()),
            *(_alone(there.name(name)) for name in followed),
            *(there.formula(of) for of in other.limits.values()),
        ]
        for name in followed:
            value = table.formula(link.by.get(name.number, _itself(name)))
            fits.let_exist(_rate_of(table, value, rates)[1], given)
        for limit in other.limits:
            here = _alone_in(link.by.get(limit, _itself(_names[limit])))
            assert here is not None
            fits.let_exist(_atoms_in(table.formula(shown.limits[here.number])), given)
        begins = writer(True)
        links.append(
            {
                "statement": number,
                "into": fits.into(there, needed, link.by, given),
                "given": [fits.proof(one) for one in link.given],
                "throughout": [fits.proof(one) for one in link.throughout],
                "changes": [
                    [there.name(_names[n]), fits.proof(one)] for n, one in link.rates.items()
                ],
                "bounds": fits.bounds(there, link.bounds),
                "fits": fits.steps,
                "start": [begins.proof(one) for one in link.start],
                "begins": begins.steps,
                "goal": [table.claim(claim) for claim in link.goal],
                "always": [table.claim(claim) for claim in link.always],
            }
        )
    many = len(shown.always)
    proofs_of = [writer(n >= many).end(proof) for n, proof in enumerate(_proofs(shown))]
    return {**data, "at_once": shown.at_once, "links": links, "proofs": proofs_of}


@dataclass(frozen=True)
class Stride:
    """One step of time in which a motion is followed."""

    time: Fraction
    start: list[Tube]
    """What holds each atom, if its width were still that of the first moment."""
    grow: list[int]
    """How much wider each tube may get during the step."""
    turned: list[list[int]] | None = None
    """How to find the errors in these tubes from the end of the step before, if they are new."""

    def tubes(self) -> list[Tube]:
        """What holds each atom during all of the step."""
        return [
            Tube(tube.terms, tube.off + more, tube.one)
            for tube, more in zip(self.start, self.grow, strict=True)
        ]


@dataclass(frozen=True)
class Path:
    """The steps in which a motion was followed, for the atoms that `atoms_to_follow` gives."""

    many: int
    """How many unknowns start anywhere between two numbers, and how many errors there are."""
    most: tuple[int, int, int]
    bits: int
    steps: list[Stride]
    when: Tube | None = None
    """When the equality of the goal comes true in the last step, from 0 to 1."""
    gaps: Sequence[Polynomial] = ()
    """Sums of unknowns, such as x - y, that the formulas below are written with."""
    changes: Sequence[Polynomial] = ()
    """How fast each atom changes, where a gap is numbered after all atoms."""
    of: Sequence[Polynomial] = ()
    """What each root is of, and what each one over something is over."""


def motion_denominators(formulas: Iterable[Unknown]) -> list[Polynomial]:
    """Divisors whose domains are needed even if arithmetic removed their reciprocal."""
    pending: list[object] = list(formulas)
    seen: set[int] = set()
    found: dict[tuple[tuple[Any, Fraction], ...], Polynomial] = {}
    while pending:
        part = pending.pop()
        if isinstance(part, tuple):
            pending.extend(part)
        elif isinstance(part, Unknown) and id(part) not in seen:
            seen.add(id(part))
            for key in part.below:
                found.setdefault(tuple(sorted(key.base.items())), dict(key.base))
            construction = part._construction or part.shape
            if construction is not None:
                pending.extend(construction[1:])
    return list(found.values())


def motion_unknowns(formulas: Sequence[Unknown]) -> list[_Name]:
    """The state variables of a motion including those in cancelled divisors."""
    names = {name.number: name for name in _unknowns_in(formulas)}
    for name in _all_names_in(*motion_denominators(formulas)):
        if _is_unknown(name) and not name.whole:
            names[name.number] = name
    return list(names.values())


def atoms_to_follow(
    shown: Shown, more: Sequence[Unknown] = (), table: _Table | None = None
) -> tuple[_Table, list[Polynomial]]:
    """All atoms of a motion that is followed, always in one order, and how fast each changes."""
    table = table or _Table()
    rates, _ = _motion(table, shown)
    for claim in [*shown.given, *shown.start, *shown.goal]:
        table.formula(claim.of)
    for formula in more:
        table.formula(formula)
    # A root that a rate or a claim was made of is followed too, even where it cancelled, as one
    # over something is. So it has to have a value all the way, as it would if it were still there.
    made = [*(shown.rates or {}).values(), *(c.of for c in [*shown.start, *shown.goal]), *more]
    for one in made:
        for part in _forgotten(one):
            if part.square is not None or part.log is not None:
                table.name(part)
    for of in motion_denominators(made):
        table.inverse(of)
    changes: list[Polynomial] = []
    while len(changes) < len(table.atoms):  # The change of a root needs one over it.
        changes.append(_rate_of(table, _alone(len(changes)), rates)[0])
    return table, changes


def _write_reaches(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    path = shown.path
    assert isinstance(path, Path)
    atoms_to_follow(shown, table=table)

    def written(tube: Tube) -> list[Any]:
        return [[[list(powers), number] for powers, number in tube.terms.items()], tube.off]

    steps = [
        {
            "time": str(step.time),
            "grow": step.grow,
            "tubes": [written(tube) for tube in step.start],
            **({} if step.turned is None else {"turned": step.turned}),
        }
        for step in path.steps
    ]
    size: dict[str, Any] = {"many": path.many, "most": list(path.most), "bits": path.bits}
    if path.when:
        size["when"] = written(path.when)
    if path.gaps:
        size["gaps"] = {
            "each": [_data(one) for one in path.gaps],
            "rates": [_data(one) for one in path.changes],
            "of": [_data(one) for one in path.of],
        }
    return {**_motion(table, shown)[1], **size, "steps": steps}


@dataclass(frozen=True)
class Enclosure:
    """For "encloses": the steps of time, each with a box for every unknown that has a rate."""

    time: Fraction
    steps: tuple[tuple[Fraction, Mapping[int, Interval], Mapping[int, Interval]], ...]


def enclosure_rates(
    shown: Shown, table: _Table | None = None
) -> tuple[_Table, dict[int, Polynomial]]:
    """Write enclosure rates with domain obligations and atoms needed by their derivatives."""
    table = table or _Table()
    rates, _ = _motion(table, shown)
    for rate in (shown.rates or {}).values():
        for part in _forgotten(rate):
            if part.log is not None:
                table.name(part)
    for of in motion_denominators((shown.rates or {}).values()):
        table.inverse(of)
    for polynomial in rates.values():
        _rate_of(table, polynomial, rates)
    return table, rates


def _write_encloses(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    path = shown.path
    if not isinstance(path, Enclosure):
        raise NotWritten("an enclosure does not say in which boxes the motion is")
    enclosure_rates(shown, table)
    data = _motion(table, shown)[1]
    atoms = {number: table.name(_names[number]) for number in shown.rates or {}}
    # The checker reads the box of each unknown that moves in the order of its atom.
    order = [number for number, _ in sorted(atoms.items(), key=lambda pair: pair[1])]
    steps = [
        {
            "time": str(time),
            "box": [[str(box[number][0]), str(box[number][1])] for number in order],
            "end": [[str(end[number][0]), str(end[number][1])] for number in order],
        }
        for time, box, end in path.steps
    ]
    return {**data, "time": str(path.time), "steps": steps}


def _write_comes_back(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    if shown.back is None:
        raise NotWritten("a motion that goes round does not say what shows that it is back")
    # That one is written first, so that this one can name it by its number.
    return {"back": book.number(shown.back), **_motion(table, shown)[1]}


def _write_tells(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    method = shown.method
    assert isinstance(method, Method)
    _, data = _motion(table, shown)
    moving = frozenset(shown.rates or {})

    def writer(known: Sequence[Claim]) -> _Writer:
        # No motion is at hand where a method works out its numbers, so it has no rates to lean on.
        return _Writer(book, table, _one_of(known), moving)

    def pairs(values: Mapping[int, Unknown]) -> list[Any]:
        return [[table.name(_names[n]), _data(table.formula(one))] for n, one in values.items()]

    def values(known: Sequence[Claim], formulas: Iterable[Unknown]) -> list[Step]:
        """That each of these formulas has a value."""
        one = writer(known)
        one.let_exist({atom for of in formulas for atom in _atoms_in(table.formula(of))}, known)
        return one.steps

    def put_in(
        known: Sequence[Claim], of: Unknown, to: Mapping[int, Unknown], proof: Proof
    ) -> dict[str, Any]:
        """A proof about a formula, once each number is what a step makes it."""
        one = writer(known)
        into = one.into(table, [table.formula(of)], to, proof.given)
        needed = {atom for new in to.values() for atom in _atoms_in(table.formula(new))}
        needed |= _atoms_in(table.formula(proof.claim.of))
        return {"into": into, "steps": one.end(proof, needed)}

    def place(node: Place) -> dict[str, Any]:
        known = node.known
        if isinstance(node, Asked):
            return {
                "ask": table.claim(node.claim),
                "value": values(known, [node.claim.of]),
                "yes": place(node.yes),
                "no": place(node.no),
            }
        if isinstance(node, Went):
            assert method.count is not None
            count, _ = method.count
            kept = zip(method.keeps, node.keeps, strict=True)
            return {
                "go_on": pairs(node.after),
                "value": values(known, node.after.values()),
                "keeps": [put_in(known, claim.of, node.after, proof) for claim, proof in kept],
                "count": writer(known).end(node.count),
                "falls": put_in(known, count, node.after, node.falls),
            }
        if isinstance(node, WentBy):
            number = book.number(node.shown)
            there, one = book.tables[number], writer(known)
            given = [one.proof(proof) for proof in node.given]
            needed = [there.formula(claim.of) for claim in node.shown.given]
            return {
                "statement": number,
                "into": one.into(there, needed, {}, known),
                "given": given,
                "bounds": one.bounds(there, {}),
                "steps": one.steps,
            }
        parts = []
        for part in node.parts:
            joined = _write_joined(book, table, part)
            limits = [
                [table.name(_names[n]), _data(table.formula(of))] for n, of in part.limits.items()
            ]
            proof = {word: joined[word] for word in ("at_once", "links", "proofs")}
            parts.append({**proof, "limits": limits})
        less = [claim.of for claim in node.named]
        some = zip(pairs(node.some), less, strict=True)
        return {
            "say": node.which,
            "some": [[*pair, _data(table.formula(of))] for pair, of in some],
            "value": values(known, [*node.some.values(), *less]),
            "says": parts,
        }

    first = zip(method.keeps, method.first, strict=True)
    count = None
    if method.count is not None:
        count = [_data(table.formula(one)) for one in method.count]
    told = {
        "starts": pairs(method.begins),
        "value": values(shown.given, method.begins.values()),
        "keeps": [table.claim(claim) for claim in method.keeps],
        "first": [put_in(shown.given, claim.of, method.begins, proof) for claim, proof in first],
        "count": count,
        "sure": [] if method.sure is None else writer(shown.given).end(method.sure),
        "tree": place(method.tree),
    }
    return {**data, "endings": _endings(table, shown), "method": told}


def _endings(table: _Table, shown: Shown) -> list[dict[str, Any]]:
    """The answers that a method may give, as `json` can write them."""
    return [
        {
            "name": one.name,
            "some": [table.name(_names[n]) for n in one.some],
            "says": [
                {
                    "each": [table.name(_names[n]) for n in part.for_each],
                    "goal": [table.claim(claim) for claim in part.once],
                    "always": [table.claim(claim) for claim in part.always],
                }
                for part in one.parts
            ],
        }
        for one in shown.endings
    ]


def _stated(table: _Table, shown: Shown) -> dict[str, Any]:
    """What a statement that is open says beside its claims: its motion and its endings, if any.

    It has no proof. Only "numbers" and "tells" can be stated (`stated`).
    """
    if shown.rule == "numbers":
        return {}
    assert shown.rule == "tells", shown.rule
    _, data = _motion(table, shown)
    return {**data, "endings": _endings(table, shown)}


def _placed_in(method: dict[str, Any]) -> list[Any]:
    """Every proof in a method that puts formulas in for its own unknowns."""
    found, waiting = list(method["first"]), [method["tree"]]
    while waiting:
        node = waiting.pop()
        if "ask" in node:
            waiting += [node["yes"], node["no"]]
        elif "go_on" in node:
            found += [*node["keeps"], node["falls"]]
    return found


def _write_finite_states(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the explicit graph and the claim made on it."""
    assert shown.finite_claim is not None
    graph, claim = shown.finite_claim
    return {"graph": graph, "finite_claim": claim}


def _write_linear_program(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the LP and its rational witness."""
    assert shown.linear_program is not None
    return {"linear_program": shown.linear_program}


_WRITE: dict[str, Callable[[Book, _Table, Shown], dict[str, Any]]] = {
    "finite_states": _write_finite_states,
    "linear_program": _write_linear_program,
    "numbers": _write_numbers,
    "there_is": _write_point,
    "there_is_by": _write_witness_terms,
    "refutes": _write_point,
    "cases": _write_cases,
    "each_n": _write_each_n,
    "eventually": _write_eventually,
    "lasts": _write_lasts,
    "happens": _write_happens,
    "returns": _write_returns,
    "hits": _write_hits,
    "root": _write_root,
    "settles": _write_settles,
    "settles_at": _write_settles_at,
    "repeats": _write_repeats,
    "joined": _write_joined,
    "reaches": _write_reaches,
    "encloses": _write_encloses,
    "comes_back": _write_comes_back,
    "tells": _write_tells,
    "no_closed_orbit": _write_no_closed_orbit,
}
