"""A bound on every partial derivative of order a to b at once: `partials_at_most` (ADR 147).

`partials_at_most(F(y), of=[y], orders=(0, 3), bound=1)` is the claim that F(y) and each of its
partial derivatives in y through order 3 has a value and is at most 1 in size. It is one claim
`1 - P >= 0`, where P is a name of its own: the largest size of those partial derivatives. P is
written with a template, the formulas with each unknown in them put in by a fresh slot, and the
unknowns themselves as its members (`_Table.bounded`), so that the second checker reads the
partials in the slots, at the members, also where another statement puts formulas in.

What may hold one, and how it is read, is the second checker's (`certificates/bounded_partials`):
a claim of `show`, and a claim of `everywhere`, whose example meets each partial derivative of it
in the range (`_instances_of`). Nothing here proves such a claim.
"""

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import comb
from typing import TYPE_CHECKING

from totum.certificates.atoms import _at_least
from totum.certificates.bounded_partials import (
    _ITS_SLOTS,
    _ITSELF,
    _KINDS_IN,
    _NO_EXTREME,
    _NOT_ITS_KIND,
    _OF_THE_MOTION,
    _ONE_ORDER,
    _base_past,
    _tangent_past,
)
from totum.errors import ChemError
from totum.prover.core.claims import Claim, _ask_its_tangents
from totum.prover.core.fields import _differentiate
from totum.prover.core.state import _PLAIN, _Name, _names
from totum.prover.core.substitution import _Formal, _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_ordinary_name,
    _named,
    _parts_of,
)
from totum.prover.polynomials import Polynomial

if TYPE_CHECKING:
    from totum.prover.motions.follows import Follow

_HIGHEST = 32
"""The highest order of a bound, as of a field (`certificates.atom_reader._HIGHEST_ORDER`)."""


@dataclass(frozen=True, eq=False)
class _Bounded:
    """What a bound on partial derivatives is of: formulas of its slots, and where."""

    slots: tuple[_Name, ...]
    of: tuple[int, ...]
    least: int
    most: int
    formulas: tuple[Unknown, ...]
    members: tuple[Polynomial, ...]
    pending: str | None = None
    """Of a template that is not a polynomial in its slots and jets at polynomials of them: the
    first refusal of what it holds, past its kinds, which is asked where the bound is used. At
    every point the checker refuses such a template whole first (`_AT_EVERY_POINT`), and in a
    claim of `show` it asks this; so `show` raises it, and a premise its own words."""


_bounds: dict[tuple[object, ...], _Name] = {}
"""Each bound made so far, by what it is of, so that one claim made twice is one atom."""


def partials_at_most(
    formula: object, *, of: Sequence[object], orders: Sequence[int], bound: object
) -> Claim:
    """Claim that each partial derivative of `formula` in `of`, of the orders `orders = (a, b)`,
    has a value and is at most `bound` in size.

    `formula` is a formula, or a list of them, all in one unit. `of` are distinct unknowns without
    a unit. With a = 0 the formula itself is among them. It is one claim, `bound - P >= 0`, that
    `show` may make and `everywhere` may take for true, with an example that meets each partial
    derivative in the range (ADR 147), and that `claimed_everywhere` may claim of a chosen field,
    shown by each partial of its witness (ADR 159). At every point, the formula is a polynomial in
    its unknowns and in fields at them. Nothing else proves such a claim yet but a written proof.
    """
    formulas = list(formula) if isinstance(formula, (list, tuple)) else [formula]
    if not formulas:
        raise ChemError("say what the partial derivatives are of, as partials_at_most(F(y), ...)")
    read = [_formula(one, partials=True) for one in formulas]
    if any(one is None for one in read):
        raise ChemError("say what the partial derivatives are of: formulas, as F(y) or 1 / y")
    # A slope `partial(F(y), y)` is its jet: the formula of jets that it is, as a premise reads it.
    tops = [
        Unknown(one.top, one.below, one.dimension, needs=one.needs)
        for one in read
        if one is not None
    ]
    _ask_kinds(tops)
    unit = tops[0].dimension
    if any(one.dimension != unit for one in tops):
        raise ChemError("the formulas of a bound on partial derivatives have one unit")
    if not (
        isinstance(orders, (list, tuple))
        and len(orders) == 2
        and all(type(n) is int for n in orders)
        and 0 <= orders[0] <= orders[1] <= _HIGHEST
    ):
        raise ChemError(
            f"the orders of a bound are a pair (a, b) of whole numbers, 0 <= a <= b <= {_HIGHEST}"
        )
    axes = []
    for one in of:
        name = _alone(one) if isinstance(one, Unknown) else None
        if name is None or not _is_ordinary_name(name) or name in axes:
            raise ChemError("a bound on partial derivatives is in distinct unknowns, as of=[y]")
        if name.dimension != _PLAIN:
            raise ChemError(
                f"a bound on partial derivatives is in unknowns without a unit, not {name.text}"
            )
        axes.append(name)
    if not axes:
        raise ChemError("say in which unknowns, as of=[y]")
    most = _formula(bound)
    if most is None or most.dimension != unit:
        raise ChemError("the bound of partial derivatives is a formula in their unit")
    unknowns = [
        name
        for name in _all_names_in(*(part for one in tops for part in _parts_of(one)))
        if _is_ordinary_name(name)
    ]
    for name in axes:
        if name not in unknowns:
            unknowns.append(name)
    pending = _what_it_holds(tops, axes, orders[1], {name.number for name in unknowns})
    places = tuple(unknowns.index(name) for name in axes)
    key = (
        tuple((frozenset(one.top.items()), frozenset(one.below.items())) for one in tops),
        places,
        orders[0],
        orders[1],
        tuple(name.number for name in unknowns),
        # Two formulas alike but for their unit are two bounds: the template keeps the unit.
        unit,
        # And two alike but for what they were made of, as a root that cancelled (`needs`), whose
        # refusal waits for where the bound is used: one made first would lend its refusal to the
        # other, or take none from it. Alike in that too, they are one bound, as before W8.
        pending,
    )
    found = _bounds.get(key)
    if found is None:
        # Fresh slots for each bound: the slots of a template are its own (ADR 147).
        slots = tuple(_named(f"{name.text}_slot", name.dimension) for name in unknowns)
        put = {
            name.number: Unknown({((slot.number, 1),): Fraction(1)}, {}, slot.dimension)
            for name, slot in zip(unknowns, slots, strict=True)
        }
        # The template is the function of its slots that the formula is of its unknowns, where
        # it has a value: so nothing is asked of a slot, as `ends` puts numbers in (`_Formal`).
        template = tuple(
            _replaced(one, put, specialize_jets=True, formal=_Formal()) for one in tops
        )
        members: tuple[Polynomial, ...] = tuple(
            {((name.number, 1),): Fraction(1)} for name in unknowns
        )
        text = f"partials({', '.join(name.text for name in unknowns)})"
        found = _named(text, unit)
        found.bound = _Bounded(slots, places, orders[0], orders[1], template, members, pending)
        _bounds[key] = found
    whole = Unknown({((found.number, 1),): Fraction(1)}, {}, unit)
    return Claim(most - whole, ">=")


def _what_it_holds(
    tops: Sequence[Unknown], axes: Sequence[_Name], most: int, slots: set[int]
) -> str | None:
    """Ask what a template holds past its kinds, as `certificates/bounded_partials._ask_template`
    does: no motion that holds a field or another's numbers (`_HELD`), and the orders of the
    motions' numbers and the fields in it. A template that is a polynomial in its slots and in
    jets at polynomials of them is refused here; one that is not is refused where the bound is
    used, as the checker asks it there first: whole at every point (`_AT_EVERY_POINT`), and this
    in a claim of `show`. So its refusal is kept, and given back."""
    try:
        _ask_plain_definitions(tops)
        _ask_orders_of_definitions(tops, axes, most)
        _ask_orders_of_fields(tops, axes, most)
    except ChemError as refusal:
        if _is_total(tops, slots):
            raise
        return str(refusal)
    return None


def _is_total(formulas: Sequence[Unknown], slots: set[int]) -> bool:
    """Whether formulas are polynomials in `slots` and in jets of fields at polynomials of them,
    as `certificates.atom_reader` works out `Bound.total`."""

    def plain(formula: Unknown) -> bool:
        names = _all_names_in(*_parts_of(formula))
        return not formula.below and all(name.number in slots for name in names)

    return all(
        not formula.below
        and all(
            name.number in slots or (name.jet is not None and all(map(plain, name.jet.arguments)))
            for name in _all_names_in(formula.top)
        )
        for formula in formulas
    )


def _total(bound: _Bounded) -> bool:
    """Whether a bound's template is of class P (`Bound.total`)."""
    return _is_total(bound.formulas, {slot.number for slot in bound.slots})


def _ask_template_tangents(bound: _Bounded) -> None:
    """In a statement that is shown, refuse a first derivative with no tangents of a motion's
    number in a template, as the checker refuses it as it reads the motion, before the bound."""
    for name in _all_names_in(*(part for one in bound.formulas for part in _parts_of(one))):
        if name.follow is not None:
            _ask_its_tangents(name)


def _ask_kinds(formulas: Sequence[Unknown]) -> None:
    """What a template is made of, as `certificates/bounded_partials._ask_template` asks first, in
    its words: no whole number, as its unknowns are its slots alone, and each atom, at any depth,
    of a kind that a bound in a claim of `show` takes (ADR 147), and no least or greatest over a
    window, at any order and whether or not it moves with an unknown of `of` (ADR 148). Taking the
    bound apart refused most others in other words, and a least only from order 1; a bound whose
    partials no step gives is not taken apart (ADR 153), so it is asked here of every bound."""
    names = _all_names_in(*(part for one in formulas for part in _parts_of(one)))
    if any(name.whole for name in names):
        raise ChemError(_ITS_SLOTS)
    if any(_kind_written(name) not in _KINDS_IN for name in names):
        raise ChemError(_NOT_ITS_KIND)
    if any(name.follow is not None and name.follow.extreme is not None for name in names):
        raise ChemError(_NO_EXTREME)


def _kind_written(name: _Name) -> str:
    """The kind of the atom that the writer gives a name (`witness/table._Table.name`), asked in
    its order."""
    if name.follow is not None:
        return "follow"
    if name.bound is not None:
        return "partials"
    if name.jet is not None:
        return "jet"
    if name.box_root is not None:
        return "box_root"
    if name.integral is not None:
        return "integral"
    if name.opened is not None:
        return "open"
    if name.least is not None:
        return "least"
    if name.inverse is not None:
        return "inverse"
    if name.exp is not None:
        return "exp"
    if name.log is not None:
        return "log"
    if name.complex_rule is not None:
        return str(name.complex_rule.kind)
    if name.analytic is not None:
        return str(name.analytic)
    if name.trig is not None:
        return str(name.trig)
    if name.pi_symbol:
        return "pi"
    if name.whole:
        return "whole"
    if name.whole_turn:
        return "whole_turn"
    if name.square is not None:
        return "root"
    return "unknown"


def _ask_plain_definitions(formulas: Sequence[Unknown]) -> None:
    """A number that a motion defines in a bound is of a definition whose rates, start and end
    hold no number of another and no field (ADR 145, 146), as `certificates/bounded_partials`
    asks of the template: nothing argues yet for the partials of such a number."""
    names = _all_names_in(*(part for one in formulas for part in _parts_of(one)))
    for name in names:
        if name.follow is None:
            continue
        definition = name.follow.definition
        # Of order 2 or more, such a definition has its order rule instead (ADR 151).
        if definition.order == 1 and _holds_another(definition):
            raise ChemError(
                "a bound on partial derivatives is of a number of a motion that holds no number "
                "of another motion and no field, so far"
            )


def _holds_another(definition: Follow) -> bool:
    """Whether a definition's rates, start or end hold a field or a number of another."""
    held = [*definition.rates.values(), *definition.start.values(), definition.until]
    inside = _all_names_in(*(part for one in held for part in _parts_of(one)))
    return any(one.has_field for one in held) or any(one.follow for one in inside)


def _ask_orders_of_definitions(
    formulas: Sequence[Unknown], axes: Sequence[_Name], most: int
) -> None:
    """Of each number that a motion defines at arguments that hold an unknown of `of`, what
    `certificates/bounded_partials._ask_template` asks, in its words (ADR 149, 151, 153). Of a
    definition of order 1, the number itself, of order `most` <= 1. Of order K >= 2, the number
    itself and not a derivative of it; a tangent's number of a definition that holds a field or
    another's numbers of order `most` <= K - 1; any other number of order `most` <= K, and a
    tangent's number of a plain definition of order `most` <= 1. Nothing is asked of any other
    number here, and `_HELD` is asked before this (`_ask_plain_definitions`).

    The prover gives no derivative of order 2 or more a value, and does not take apart a bound
    that holds one (`_partials_no_step_gives`), so these are asked here and not left to its chain
    rule. A least or greatest over a window of a plain definition is refused apart, where the
    bound is taken apart (ADR 148)."""
    differentiated = {name.number for name in axes}
    for name in _all_names_in(*(part for one in formulas for part in _parts_of(one))):
        applied = name.follow
        if applied is None:
            continue
        definition = applied.definition
        inside = _all_names_in(*(part for one in applied.arguments for part in _parts_of(one)))
        if not {one.number for one in inside} & differentiated:
            continue
        held = _holds_another(definition)
        if applied.extreme is not None and not held:
            continue
        if definition.order == 1:
            # Of order 1 one that holds a field or another's numbers is refused by `_HELD`.
            if applied.by is not None or most > 1:
                raise ChemError(_ONE_ORDER)
            continue
        if applied.by is not None:
            raise ChemError(_ITSELF)
        # A least or greatest over a window (W5-Q1) names no unknown: it is refused apart.
        x = definition.unknowns[applied.unknown] if applied.unknown is not None else None
        tangent = x is not None and x not in definition.base()
        # A tangent's number is asked first, as the checker does: past the motion's order too,
        # its words name the order that it needs, one more than the base's.
        if held and x is not None and tangent:
            if 1 + most > definition.order:
                raise ChemError(
                    _tangent_past(most, f"{definition.name}.{x.text}", definition.order)
                )
            continue
        if most > definition.order:
            raise ChemError(_base_past(most, definition.name))
        if tangent and most > 1:
            raise ChemError(_OF_THE_MOTION)


def _ask_orders_of_fields(formulas: Sequence[Unknown], axes: Sequence[_Name], most: int) -> None:
    """Of each derivative of a field at arguments that hold an unknown of `of`, that the field has
    the order of the derivative and `most` more, as `certificates/bounded_partials._ask_template`
    asks, in its words. Taking a bound apart refused it too, in other words; a bound whose
    partials no step gives is not taken apart (ADR 153), so it is asked here of every bound."""
    differentiated = {name.number for name in axes}
    for name in _all_names_in(*(part for one in formulas for part in _parts_of(one))):
        jet = name.jet
        if jet is None:
            continue
        inside = _all_names_in(*(part for one in jet.arguments for part in _parts_of(one)))
        if not {one.number for one in inside} & differentiated:
            continue
        needed = sum(jet.index) + most
        if not _at_least(jet.field._order, needed):
            raise ChemError(
                f"a bound on partial derivatives of order {most} of field {jet.field._name} "
                f"needs it of order {needed}: declare it so"
            )


def _split(claim: Claim) -> tuple[_Name, Unknown] | None:
    """If a claim is B - P >= 0 with P a bound, P and B; else None."""
    if claim.kind != ">=":
        return None
    top = claim.of.top
    found = [
        (monomial, number)
        for monomial, number in top.items()
        if any(_names[x].bound is not None for x, _ in monomial)
    ]
    if len(found) != 1:
        return None
    [(monomial, number)] = found
    if number != -1 or len(monomial) != 1 or monomial[0][1] != 1:
        return None
    rest = {term: value for term, value in top.items() if term != monomial}
    return _names[monomial[0][0]], Unknown(rest, claim.of.below, claim.of.dimension)


def _holds_a_bound(claim: Claim) -> bool:
    """Whether a claim holds a bound on partial derivatives."""
    return any(_names[x].bound is not None for monomial in claim.of.top for x, _ in monomial)


def _partials_no_step_gives(claim: Claim) -> bool:
    """Whether a claim is a bound whose partial derivatives in range hold a derivative of a number
    that a motion defines that no step gives a value (ADR 149, 153): one of order 2 or more of a
    number of the motion itself, or of order 1 or more of a tangent's number. That is a number at
    arguments that hold a slot of `of`, at any depth of the template as written, as
    `certificates/bounded_partials._ask_template` finds the numbers that a bound differentiates,
    in a bound of order b >= 2, or b >= 1 of a tangent's number.

    No theorem of `meets` can show such a partial at an example, so the bound is not taken apart
    for one (`given._with_each_partial`). A bound that holds a least or greatest over a window is
    never one: it is taken apart, and refused there (ADR 148)."""
    split = _split(claim)
    if split is None:
        return False
    bounded = split[0].bound
    assert isinstance(bounded, _Bounded)
    names = _all_names_in(*(part for one in bounded.formulas for part in _parts_of(one)))
    if any(name.follow is not None and name.follow.extreme is not None for name in names):
        return False
    differentiated = {bounded.slots[place].number for place in bounded.of}
    for name in names:
        applied = name.follow
        if applied is None or applied.unknown is None or applied.by is not None:
            continue
        inside = _all_names_in(*(part for one in applied.arguments for part in _parts_of(one)))
        if not {one.number for one in inside} & differentiated:
            continue
        definition = applied.definition
        itself = definition.unknowns[applied.unknown] in definition.base()
        if bounded.most >= (2 if itself else 1):
            return True
    return False


def _instances_of(
    claim: Claim,
    with_examples: object,
    examples: object,
    known: object,
    most_goals: int | None = None,
) -> list[Claim]:
    """What an example has to meet of a claim `B - P >= 0` at every point, in the order in which
    the second checker lists it (`bounded_partials._example_goals`): for each formula, each
    multi-index up to its degree in the slots, `B - D >= 0` and `B + D >= 0`, D at the members;
    and `B >= 0` once more if some multi-index in range is past some degree.

    With `most_goals`, the examples are the witnesses of chosen fields, and a claim with more
    goals than that is refused before any is listed (ADR 159)."""
    assert callable(with_examples)
    split = _split(claim)
    if split is None:
        raise ChemError("a bound on partial derivatives is claimed as bound - partials(...) >= 0")
    name, rest = split
    bounded = name.bound
    assert isinstance(bounded, _Bounded)
    most = with_examples(rest, examples, known)
    put = {
        slot.number: with_examples(Unknown(member, {}, slot.dimension), examples, known)
        for slot, member in zip(bounded.slots, bounded.members, strict=True)
    }
    axes = [bounded.slots[place] for place in bounded.of]
    found: list[Claim] = []
    past = False
    put_in: list[tuple[Unknown, int]] = []
    for formula in bounded.formulas:
        example = with_examples(formula, examples, known)
        if example.below:
            raise ChemError("the example of a bound on partial derivatives is a polynomial")
        degree = max(
            (
                sum(power for x, power in term if any(x == a.number for a in axes))
                for term in example.top
            ),
            default=0,
        )
        put_in.append((example, degree))
    if most_goals is not None:
        _ask_few_goals(len(axes), bounded.least, bounded.most, put_in, most_goals)
    for example, degree in put_in:
        top_order = min(bounded.most, degree)
        past = past or bounded.most > degree
        if top_order < bounded.least:
            continue
        if comb(len(axes) + top_order, len(axes)) > 100_000:
            raise ChemError("the example of a bound has too many partial derivatives to meet here")
        for index in _indices(len(axes), bounded.least, top_order):
            value = example
            for axis, count in zip(axes, index, strict=True):
                for _ in range(count):
                    value = _differentiate(value, axis)
            at = _replaced(value, put, specialize_jets=True)
            found += [Claim(most - at, ">="), Claim(most + at, ">=")]
    if past:
        found.append(Claim(most, ">="))
    return found


def _ask_few_goals(
    n: int, least: int, most: int, put_in: Sequence[tuple[Unknown, int]], cap: int
) -> None:
    """Refuse a bound claimed of a chosen field whose witness has more goals than `cap` to show,
    counted as `_instances_of` lists them, before any is (ADR 159)."""
    count = 0
    past = False
    for _, degree in put_in:
        top = min(most, degree)
        past = past or most > degree
        if top >= least:
            count += 2 * (comb(n + top, n) - (comb(n + least - 1, n) if least else 0))
    count += 1 if past else 0
    if count > cap:
        raise ChemError(
            f"a bound that is claimed of a chosen field has {count:,} goals to show of the partial "
            f"derivatives of its witness, more than {cap:,} here: lower its orders or its "
            "witness's degree"
        )


def _each_partial(claim: Claim) -> list[Claim]:
    """A claim `B - P >= 0` as the conjunction that it is: `B - D >= 0` and `B + D >= 0` for each
    formula and each multi-index in range, D at the members. So an exact example checks each
    (`given._instance_counterexample`); a bound with more than 10,000 is not checked so."""
    split = _split(claim)
    if split is None:
        raise ChemError("a bound on partial derivatives is claimed as bound - partials(...) >= 0")
    name, most = split
    bounded = name.bound
    assert isinstance(bounded, _Bounded)
    axes = [bounded.slots[place] for place in bounded.of]
    count = len(bounded.formulas) * (
        comb(len(axes) + bounded.most, len(axes))
        - (comb(len(axes) + bounded.least - 1, len(axes)) if bounded.least else 0)
    )
    if count > 10_000:
        raise ChemError(
            f"a bound on {count} partial derivatives is too many to check at an example"
        )
    put = {
        slot.number: Unknown(member, {}, slot.dimension)
        for slot, member in zip(bounded.slots, bounded.members, strict=True)
    }
    found: list[Claim] = []
    for formula in bounded.formulas:
        for index in _indices(len(axes), bounded.least, bounded.most):
            value = formula
            for axis, many in zip(axes, index, strict=True):
                for _ in range(many):
                    value = _differentiate(value, axis, formal=True)
            at = _replaced(value, put, specialize_jets=True, formal=_Formal())
            found += [Claim(most - at, ">="), Claim(most + at, ">=")]
    return found


def _indices(n: int, least: int, most: int) -> Iterator[tuple[int, ...]]:
    """Each multi-index over n slots of an order from `least` to `most`, in the second checker's
    order (`bounded_partials._indices`): by order, then with the first slot's count highest. One
    at a time: a wide bound has few indices for its caps, but each holds a count for every slot."""
    for order in range(least, most + 1):
        yield from _of_order(n, order)


def _of_order(n: int, order: int) -> Iterator[tuple[int, ...]]:
    """Each multi-index over n slots of exactly this order, in `bounded_partials._of_order`'s
    order, with no call for each slot, one at a time."""
    counts = [order, *([0] * (n - 1))]
    yield tuple(counts)
    while (last := next((i for i in range(n - 2, -1, -1) if counts[i] > 0), None)) is not None:
        after = sum(counts[last + 1 :]) + 1
        counts[last] -= 1
        counts[last + 1 :] = [after, *([0] * (n - last - 2))]
        yield tuple(counts)
