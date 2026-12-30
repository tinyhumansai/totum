"""What holds of fields at every point: `everywhere`, and its instances at the points a proof needs.

`with everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)]):` takes it for true that the claim
holds at every number y, for the fields of a motion (ADR 113). A proof at one moment uses it at a
point: `_instances` puts in, for its points, the arguments of each jet of the same field that the
claim to be shown, or what is given, speaks of. For an equation on an open set it also puts in its
partial derivatives (ADR 114). Each instance is a claim whose `shown_by` is an `AtPoint`, which
the writer turns into the step `at_point` or `differentiated` of `certificates/`.
"""

import sys
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from types import TracebackType

from totum.certificates.bounded_partials import _AT_EVERY_POINT
from totum.checking.evidence import assume, stating
from totum.errors import ChemError
from totum.prover.core.bounds import (
    _ask_template_tangents,
    _Bounded,
    _holds_a_bound,
    _instances_of,
    _total,
)
from totum.prover.core.claims import Claim
from totum.prover.core.domains import _is_defined
from totum.prover.core.fields import Field, _differentiate
from totum.prover.core.given import _STOPS, _as_claims
from totum.prover.core.state import _Name, _names, _now
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_ordinary_name,
    _is_unknown,
    _parts_of,
    _written_names_in,
)
from totum.prover.polynomials import Polynomial
from totum.prover.proofs import AtPoint, Proof


@dataclass(frozen=True, eq=False)
class Premise:
    """At each point `at` of which all of `where` is true, all of `claims` is.

    `examples` gives some fields a polynomial in their coordinates with which this is true, so that
    it can be met. Each formula is a polynomial in unknowns, whole numbers and jets of fields, with
    e to a power of fixed numbers in its claims.
    """

    at: tuple[_Name, ...]
    where: tuple[Claim, ...]
    claims: tuple[Claim, ...]
    examples: tuple[tuple[Field, Unknown], ...]
    claimed: bool = False
    """That it is claimed of what `same_for_all` chooses, by `claimed_everywhere` (ADR 121), and
    not taken for true. In a stated one it has no example: it is what is still to be shown."""

    def formulas(self) -> list[Unknown]:
        """The formulas of `where` and of `claims`."""
        return [claim.of for claim in (*self.where, *self.claims)]

    def is_open(self) -> bool:
        """Whether `where` is an open set: each claim is `>` or `!=` of a continuous formula."""
        return all(claim.kind in (">", "!=") for claim in self.where)


class everywhere:
    """Take it for true that claims about fields hold at every point, in a `with` block.

    `with everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)]):` says that at every number
    y, F(y)^2 is at most eps^2. A motion claim inside the block, such as `lasts`, then holds for
    every field F of which that is true. The claims may hold only where all of `where` is, as
    `where=[y > 0]`. The points in `at` are unknowns that may be any number and that the rest of the
    claim does not speak of. Each other unknown in a claim has to be fixed in the motion.

    Each claim is a polynomial in unknowns, whole numbers and fields applied to them, with no
    division, root or other function: so it has a value at every point, as a field has. A claim,
    and not `where`, may also have e to a power and logs of fixed numbers alone, as `p ** (2 * N)`
    for a whole N inside `given(p > 0)` (ADR 123); each is one number at every point, and the
    proof writes that it has one from what is given. `partial(F(y), y)` is the jet of F's slope at
    y, and the field needs its order.

    From what can never be true, anything follows. So `example` gives each field in a claim a
    polynomial in its coordinates, and in fixed unknowns, with which every claim holds at every
    point. That is shown when the block opens, and again by the checker.

    A proof at one moment uses a claim at the arguments of each application of the same field
    that it speaks of, such as F at the state x. An equation, where `where` is `>` or `!=` only, is
    also used differentiated by the points, as `F(y) == G(y)` gives `F'(x) == G'(x)`.
    """

    def __init__(
        self,
        claims: Sequence[object],
        at: Sequence[object],
        where: Sequence[object] = (),
        example: Sequence[object] = (),
    ) -> None:
        """Read the claims, the points, where they hold, and the example fields."""
        points, inside, said = _read_premise(claims, at, where)
        examples: list[tuple[Field, Unknown]] = []
        for pair in example:
            if not (isinstance(pair, tuple) and len(pair) == 2 and isinstance(pair[0], Field)):
                raise ChemError("an example is a pair of a field and a polynomial, as (F, 0)")
            value = _formula(pair[1])
            if value is None or value.below:
                raise ChemError(f"the example of field {pair[0]._name} is a polynomial")
            if any(field is pair[0] for field, _ in examples):
                raise ChemError(f"field {pair[0]._name} has two examples")
            examples.append((pair[0], value))
        self.premise = Premise(points, inside, said, tuple(examples))
        _ask_polynomial(self.premise)

    def __enter__(self) -> None:
        """Take it for true, once the example is shown to meet it."""
        caller = sys._getframe(1).f_code
        if caller.co_flags & _STOPS:
            raise ChemError("`everywhere` cannot be used in a generator or a coroutine")
        _ask_met(self.premise, _now.given)
        premise = self.premise
        at = ", ".join(name.text for name in premise.at)
        where = " with " + " and ".join(f"'{claim}'" for claim in premise.where)
        said = " and ".join(f"'{claim}'" for claim in premise.claims)
        assume([f"at every point {at}{where if premise.where else ''}: {said}"], caller)
        _now.everywhere.append(self.premise)

    def __exit__(
        self,
        kind: type[BaseException] | None,
        error: BaseException | None,
        trace: TracebackType | None,
    ) -> None:
        """Take it for true no more."""
        _now.everywhere.remove(self.premise)


def _read_premise(
    claims: Sequence[object], at: Sequence[object], where: Sequence[object]
) -> tuple[tuple[_Name, ...], tuple[Claim, ...], tuple[Claim, ...]]:
    """The points of a premise at every point, where it holds, and what holds there."""
    points: list[_Name] = []
    for one in at:
        name = _alone(one) if isinstance(one, Unknown) and one._construction is None else None
        if (
            name is None
            or not _is_ordinary_name(name)
            or name.measured
            or any(bound is not None for bound in (name.above, name.below, name.between))
            or name in points
        ):
            raise ChemError("the points of `everywhere` are distinct unknowns with no bound")
        points.append(name)
    if not points:
        raise ChemError("say at which points it holds, as in everywhere([...], at=[y])")
    said = tuple(
        _plain(claim) for claim in _as_claims(claims, "everywhere", partials=True, bounds=True)
    )
    if not said:
        raise ChemError("say what holds at every point, as in everywhere([F(y) >= 0], at=[y])")
    inside = tuple(
        _plain(claim) for claim in _as_claims(where, "where", partials=True, bounds=True)
    )
    return tuple(points), inside, said


def _ask_steady(premises: Sequence[Premise], formulas: Sequence[Unknown]) -> None:
    """Refuse a premise around a claim about numbers that names, beside its points, what is no one
    number of the claim, in the words of `certificates/` (ADR 150).

    `formulas` are what the statement says beside its premises: what is given and claimed. As
    `certificates.premises._steady` works it out from the atoms, a premise may name beside its
    points no coordinate of a field, no name that an integral or a bound on partial derivatives
    binds, nor what changes along an integral by parts, no unknown or argument of a motion that
    defines numbers, and no point of another premise.
    """
    from totum.certificates.premises import _AT_A_COORDINATE, _NAMES_A_BINDER, _NEVER_CHANGES

    bound = _Held.of(premises, formulas)
    for premise in premises:
        mine = {name.number for name in premise.at}
        named = {
            name.number
            for one in premise.formulas()
            for name in _all_names_in(*_parts_of(one))
            if _is_unknown(name)
        } - mine
        if named & bound.coordinates:
            raise ChemError(_AT_A_COORDINATE)
        if named & (bound.binders | bound.slots):
            raise ChemError(_NAMES_A_BINDER)
        if named & bound.held:
            raise ChemError(_HELD_ELSEWHERE)
        if named & (bound.points | bound.own):
            raise ChemError(_NEVER_CHANGES)


def _ask_points_around_numbers(premises: Sequence[Premise], formulas: Sequence[Unknown]) -> None:
    """Refuse a point of a premise around a claim about numbers that an integral of the claim binds
    or changes, or that is an unknown or argument of a motion that defines numbers (review C1), in
    the words and the order of `certificates.premises._check_premises` (ADR 150). One of a motion
    that holds a field is refused first, as the checker refuses it as it reads the premises
    (`statement_reader._ask_premises_outside_definitions`, ADR 146)."""
    from totum.certificates.premises import _POINT_IS_BOUND, _POINT_OF_A_DEFINITION

    bound = _Held.of(premises, formulas)
    points = [name.number for premise in premises for name in premise.at]
    if any(point in bound.held for point in points):
        raise ChemError(_HELD_ELSEWHERE)
    if any(point in bound.binders for point in points):
        raise ChemError(_POINT_IS_BOUND)
    if any(point in bound.own for point in points):
        raise ChemError(_POINT_OF_A_DEFINITION)


def _ask_one_number_inside(
    premises: Sequence[Premise], formulas: Sequence[Unknown], top: set[int]
) -> None:
    """Refuse a number of `same_for_all`, or a member of its lists, that is no one number of a claim
    about numbers with a premise at every point inside it, in the words and the order of
    `certificates.same_for_all._ask_numbers` (ADR 150)."""
    from totum.certificates.same_for_all import _ONE_NUMBER_INSIDE

    bound = _Held.of(premises, formulas)
    if top & bound.runs:
        raise ChemError("a number, or what it is made of, runs inside an integral")
    if top & bound.coordinates:
        raise ChemError("a number, or what it is made of, is an axis of a field")
    # The parameter and what changes along an integral are refused above, so a name that is bound
    # here is the rate of what changes along one by parts, as the checker finds it.
    if top & (bound.points | bound.slots | bound.own | bound.held | bound.binders):
        raise ChemError(_ONE_NUMBER_INSIDE)


_HELD_ELSEWHERE = (
    "an unknown or an argument of a motion that defines numbers is in another part of the statement"
)
"""As `certificates.statement_reader._ask_premises_outside_definitions` says it (ADR 146)."""


@dataclass
class _Held:
    """What the names of a claim about numbers and its premises hold, all the way down, also
    inside an integral, as `certificates/` finds them among its atoms.

    `coordinates` of each field; `binders`, the parameter of each integral and what changes along
    one by parts, and `runs`, the parameter and each unknown of the rates of each; `slots` of each
    bound on partial derivatives; the unknowns and arguments of each motion that defines numbers,
    in `held` for one that holds a field and else in `own`; and the `points` of each premise.
    A motion's rates, start and end are walked too, once for each motion, as the checker's atoms
    hold the numbers of each motion that another's rates hold (ADR 145), and their own atoms.
    """

    coordinates: set[int]
    binders: set[int]
    runs: set[int]
    slots: set[int]
    own: set[int]
    held: set[int]
    points: set[int]

    @staticmethod
    def of(premises: Sequence[Premise], formulas: Sequence[Unknown]) -> _Held:
        """What the names of these formulas and premises hold."""
        found = _Held(set(), set(), set(), set(), set(), set(), set())
        found.points.update(name.number for premise in premises for name in premise.at)
        everything = [*formulas, *(one for premise in premises for one in premise.formulas())]
        waiting: list[Polynomial] = [p for one in everything for p in _parts_of(one)]
        seen: set[int] = set()
        motions: set[int] = set()
        while waiting:
            for name in _all_names_in(waiting.pop()):
                if name.number not in seen:
                    seen.add(name.number)
                    waiting += found._add(name, motions)
        return found

    def _add(self, name: _Name, motions: set[int]) -> list[Polynomial]:
        """Note what one name holds, and give what it is made of beside what `_all_names_in`
        finds of it: of a number of a motion that `motions` has not met, the parts of its rates,
        start and end."""
        more: list[Polynomial] = []
        one = name.integral if name.integral is not None else name.opened
        if one is not None:
            self.binders.add(one.by.number)
            self.runs |= {one.by.number, *one.rates}
            if name.opened is not None or (name.integral and name.integral.against is not None):
                # What changes along it, and the rate of each, which is any function there.
                self.binders |= set(one.rates)
                self.binders |= {
                    n.number for rate in one.rates.values() for n in _all_names_in(rate.top)
                }
            ends = (*one.at_from.values(), *one.at_to.values())
            more += [one.of, *(p for f in (*one.rates.values(), *ends) for p in _parts_of(f))]
        if isinstance(name.bound, _Bounded):
            self.slots |= {slot.number for slot in name.bound.slots}
            more += [p for formula in name.bound.formulas for p in _parts_of(formula)]
        if name.jet is not None:
            self.coordinates |= {axis.number for axis in name.jet.field._coordinates}
        if name.follow is not None:
            definition = name.follow.definition
            mine = {x.number for x in (*definition.unknowns, *definition.arguments)}
            said = [*definition.rates.values(), *definition.start.values(), definition.until]
            (self.held if any(f.has_field for f in said) else self.own).update(mine)
            if id(definition) not in motions:
                motions.add(id(definition))
                more += [p for f in said for p in _parts_of(f)]
        return more


def _taken_here(premise: Premise) -> bool:
    """Whether a premise of a theorem that this one builds on is taken for true here: by the same
    `everywhere` block, or claimed here, word for word, at the same points, by
    `claimed_everywhere` (ADR 121). `certificates/` asks the same, word for word."""
    return any(
        premise is here or (here.claimed and _same_premise(premise, here))
        for here in _now.everywhere
    )


def _same_premise(one: Premise, other: Premise) -> bool:
    if [name.number for name in one.at] != [name.number for name in other.at]:
        return False
    for mine, theirs in ((one.where, other.where), (one.claims, other.claims)):
        if len(mine) != len(theirs) or any(
            a.kind != b.kind or bool((a.of - b.of).top) or bool((a.of - b.of).below)
            for a, b in zip(mine, theirs, strict=True)
        ):
            return False
    return True


def _plain(claim: Claim) -> Claim:
    """A claim made with `partial`, as the claim in jets that it is: see `_as_formula_in_jets`."""
    of = claim.of
    return Claim(Unknown(of.top, of.below, of.dimension, needs=of.needs), claim.kind)


def _ask_polynomial(
    premise: Premise, examples: bool = True, valued: frozenset[int] = frozenset()
) -> None:
    """Each formula is a polynomial in unknowns, whole numbers and jets, and, with `examples`, each
    field in it has an example. Its claims may also hold the numbers that a motion defines in
    `valued`, which a stated `same_for_all` claims and `claimed_values` asked (ADR 156).

    A claim, and not `where`, may also have e to a power and logs of fixed numbers alone, as
    `p ** (2 * N)` (ADR 123). One that reaches a point or a field is refused, so far: at a point
    it would be left as it is, as no formula is put in for what it is made of.
    """
    points = {name.number for name in premise.at}
    parts = [(claim.of, False) for claim in premise.where]
    parts += [(claim.of, True) for claim in premise.claims]
    # A bound at every point is of a polynomial in its slots and in jets of fields at polynomials
    # of them (ADR 147, 159), as `certificates/` asks of its template when it reads the atom.
    for one, _ in parts:
        for name in _all_names_in(*_parts_of(one)):
            if isinstance(name.bound, _Bounded) and not _total(name.bound):
                # A statement that is shown reads its motions first, and their tangents.
                if not stating():
                    _ask_template_tangents(name.bound)
                raise ChemError(_AT_EVERY_POINT)
    for one, claimed in parts:
        names = _all_names_in(*_parts_of(one))
        for name in names:
            power = name.exp if name.exp is not None else name.log
            if power is None:
                continue
            inside = _all_names_in(power)
            if any(part.jet is not None for part in inside):
                raise ChemError(
                    "a premise with e to a power or a log of a field is not taken yet, and not "
                    f"'{one}'"
                )
            if any(part.number in points for part in inside):
                raise ChemError(
                    "a premise with a power of a point is not taken yet: e to a power or a log "
                    f"in `everywhere` is of fixed numbers alone, and not '{one}'"
                )
            if not all(
                _is_unknown(part) or part.exp is not None or part.log is not None for part in inside
            ):
                raise ChemError(
                    "e to a power or a log in `everywhere` is of fixed numbers alone, so far: not "
                    f"of a root, a division, a wave or another function, and not '{one}'"
                )
        if one.below or not all(
            _is_unknown(name)
            or name.jet is not None
            or (claimed and (name.exp is not None or name.log is not None))
            or (claimed and name.bound is not None)
            or (claimed and name.number in valued)
            for name in names
        ):
            raise ChemError(
                "what holds at every point is a polynomial in unknowns, whole numbers and fields, "
                "with no division, root or other function but e to a power or a log of fixed "
                f"numbers in what it claims, and not '{one}'"
            )
        # The fields of a bound's template need an example too (ADR 147).
        inside = [
            part
            for name in names
            if isinstance(name.bound, _Bounded)
            for formula in name.bound.formulas
            for part in _all_names_in(*_parts_of(formula))
        ]
        for name in [*names, *inside] if examples else ():
            if name.jet is not None and not any(
                field is name.jet.field for field, _ in premise.examples
            ):
                raise ChemError(
                    f"give field {name.jet.field._name} an example for which this holds at every "
                    f"point, as everywhere(..., example=[({name.jet.field._name}, 0)])"
                )


def _example_value(name: _Name, examples: dict[int, Unknown], known: dict[int, Unknown]) -> Unknown:
    """A jet of a field, as the polynomial that it is for the field's example."""
    if name.number in known:
        return known[name.number]
    jet = name.jet
    assert jet is not None
    value = examples[id(jet.field)]
    for coordinate, count in zip(jet.field._coordinates, jet.index, strict=True):
        for _ in range(count):
            value = _differentiate(value, coordinate)
    arguments = {
        coordinate.number: _with_examples(argument, examples, known)
        for coordinate, argument in zip(jet.field._coordinates, jet.arguments, strict=True)
    }
    found = _replaced(value, arguments)
    known[name.number] = found
    return found


def _with_examples(
    formula: Unknown, examples: dict[int, Unknown], known: dict[int, Unknown]
) -> Unknown:
    """A formula with each jet in it put in from the examples of its field."""
    jets = {
        name.number: _example_value(name, examples, known)
        for name in _all_names_in(*_parts_of(formula))
        if name.jet is not None
    }
    return _replaced(formula, jets, specialize_jets=True) if jets else formula


def _examples_of(premises: Iterable[Premise]) -> dict[int, Unknown]:
    """The example of each field, by the field: one only, for all the premises."""
    found: dict[int, tuple[Field, Unknown]] = {}
    for premise in premises:
        for field, value in premise.examples:
            other = found.setdefault(id(field), (field, value))[1]
            if other is not value and (other - value).top:
                raise ChemError(f"field {field._name} has two examples")
    return {key: value for key, (_, value) in found.items()}


def _met(
    premise: Premise, examples: dict[int, Unknown], most_goals: int | None = None
) -> tuple[list[Claim], list[Claim | list[Claim]]]:
    """The claims of a premise for the example fields, and where it holds for them. A bound on
    partial derivatives is what the example has to meet of each partial in its range, a list, in
    the second checker's order (ADR 147). With `most_goals`, the examples are the witnesses of
    chosen fields, and a bound with more goals than that is refused (ADR 159)."""
    known: dict[int, Unknown] = {}
    where = [Claim(_with_examples(c.of, examples, known), c.kind) for c in premise.where]
    claims: list[Claim | list[Claim]] = [
        _instances_of(c, _with_examples, examples, known, most_goals)
        if _holds_a_bound(c)
        else Claim(_with_examples(c.of, examples, known), c.kind)
        for c in premise.claims
    ]
    return where, claims


def _ask_met(
    premise: Premise,
    given: Sequence[Claim],
    without_formulas: bool = False,
    lists_alone: bool = False,
) -> None:
    """Refuse a premise that its example does not meet, with what is given now.

    With `without_formulas`, what is given is that of the statement inside `same_for_all` but the
    formulas of its numbers, which the example may not use (ADR 122), and the words say so. With
    `lists_alone`, it is what is given of the lists alone, for a premise of the lists of a field
    made of another (ADR 157), and the words say so.
    """
    where, claims = _met(premise, _examples_of([premise]))
    before = _now.given[:]
    _now.given[:] = [*given, *where]
    try:
        for claim, example in zip(premise.claims, claims, strict=True):
            met = example if isinstance(example, list) else [example]
            if all(proof is not None for proof in _proofs_of(met)):
                continue
            if lists_alone:
                raise ChemError(
                    f"the example does not meet '{claim}' at every point from what is given of "
                    "the lists alone, or that cannot be shown: what a field that a chosen field "
                    "is made of is taken to be is said before what is chosen, so give it in "
                    "`given` of the lists, or give fields with which it does"
                )
            if without_formulas:
                raise ChemError(
                    f"the example does not meet '{claim}' at every point from what is given but "
                    "the formulas of the numbers, or that cannot be shown: claim in `given` what "
                    "it needs of them, or give fields with which it does"
                )
            raise ChemError(
                f"the example does not meet '{claim}' at every point, or that cannot be shown; "
                "give fields with which it does"
            )
    finally:
        _now.given[:] = before


def _proofs_of(claims: Sequence[Claim]) -> list[Proof | None]:
    """A proof of each claim, with what is given now: one search for each claim that differs, as
    the partials of an example of a bound are often one claim many times (ADR 147)."""
    found: dict[tuple[object, ...], Proof | None] = {}
    proofs = []
    for claim in claims:
        key = (claim.kind, frozenset(claim.of.top.items()), frozenset(claim.of.below.items()))
        if key not in found:
            found[key] = claim.proof()
        proofs.append(found[key])
    return proofs


def _example_proofs(
    premises: Sequence[Premise],
    given: Sequence[Claim],
    examples: dict[int, Unknown] | None = None,
) -> list[tuple[list[Claim], list[Proof | list[Proof]]]]:
    """For each premise, where it holds and a proof of each claim, for the example fields: those
    of these premises, or `examples`."""
    examples = _examples_of(premises) if examples is None else examples
    found = []
    before = _now.given[:]
    try:
        for premise in premises:
            where, claims = _met(premise, examples)
            _now.given[:] = [*given, *where]
            proofs: list[Proof | list[Proof]] = []
            for claim in claims:
                listed = claim if isinstance(claim, list) else [claim]
                each = []
                for one, proof in zip(listed, _proofs_of(listed), strict=True):
                    if proof is None:
                        raise ChemError(f"the example does not meet '{one}' at every point")
                    each.append(proof)
                proofs.append(each if isinstance(claim, list) else each[0])
            found.append((where, proofs))
    finally:
        _now.given[:] = before
    return found


def _patterns(premise: Premise) -> list[tuple[Field, tuple[int, ...], tuple[int, ...]]]:
    """Each jet of a premise at its points alone: its field, which point is in each slot, index."""
    found: list[tuple[Field, tuple[int, ...], tuple[int, ...]]] = []
    points = {name.number for name in premise.at}
    for one in premise.formulas():
        for name in _all_names_in(*_parts_of(one)):
            jet = name.jet
            if jet is None:
                continue
            slots = [_alone(argument) for argument in jet.arguments]
            numbers = tuple(-1 if slot is None else slot.number for slot in slots)
            if set(numbers) == points and len(set(numbers)) == len(numbers):
                key = (jet.field, numbers, jet.index)
                if all(key[0] is not f or key[1:] != (n, i) for f, n, i in found):
                    found.append(key)
    return found


def _instances(goal: Claim) -> list[Claim]:
    """The premises at the points that a proof of the goal may need, each as a claim to use.

    For each application of a field in the goal, or in what is given, and each jet of the same
    field in a premise whose arguments are the premise's points, each in one slot, the premise is
    put in at the arguments of that application. Where the application has a higher index, and
    the premise is an equation on an open set, the equation is put in differentiated by the points
    of those slots, so far as the index is higher.
    """
    targets: dict[int, _Name] = {}
    for one in (goal, *_now.given):
        for name in _all_names_in(*_parts_of(one.of)):
            if name.jet is not None:
                targets.setdefault(name.number, name)
    found: list[Claim] = []
    seen = {
        _key(one.shown_by.premise, one.shown_by.axes, one.shown_by.at)
        for one in _now.given
        if isinstance(one.shown_by, AtPoint)
    }
    _now.instancing = True
    try:
        for premise in _now.everywhere:
            for field, slots, index in _patterns(premise):
                for target in targets.values():
                    jet = target.jet
                    assert jet is not None
                    if jet.field is not field:
                        continue
                    more = [high - low for high, low in zip(jet.index, index, strict=True)]
                    if any(count < 0 for count in more) or (any(more) and not premise.is_open()):
                        continue
                    axes = tuple(
                        _names[slot]
                        for slot, count in zip(slots, more, strict=True)
                        for _ in range(count)
                    )
                    values = {
                        slot: argument for slot, argument in zip(slots, jet.arguments, strict=True)
                    }
                    at = tuple(values[point.number] for point in premise.at)
                    key = _key(premise, axes, at)
                    if key not in seen:
                        seen.add(key)
                        found += _at_point(premise, values, axes)
    finally:
        _now.instancing = False
    return found


def _about_what_runs(premise: Premise, which: int, running: frozenset[int]) -> bool:
    """Whether claim `which` of a premise, or where it holds, is about a name that runs, other
    than its points, so that it is not read.

    In a proof for any one number between two ends, as inside `increases`, that number runs. A
    premise holds for one value of each of its numbers, and not for each value of one that runs:
    the second checker refuses it there (`certificates/points._premise`), and so it is not put in
    at a point. A point may run: the premise is about every number there.
    """
    names = running - {point.number for point in premise.at}
    formulas = [claim.of for claim in (*premise.where, premise.claims[which])]
    # As it is written, which is what the second checker reads: a part that cancelled is not in it.
    return bool(names) and any(
        name.number in names for formula in formulas for name in _written_names_in(formula)
    )


def _key(premise: object, axes: tuple[_Name, ...], at: tuple[Unknown, ...]) -> tuple[object, ...]:
    """Which premise, differentiated how, at which point: so that each is put in once."""
    return (id(premise), tuple(axis.number for axis in axes), tuple(str(value) for value in at))


def _at_point(premise: Premise, values: dict[int, Unknown], axes: tuple[_Name, ...]) -> list[Claim]:
    """The claims of a premise at a point, if `where` is shown there and they have a value."""
    where = []
    for claim in premise.where:
        there = Claim(_replaced(claim.of, values, specialize_jets=True), claim.kind)
        proof = there.proof(quickly=True) if _is_defined(there.of) else None
        if proof is None:
            return []
        where.append(proof)
    found = []
    for which, claim in enumerate(premise.claims):
        if axes and claim.kind != "==":
            continue
        if _holds_a_bound(claim):
            # A bound is used by the step `partial` alone, which the search does not take yet.
            continue
        if _about_what_runs(premise, which, _now.running):
            continue
        of = claim.of
        for axis in axes:
            of = _differentiate(of, axis)
        there = Claim(_replaced(of, values, specialize_jets=True), claim.kind)
        if not _is_defined(there.of):
            continue
        at = tuple(values[point.number] for point in premise.at)
        found.append(there.once_shown(AtPoint(premise, which, axes, at, tuple(where), of)))
    return found
