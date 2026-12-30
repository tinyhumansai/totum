"""Using what a theorem showed: `Usable`, `Placed`, and the checks of where one fits.

A theorem is a `Usable`, and `theorem.where([(x, 2 * y)])` is a `Placed` one: the same claims,
with formulas for some of its unknowns. `_help_from` and `_used` turn the `using=[...]` of a
word into polynomials and claims, `_check_placement` refuses one that does not hold in the new
place (as a wave of an angle that was put in), and `_need` proves a claim with what helps. The
premises and the conclusions of the words about numbers are collected here as well.
"""

from collections.abc import Callable, Container, Iterable, Mapping, Sequence
from dataclasses import dataclass, fields, is_dataclass
from dataclasses import field as dataclass_field
from fractions import Fraction
from types import CodeType
from typing import cast

from totum.certificates.steps import _USED_WITH_PREMISES
from totum.checking.evidence import Evidence, use_theorem
from totum.errors import ChemError
from totum.numbers.units import Quantity
from totum.prover.core.cases import _a_case, _spoken
from totum.prover.core.claims import Claim, _not_shown
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import _as_claims, _listed, _proof_with
from totum.prover.core.state import _Name, _names, _now
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_plain_zero,
    _is_unknown,
    _parts_of,
    _unknowns_in,
)
from totum.prover.motion import ABOUT_NUMBERS, Shown
from totum.prover.polynomials import Monomial, Polynomial, constant
from totum.prover.proofs import Kept, Proof, Use


def _wave_angles_in_names(names: Iterable[_Name]) -> set[int]:
    """Every name that makes up the angle of a wave among these names."""
    found: set[int] = set()
    for name in names:
        angle = name.wave_angle
        if name.trig is not None and angle is not None:
            found |= {
                one.number for one in _all_names_in(angle.top, *(key.base for key in angle.below))
            }
    return found


def _wave_angles_of(formulas: Iterable[Unknown]) -> set[int]:
    """Every name that makes up the angle of a wave in these formulas."""
    found: set[int] = set()
    for formula in formulas:
        found |= _wave_angles_in_names(
            _all_names_in(formula.top, *(key.base for key in formula.below))
        )
    return found


def _wave_angles_in_terms(key: object) -> set[int]:
    """Every name that makes up the angle of a wave in a polynomial's monomial."""
    if not isinstance(key, tuple) or any(
        not (
            isinstance(one, tuple)
            and len(one) == 2
            and isinstance(one[0], int)
            and isinstance(one[1], int)
        )
        for one in key
    ):
        return set()
    return _wave_angles_in_names(_all_names_in({cast(Monomial, key): Fraction(1)}))


def _wave_angles_in(*roots: object) -> set[int]:
    """Every angle of a wave in these statements and proofs.

    It follows the fields of each statement and proof, so a field added later is read without
    another list to keep in step. A formula is read where it is made, and a proof through its
    claim, what it is given, and the parts and facts of its polynomial proof.
    """
    found: set[int] = set()
    seen: set[int] = set()
    pending = list(roots)
    while pending:
        value = pending.pop()
        if isinstance(value, Unknown):
            found |= _wave_angles_of((value,))
        elif isinstance(value, _Name):
            if id(value) in seen:
                continue
            seen.add(id(value))
            found |= _wave_angles_in_names((value,))
            pending += [value.wave_angle, value.square, value.inverse, value.whole_turn_of]
        elif isinstance(value, Claim):
            if id(value) in seen:
                continue
            seen.add(id(value))
            pending += [value.of, value.sides, value.shown_by, value.same_as]
        elif isinstance(value, Use):
            # The theorem it uses is checked where it is placed. What is written here is what
            # this theorem puts in, and the proofs that it fits.
            if id(value) not in seen:
                seen.add(id(value))
                pending += [value.by, value.needs, value.bounds]
        elif isinstance(value, Kept):
            if id(value) not in seen:
                seen.add(id(value))
                pending += list(value.needs)
        elif is_dataclass(value) and not isinstance(value, type):
            if id(value) in seen:
                continue
            seen.add(id(value))
            pending += [getattr(value, one.name) for one in fields(value)]
        elif isinstance(value, Mapping):
            if id(value) in seen:
                continue
            seen.add(id(value))
            for key, item in value.items():
                found |= _wave_angles_in_terms(key)
                pending.append(item)
        elif isinstance(value, tuple | list | set | frozenset):
            pending += list(value)
    return found


def _refuse_wave_placement(by: Mapping[int, Unknown], angles: Container[int], word: str) -> None:
    """Refuse to replace an angle whose wave these statements and proofs use.

    The checker reads a wave from the angle that it was written with, so a proof that changed the
    angle of a wave could not be written down and checked. Refusing it here keeps the prover and
    the checker about the same theorems.
    """
    for number, value in by.items():
        name = _names[number]
        if number in angles and (value.below or value.top != {((number, 1),): Fraction(1)}):
            raise ChemError(
                f"`{word}` cannot put a formula in for {name.text}: it is the angle of a wave "
                "that is used"
            )


class Help:
    """Facts that a word gives `show` by a rule of its own, such as `ends` (ADR 119)."""

    unused = ""
    """After `facts`: why something that it could say was left out, for the message of a claim that
    is then not shown."""

    def facts(self, caller: CodeType) -> list[Claim]:
        """The facts, each with why it is so. They are given until the caller ends."""
        raise NotImplementedError


def _help_from(using: Sequence[object], caller: CodeType) -> list[Polynomial]:
    """Formulas whose squares may help. Claims are shown, and then given until the caller ends."""
    helpers = []
    for hint in _listed(using, "using", "claims, formulas, and theorems"):
        if isinstance(hint, Help):
            _now.given.extend(hint.facts(caller))
            continue
        if isinstance(hint, Usable | Placed):
            _now.given.extend(_used(hint, caller))
            continue
        if isinstance(hint, Unknown):
            if not _is_defined(hint):
                raise ChemError(f"{hint} may divide by zero, so it cannot help")
            helpers.append(hint.top)
            continue
        for step in _as_claims([hint], "using"):
            proof = step.proof()
            if not proof:
                raise _not_shown(step)
            _now.given.append(step.once_shown(proof))
    return helpers


# --- Using what a theorem showed. ---
class Usable:
    """What has a name and evidence, so that other claims can build on what it showed."""

    name: str
    evidence: Evidence
    shown: tuple[object, ...]

    def where(self, pairs: Sequence[object]) -> Placed:
        """The same for other formulas: `theorem.where([(x, 2 * y)])` has `2 * y` for each `x`.

        Use it in `show(..., using=[...])` or in `joined`. An unknown that is not in a pair stays
        as it is.
        """
        return Placed(self, _pairs(pairs, "formulas"))


@dataclass(frozen=True)
class Placed:
    """A theorem, with formulas to put in for some of its unknowns."""

    of: Usable
    by: Mapping[int, Unknown] = dataclass_field(default_factory=dict)


def _builds_on_none(name: str, statements: Iterable[object], word: str) -> None:
    """Refuse to build on a theorem that says there are numbers the same for all of something.

    Read as the statement inside it, a number would stand for any formula, and the theorem says
    what it says of one only. `certificates/` refuses it too: no rule that reads another names it.
    """
    if any(isinstance(one, Shown) and one.rule == "same_for_all" for one in statements):
        raise ChemError(
            f"theorem '{name}' says that there are numbers the same for all of what it shows, and "
            f"`{word}` cannot build on that yet: there, a number would stand for any formula"
        )


def _named(formula: Unknown) -> set[int]:
    """The numbers of the unknowns that a formula names, also inside a root or below a line."""
    return {name.number for name in _all_names_in(*_parts_of(formula)) if _is_unknown(name)}


def _numbers_givens(shown: Shown) -> tuple[list[Claim], list[Claim], list[Claim]]:
    """For `same_for_all`: what the statement inside is given of the lists alone, what it is given
    that is claimed of the numbers, and the rest. The formulas of the numbers are in none of them.

    It splits them as `certificates/` does: what names no number, and nothing outside the lists,
    is of the lists; what names numbers, and nothing outside their lists, is claimed of them.
    """
    inner = shown.inner
    assert inner is not None
    witnessed = {id(claim) for _, claim in shown.choice}
    lists = dict(shown.chosen)
    listed = {member for members in lists.values() for member in members}
    # And what the lists of the fields hold (ADR 121).
    listed |= {member for _, members in shown.fields_chosen for member in members}
    about: list[Claim] = []
    claimed: list[Claim] = []
    rest: list[Claim] = []
    for claim in inner.given:
        if id(claim) in witnessed:
            continue
        names = _named(claim.of)
        numbers = names & lists.keys()
        others = names - numbers
        if not numbers:
            (about if others <= listed else rest).append(claim)
        elif others <= {member for number in numbers for member in lists[number]}:
            claimed.append(claim)
        else:
            rest.append(claim)
    return about, claimed, rest


def _fields_named_by(formulas: Iterable[Unknown]) -> dict[int, object]:
    """The fields that some formulas name, as a jet of each, by `id`, also in a bound's template
    (ADR 147), as `certificates/` sees inside it."""
    from totum.prover.core.bounds import _Bounded

    names = _all_names_in(*(part for one in formulas for part in _parts_of(one)))
    names += [
        one
        for name in names
        if isinstance(name.bound, _Bounded)
        for formula in name.bound.formulas
        for one in _all_names_in(*_parts_of(formula))
    ]
    return {id(name.jet.field): name.jet.field for name in names if name.jet is not None}


def _premises_of_the_lists(shown: Shown) -> list[int]:
    """For a stated `same_for_all` whose lists hold fields (ADR 157): the places in the statement
    inside of the premises of the lists, as `certificates.words._premises_of_the_lists` finds
    them: taken for true, and naming a field that a list holds."""
    inner = shown.inner
    if not shown.fields_listed or inner is None:
        return []
    listed = {id(one) for _, fields in shown.fields_listed for one in fields}
    witnessed = [premise for _, premise in shown.field_choice]
    return [
        index
        for index, premise in enumerate(inner.everywhere)
        if not premise.claimed
        and not any(premise is one for one in witnessed)
        and _fields_named_by(premise.formulas()).keys() & listed
    ]


def _used(what: Usable | Placed, caller: CodeType) -> list[Claim]:
    """What a theorem about numbers says of the ones here, if all that it was given is so here."""
    placed = what if isinstance(what, Placed) else Placed(what)
    _builds_on_none(placed.of.name, placed.of.shown, "using")
    use_theorem(placed.of.name, placed.of.evidence, caller, assumed=False)
    about = [one for one in placed.of.shown if isinstance(one, Shown)]
    if not about:
        raise ChemError(
            f"theorem '{placed.of.name}' keeps nothing to build on; "
            "state what it shows with `show`, `lasts`, `happens`, or `settles`"
        )
    numbers = [one for one in about if one.rule in NUMBER_PREMISES]
    if not numbers and any(one.rule == "whether" for one in about):
        raise ChemError(
            f"theorem '{placed.of.name}' asks a question, which is not a fact to build on; "
            "use the theorem that shows its side"
        )
    if not numbers:
        raise ChemError(
            f"theorem '{placed.of.name}' is about a motion; give `rates` to `show` or use `joined`"
        )
    return _all_that_fit(placed, numbers, lambda shown: _fitted(placed, shown))


def _all_that_fit(
    placed: Placed, about: Iterable[Shown], fit: Callable[[Shown], list[Claim]]
) -> list[Claim]:
    """All that the fitting ones say. A theorem can show steps that it needed for itself alone.

    If none fits, the reason is that of the one that was given the least. A theorem that took
    cases says most with no side given, so that is the one that was meant.
    """
    found: list[Claim] = []
    why: ChemError | None = None
    least = 0
    for shown in about:
        try:
            found += fit(shown)
        except ChemError as error:
            if why is None or len(shown.given) < least:
                why, least = error, len(shown.given)
    if not found and why is not None:
        raise ChemError(f"theorem '{placed.of.name}' does not fit here: {why}")
    return found


def _check_placement(placed: Placed, shown: Shown) -> None:
    """Refuse to put a formula in for what is not a free number.

    A sine, a cosine, pi, and a whole turn are not free: what is shown of one rests on what it is.
    Neither is an angle whose wave the statement uses, as putting a number in for it would make a
    wave stand for one that it was not shown of.
    """
    angles = _wave_angles_in(shown)
    for number in placed.by:
        name = _names[number]
        if (
            name.trig is not None
            or name.complex_rule is not None
            or name.analytic is not None
            or name.pi_symbol
            or name.whole
            or name.whole_turn
        ):
            raise ChemError(f"cannot put a formula in for {name.text}: it is not a free number")
    _refuse_wave_placement(placed.by, angles, "where")


def _fitted(placed: Placed, shown: Shown, helpers: Sequence[Claim] = ()) -> list[Claim]:
    """What a statement about numbers says here. All that it was given has to be shown here.

    One that takes a premise at every point holds of the fields that meet it alone, and is used
    nowhere, so far, as `certificates/` refuses it (ADR 150)."""
    if shown.everywhere:
        raise ChemError(_USED_WITH_PREMISES)
    _check_placement(placed, shown)
    premises, conclusions = _number_premises(shown), _number_conclusions(shown)
    names = _unknowns_in(claim.of for claim in (*premises, *conclusions))
    bounds = _check_formulas(placed, names)
    needs = tuple(_need(_put_into(claim, placed.by), "it was given", helpers) for claim in premises)
    reading, _now.reading = _now.reading, True
    try:
        put = [_put_into(claim, placed.by) for claim in conclusions]
    finally:
        _now.reading = reading
    return [
        claim.once_shown(Use(shown, which, placed.by, needs, bounds))
        for which, claim in enumerate(put)
    ]


def _check_formulas(
    placed: Placed, names: Iterable[_Name], bounded: Container[int] | None = None
) -> dict[int, Proof]:
    """Whether each formula may stand for its unknown: it has a value, its unit, and its bound.

    The bound is what the unknown is `above`. It is asked of those in `bounded`, or of all. Gives
    the proofs of those that had to be shown.
    """
    shown: dict[int, Proof] = {}
    for name in names:
        value = placed.by.get(name.number)
        if value is not None:
            if value.dimension != name.dimension and not _is_plain_zero(value):
                raise ChemError(f"{name.text} has another unit than '{value}'")
            if not _is_defined(value):
                raise ChemError(f"'{value}', put in for {name.text}, may have no value here")
        if bounded is not None and name.number not in bounded:
            continue
        if name.above is not None and (value is not None or name.number in _now.moving):
            one = _itself(name) if value is None else value
            bound = Unknown(constant(name.above), {}, one.dimension)
            shown[name.number] = _need(
                Claim(one - bound, ">"), f"{name.text} is above a bound there"
            )
        if name.below is not None and (value is not None or name.number in _now.moving):
            one = _itself(name) if value is None else value
            bound = Unknown(constant(name.below), {}, one.dimension)
            shown[name.number] = _need(
                Claim(bound - one, ">"), f"{name.text} is below a bound there"
            )
        if name.between is not None and (value is not None or name.number in _now.moving):
            one = _itself(name) if value is None else value
            low = name.between[0]
            lo = Unknown(constant(low), {}, one.dimension)
            shown[name.number] = _need(
                Claim(one - lo, ">="), f"{name.text} is within its range there"
            )
    return shown


def _itself(name: _Name) -> Unknown:
    return Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension)


def _above(name: _Name) -> Claim:
    """That an unknown is above the bound that it was made with."""
    assert name.above is not None
    return Claim(_itself(name) - Quantity(name.above, name.dimension), ">")


NUMBER_PREMISES = (*ABOUT_NUMBERS, "each_n", "repeats")


def _number_premises(shown: Shown) -> tuple[Claim, ...]:
    """The hypotheses of a statement used as a scalar implication."""
    if shown.rule == "each_n":
        return (*shown.given, *shown.each, *shown.large)
    return shown.given


def _number_conclusions(shown: Shown) -> tuple[Claim, ...]:
    """The claims of a scalar implication or the checked initial claims of an induction."""
    return shown.initial if shown.rule == "repeats" else shown.always


def _put_into(claim: Claim, by: Mapping[int, Unknown]) -> Claim:
    """The claim with formulas put in. What was defined there need not be here, so ask again."""
    result = Claim(_replaced(claim.of, by, True), claim.kind)
    if not _is_defined(result.of):
        raise ChemError(f"'{result}' may divide by zero here, or take a root of what is below it")
    return result


def _need(claim: Claim, why: str, helpers: Sequence[Claim] = ()) -> Proof:
    """Show a claim that a theorem rests on, or say which one is missing."""
    before = len(_now.given)
    try:
        proof = _proof_with(claim, helpers)
        if not proof:
            case = _a_case([*_now.given, claim.opposite()])
            where = f"; it fails for {_spoken(case)}" if case else ""
            raise ChemError(f"cannot show '{claim}' here, and {why}{where}")
        return proof
    finally:
        del _now.given[before:]


def _pairs(pairs: Sequence[object], word: str) -> dict[int, Unknown]:
    found: dict[int, Unknown] = {}
    for pair in _listed(pairs, word, "pairs"):
        if not isinstance(pair, tuple) or len(pair) != 2 or not isinstance(pair[0], Unknown):
            raise ChemError(f"`{word}` takes pairs of an unknown and a formula, as in [(x, x + 1)]")
        name, value = _alone(pair[0]), _formula(pair[1])
        if name is None or value is None:
            raise ChemError(f"`{word}` takes only a single unknown for each formula, not {pair[0]}")
        if (
            name.trig is not None
            or name.complex_rule is not None
            or name.analytic is not None
            or name.pi_symbol
            or name.whole
            or name.whole_turn
            or name.box_root is not None
        ):
            raise ChemError(f"`{word}` cannot put a formula in for {name.text}: it is not free")
        if name.number in found:
            raise ChemError(f"{name.text} has two {word}")
        found[name.number] = value
    return found
