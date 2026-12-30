"""What is taken as given: the `given` block, and the examples and starts that go with it.

`with given(x > 0):` takes claims as true inside the block, if they have a value in every case
that is open. `nothing_given` and `set_aside` clear what is given for a moment, `take_choices`
keeps the choices that were made. `_case_for_example` finds a case where what is given is true,
so that a `given` is never about nothing, and `_ask_for_a_start` asks the same for the start of a
motion. `_use_if_defined` and `_use_if_shown` add helpers that follow from what is given.
"""

import sys
from collections.abc import Container, Iterable, Iterator, Sequence
from contextlib import contextmanager
from fractions import Fraction
from inspect import CO_ASYNC_GENERATOR, CO_COROUTINE, CO_GENERATOR
from typing import TYPE_CHECKING

from totum.certificates.bounded_partials import _NOT_HERE
from totum.checking.evidence import assume, mark_fixed_unknown
from totum.errors import ChemError
from totum.prover.core.arithmetic import forget_kept
from totum.prover.core.bounds import _each_partial, _holds_a_bound, _partials_no_step_gives
from totum.prover.core.cases import (
    _a_case,
    _Case,
    _consistent_jets,
    _in_bounds,
    _is_met,
    _read_from_the_case,
    _spoken,
)
from totum.prover.core.claims import Claim, choices_of_a_claim
from totum.prover.core.domains import _is_defined
from totum.prover.core.state import _Choice, _Name, _names, _now
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _is_ordinary_name,
    _is_unknown,
    _mentions,
    _names_in,
    _note_measurements,
    _parts_of,
    _unknowns_in,
)
from totum.prover.polynomials import ONE
from totum.prover.proofs import Proof

if TYPE_CHECKING:
    from totum.prover.core.premises import Premise


def _listed(values: object, word: str, what: str) -> list[object]:
    """All of them at once, as what gives them one at a time can be gone through only once."""
    if not isinstance(values, Iterable):
        raise ChemError(f"`{word}` takes a list of {what}, and not {values!r}")
    return list(values)


def _as_claims(
    claims: Iterable[object], word: str, *, partials: bool = False, bounds: bool = False
) -> list[Claim]:
    """The claims of a word, read. A bound on partial derivatives is refused by name, in the
    second checker's words, but where `bounds` says that the word takes one: what holds at every
    point. `show` reads its claim itself (ADR 147, 159)."""
    claims = _listed(claims, word, "claims")
    for claim in claims:
        if claim is False or not isinstance(claim, Claim | bool):
            raise ChemError(f"{word} takes comparisons of unknowns, such as x > 0, not {claim!r}")
        if not partials and isinstance(claim, Claim) and claim.of._has_partial:
            raise ChemError("use show(...) for comparisons of partial derivatives")
        if not bounds and isinstance(claim, Claim) and _holds_a_bound(claim):
            raise ChemError(_NOT_HERE)
    return [claim for claim in claims if isinstance(claim, Claim)]


class given:
    """Assume something inside the `with` block, such as `with given(x > y):`.

    From what can never be true, anything follows. So at least one case has to meet all that is
    given. It is looked for, and `example=[x == 2, y == 1]` names one if none is found.
    For a field, a premise restricts its jet at the application point. An example can
    assign a field value or a derivative that isolates one jet entry.

    Write it in the theorem or `assert` itself, which then says that it rests on this.
    """

    def __init__(self, *claims: object, example: Sequence[object] = ()) -> None:
        """Say what to assume. Nothing is assumed until the block begins."""
        self._claims = _as_claims(claims, "given", partials=True)
        self._example = _as_claims(example, "example", partials=True)

    def __enter__(self) -> None:
        caller = sys._getframe(1).f_code
        if caller.co_flags & _STOPS:
            # It can stop inside the block, and what is given would then hold for whoever goes on.
            raise ChemError("`given` cannot be used in a generator or a coroutine")
        for claim in self._claims:
            if any(name.follow is not None for name in _all_names_in(*_parts_of(claim.of))):
                raise ChemError(
                    f"'{claim}' cannot be given: what is given speaks of no number that a motion "
                    "defines, so say it in the claim, with `ends` in `using`"
                )
            if not _is_defined(claim.of):
                raise ChemError(
                    f"'{claim}' cannot be given, as it may divide by zero; give what rules that "
                    "out in a `with given(...):` block around this one"
                )
            if claim.kind == "==":
                terms = list(claim.of.top.items())
                variables = [(monomial, coefficient) for monomial, coefficient in terms if monomial]
                constants = [coefficient for monomial, coefficient in terms if not monomial]
                if (
                    len(variables) == 1
                    and len(constants) <= 1
                    and len(variables[0][0]) == 1
                    and variables[0][0][0][1] == 1
                ):
                    mark_fixed_unknown(_names[variables[0][0][0][0]].text)
        assume([f"given: '{claim}'" for claim in self._claims], caller)
        for claim in self._claims:
            _note_measurements(_all_names_in(claim.of.top, *(key.base for key in claim.of.below)))
        before = len(_now.given)
        _now.given.extend(self._claims)
        try:
            found = _case_for(self._example, fields=True)
        except BaseException:
            del _now.given[before:]  # The block never opens, so nothing in it is given.
            raise
        if found is None:
            everything = " and ".join(f"'{claim}'" for claim in _now.given)
            del _now.given[before:]
            raise ChemError(
                f"no case was found in which {everything}. If there is "
                "one, name it with example=[x == 2, ...], with a number for each unknown"
            )
        self._previous_case, _now.given_case = _now.given_case, found

    def __exit__(self, *failure: object) -> None:
        _now.given_case = self._previous_case
        first = len(_now.given) - len(self._claims)
        last = _now.given[max(first, 0) :]
        if first < 0 or any(a is not b for a, b in zip(last, self._claims, strict=True)):
            _now.given.clear()
            if failure[0] is not None:
                return  # What went wrong inside says more.
            raise ChemError(
                "of several `with given(...):` blocks, the one opened last has to close first"
            )
        del _now.given[first:]
        if failure[0] is None:
            _end_what_has_no_value()


def _end_what_has_no_value() -> None:
    """Take back each side of the path that has a value only by what a block gave, as it closes.

    A side that was taken in an `if` stays true for the rest of the run, and so after the block in
    which it was taken. But `x / m > 1` that was written where `m > 0` was given says `x > m`, and
    that is wrong where `m` is below zero. So it ends with the block, as what the block gave does.
    """
    at = 0
    while at < len(_now.path) and at < len(_now.given) and _now.given[at] is _now.path[at]:
        claim = _now.given.pop(at)
        if _is_defined(claim.of):
            _now.given.insert(at, claim)
            at += 1
        else:
            del _now.path[at]
            at = 0  # One that is still there may have its value from this one.


_STOPS = CO_GENERATOR | CO_COROUTINE | CO_ASYNC_GENERATOR


@contextmanager
def nothing_given() -> Iterator[list[_Choice]]:
    """Check a claim that has to say itself what it assumes, and what it chooses.

    The choices that the claim puts in the list that this gives are kept for the program.
    """
    if _now.given:
        _now.given.clear()
        raise ChemError("a claim starts with nothing given, so write `given` inside it")
    try:
        with choices_of_a_claim() as kept:
            yield kept
        if _now.given:
            raise ChemError("this claim left a `with given(...):` block open")
    finally:
        _now.given.clear()


@contextmanager
def set_aside() -> Iterator[list[_Choice]]:
    """Run another program, for which nothing that is assumed or chosen here is given.

    It gives the choices that the program makes. Once it has run, those of its claims are gone,
    and what is left are those that made the formulas that it defines. Once a program that no
    other runs has run, what the search kept of its products is let go (`forget_kept`).
    """
    given_here, moving, cases, path = _now.given[:], _now.moving, _now.cases, _now.path
    chosen, watch, used, refused = _now.choices, _now.watch, _now.used, _now.refused
    given_case, _now.given_case = _now.given_case, None
    pi_bounds, _now.pi_bounds = _now.pi_bounds, False
    _now.given[:], _now.moving, _now.cases, _now.path = [], frozenset(), None, []
    _now.choices, _now.watch, _now.used, _now.refused = [], None, [], []
    try:
        yield _now.choices
    finally:
        _now.given[:], _now.moving, _now.cases, _now.path = given_here, moving, cases, path
        _now.choices, _now.watch, _now.used = chosen, watch, used
        _now.refused = refused
        _now.given_case = given_case
        _now.pi_bounds = pi_bounds
        if chosen is None:
            forget_kept()


def take_choices(chosen: Sequence[_Choice]) -> None:
    """Remember the choices of another program, whose formulas this one uses."""
    if _now.choices is not None:
        _now.choices.extend(chosen)


def _has_a_case(example: list[Claim]) -> bool:
    return _case_for(example) is not None


def _case_for(example: list[Claim], *, fields: bool = False) -> _Case | None:
    """Check an exact assignment supplied as equalities, or find one if none was supplied.

    An example that names a field's value or jet is read so, as `given` reads one, wherever it
    names a case (ADR 152). Each field that a premise at every point gives an example then has
    that example's value there, so that the example field and the case meet all at once.
    """
    if not example:
        if any(_defines(claim) for claim in _now.given):
            # No case can work such a number out: an example names one, with `meets`.
            return None
        return _a_case(_now.given, 5000)  # Being refused for bad luck is worse than slow.
    if not fields and _names_a_field(example):
        return _case_for_example(example, _now.given, fields=True, premises=_now.everywhere)
    return _case_for_example(example, _now.given, fields=fields)


def _names_a_field(example: Sequence[Claim]) -> bool:
    """Whether an example names a field's value or one of its jets (ADR 152)."""
    return any(name.jet is not None for claim in example for name in _names_in(claim.of.top))


def _held_to_premises(case: _Case, premises: Sequence[Premise]) -> None:
    """Refuse a case that gives a field, at a point, another value than the example of that field
    in a premise at every point gives there (ADR 152).

    A field is any field that meets the premises. The example field meets them, which is shown when
    the block opens. So a case in which each named jet is that example's jet meets, with the example
    field, all that is taken for true, and the theorem is about something. A field that no premise
    held as true gives an example is any field, and its jets at one point are any numbers.
    """
    # Imported here: the premises import what is given.
    from totum.prover.core.premises import _example_value, _examples_of

    held = [one for one in premises if not one.claimed]
    if not held:
        return
    examples = _examples_of(held)
    put = {
        number: Unknown({ONE: value}, {}, _names[number].dimension)
        for number, value in case.items()
    }
    for number in sorted(case):
        name = _names[number]
        if name.jet is None or id(name.jet.field) not in examples:
            continue
        # A jet at a point that another jet gives, as F at G(b), is at the case's value of that
        # one, which is held itself where its field has an example.
        others = {one: put[one] for one in case if one != number and _names[one].jet is not None}
        there = _replaced(_example_value(name, examples, others), put, True)
        if set(there.top) - {ONE} or there.below:
            raise ChemError(
                f"the example names {name.text}, and the example of {name.jet.field._name} at "
                "every point needs a number for each unknown that it is made of there"
            )
        expected = there.top.get(ONE, Fraction(0))
        if expected != case[number]:
            raise ChemError(
                f"the example gives {name.text} the value {case[number]}, but the example of "
                f"{name.jet.field._name} at every point gives {expected} there: give it that value"
            )


def _defines(claim: Claim) -> bool:
    """Whether a claim speaks of a number that a motion defines, which no case can work out."""
    return any(
        name.follow is not None
        for name in _all_names_in(claim.of.top, *(key.base for key in claim.of.below))
    )


def _met_by_theorems(claims: Sequence[Claim], case: _Case) -> bool:
    """Whether each claim, with the exact case put in, is one that a theorem of `meets` shows.

    A number that a motion defines has no value that a case can work out (ADR 120). So an example
    meets a claim with one only if a shown claim about numbers says exactly that claim at the
    example's exact numbers (`meets=[...]`, ADR 126). It is a guard against a theorem about no
    motion, as `_has_a_case` is, and not a check that the theorem is true.

    The numbers are put in with nothing asked of a root of what is written as a square, as `abs`
    writes |A - B| (`_replaced`, `squares`): it is not below zero wherever what it is made of has a
    value, and a number that a motion defines has none here to ask with. Every other root, and
    each divisor, is asked of as before. What comes out is only compared with what is shown.
    """
    put = {
        number: Unknown({ONE: value}, {}, _names[number].dimension)
        for number, value in case.items()
    }
    for claim in claims:
        here = _replaced(claim.of, put, True, squares=True)
        if not any(
            known.kind == claim.kind
            and dict(known.of.top) == dict(here.top)
            and dict(known.of.below) == dict(here.below)
            for known in _now.meets
        ):
            return False
    return True


def _case_for_example(
    example: Sequence[Claim],
    given: Sequence[Claim],
    *,
    fields: bool = False,
    goals: Sequence[Claim] = (),
    premises: Sequence[Premise] = (),
) -> _Case | None:
    """The exact case named by an example, if it meets what is given.

    A claim with a number that a motion defines is met only as a theorem of `meets` says it. With
    `fields`, the example may name jets of fields that what is given, or the `goals` to be checked
    there, speak of; with `premises`, each is held to the example of its field (ADR 152).
    """
    defined = [claim for claim in given if _defines(claim)]
    given = [claim for claim in given if not _defines(claim)]
    case: _Case = {}
    for claim in example:
        names = _names_in(claim.of.top)
        if claim.kind != "==" or len(names) != 1 or names[0].square or claim.of.below:
            raise ChemError(f"an example names one number at a time, as in x == 2, not '{claim}'")
        alone = ((names[0].number, 1),)
        if set(claim.of.top) - {alone, ONE}:
            raise ChemError(f"an example names one number at a time, as in x == 2, not '{claim}'")
        if not (
            _is_ordinary_name(names[0]) or names[0].whole or (fields and names[0].jet is not None)
        ):
            raise ChemError(
                f"an example cannot name {names[0].text}, as it is worked out from other numbers; "
                "name the numbers that it is made of"
            )
        if names[0].number in case:
            raise ChemError(f"the example gives two numbers for {names[0].text}")
        value = -claim.of.top.get(ONE, Fraction(0)) / claim.of.top[alone]
        if names[0].whole and value.denominator != 1:
            raise ChemError(
                f"the example gives {names[0].text} the value {value}, which is not a whole number"
            )
        case[names[0].number] = value
    mentioned = {
        name.number
        for name in _all_names_in(
            *(a for c in (*given, *goals) for a in (c.of.top, *(key.base for key in c.of.below)))
        )
    }
    for name in _all_names_in(
        *(a for c in example for a in (c.of.top, *(key.base for key in c.of.below)))
    ):
        if fields and name.jet is not None and name.number not in mentioned:
            raise ChemError(f"the example names {name.text}, which no given mentions")
    unnamed_field = False
    for name in _all_names_in(
        *(a for c in (*given, *example) for a in (c.of.top, *(key.base for key in c.of.below)))
    ):
        if name.number in case:
            continue
        if _is_unknown(name) or (fields and name.jet is not None):
            raise ChemError(f"the example gives no number for {name.text}")
        if name.jet is not None:
            # What is given speaks of a field's value, which an example that names none has no
            # number for: so it is no case (ADR 152), and not one to work out.
            unnamed_field = True
            continue
        if _read_from_the_case(name):
            raise ChemError(
                f"the example gives no number for {name.text}, and an example cannot name it"
            )
    if unnamed_field:
        return None
    if not all(_in_bounds(_names[number], value) for number, value in case.items()):
        return None
    above = (None if number in _now.moving else _names[number].above for number in case)
    if not all(low is None or value > low for low, value in zip(above, case.values(), strict=True)):
        return None
    if any(_names[number].jet is not None for number in case) and not _consistent_jets(case):
        raise ChemError("the example gives different values for the same jet entry at one point")
    if not _is_met(given, case):
        return None
    if defined and not _met_by_theorems(defined, case):
        return None
    if premises:
        # Only once the case meets what is given: one that does not is of another way through
        # the theorem, and is passed over, not refused (ADR 152).
        _held_to_premises(case, premises)
    if any(claim.of._has_partial for claim in example):
        # Check the derivative where the example puts it. A retained domain can involve
        # a coordinate that has disappeared from the normalized assignment.
        before = _now.given[:]
        _now.given[:] = example
        try:
            for claim in example:
                if claim.of._has_partial and not _is_defined(claim.of):
                    raise ChemError("the derivative in an example must have a value at that point")
        finally:
            _now.given[:] = before
    return case


def _with_each_partial(claims: Sequence[Claim]) -> list[Claim]:
    """The claims, with each bound on partial derivatives taken apart into its partials, but one
    whose partials hold a derivative that no step gives a value, which is kept whole: no case
    and no theorem of `meets` can meet such a partial (ADR 153)."""
    return [
        one
        for claim in claims
        for one in (
            _each_partial(claim)
            if _holds_a_bound(claim) and not _partials_no_step_gives(claim)
            else [claim]
        )
    ]


def _beyond_meets(claim: Claim) -> bool:
    """Whether a claim speaks of a derivative of a number that a motion defines that no step gives
    a value, so that no theorem of `meets` can be shown of it (ADR 149, 153): one of order 2 or
    more, written with `by=[...]`, or among the partials of a bound (`_partials_no_step_gives`)."""
    names = _all_names_in(claim.of.top, *(key.base for key in claim.of.below))
    return any(name.follow is not None and isinstance(name.follow.by, tuple) for name in names) or (
        _holds_a_bound(claim) and _partials_no_step_gives(claim)
    )


def _at_a_field(name: _Name) -> bool:
    """Whether a name is a number that a motion defines at arguments that hold a field, as a jet
    of it at any depth (ADR 156)."""
    return name.follow is not None and any(one.has_field for one in name.follow.arguments)


def _no_example_can_meet(claims: Sequence[Claim]) -> bool:
    """Whether a claim speaks of a number that a motion defines, also inside a bound on partial
    derivatives, that no example can be shown to meet (ADR 152).

    No exact case works out a number that a motion defines: an example meets a claim of one only
    as a theorem of `meets` says, with the example's numbers put in (ADR 126), and such a theorem
    is shown with `ends`. That cannot be for a claim of a number of a definition that holds a
    field or a number of another definition, as the second checker refuses `ends` of it (ADR 145,
    146). Nor for a claim that also holds a derivative of a field, as the prover puts no numbers
    into a formula built with a partial derivative. Nor for a claim of a derivative of order 2 or
    more of any such number, also among the partials of a bound (`_beyond_meets`, ADR 153): no
    step gives one a value (ADR 149), so no theorem of `meets` can be shown of it. Nor for a claim
    of such a number at an argument that holds a field, at any depth (`_at_a_field`, ADR 156): a
    theorem of `meets` is shown with `ends`, which takes no field, and no case puts numbers into a
    field's value there.

    Every other bound is taken apart first, so that what refuses it there refuses it still.
    """
    for one in _with_each_partial(claims):
        if _beyond_meets(one):
            return True
        names = _all_names_in(one.of.top, *(key.base for key in one.of.below))
        defined = [name.follow.definition for name in names if name.follow is not None]
        if not defined:
            continue
        if any(_at_a_field(name) for name in names):
            return True
        if one.of._has_partial and any(
            name.jet is not None and any(name.jet.index) for name in names
        ):
            return True
        for definition in defined:
            held = [*definition.rates.values(), *definition.start.values(), definition.until]
            inside = _all_names_in(*(part for formula in held for part in _parts_of(formula)))
            if any(formula.has_field for formula in held) or any(
                other.follow is not None for other in inside
            ):
                return True
    return False


def _instance_counterexample(
    example: Sequence[Claim],
    given: Sequence[Claim],
    goals: Sequence[Claim],
    premises: Sequence[Premise] = (),
    *,
    stated: bool = False,
) -> tuple[bool, str | None]:
    """Whether an exact example meets these givens, and its counterexample if a goal fails.

    Of a `stated` claim under premises, a goal that no theorem of `meets` can serve is not worked
    out (ADR 153, part 2); of a shown one, it is asked as before.

    An example that names a field's jet is read as `_case_for` reads one, with the `premises` at
    every point of the statement (ADR 152). Under premises at every point, each jet of a goal is
    what it is for the example fields of the premises (ADR 150): the example of its field
    differentiated by its index, at its arguments, if each field that the goals speak of has one.
    """
    # A bound on partial derivatives is the conjunction of its partials there (ADR 147). It is
    # taken apart first, so that a number that a motion defines inside one is seen (ADR 152), and,
    # before the case is read, so that an example may name a jet of its partials: the goals that
    # it is read against are those that are checked. An example that names no field is read
    # first, so that one that meets no given of this way is passed over as before.
    if _names_a_field(example):
        goals = _with_each_partial(goals)
        case = _case_for_example(example, given, fields=True, goals=goals, premises=premises)
    else:
        case = _case_for_example(example, given)
    if case is None:
        return False, None
    goals = _with_each_partial(goals)
    if premises and stated:
        # Under premises at every point the example still has to meet each given, exactly, with
        # its field values held to the premises' examples (above): that is what shows that what
        # is given can be met. A goal that no theorem of `meets` can serve, and no case work out,
        # is not worked out there; every other goal is (ADR 153, part 2).
        goals = [claim for claim in goals if not _no_example_can_meet([claim])]
    # A bound kept whole holds a partial that no step gives a value, which no theorem of `meets`
    # can show there (ADR 153).
    if any(_holds_a_bound(claim) for claim in goals):
        return True, f"the example {_spoken(case)}, as no theorem of `meets` shows it there"
    # A goal with a number that a motion defines holds at the example only as a theorem of
    # `meets` says (ADR 126): no case can work such a number out.
    defined = [claim for claim in goals if _defines(claim)]
    if defined and not _met_by_theorems(defined, case):
        return True, f"the example {_spoken(case)}, as no theorem of `meets` shows it there"
    goals = [claim for claim in goals if not _defines(claim)]
    if premises:
        goals = _with_example_fields(goals, premises)
    for claim in goals:
        for name in _all_names_in(claim.of.top, *(key.base for key in claim.of.below)):
            if (
                name.square is None
                and name.integral is None
                and name.opened is None
                and name.exp is None
                and name.log is None
                and name.trig is None
                and name.complex_rule is None
                and name.analytic is None
                and not name.pi_symbol
                and not name.whole_turn
                and name.number not in case
            ):
                raise ChemError(f"the example gives no number for {name.text}")
    if not _is_met(goals, case):
        return True, f"the example {_spoken(case)}"
    return True, None


def _with_example_fields(goals: Sequence[Claim], everywhere: Sequence[Premise]) -> list[Claim]:
    """The goals with each jet put in from the example fields of the premises, if each field that
    they speak of has one; else as they are, and the instance asks a number for each jet.

    A goal made with `partial` is put in as the claim in jets that it is (`premises._plain`), as
    each partial of a bound is: this works out its value at one example, which no proof keeps, so
    the refusal to substitute into a partial derivative of a proof is not asked of it."""
    from totum.prover.core.premises import _examples_of, _plain, _with_examples

    examples = _examples_of(everywhere)
    jets = [
        name
        for claim in goals
        for name in _all_names_in(*_parts_of(claim.of))
        if name.jet is not None
    ]
    if any(id(name.jet.field) not in examples for name in jets if name.jet is not None):
        return list(goals)
    known: dict[int, Unknown] = {}
    plain = [_plain(claim) if claim.of._has_partial else claim for claim in goals]
    return [Claim(_with_examples(claim.of, examples, known), claim.kind) for claim in plain]


def _ask_for_a_start(
    claims: Sequence[Claim],
    example: list[Claim],
    changing: Container[int],
    what: str,
    takes_example: bool = True,
    checked_later: bool = True,
) -> None:
    """Refuse a motion that cannot start where all that is given, and these claims, are true.

    What is given about an unknown that moves is not used after the start, as it may be true only
    there, and nor is what it is `above`. But the theorem rests on both. So some state at the start
    has to meet them with `claims`, or the theorem is about no motion at all, as it is when what is
    given can never be true. Ask this before the unknowns that move are taken to move.

    With `checked_later`, the word asks itself for a state that meets `claims` and what is given of
    what does not move, and says so in its own words if there is none. Then this says nothing.
    """
    before, moving = _now.given[:], _now.moving
    _now.given.extend(claims)
    try:
        if _has_a_case(example):
            return
        if not checked_later:
            raise _no_start(before, changing, what, takes_example)
        # If the claims cannot be met even without what is given of what moves, the word says so
        # itself, in its own words.
        _now.given[:] = [claim for claim in before if not _mentions(claim.of, changing)]
        _now.given.extend(claims)
        _now.moving = moving | frozenset(number for number in _unknown_numbers(claims, changing))
        if not _has_a_case(example):
            return
    finally:
        _now.given[:], _now.moving = before, moving
    raise _no_start(before, changing, what, takes_example)


def _no_start(
    given: Sequence[Claim], changing: Container[int], what: str, takes_example: bool
) -> ChemError:
    """Why a motion cannot start, naming what is given about what moves."""
    about = ", ".join(f"'{claim}'" for claim in given if _mentions(claim.of, changing))
    return ChemError(
        f"no state was found at the start that meets {what}, all that is given"
        + (f" ({about})" if about else "")
        + ", and what each unknown is above. A theorem about such a start would be about no "
        "motion at all. "
        + (
            "If there is one, name it with example=[x == 2, ...]"
            if takes_example
            else "Start where what is given is true"
        )
    )


def _unknown_numbers(claims: Sequence[Claim], among: Container[int]) -> list[int]:
    """The numbers of the unknowns in these claims, or in what is given, that are among some."""
    formulas = [claim.of for claim in [*claims, *_now.given]]
    return [one.number for one in _unknowns_in(formulas) if one.number in among]


def _new_number(one: object, word: str) -> _Name:
    """The unknown that `settles` takes for a limit or a margin."""
    name = _alone(one) if isinstance(one, Unknown) else None
    if name is None:
        raise ChemError(f"`{word}` takes a single unknown of its own, and not {one!r}")
    if not _is_ordinary_name(name):
        raise ChemError(f"`{word}` takes an ordinary unknown, and {name.text} is not one")
    return name


def _use_if_defined(claims: Sequence[Claim]) -> None:
    """Take as given those that have a value in every case that is open now."""
    for claim in claims:
        if not _is_given(claim) and _is_defined(claim.of):
            _now.given.append(claim)


def _is_given(claim: Claim) -> bool:
    return any(claim is one or claim is one.same_as for one in _now.given)


def _use_if_shown(claims: Sequence[Claim], quickly: bool = True) -> None:
    """Take as given those that follow from what is given now."""
    for claim in claims:
        if _is_given(claim) or not _is_defined(claim.of):
            continue
        proof = claim.proof(quickly=quickly)
        if proof:
            _now.given.append(claim.once_shown(proof))


def _proof_with(claim: Claim, helpers: Sequence[Claim]) -> Proof | None:
    """A proof of a claim, with a long search for what helps only if it is needed."""
    _use_if_shown(helpers)
    quick = claim.proof(quickly=True)
    if quick:
        return quick
    _use_if_shown(helpers, quickly=False)
    return claim.proof()
