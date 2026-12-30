"""`goes`: what each motion from a start does for the rest of its life, as one of some ways.

`tells` says how a motion ends with a method that tells the ways apart. `goes` says only that each
motion goes one of its `ways`, with no method, for each motion that goes as its `assuming` says.
It is shown in one of three ways: one way is true of every such motion (`answers`, as for a
method); or the fixed numbers are split by a comparison (`either_fixed`); or the motions are split
by the whole life of one claim (`either`). Each side of a split is a theorem of its own that used
`goes`. Nothing else builds on a `goes`: its ways hold only of the motions that meet its
assumptions. `certificates/rules_goes.py` has the rule.
"""

import sys
from collections.abc import Mapping, Sequence, Set
from dataclasses import dataclass, field
from types import CodeType

from totum.certificates.endings import _SURE_IN_A_WAY
from totum.certificates.rules_methods import _SAID_MATCHED
from totum.checking.evidence import assume, keep_shown, stating, use_theorem
from totum.errors import ChemError
from totum.motions.goes_events import _event_of_goes, _same_events
from totum.motions.joins import (
    Assumed,
    _by_the_deadline,
    _is_polynomial,
    _placed,
    put_together,
)
from totum.motions.method_proofs import (
    _ask_for_one_part_each,
    _ask_unit,
    _given,
    _Going,
    _is_one_claim,
    _is_one_ending,
)
from totum.motions.methods import Answered, Answers, Assumes, Ending, Says, _ask_moments_in_all
from totum.motions.moments import _checked_chain, _stretches, put_in_turn
from totum.prover import (
    Claim,
    Placed,
    Shown,
    Unknown,
    Usable,
    _alone,
    _as_claims,
    _ask_for_a_start,
    _choices_hold,
    _is_defined,
    _is_ordinary_name,
    _itself,
    _listed,
    _mentions,
    _names,
    _now,
    _number_alone,
    _rates,
    _said_of_fixed,
    _unknowns_in,
)
from totum.prover.core.placement import Help
from totum.prover.core.premises import _taken_here
from totum.prover.core.unknowns import _wholes_in
from totum.prover.motion import InStartShown, Jump
from totum.prover.motions.follows import meeting
from totum.prover.motions.tangents import (
    _as_checked,
    _in_the_start,
    _said_blocks,
    _said_directions,
)

# --- How the motions are split. ---


@dataclass(frozen=True, eq=False)
class EitherFixed:
    """A split of the fixed numbers by one comparison. Make it with `either_fixed`."""

    claim: Claim
    yes: Usable
    no: Usable


@dataclass(frozen=True, eq=False)
class Either:
    """A split of the motions by the whole life of one claim. Make it with `either`."""

    claim: Claim
    yes: Usable
    no: Usable
    form: str
    number: int | None = None
    clock: int | None = None
    after: int | None = None


def _theorem(one: object, word: str) -> Usable:
    if isinstance(one, Placed):
        raise ChemError(f"`{word}` takes a theorem as it is, without `where`")
    if not isinstance(one, Usable):
        raise ChemError(f"`{word}` takes a theorem by name, without calling it, not {one!r}")
    return one


def either_fixed(claim: object, yes: object, no: object) -> EitherFixed:
    """Split the fixed numbers in two by a comparison, as `goes` may in its `by`.

    `yes` is a theorem that used `goes` with the claim among what it was given, and `no` one with
    the other side, as in `either_fixed(v > 0, when_it_leaves, when_it_stays)`. Each is about the
    same motion, from the same start, with the same `throughout` and `assuming`, and each of its
    ways is one here. The comparison is about the fixed numbers alone, and has to have a value
    wherever what is given here is true: then one of the two sides is so.
    """
    if not isinstance(claim, Claim):
        raise ChemError(f"`either_fixed` splits by a comparison, such as v > 0, and not {claim!r}")
    return EitherFixed(claim, _theorem(yes, "either_fixed"), _theorem(no, "either_fixed"))


def either(
    claim: object,
    yes: object,
    no: object,
    bounded: object = None,
    for_good: object = None,
    clock: object = None,
    after: object = None,
) -> Either:
    """Split the motions in two by the whole life of a claim P, as `goes` may in its `by`.

    `yes` and `no` are theorems that used `goes`, each with what is assumed here and one more
    assumption, which this makes from P. With `not P` the other side of P:

    - `either(P, yes, no)`: `yes` assumes `says(always=[P])`, and `no` assumes
      `says(once=[not P])`. P is true at every moment, or at some moment it is not.
    - `either(P, yes, no, bounded=R)`: there is R with which P is true at every moment, or for
      each R it is not at some moment. `yes` assumes `ending(name, says(always=[P]), some=[R])` and
      `no` assumes `says(once=[not P], for_each=[R])`.
    - `either(P, yes, no, for_good=N, clock=t, after=T)`: for each N, from some moment on P is true
      for good, or there is N for which P fails again and again: for each T, at a moment at which
      the clock t is past T. `t` changes at the rate 1. `yes` assumes
      `says(once=[P], always=[P], for_each=[N])` and `no` assumes
      `ending(name, says(once=[not P, t > T], for_each=[T]), some=[N])`.

    P has to have a value at every moment, as one made of plain unknowns does, or one that what is
    given and `throughout` give a value. A motion that ends meets what only comes unless it ends
    first, so each motion is on one side at least.
    """
    if not isinstance(claim, Claim):
        raise ChemError(f"`either` splits by a comparison, such as x > R, and not {claim!r}")
    if bounded is not None and for_good is not None:
        raise ChemError("say `bounded` or `for_good`, and not both")
    if for_good is None and (clock is not None or after is not None):
        raise ChemError(
            "`clock` and `after` go with `for_good`, as in for_good=N, clock=t, after=T"
        )
    yes_side, no_side = _theorem(yes, "either"), _theorem(no, "either")
    if bounded is not None:
        return Either(claim, yes_side, no_side, "bounded", _plain(bounded, "bounded"))
    if for_good is not None:
        if clock is None or after is None:
            raise ChemError("`for_good` needs a `clock` and an `after`, as in clock=t, after=T")
        return Either(
            claim,
            yes_side,
            no_side,
            "for_good",
            _plain(for_good, "for_good"),
            _plain(clock, "clock"),
            _plain(after, "after"),
        )
    return Either(claim, yes_side, no_side, "always")


def _plain(one: object, word: str) -> int:
    name = _alone(one) if isinstance(one, Unknown) else None
    if name is None or not _is_ordinary_name(name):
        raise ChemError(f"`{word}` takes an ordinary unknown, and not {one!r}")
    return name.number


# --- What `goes` keeps of its proof. ---


@dataclass(frozen=True)
class SplitFixed:
    """A split of the fixed numbers, with the theorem for each side."""

    claim: Claim
    sides: tuple[Shown, Shown]
    known: tuple[Claim, ...]
    """What was given, which says why the claim has a value."""


@dataclass(frozen=True)
class Split:
    """A split of the motions by the whole life of a claim, with the theorem for each side."""

    claim: Claim
    form: str
    number: int | None
    clock: int | None
    after: int | None
    sides: tuple[Shown, Shown]
    known: tuple[Claim, ...]
    """What is given and true at every moment, which says why the claim has a value."""


@dataclass
class _Ways(_Going):
    """What is needed to show one way: a method's answer, with no method, and with assumptions."""

    throughout: list[Claim] = field(default_factory=list)
    assumed: list[Ending] = field(default_factory=list)
    event: Jump | None = None
    """The event of the motion, if it has one (ADR 143): each link follows the motion with it."""

    def _part(
        self,
        part: Says,
        because: object,
        facts: list[Claim],
        what: str,
        some: frozenset[int],
        start: Sequence[Claim],
        helps: Sequence[Help] = (),
    ) -> Shown:
        """Show one thing that a way says, from theorems, and from what is assumed.

        `start` is that of the motion: a way has no `later` (`goes` refuses it).
        """

        def placing(one: object) -> Placed | Assumed:
            if isinstance(one, Says | Assumes | Ending):
                return self._assumed(one, what)
            if isinstance(one, Usable | Placed):
                return _placed(one)
            raise ChemError(
                f"{what}, `because` takes theorems by name, and parts of what is assumed, and "
                f"not {one!r}"
            )

        try:
            chain = _checked_chain(part.moments, self.changing)
            stretches = _stretches(because, chain, "because", placing)
        except ChemError as error:
            raise ChemError(f"{what}: {error}") from error
        placed = [one for stretch in stretches for one in stretch]
        _ask_no_wait_for_assumed(part, placed, what)
        for one in placed:
            if isinstance(one, Placed):
                use_theorem(one.of.name, one.of.evidence, self.caller, assumed=False)
        with _given(facts):
            try:
                if chain:
                    shown, said = put_in_turn(
                        stretches,
                        self.changing,
                        start,
                        self.throughout,
                        part.always,
                        chain,
                        [],
                        helps=helps,
                        caller=self.caller,
                    )
                else:
                    shown, said = put_together(
                        placed,
                        self.changing,
                        start,
                        self.throughout,
                        part.always,
                        part.once,
                        [],
                        by=_by_the_deadline(part.by, self.changing),
                        first=part.first,
                        so=part.so,
                        when=part.when,
                        helps=helps,
                        caller=self.caller,
                        event=self.event,
                    )
            except ChemError as error:
                raise ChemError(f"{what}: {error}") from error
        spoken = {*self.known, *part.for_each, *some, *shown.limits}
        taken = {_names[n].text for n in shown.limits if n in self.known}
        if taken:
            raise ChemError(
                f"{what}, {', '.join(sorted(taken))} stands for where something settles, so it "
                "cannot also be a number that is fixed"
            )
        put = [value for one in placed if isinstance(one, Assumed) for value in one.each.values()]
        loose = sorted(
            {_names[n].text for n in shown.fixed if n not in spoken}
            | {
                one.text
                for one in [*_unknowns_in(put), *_wholes_in(put)]
                if one.number not in spoken
            }
        )
        if loose:
            raise ChemError(
                f"{what}, a theorem in `because`, or what is put in for an assumption, is about "
                f"{', '.join(loose)}, of which neither the way nor the motion speaks"
            )
        self.waits += [f"{what}, {one}" for one in said if one.startswith("the motion goes on")]
        return shown

    def _assumed(self, one: Says | Assumes | Ending, what: str) -> Assumed:
        """A part of an assumption, by its place, with what is put in for its numbers."""
        if isinstance(one, Ending):
            if len(one.parts) != 1:
                raise ChemError(f"{what}, name one part of {one!r} at a time")
            one = one.parts[0]
        part, each = (one, {}) if isinstance(one, Says) else (one.part, dict(one.each))
        for first, assumption in enumerate(self.assumed):
            for second, mine in enumerate(assumption.parts):
                if mine is part:
                    if set(each) != set(part.for_each):
                        names = ", ".join(_names[n].text for n in part.for_each)
                        raise ChemError(
                            f"{what}, say what each of {names} is in that assumption, and nothing "
                            "else, as in it.where([(N, 2 * a)])"
                        )
                    for number, value in each.items():
                        _ask_unit(_names[number], value)
                    for claim in (*part.once, *part.always) if each else ():
                        if _mentions(claim.of, each.keys()) and not _is_polynomial(claim.of):
                            raise ChemError(
                                f"{what}, '{claim}' is assumed for each number of `for_each`, and "
                                "a number is put in for one only where all of a claim is made of "
                                "plain unknowns"
                            )
                    return Assumed((first, second), part.once, part.always, each)
        raise ChemError(f"{what}, `because` has a `says` that is not assumed here")


# --- The word. ---


def _ask_no_wait_for_assumed(part: Says, placed: Sequence[object], what: str) -> None:
    """With `by` or `first`, no link of a way waits for what is assumed, so far. An assumed moment
    comes only unless the motion ends first, by no deadline, and the first moment of something may
    come before it. With `sure` the moment comes, but no proof takes that from it (ADR 133). A part
    with only `always` is so at every moment, and may be taken."""
    if (part.by is not None or part.first is not None) and any(
        isinstance(one, Assumed) and one.once for one in placed
    ):
        raise ChemError(
            f"{what}, with `by` or `first`, no link waits for what is assumed, so far: an "
            "assumed moment comes only unless the motion ends first, by no deadline, and the "
            "first moment of something may come before it"
        )


def goes(
    rates: object,
    start: Sequence[object] = (),
    ways: Sequence[object] = (),
    assuming: Sequence[object] = (),
    throughout: Sequence[object] = (),
    by: object = None,
    exact: bool = False,
    example: Sequence[object] = (),
    meets: Sequence[object] = (),
    before: Sequence[object] = (),
    events: Sequence[object] = (),
) -> bool:
    """Show that each motion from a start goes one of some ways, for the rest of its life.

    `rates` says how the unknowns change, and `start` where they begin, as in `joined`. Each
    unknown that has no rate, and is not a number of a way or an assumption, is fixed: it never
    changes. `ways` holds each `ending` that the motion may go. `assuming` holds what is assumed
    of each motion that this speaks of, each a `says`, or an `ending` for one with `some` numbers,
    whose name is not part of the claim. `throughout` is as in `joined`: the motion is cut where
    one of it first fails. With `exact`, it is said only of fractions for what is fixed, as `tells`
    is. `example` names one start, as for `tells`.

    `by` shows it, in one of three ways:

    - `answers(way, because, some=...)`: as for a method, one way is so of every such motion. A
      number in its `some` is a formula of what is fixed, and of the numbers that an assumption
      says there are. `because` holds the theorems, in the order that `joined` takes them, and also
      parts of the assumptions: a `says` of `assuming`, or `that_says.where([(M, 2 * N)])` with a
      formula of what never changes for each number of its `for_each`. One with only `always` is
      true from the start on. One with `once` is waited for, before anything else is: after that,
      only its `always` is known, from the later of the two moments on.
    - `either_fixed(claim, yes, no)`: two theorems, one for each side of a comparison of the fixed
      numbers.
    - `either(claim, yes, no, ...)`: two theorems, one for each side of the whole life of a claim.

    **What it shows.** For each motion that obeys the rates and begins as `start` says, and that
    goes as each of `assuming` says, one of `ways` is true. What it says of a later moment is so
    unless the motion ends first, as for `happens`. An assumption with `once` says nothing of a
    motion that ends first. One with `sure=True` leaves such a motion out: it speaks only of those
    that get to a moment at which `once` is so (ADR 133). A proof takes the same from both.

    **What it is not.** Nothing builds on it but another `goes`: no `joined`, `comes_back`, or
    `goes_by` takes it, as its ways are true only of the motions that meet its assumptions. An
    assumption with only `always` says no more than `throughout` would let a proof use: it says
    the same of fewer motions, as a text often does.

    Inside `stated` it has no `by`: it says only what is so, and shows nothing.

    **A past** (ADR 141). `before` holds what each motion that this speaks of was before its start,
    as `assuming` holds what it does from the start on: each a `says`, or an `ending` for one with
    `some` numbers. Each part speaks of the motion from the start with each rate times minus one,
    so its later moments are the moments before the start: `says(once=[-t - N > 0],
    for_each=[N], sure=True)`, with t a clock of rate 1, says that the motion goes on for ever
    back. No proof takes anything from the past yet, so a way is shown of every motion from the
    start, and a split's sides say the same of the past, word for word. A number of the past is
    its own, as one of an assumption is. A motion with a past takes no premise at every point and
    no derivatives in the start, its past names no field and no number that a motion defines, so
    far, and a question about it has no answer no yet.

    **Numbers that a motion defines** may be in `start`, `throughout`, and what the ways and
    assumptions say (ADR 126), and in the rates, by their value, at arguments that are polynomials
    in plain unknowns, moving or fixed (ADR 137). Not in a way's `by` or `first`, nor in a number
    of `some` or `for_each`. The ways are shown by `joined`, so `answers(..., using=[ends(...)])`
    gives each of their proofs what `ends` says at the state, and a `lasts` with such a rate takes
    `ends` in its `using`. `example` names the start, and `meets` the theorems that show its claims
    there, as for `lasts`. The example may name a field's value or jet at the start, as
    `F(b) == 0`, which is then that of the field's example in a premise at every point (ADR 152).

    **An event** (ADR 143): `events=[event(steps, first=g >= 0)]`, one that has to happen, which
    may `choose`. Each motion then jumps at the first moment after the start, and after each event,
    at which g >= 0, and its life ends where the events pile up or one does not leave its level.
    A way is shown by a `lasts` with the same event, from the start, and by theorems about what
    the event does not step; what it assumes names nothing that the event steps.
    """
    caller = sys._getframe(1).f_code
    open_why = stating()
    changing = _rates(rates, said=bool(open_why))
    if not changing:
        raise ChemError("nothing moves; say how each unknown changes, such as [(place, speed)]")
    given_start = _as_claims(start, "start")
    begins_along, tangent = _in_the_start(rates, given_start, bool(open_why))
    # Said derivatives in the start have no rate and are not fixed (ADR 155).
    said = _said_blocks(tangent)
    begun = [*begins_along, *given_start]
    nature = _as_claims(throughout, "throughout")
    found = _listed(ways, "ways", "endings")
    endings = [one for one in found if isinstance(one, Ending)]
    if not endings or len(endings) != len(found):
        raise ChemError("`ways` takes what `ending` makes, as in ways=[it_falls, it_leaves]")
    if len({one.name.lower() for one in endings}) != len(endings):
        raise ChemError("two ways have the same name")
    _ask_moments_in_all(endings)
    if any(part.sure for one in endings for part in one.parts):
        raise ChemError(_SURE_IN_A_WAY)
    assumed = [_assumption(one) for one in _listed(assuming, "assuming", "assumptions")]
    past = [_assumption(one, "before") for one in _listed(before, "before", "parts of the past")]
    _ask_its_past(past, tangent)
    jump = _event_of_goes(events, changing, nature, assumed, endings, tangent, begun)
    if past and jump is not None:
        # As `certificates/endings._ask_its_past` refuses it (ADR 141, 143).
        raise ChemError(_NO_EVENT_WITH_A_PAST)
    if not isinstance(exact, bool):
        raise ChemError(f"`exact` is True or False, and not {exact!r}")
    numbers = {n for one in endings for part in one.parts for n in part.for_each}
    named = {n for one in endings for n in one.some}
    _ask_for_one_part_each(changing, {}, numbers, named)
    # A number of the past is its own, as one of an assumption is (ADR 141).
    own = _assumed_numbers([*assumed, *past], changing, numbers | named)
    _ask_unbounded([*numbers, *named, *own])
    not_exact = {*changing, *numbers, *named, *own, *said}
    _choices_hold("goes", not_exact, nature)
    fixed = [claim for claim in _now.given if not _mentions(claim.of, not_exact)]
    # What the event's level, steps and guards name is spoken of too (ADR 143): an unknown that
    # only they name has no rate, so it is fixed, as the second checker asks of the event. So
    # are the directions of a said tangent, which no block start names (ADR 155).
    told = (
        []
        if jump is None
        else [*jump.formulas(), *([jump.level] if jump.level is not None else [])]
    )
    told += _said_directions(tangent)
    still = _fixed_numbers(
        changing, [*begun, *nature], [*endings, *assumed, *past], fixed, not_exact, told, said
    )
    what = "all claims of `start` and `throughout`"
    with meeting(meets, caller):
        _ask_for_a_start(
            [*begun, *nature],
            _as_claims(example, "example", partials=True),
            not_exact,
            what,
            checked_later=False,
        )
    names = [_names[number] for number in sorted(still)]
    here = _Here(
        changing,
        tuple(fixed),
        tuple(begun),
        tuple(nature),
        endings,
        assumed,
        exact,
        tangent,
        past,
        jump,
    )
    if open_why:
        if by is not None:
            raise ChemError("a stated `goes` has no `by`: say only how it goes, and show it later")
        assume(_said_of_fixed(names), caller)
        keep_shown(_as_checked(here.shown(still, open=open_why)))
        return True
    waits: list[str] = []
    was_moving = _now.moving
    _now.moving = was_moving | not_exact
    try:
        record: Answered | SplitFixed | Split
        if isinstance(by, Answers):
            some = {n for one in assumed for n in one.some}
            if by.later:
                raise ChemError(
                    "a way of `goes` is shown of every motion from the start: `later` is for a "
                    "method that follows the motion"
                )
            going = _Ways(
                changing,
                begun,
                endings,
                {},
                [],
                None,
                {*still, *some},
                caller,
                waits,
                throughout=nature,
                assumed=assumed,
                event=jump,
            )
            if jump is not None:
                # The level is below zero at the start, which the statement assumes (ADR 117).
                assert jump.level is not None
                going.begun = [*begun, Claim(-jump.level, ">")]
            record = going._answered(by, fixed)
        elif isinstance(by, EitherFixed):
            record = _split_fixed(by, here, still, caller)
        elif isinstance(by, Either):
            if jump is not None:
                raise ChemError(
                    "a motion with an event is not split by the whole life of a claim, so far: "
                    "its sides would need an argument across the jumps"
                )
            record = _split(by, here, still, not_exact, caller)
        else:
            raise ChemError(
                "say in `by` how it goes: with `answers`, `either_fixed`, or `either`, or state it "
                "without one inside `stated`, for others to show"
            )
    finally:
        _now.moving = was_moving
    assume([*_said_of_fixed(names), *dict.fromkeys(waits)], caller)
    keep_shown(_as_checked(here.shown(still, method=record)))
    return True


@dataclass(frozen=True)
class _Here:
    """What a `goes` says, beside what is fixed: what a side of a split has to fit."""

    rates: dict[int, Unknown]
    given: tuple[Claim, ...]
    start: tuple[Claim, ...]
    throughout: tuple[Claim, ...]
    endings: list[Ending]
    assumed: list[Ending]
    exact: bool
    tangent: InStartShown | None = None
    past: list[Ending] = field(default_factory=list)
    event: Jump | None = None

    def shown(self, still: set[int], method: object = None, open: str = "") -> Shown:
        """What is kept of it, with its proof or what is still to be shown."""
        return Shown(
            "goes",
            given=self.given,
            rates=dict(self.rates),
            fixed=frozenset(still),
            start=self.start,
            throughout=self.throughout,
            endings=tuple(self.endings),
            assuming=tuple(self.assumed),
            past=tuple(self.past),
            exact=self.exact,
            method=method,
            open=open,
            in_start=self.tangent,
            events=() if self.event is None else (self.event,),
        )


def _ask_unbounded(numbers: Sequence[int]) -> None:
    """A number of a way, of an assumption, or of a split is any number: it has no bound at all."""
    for number in sorted(set(numbers)):
        name = _names[number]
        if name.above is not None or name.below is not None or name.between is not None:
            raise ChemError(
                f"{name.text} has a bound of its own, so it is not any number. A number of a way, "
                "an assumption, or a split is made without one"
            )


_NO_EVENT_WITH_A_PAST = (
    "a motion with a past has no event, so far: its event comes at the first moment after the "
    "start, and the past would need each of its steps undone"
)
"""Why `before` and `events` are not said together (ADR 143): the event is the first moment after
the start at which its level is reached, and nothing says what the motion run back does there."""


def _ask_its_past(past: Sequence[Ending], tangent: InStartShown | None) -> None:
    """What a motion with a past does not take, so far, as `certificates/endings._ask_its_past`
    refuses it (ADR 141): a premise at every point, derivatives in the start, and a field or a
    number that a motion defines in what is said of the past."""
    if not past:
        return
    if _now.everywhere:
        raise ChemError(
            "a motion with a past takes no premise at every point, so far: leave out `before`, or "
            "the `everywhere` block"
        )
    if tangent is not None:
        raise ChemError("a motion with a past has no derivatives in the start, so far")
    claims = [claim for one in past for part in one.parts for claim in part.claims()]
    if any(claim.of.has_field for claim in claims):
        raise ChemError("what was before the start names no field, so far")
    if any(_names_a_defined_number(claim) for claim in claims):
        raise ChemError("a number that a motion defines is not in `before`, so far")


def _names_a_defined_number(claim: Claim) -> bool:
    from totum.prover.core.unknowns import _all_names_in, _parts_of

    return any(name.follow is not None for name in _all_names_in(*_parts_of(claim.of)))


def _assumption(one: object, word: str = "assuming") -> Ending:
    """What is assumed, as an ending without a name. It has no `by` and no `first`, yet: `_assume`
    would need an argument of its own for a moment that it waits for by a deadline, or the first.
    Nor moments one after another (ADR 130), whose `always` is so from the last of them on: a link
    that takes an assumption knows only its `once` and its `always`, so it would take that `always`
    from the start on. The second checker refuses each, in this order (`endings._read_assumed`)."""
    parts = one.parts if isinstance(one, Ending) else (one,) if isinstance(one, Says) else ()
    what = "what was before the start" if word == "before" else "an assumption"
    if any(part.by is not None or part.first is not None for part in parts):
        raise ChemError(f"{what} has no `by` and no `first`, so far")
    if any(part.moments for part in parts):
        raise ChemError(f"{what} has no moments one after another, so far")
    if any(part.so for part in parts):
        raise ChemError(
            f"{what} says nothing only at the moments of `when`, so far: what a way takes "
            "for true of it is so at every moment from one on"
        )
    if isinstance(one, Says):
        return Ending("", (one,), ())
    if isinstance(one, Ending):
        return Ending("", one.parts, one.some)
    raise ChemError(
        f"`{word}` takes what `says` makes, or an `ending` for some numbers, and not {one!r}"
    )


def _assumed_numbers(
    assumed: Sequence[Ending], changing: Mapping[int, Unknown], ways: set[int]
) -> set[int]:
    """The numbers of the assumptions, which no way and no other assumption has a part in."""
    some = [n for one in assumed for n in one.some]
    each = {n for one in assumed for part in one.parts for n in part.for_each}
    for number in sorted({*some, *each}):
        text = _names[number].text
        if number in changing:
            raise ChemError(f"{text} cannot be both: it has a rate, and an assumption speaks of it")
        if number in ways:
            raise ChemError(
                f"{text} is a number of a way and of an assumption. Give each its own, as what a "
                "way says is the same for each motion that meets the assumptions"
            )
        if some.count(number) > 1 or (number in some and number in each):
            raise ChemError(
                f"two assumptions speak of {text}. Give each its own, as each number that an "
                "assumption says there is may be another for another"
            )
    return {*some, *each}


def _fixed_numbers(
    changing: Mapping[int, Unknown],
    claims: Sequence[Claim],
    endings: Sequence[Ending],
    fixed: Sequence[Claim],
    not_fixed: set[int],
    told: Sequence[Unknown] = (),
    said: Set[int] = frozenset(),
) -> set[int]:
    """What never changes: every unknown that is spoken of and has no other part. `told` holds
    other formulas that the statement speaks of: those of its event and the directions of a said
    tangent, and `said` the derivatives in the start that are said (ADR 155), which have no rate
    and are no number of a way."""
    spoken = [*changing.values(), *(claim.of for claim in (*claims, *fixed)), *told]
    spoken += [c.of for one in endings for part in one.parts for c in part.claims()]
    found = {one.number for one in _unknowns_in(spoken)} - not_fixed
    for number in sorted(found):
        if not _is_ordinary_name(_names[number]):
            raise ChemError(f"{_names[number].text} is no plain unknown, so it cannot be fixed")
    # A whole number is fixed wherever it is: it has no rate, and a number of a way or of an
    # assumption is a plain unknown (`says`, `ending`). ADR 108.
    found |= {one.number for one in _wholes_in(spoken)}
    for one in endings:
        what = f"the way '{one.name}'" if one.name else "an assumption"
        for part in one.parts:
            for claim in part.claims():
                for name in _unknowns_in([claim.of]):
                    free = name.number in not_fixed and name.number not in (*changing, *said)
                    if free and name.number not in (*part.for_each, *one.some):
                        raise ChemError(
                            f"{what} speaks of {name.text}, so put it in its `for_each` or `some`"
                        )
    return found


def _side(
    theorem: Usable,
    here: _Here,
    taken: Sequence[Claim],
    assumed: Sequence[Ending],
    caller: CodeType,
) -> Shown:
    """The `goes` of a theorem for one side of a split, which has to fit here."""
    name = theorem.name
    shown = next(
        (one for one in theorem.shown if isinstance(one, Shown) and one.rule == "goes"), None
    )
    if shown is None:
        raise ChemError(f"theorem '{name}' does not say how a motion goes; a side uses `goes`")
    # As `certificates/` asks by `_moves_alike` (ADR 155): its blocks have no rate.
    if shown.in_start is not None and shown.in_start.said:
        raise ChemError(_SAID_MATCHED)
    rates = shown.rates or {}
    same = (
        rates.keys() == here.rates.keys()
        and all(_is_one_formula_of(rates[n], here.rates[n]) for n in here.rates)
        and _same_claims(shown.start, here.start)
        and _same_claims(shown.throughout, here.throughout)
    )
    if not same:
        raise ChemError(
            f"theorem '{name}' is about another motion: a side has the same rates, `start`, and "
            "`throughout`"
        )
    # And the same event, as `certificates/` asks by `_moves_alike` (ADR 143).
    if not _same_events(shown.events, () if here.event is None else (here.event,)):
        raise ChemError(
            f"theorem '{name}' is about a motion with another event: a side has the same event as "
            "here, its level, its guards and the steps of each case"
        )
    for claim in shown.given:
        if not any(_is_one_claim(claim, other) for other in (*here.given, *taken)):
            raise ChemError(f"theorem '{name}' is given '{claim}', which is not given here")
    for one in shown.endings:
        if not any(_is_one_ending(one, other) for other in here.endings):
            raise ChemError(f"theorem '{name}' may go {one!r}, which is not among `ways` here")
    if not _same_endings(list(shown.assuming), list(assumed)):
        raise ChemError(f"theorem '{name}' assumes something else than this side")
    # Each list with its own (ADR 141): a part of the past is not one from the start on.
    if not _same_endings(list(shown.past), list(here.past)):
        raise ChemError(
            f"theorem '{name}' says something else of the past than this: a side has the same "
            "`before`"
        )
    if shown.exact and not here.exact:
        raise ChemError(f"theorem '{name}' speaks only of fractions, so say `exact=True` here too")
    # A side is true of the fields that meet its premises: each is taken here, as for `goes_by`.
    if not all(_taken_here(premise) for premise in shown.everywhere):
        raise ChemError(
            f"theorem '{name}' takes for true what holds at every point, which is not taken here: "
            "put this claim in the same `everywhere` block"
        )
    use_theorem(name, theorem.evidence, caller, assumed=False)
    return shown


def _is_one_formula_of(here: Unknown, there: Unknown) -> bool:
    return _is_one_claim(Claim(here, "=="), Claim(there, "=="))


def _same_claims(one: Sequence[Claim], other: Sequence[Claim]) -> bool:
    return all(any(_is_one_claim(a, b) for b in other) for a in one) and all(
        any(_is_one_claim(a, b) for b in one) for a in other
    )


def _same_endings(one: list[Ending], other: list[Ending]) -> bool:
    """Whether two lists of assumptions have the same ones, in any order."""
    left = list(other)
    for ending in one:
        match = next((n for n, mine in enumerate(left) if _is_one_ending(ending, mine)), None)
        if match is None:
            return False
        left.pop(match)
    return not left


def _split_fixed(by: EitherFixed, here: _Here, still: set[int], caller: CodeType) -> SplitFixed:
    claim = by.claim
    # A field at fixed numbers, as F(0), is not a fixed number: it would split each field.
    if claim.of.has_field or any(
        one.number not in still for one in [*_unknowns_in([claim.of]), *_wholes_in([claim.of])]
    ):
        raise ChemError(
            f"`either_fixed` splits by '{claim}', which is not about fixed numbers alone"
        )
    with _given(here.given):
        if not _is_defined(claim.of):
            raise ChemError(f"'{claim}' may have no value, so it splits nothing")
        other = claim.opposite()
    yes = _side(by.yes, here, [claim], here.assumed, caller)
    no = _side(by.no, here, [other], here.assumed, caller)
    return SplitFixed(claim, (yes, no), here.given)


def _split(by: Either, here: _Here, still: set[int], spoken: set[int], caller: CodeType) -> Split:
    claim = by.claim
    fresh = [n for n in (by.number, by.after) if n is not None]
    # Nor a point of a premise at every point, which a side would speak of as a number (ADR 122).
    points = {name.number for premise in _now.everywhere for name in premise.at}
    for number in fresh:
        if number in spoken or number in still or number in points:
            raise ChemError(f"{_names[number].text} is spoken of here, so it cannot be split by")
    _ask_unbounded(fresh)
    if by.after is not None and by.after == by.number:
        raise ChemError("`after` and `for_good` are two numbers")
    inside = {one.number for one in [*_unknowns_in([claim.of]), *_wholes_in([claim.of])]}
    if not inside <= {*here.rates, *still, *fresh[:1]} or (fresh and fresh[0] not in inside):
        raise ChemError(
            f"'{claim}' speaks of what neither moves nor is fixed, beside the number of the split"
        )
    if by.clock is not None:
        rate = here.rates.get(by.clock)
        if rate is None or _number_alone(rate) != 1:
            raise ChemError(f"{_names[by.clock].text} is no clock: it has to change at the rate 1")
    known = (*here.given, *here.throughout)
    if not _is_polynomial(claim.of):
        with _given(known):
            if not _is_defined(claim.of):
                raise ChemError(
                    f"'{claim}' may have no value at some moment, so a motion may be on neither "
                    "side. Split by a claim that has one, or say in `throughout` why it does"
                )
    yes_assumes, no_assumes = _made_sides(by)
    yes = _side(by.yes, here, [], [*here.assumed, yes_assumes], caller)
    no = _side(by.no, here, [], [*here.assumed, no_assumes], caller)
    return Split(claim, by.form, by.number, by.clock, by.after, (yes, no), known)


def _made_sides(by: Either) -> tuple[Ending, Ending]:
    """What each side assumes, made from the claim as `certificates/rules_goes.py` makes it."""
    claim, other = by.claim, by.claim.opposite()
    if by.form == "always":
        return Ending("", (Says((), (claim,), ()),), ()), Ending("", (Says((other,), (), ()),), ())
    assert by.number is not None
    if by.form == "bounded":
        return (
            Ending("", (Says((), (claim,), ()),), (by.number,)),
            Ending("", (Says((other,), (), (by.number,)),), ()),
        )
    assert by.clock is not None and by.after is not None
    past = Claim(_itself(_names[by.clock]) - _itself(_names[by.after]), ">")
    return (
        Ending("", (Says((claim,), (claim,), (by.number,)),), ()),
        Ending("", (Says((other, past), (), (by.after,)),), (by.number,)),
    )
