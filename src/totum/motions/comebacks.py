"""A motion that goes round: `comes_back` turns "it is back where it began" into "for ever".

`comes_back` takes one theorem that says a motion is where it began at a later moment, and
shows that the motion then repeats. It trusts one thing beyond the prover and `joined`: that
one start has one motion. `_clock` reads the optional clock of such a claim.
"""

import sys
from collections.abc import Mapping, Sequence

from totum.checking.evidence import keep_shown, use_theorem
from totum.errors import ChemError
from totum.motions.joins import _is_one_formula, _is_polynomial
from totum.prover import (
    Claim,
    Placed,
    Shown,
    Unknown,
    Usable,
    _alone,
    _choices_hold,
    _formula,
    _itself,
    _mentions,
    _Name,
    _names,
    _rates,
    _unknowns_in,
)
from totum.prover.core.placement import _builds_on_none

_WAITS = ("happens", "hits", "joined", "reaches", "eventually")
"""The rules that say that something is so at a later moment, and nothing of where it settles."""


def comes_back(theorem: object, rates: object, clock: object = None) -> bool:
    """Show that a motion goes round for ever, from a theorem that it is back where it began.

        comes_back(it_is_back, [(x, v), (v, -2 * x**3), (t, 1)], clock=t)

    `theorem` is one about this motion that used `joined` with `once`, or `reaches`. Its `start`
    says exactly where each unknown begins, as in `x == x0`, with `x0` an unknown that never
    changes or a number. What it shows for the later moment has each of those claims again. That
    is the hard part, and it is all in that theorem: often `reaches` follows the motion until it
    crosses a line again, something that the motion keeps pins it down on that line, and `joined`
    puts the two together.

    Give a theorem from `periodic_orbit` without a clock to extend its existential return.
    For an exact return from a given start, `clock` changes at rate 1 and is in no other rate.
    The theorem starts it at 0 and shows `clock > 0` for the later moment.

    `rates` is as for `lasts`, and the same as in the theorem. Each rate is a polynomial: sums and
    products of unknowns and exact numbers, with no division and no root.

    **What it shows.** Call the time to that moment a turn. From then on, each unknown but the
    clock is at each moment what it was one turn before. And then nothing ends the motion: there is
    one from that start that goes on for ever.

    **Why.** From the later moment on, the motion obeys the same rates, from the same place. The
    rates do not have the time in them, and one start has one motion where the rates are
    polynomials (Picard and Lindelof). So what follows is what followed before. `certificates/`
    has the rule, and reads no proof for it: it asks only that the theorem says all of this.

    It takes for true all that the theorem does. With a clock, a chain can use its goal at
    the return moment.
    """
    caller = sys._getframe(1).f_code
    if isinstance(theorem, Placed) and theorem.by:
        raise ChemError("`comes_back` takes a theorem as it is, without `where`")
    if not isinstance(theorem, Usable):
        raise ChemError(
            f"`comes_back` takes a theorem by name, without calling it, and not {theorem!r}"
        )
    _builds_on_none(theorem.name, theorem.shown, "comes_back")
    changing = _rates(rates)
    if not changing:
        raise ChemError("nothing moves; say how each unknown changes, such as [(place, speed)]")
    _choices_hold("comes_back", changing)
    if clock is None:
        for one in theorem.shown:
            if (
                isinstance(one, Shown)
                and one.rule == "periodic_orbit"
                and one.rates is not None
                and changing.keys() == one.rates.keys()
                and all(
                    not rate.needs and _is_one_formula(rate, one.rates[n])
                    for n, rate in changing.items()
                )
            ):
                use_theorem(theorem.name, theorem.evidence, caller)
                keep_shown(Shown("comes_back", given=(), rates=changing, back=one))
                return True
        raise ChemError("give the clock, or a periodic_orbit theorem about these rates")
    timer = _clock(clock, changing)
    for number, rate in changing.items():
        name = _names[number].text
        if not _is_polynomial(rate):
            raise ChemError(
                f"{name} changes at '{rate}', which is no polynomial. That one start has one "
                "motion is only known here for rates that are sums and products of unknowns and "
                "exact numbers"
            )
        if number != timer.number and _mentions(rate, {timer.number}):
            raise ChemError(
                f"{name} changes at '{rate}', which has the clock {timer.text} in it. Then the "
                "same place at another time is another start, and nothing says that the motion "
                "goes round"
            )
    about = [
        one
        for one in theorem.shown
        if isinstance(one, Shown) and one.rates is not None and one.rule != "lasts_for"
    ]
    if not about:
        raise ChemError(f"theorem '{theorem.name}' is not about a motion")
    why: ChemError | None = None
    for one in about:
        try:
            _ask_that_it_is_back(theorem.name, one, changing, timer)
        except ChemError as error:
            why = why or error
            continue
        use_theorem(theorem.name, theorem.evidence, caller)
        keep_shown(
            Shown(
                "comes_back",
                given=one.given,
                rates=dict(one.rates or {}),
                fixed=one.fixed,
                start=one.start,
                throughout=one.throughout,
                goal=one.goal,
                back=one,
            )
        )
        return True
    assert why is not None
    raise why


def _clock(clock: object, changing: Mapping[int, Unknown]) -> _Name:
    """The unknown that tells the time: it changes at the rate 1."""
    formula = _formula(clock)
    name = None if formula is None else _alone(formula)
    if name is None:
        raise ChemError("`clock` takes one unknown that changes at the rate 1, as in clock=t")
    if name.number not in changing:
        raise ChemError(f"{name.text} is no clock: it has no rate, and a clock changes at 1")
    rate = changing[name.number]
    if rate.below or dict(rate.top) != {(): 1}:
        raise ChemError(
            f"{name.text} is no clock: it changes at '{rate}', and a clock changes at 1"
        )
    return name


def _is_said(claims: Sequence[Claim], kind: str, of: Unknown) -> bool:
    """Whether one of the claims is this one. `a == 0` and `-a == 0` are one claim."""
    sides = [dict(of.top), dict((-of).top)] if kind == "==" else [dict(of.top)]
    return any(
        claim.kind == kind and not claim.of.below and dict(claim.of.top) in sides
        for claim in claims
    )


def _ask_that_it_is_back(
    theorem: str, shown: Shown, changing: Mapping[int, Unknown], clock: _Name
) -> None:
    """Refuse a theorem that does not say that this motion is back where it began, later."""
    there = shown.rates or {}
    if shown.moments:
        raise ChemError(
            f"theorem '{theorem}' says moments one after another, and nothing builds on that: a "
            "later one may not come"
        )
    if shown.rule not in _WAITS or not shown.goal or shown.at_once:
        raise ChemError(
            f"theorem '{theorem}' does not say that anything is so at a later moment. "
            "`comes_back` takes a theorem that used `joined` with `once`, or `reaches`"
        )
    if shown.first is not None:
        raise ChemError(
            f"theorem '{theorem}' is about the first moment at which '{shown.first[0]}', if there "
            "is one, and does not say that the motion gets to a later moment"
        )
    if shown.limits or shown.events:
        raise ChemError(f"theorem '{theorem}' is about what settles or jumps, which is not taken")
    for number in {*there, *changing}:
        name = _names[number].text
        if number not in there or number not in changing:
            only = "there" if number in there else "here"
            raise ChemError(
                f"theorem '{theorem}' is about another motion: {name} has a rate {only} only"
            )
        if not _is_one_formula(changing[number], there[number]):
            raise ChemError(
                f"theorem '{theorem}' is about another motion: {name} changes at "
                f"'{there[number]}' there, and at '{changing[number]}' here"
            )
    claims = (*shown.given, *shown.throughout, *shown.start, *shown.goal)
    inside = [*changing.values(), *(claim.of for claim in claims)]
    for one in _unknowns_in(inside):
        if one.number not in changing and one.number not in shown.fixed:
            raise ChemError(
                f"{one.text} has no rate, and theorem '{theorem}' does not take it as fixed. If "
                "it may be another number at each moment, it pushes the motion from outside, and "
                f"nothing says that the motion goes round. Say something of {one.text} in `given`"
            )
    for claim in claims:
        if not _is_polynomial(claim.of):
            raise ChemError(
                f"theorem '{theorem}' says '{claim}', which is not of plain unknowns. "
                "`comes_back` takes a theorem that says nothing with a division or a root"
            )
    for claim in shown.throughout:
        if any(one.number == clock.number for one in _unknowns_in([claim.of])):
            raise ChemError(
                f"theorem '{theorem}' takes '{claim}' as true at every moment, and that is about "
                "the clock. A motion that goes round goes on for ever, and its clock with it: "
                "take that out of `throughout`"
            )
    time = _itself(clock)
    if not _is_said(shown.start, "==", time):
        raise ChemError(
            f"theorem '{theorem}' does not start the clock at 0: put `{clock.text} == 0` into "
            "its `start`"
        )
    if not _is_said(shown.goal, ">", time):
        raise ChemError(
            f"theorem '{theorem}' does not say that the moment is a later one. The clock starts "
            f"at 0, so put `{clock.text} > 0` into `once`, or into the goal"
        )
    for number in changing:
        if number != clock.number:
            _ask_that_one_is_back(theorem, shown, number, changing)


def _ask_that_one_is_back(
    theorem: str, shown: Shown, number: int, changing: Mapping[int, Unknown]
) -> None:
    """Refuse a theorem that does not start this unknown at one place, and bring it back there."""
    name, alone = _names[number].text, ((number, 1),)
    begins = [
        claim
        for claim in shown.start
        if claim.kind == "=="
        and alone in claim.of.top
        and not any(
            x in changing for monomial in claim.of.top if monomial != alone for x, _ in monomial
        )
    ]
    if not begins:
        raise ChemError(
            f"theorem '{theorem}' does not say exactly where {name} starts. Put a claim such as "
            f"`{name} == a` into its `start`, with a number or an unknown that never changes"
        )
    if not any(_is_said(shown.goal, "==", claim.of) for claim in begins):
        raise ChemError(
            f"theorem '{theorem}' does not say that {name} is back where it began. It starts "
            f"with '{begins[0]}', so that has to be true again at the later moment: put it into "
            "`once`, or into the goal"
        )
