"""`lasts_for`: a motion goes on for a time, and is somewhere at the end of it.

It is built on `lasts`, with a clock that starts at 0 and a box that the `lasts` shows the state
stays in while the clock is at most the time. `certificates/stretches.py` has the rule. A method
that follows the motion (`moves_on` in `motions/methods.py`) steps from one place to the next with
it.
"""

import sys
from collections.abc import Sequence
from dataclasses import replace

from totum.certificates.stretches import _NO_VALUE
from totum.checking.evidence import (
    assume,
    assumed_here,
    forget_assumed,
    forget_shown,
    keep_shown,
    shown_here,
)
from totum.errors import ChemError
from totum.prover.core.claims import Claim
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import _as_claims, _listed, _new_number
from totum.prover.core.placement import _itself, _need
from totum.prover.core.state import _names, _now
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _formula,
    _is_plain,
    _mentions,
    _parts_of,
)
from totum.prover.motion import Shown, Stretch, _about_motion
from totum.prover.motions.lasting import _lasts
from totum.prover.motions.system import _rates, _said_of_fixed, _taken_as_fixed
from totum.prover.proofs import Proof


def _smooth(changing: dict[int, Unknown]) -> tuple[Proof, ...] | str:
    """That each rate has a value and changes smoothly wherever what is given now holds, or what is
    in the way of it."""
    for rate in changing.values():
        if not _is_defined(rate):
            return (
                f"for the rate '{rate}', {_NO_VALUE}, so keep it away from where it has none, by "
                "the box or by a floor in never_falls"
            )
    try:
        return tuple(
            _need(claim, "a rate has to change smoothly in the box")
            for claim in _above_zero_in(changing)
        )
    except ChemError as error:
        return str(error)


def lasts_for(
    until: object,
    rates: object,
    clock: object,
    box: Sequence[object],
    at_end: Sequence[object],
    always: Sequence[object] = (),
    never_falls: Sequence[object] = (),
    using: Sequence[object] = (),
    example: Sequence[object] = (),
) -> bool:
    """Show that a motion goes on for a time, and what is so when that time is over.

    `clock` is an unknown in `rates` with the rate 1, in no other rate, and it starts at 0. The
    claims in `always` (with `>`) and `never_falls` (with `>=`) are true at the start, and `lasts`
    shows that they stay true while `clock <= until`. From them it shows that the state is in
    `box`, which has `(x, low, high)` for each other unknown that moves, with `low` and `high` made
    of fixed unknowns. There, and where each of those claims that is a polynomial is not below zero,
    the rates have a value, and change smoothly: each root or log in them is of what is above zero,
    and each division by what is not zero. So a floor, such as an energy that never falls, may keep
    the state away from a centre that is in the box (ADR 134). Then the motion does not end
    before the clock is `until`, and at that moment each claim of `at_end` is true:

        lasts_for(h, rates, clock=s, box=[(x, -2, 2), (v, -3, 3)], at_end=[x >= a - 3 * h], ...)

    **Why.** A motion that ends at a finite time leaves every closed and bounded set where its
    rates are smooth. This one stays in the box, where those claims hold, until the clock is
    `until`, so it does not end before. Every unknown in the rates that does not move is fixed.
    `until` has to be above zero.
    It says nothing of a later moment, and assumes nothing at every moment.
    """
    caller = sys._getframe(1).f_code
    changing = _rates(rates)
    name = _new_number(clock, "clock")
    if name.number not in changing or not _is_one(changing[name.number]):
        raise ChemError(f"{name.text} is the clock, so give it the rate 1 in `rates`")
    if any(_mentions(rate, {name.number}) for n, rate in changing.items() if n != name.number):
        raise ChemError(f"{name.text} is the clock, so it is in no other rate")
    time = _formula(until)
    if time is None or _mentions(time, changing) or not _is_plain(time):
        raise ChemError(
            "`until` is how long the clock runs: a sum of products of what never changes"
        )
    for one in _all_names_in(*(part for rate in changing.values() for part in _parts_of(rate))):
        if (
            one.integral is not None
            or one.opened is not None
            or one.least is not None
            or one.analytic is not None
            or one.complex_rule is not None
            or one.box_root is not None
            or one.whole
            or one.whole_turn
        ):
            raise ChemError(
                f"the rates of `lasts_for` are made of unknowns, roots, one over, e, logs, and "
                f"waves only, and not of {one.text}"
            )
    ends = _box(box, changing, name.number)
    faces = [
        face
        for number, (low, high) in ends.items()
        for face in (
            Claim(_itself(_names[number]) - low, ">="),
            Claim(high - _itself(_names[number]), ">="),
        )
    ]
    left = Claim(time - _itself(name), ">=")
    since = Claim(_itself(name), ">=")
    fixed = [claim for claim in _now.given if not _mentions(claim.of, changing)]
    earlier, said = len(shown_here()), assumed_here()
    try:
        _lasts(caller, rates, always, never_falls, [left], using=using, example=example, so=faces)
        (invariant,) = shown_here()[earlier:]
        assert isinstance(invariant, Shown)
    finally:
        forget_shown(earlier)
        forget_assumed(said)
    before = _now.given[:]
    try:
        _now.given[:] = fixed
        long = _need(Claim(time, ">"), "how long it lasts has to be above zero")
        start = (Claim(_itself(name), "=="), *invariant.start)
        # Each state that meets the start is in the box, without leaning on the motion.
        _now.given[:] = [*fixed, *start]
        inside = tuple(
            _need(face, "the start has to be in the box, as each claim of it says")
            for face in faces
        )
        # What lasts holds there too. The second checker takes the claims of it that hold on a
        # closed set, those that are polynomials in unknowns, each as one that is not below 0.
        # They are used only where the box is not enough, so that a proof that the box gives is
        # the one that it was before they could be (ADR 134).
        closed = [Claim(claim.of, ">=") for claim in invariant.start if _is_plain(claim.of)]
        _now.given[:] = [*fixed, *faces, since, left]
        found = _smooth(changing)
        if closed and not isinstance(found, tuple):
            _now.given[:] = [*_now.given, *closed]
            found = _smooth(changing)
        if not isinstance(found, tuple):
            raise ChemError(found)
        smooth, smooth_given = found, tuple(_now.given)
        _now.given[:] = [
            *fixed,
            *invariant.start,
            *faces,
            Claim(_itself(name) - time, "=="),
        ]
        end_given = tuple(_now.given)
        ends_with = [
            _need(claim, "it is what is so at the end") for claim in _as_claims(at_end, "at_end")
        ]
    finally:
        _now.given[:] = before
    if not ends_with:
        raise ChemError("say what is so at the end, as in at_end=[x >= 0]")
    followed = [time, *changing.values(), *(of for pair in ends.values() for of in pair)]
    followed += [claim.of for claim in invariant.start]
    still = _taken_as_fixed(changing, followed, [])
    names = still + [_names[number] for number in sorted(invariant.fixed)]
    assume([f"at the start: '{claim}'" for claim in start], caller)
    assume(_said_of_fixed(names), caller)
    shown = _about_motion(
        "lasts_for",
        changing,
        names,
        fixed,
        start=start,
        goal=tuple(proof.claim for proof in ends_with),
        proofs=ends_with,
    )
    keep_shown(
        replace(
            shown,
            stretch=Stretch(
                name.number, time, ends, invariant, long, inside, smooth, smooth_given, end_given
            ),
        )
    )
    return True


def _is_one(rate: Unknown) -> bool:
    return not rate.below and dict(rate.top) == {(): 1}


def _box(
    entries: Sequence[object], changing: dict[int, Unknown], clock: int
) -> dict[int, tuple[Unknown, Unknown]]:
    """Two ends, made of what never changes, for each unknown that moves, but the clock."""
    found: dict[int, tuple[Unknown, Unknown]] = {}
    for entry in _listed(entries, "box", "triples"):
        if not isinstance(entry, tuple) or len(entry) != 3:
            raise ChemError("`box` takes (x, low, high) for each unknown that moves")
        name = _new_number(entry[0], "box")
        low, high = _formula(entry[1]), _formula(entry[2])
        if name.number not in changing or name.number == clock or name.number in found:
            raise ChemError("`box` takes each unknown that moves once, and not the clock")
        if (
            low is None
            or high is None
            or _mentions(low, changing)
            or _mentions(high, changing)
            or not (_is_plain(low) and _is_plain(high))
        ):
            raise ChemError(
                f"the ends of the box for {name.text} are sums of products of what never changes"
            )
        _itself(name) - low  # The units have to fit.
        _itself(name) - high
        found[name.number] = low, high
    if found.keys() != changing.keys() - {clock}:
        raise ChemError("`box` takes each unknown that moves once, and not the clock")
    return found


def _above_zero_in(changing: dict[int, Unknown]) -> list[Claim]:
    """What each root and log in the rates is of, which has to be above zero in the box."""
    found: list[Claim] = []
    for name in _all_names_in(*(part for rate in changing.values() for part in _parts_of(rate))):
        if name.square is not None:
            square = _itself(name) * _itself(name)
            found.append(Claim(Unknown(name.square, {}, square.dimension), ">"))
        elif name.log is not None and name.arg is not None:
            found.append(Claim(name.arg, ">"))
    return found
