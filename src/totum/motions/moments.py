"""Moments one after another in `joined` and in the parts of endings and ways (ADR 130).

`joined` with `after`, `then`, `comes` or `up_to`, or with `always` after a first moment, puts
its theorems together stretch by stretch, as the second checker goes through them (`_Chain` in
`certificates/moments.py`): `put_in_turn` follows each stretch from the moment reached, and ends it
with a `Reached` that holds the proofs of its moment. `tells` and `goes` show each part with
moments so. What follows each theorem is `_follow` of `joins.py`, which keeps what holds up to a
first moment apart, and takes the theorem that shows that a moment comes.

**What has to be trusted.** Beside the prover, nothing: the second checker asks all of it again.
"""

from collections.abc import Callable, Mapping, Sequence
from dataclasses import replace
from types import CodeType

from totum.certificates.endings import _MOST_MOMENTS
from totum.errors import ChemError
from totum.motions.joins import Assumed, _assume, _by_the_deadline, _follow, _take, _Told, _valued
from totum.prover import (
    Assumption,
    Claim,
    Link,
    Moment,
    Placed,
    Proof,
    Reached,
    Shown,
    Unknown,
    Usable,
    _about_motion,
    _has_a_case,
    _is_defined,
    _listed,
    _mentions,
    _need,
    _now,
    _said_of_fixed,
    _taken_as_fixed,
)
from totum.prover.core.given import _proof_with
from totum.prover.core.placement import Help

_COMES_IN_JOINED = (
    "in `joined`, `comes` takes the theorem that waits for a moment at which the formula is not "
    "below zero, as in comes=it_lands"
)


def _checked_chain(chain: Sequence[Moment], changing: Mapping[int, Unknown]) -> tuple[Moment, ...]:
    """Moments one after another, each deadline asked as that of `by` is: a clock whose rate is
    1, and what does not change."""
    if len(chain) > _MOST_MOMENTS:
        raise ChemError(
            f"a statement has at most {_MOST_MOMENTS} moments one after another, in all its parts"
        )
    return tuple(
        replace(one, by=_by_the_deadline(one.by, changing)) if one.by is not None else one
        for one in chain
    )


def _stretches[T](
    theorems: object, chain: Sequence[Moment], word: str, make: Callable[[object], T]
) -> list[list[T]]:
    """The theorems of each stretch of moments one after another, the last for `always`: with
    `then`, one list for each; with one moment, one list for each of its two stretches, or one
    list, all before it; with none, one list."""
    found = _listed(theorems, word, "theorems")
    lists = [one for one in found if isinstance(one, list)]
    if len(chain) > 1 or (chain and found and len(lists) == len(found)):
        if len(lists) != len(found) or len(found) != len(chain) + 1:
            raise ChemError(
                f"with moments one after another, `{word}` holds {len(chain) + 1} lists of "
                "theorems: one up to each moment, and one for what is so from the last one on, "
                "as in [[a], [b], []]"
            )
        return [[make(one) for one in stretch] for stretch in lists]
    return [[make(one) for one in found], *([[]] if chain else [])]


def _waits(shown: Shown) -> bool:
    """Whether a theorem waits for a later moment."""
    return shown.rule == "encloses" or (bool(shown.goal) and not shown.at_once)


def _waits_in(links: Sequence[Link | Assumption | Reached]) -> bool:
    """Whether a theorem among these links waits for a later moment."""
    return any(isinstance(one, Link) and _waits(one.shown) for one in links)


def put_in_turn(
    stretches: Sequence[Sequence[Placed | Assumed]],
    changing: dict[int, Unknown],
    begun: Sequence[Claim],
    nature: Sequence[Claim],
    wanted: Sequence[Claim],
    moments: Sequence[Moment],
    helpers: list[Claim],
    example: list[Claim] | None = None,
    *,
    held: Sequence[Unknown] = (),
    helps: Sequence[Help] = (),
    caller: CodeType | None = None,
    named: Sequence[Placed | None] = (),
) -> tuple[Shown, list[str]]:
    """What `joined` does with moments one after another: what is shown, and what it assumes.

    The theorems of each stretch begin at the moment reached, as the second checker goes through
    them (`_Chain` in `certificates/moments.py`). What each first moment is of has a value at every
    moment, from what is given and what is so at every moment alone, and so has its change with
    `after`. Without `after`, it is not above zero at the moment reached, from what was known then
    and from no theorem of its stretch. What is so at it is shown from what is so at every moment
    and from then on, what the theorems that hold up to it say, and `g == 0` (with `after`, also
    that its change is not below zero); not from what was so at the moment reached alone. A moment
    by a deadline, or neither, is one that a theorem of its stretch waits for, as for `by` or a
    goal. `always` is shown from what is so from the last moment on.
    """
    before, was_moving, was_held = _now.given[:], _now.moving, _now.held[:]
    fixed = [claim for claim in before if not _mentions(claim.of, changing)]
    _now.moving = was_moving | changing.keys()
    goes_on: list[str] = []
    try:
        _now.given[:] = fixed
        _take(nature, "throughout")
        ever = _now.given[:]
        # Both are shown before any theorem is used, so that none of what they say is taken.
        values = [
            None if one.first is None else _valued(one.first, changing, helpers) for one in moments
        ]
        rates = [_its_change(one, changing) for one in moments]
        _take(begun, "start")
        if example is not None and not _has_a_case(example):
            raise ChemError(
                "no state was found that meets all claims of `start` and `throughout`. If there is "
                "one, name it with example=[x == 2, ...]"
            )
        told = _Told(changing, ever, _now.given[len(ever) :], helpers, given=fixed)
        told.helps, told.caller, told.held = helps, caller, []
        for number, (one, stretch) in enumerate(zip(moments, stretches, strict=False)):
            told.first, told.by = one.first, one.by
            told.coming, told.came = one.comes, None
            told.named = named[number] if named else None
            known = told.known(True)
            count = len(told.links)
            waited = []
            for link in stretch:
                waited += _assume(told, link) if isinstance(link, Assumed) else _follow(told, link)
            if one.first is None and not _waits_in(told.links[count:]):
                raise ChemError(
                    f"moment {number + 1} is by a deadline, or not the first of something, so a "
                    "theorem of its stretch waits for it"
                )
            goes_on += _going_on(one, waited)
            told.links.append(_reached(told, number, one, known, values[number], rates[number]))
        told.first = told.by = told.named = None
        told.coming = False
        for link in stretches[-1]:
            if isinstance(link, Assumed):
                _assume(told, link)
                continue
            if any(isinstance(one, Shown) and _waits(one) for one in link.of.shown):
                raise ChemError(
                    f"theorem '{link.of.name}' waits for a later moment, and after the last moment "
                    "none may: what follows is so from that moment on"
                )
            _follow(told, link)
        if told.limits or told.waiting:
            raise ChemError("with moments one after another, nothing settles, so far")
        why = "it is what is to be shown"
        proofs = [told.need(claim, Placed(Usable()), why, False) for claim in wanted]
    finally:
        # What was taken as so here is so of this motion alone (`_take`).
        _now.given[:], _now.moving, _now.held[:] = before, was_moving, was_held
    said = [claim for one in moments for claim in one.claims()]
    seen = [claim.of for claim in (*begun, *nature, *wanted, *said, *fixed)]
    still = _taken_as_fixed(changing, [*told.followed, *held], seen)
    shown = _about_motion(
        "joined",
        changing,
        still,
        fixed,
        start=begun,
        throughout=nature,
        always=wanted,
        proofs=proofs,
        links=told.links,
        moments=moments,
    )
    return shown, [*_said_of_fixed(still), *goes_on]


def _its_change(one: Moment, changing: Mapping[int, Unknown]) -> Unknown | None:
    """With `after`: how the formula of the first moment changes, worked out where what is given
    of what is fixed and at every moment is so, as a root in it may need them. It has to have a
    value at every moment, as the moment is one at which it is not below zero."""
    if one.first is None or not one.after:
        return None
    rate = one.first.of.change(changing)
    if not _is_defined(rate):
        raise ChemError(
            f"'{rate}', how '{one.first.of}' changes, may have no value at a moment, so say in "
            "`throughout` why it has: the first moment after another is one at which it is not "
            "below zero"
        )
    return rate


def _going_on(one: Moment, waited: Sequence[Claim]) -> list[str]:
    """What the words of a moment rest on: that the motion gets to it."""
    if one.by is not None:
        clock, late = one.by
        return [f"the motion goes on until: '{Claim(clock - late, '==')}'"]
    if one.first is not None:
        return [f"the motion goes on until: '{one.first}'"]
    return [f"the motion goes on until: '{claim}'" for claim in waited]


def _reached(
    told: _Told,
    number: int,
    one: Moment,
    known: Sequence[Claim],
    value: Proof | None,
    rate: Unknown | None,
) -> Reached:
    """The end of the stretch of one moment: what is so at it, shown. `known` is what was known
    at the moment reached, before any theorem of the stretch."""
    assert told.held is not None
    why = "it is what is to be shown at that moment"
    told.later = True
    if one.first is None:
        goal = one.goal()
        proofs = tuple(told.need(claim, Placed(Usable()), why, True) for claim in goal)
        told.now += goal
        if one.by is not None:
            told.followed.append(one.by[1])
        return Reached(number, one, proofs)
    level = one.first
    sign = None
    if not one.after:
        before = _now.given[:]
        _now.given[:] = known
        try:
            reason = (
                f"the first moment at which '{level}' is true has to be one at which "
                f"'{level.of}' comes to zero, so it is not above zero at the moment before"
            )
            sign = _need(Claim(-level.of, ">="), reason, told.helpers)
        finally:
            _now.given[:] = before
    comes, leaves = _it_comes(told, number, one, known, rate) if one.comes else (None, ())
    # Up to the moment `g` is not above zero; what is so then is not taken from `g == 0`.
    below = (Claim(-level.of, ">="),) if one.up_to else ()
    with told.at(False):
        _now.given.extend([*told.held, *below])
        told._helped()
        until = tuple(_need(claim, why, told.helpers) for claim in one.up_to)
    then = (Claim(level.of, "=="), *([Claim(rate, ">=")] if rate is not None else []))
    with told.at(False):
        _now.given.extend([*told.held, *then, *one.up_to])
        told._helped()
        proofs = tuple(_need(claim, why, told.helpers) for claim in one.once)
    told.now[:] = [*one.once, *one.up_to, *told.held, *then]
    told.held.clear()
    told.followed += [level.of, *([rate] if rate is not None else [])]
    return Reached(number, one, proofs, sign, value, comes, leaves, until, below, then, number == 0)


def _it_comes(
    told: _Told, number: int, one: Moment, known: Sequence[Claim], rate: Unknown | None
) -> tuple[Proof, tuple[Proof, ...]]:
    """That a first moment comes: the theorem of its stretch that waits shows `g` above zero (with
    `after`) or not below it, at a moment at the one reached or later, from its goal, what is so at
    every moment and what is so from the moment reached on. With `after`, that `g` leaves the level
    first, from what was known at the moment reached: it is below zero, or not above zero and
    falling."""
    assert one.first is not None
    level = one.first.of
    if told.came is None:
        raise ChemError(
            f"moment {number + 1} comes, so one theorem of its stretch waits for a moment at which "
            f"'{one.first}' is so"
        )
    above = Claim(level, ">" if one.after else ">=")
    before = _now.given[:]
    try:
        _now.given[:] = [*told.ever, *told.came]
        why = f"it is what the theorem that waits for moment {number + 1} has to show"
        comes = _need(above, why, told.helpers)
        if rate is None:
            return comes, ()
        _now.given[:] = known
        below = Claim(-level, ">")
        proof = _proof_with(below, told.helpers)
        if proof:
            return comes, (proof,)
        why = (
            f"'{level}' has to leave zero first, after the moment before: be below it, or at most "
            "zero and falling"
        )
        return comes, (
            _need(Claim(-level, ">="), why, told.helpers),
            _need(Claim(-rate, ">"), why, told.helpers),
        )
    finally:
        _now.given[:] = before
