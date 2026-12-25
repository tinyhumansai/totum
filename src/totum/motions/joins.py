"""Putting theorems about one motion together, with each place where they meet checked.

A proof about a motion has several steps: something never falls, so something else stays true, so
a third thing happens. Each step is a theorem of its own. `a() and b()` says that both are true, and
not that the second is about what the first has shown. `joined` checks that.

**What has to be trusted.** Beside the prover, the rule in `joined`, and what `Shown` says that
each kind of theorem means.

`handed_over` joins a theorem about one motion to another that starts where the first ends.
`comes_back`, in `comebacks.py`, builds on `joined`.
"""

import sys
from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from fractions import Fraction
from types import CodeType

from totum.certificates import check
from totum.certificates.core import _MOTIONS
from totum.certificates.rounds import _HANDED_FIRST, _HANDED_SECOND, _follows_from_one
from totum.checking.evidence import assume, keep_shown, settle, use_theorem
from totum.errors import ChemError
from totum.motions.methods import _chain_of
from totum.prover import (
    _PLAIN,
    NUMBER_PREMISES,
    ONE,
    Assumption,
    Claim,
    Link,
    Placed,
    Proof,
    Reached,
    Shown,
    Tangent,
    Unknown,
    Usable,
    _about_motion,
    _all_that_fit,
    _alone,
    _as_claims,
    _as_limits,
    _ask_for_a_start,
    _check_formulas,
    _check_placement,
    _choices_hold,
    _fitted,
    _formula,
    _has_a_case,
    _is_defined,
    _is_ordinary_name,
    _is_plain_zero,
    _itself,
    _listed,
    _mentions,
    _Name,
    _names,
    _need,
    _now,
    _number_alone,
    _put_into,
    _rates,
    _replaced,
    _said_of_fixed,
    _said_of_limits,
    _taken_as_fixed,
    _unknowns_in,
    _use_if_defined,
    _written_out,
)
from totum.prover.core.placement import Help, _builds_on_none
from totum.prover.core.premises import _taken_here
from totum.prover.core.unknowns import _all_names_in, _parts_of
from totum.prover.motions.follows import meeting
from totum.prover.motions.lasting import _refuse_moving_integrals
from totum.prover.motions.tangents import _as_checked


@dataclass
class _Told:
    """What is known of the motion so far, while its theorems are gone through in turn."""

    rates: dict[int, Unknown]
    ever: list[Claim]
    """True at each moment from the one that we have come to."""
    now: list[Claim]
    """True at that moment, and perhaps at no other."""
    helpers: list[Claim]
    followed: list[Unknown] = field(default_factory=list)
    """Formulas whose change was worked out, so that what has no rate in them has to be fixed."""
    limits: dict[int, Unknown] = field(default_factory=dict)
    """The unknowns that stand for where something settles, as far as that was shown."""
    waiting: set[int] = field(default_factory=set)
    """Those of which it was not shown yet that there is such a number."""

    def known(self, moment: bool) -> list[Claim]:
        """What is true at this `moment`, or only what is true at every one.

        What is said of a limit does not count before it was shown that there is one. Otherwise
        that could rest on what was assumed of it.
        """
        found = [*self.ever, *(self.now if moment else [])]
        if not self.waiting:
            return found
        return [claim for claim in found if not _mentions(claim.of, self.waiting)]

    @contextmanager
    def at(self, moment: bool) -> Iterator[None]:
        """Take for given what is true at this `moment`, or only what is true at every one."""
        before = _now.given[:]
        _now.given[:] = self.known(moment)
        try:
            yield
        finally:
            _now.given[:] = before

    links: list[Link | Assumption | Reached] = field(default_factory=list)
    later: bool = False
    """Whether the moment that we have come to is a later one than the first."""
    by: tuple[Unknown, Unknown] | None = None
    """With `by`: the clock, and the deadline that each theorem that waits has to keep."""
    first: Claim | None = None
    """With `first`: the comparison whose first moment the goal is about."""
    given: list[Claim] = field(default_factory=list)
    """What is given, about what does not move: a deadline is shown from that alone."""
    held: list[Claim] | None = None
    """In a join of moments one after another (ADR 130): what the theorems that hold up to a
    first moment say, which is so up to it and at it, and of no later moment. No theorem is
    placed with it."""
    coming: bool = False
    """In the stretch of a first moment that comes: one theorem of it may wait, for a moment at
    which the formula is not below zero."""
    came: list[Claim] | None = None
    """The goal of that theorem, once it is followed. It is used for nothing but to show that the
    moment comes."""
    named: Placed | None = None
    """In `joined`, the theorem that `comes` names: it is that one that waits, and no other. In a
    part of an ending or a way, None: the one theorem of the stretch that waits."""

    helps: Sequence[Help] = ()
    """Steps such as `ends` (ADR 126), which give facts at the state at a moment."""
    caller: CodeType | None = None

    def need(self, claim: Claim, by: Placed, why: str, moment: bool = False) -> Proof:
        """Show what a theorem rests on, put in terms of this motion."""
        with self.at(moment):
            self._helped()
            return _need(_put_into(claim, by.by), why, self.helpers)

    def need_at_first(self, claim: Claim, zero: Claim, why: str) -> Proof:
        """Show a claim at the first moment, from what is true at every moment and from `zero`.

        What is true at the start alone is not taken: the first moment may be a later one.
        """
        with self.at(False):
            _now.given.append(zero)
            self._helped()
            return _need(claim, why, self.helpers)

    def need_when(self, claim: Claim, when: Sequence[Claim], why: str) -> Proof:
        """Show a claim at each moment from the one that we have come to at which all of `when` is
        so: from what is true at every one of them, and from `when`, as the checker asks.

        What is true at the start alone, or at the moment that we have come to alone, is not taken.
        Each claim of `when` has to have a value there, from what is so then.
        """
        with self.at(False):
            for _ in when:
                _use_if_defined(when)
            for one in when:
                if not _is_defined(one.of):
                    raise ChemError(
                        f"'{one}' in `when` may divide by zero, so say in `throughout` why not"
                    )
            self._helped()
            return _need(claim, why, self.helpers)

    def _helped(self) -> None:
        """What `ends` and the like say at the state, from what is known at this moment. One
        that does not fit there gives nothing: the claim may not need it."""
        assert self.caller is not None or not self.helps
        for one in self.helps:
            try:
                _now.given.extend(one.facts(self.caller))  # type: ignore[arg-type]
            except ChemError:
                continue


def joined(
    theorems: Sequence[object],
    rates: object,
    always: Sequence[object] = (),
    once: Sequence[object] = (),
    start: Sequence[object] = (),
    throughout: Sequence[object] = (),
    using: Sequence[object] = (),
    example: Sequence[object] = (),
    by: object = None,
    first: object = None,
    meets: Sequence[object] = (),
    after: bool = False,
    then: Sequence[object] = (),
    comes: object = None,
    up_to: Sequence[object] = (),
) -> bool:
    """Put theorems together to one about a motion, and check that each builds on those before it.

    `rates` says how the unknowns change, as in `lasts`. `theorems` are gone through in the order
    given. Each uses `show`, `lasts`, `happens`, `settles`, `settles_at`, `joined`, or `encloses`.
    Use `theorem.where([(x, r - a)])` to put formulas in for its unknowns. For each motion
    theorem, this shows that:

    - its unknowns change here as they do there, and what it takes as fixed is fixed here,
    - what it was given, and what it says is true at every moment, is true at every moment here,
    - what it needs at the start is true at the moment that we have come to.

    Then what it says is known from here on. After one that used `happens`, we have come to the
    moment at which its goal is met. What was true at each moment is still so, and what was
    only true at the moment before is forgotten.

    An `encloses` theorem may be the first link that waits. Its exact `goal` and its `always`
    claims are available at the certified end time. The `always` claims are not known after that
    instant. Put the enclosure before any link that waits. A `comes_back` theorem supplies its
    goal at the moment of return. A `tells` theorem supplies claims shared by every ending from
    the start onward, with exact rational constants in for its fixed unknowns.

    Numeric premises apply wherever their hypotheses hold. For `for_each_n`, show `given`,
    `each`, and `large` at the chosen values. For `repeats`, the claim is about the initial state.

    `always` is what is then to be shown for every moment from the last one on, and `once` for that
    moment itself. `start` is what is true at the start, and `throughout` at every moment. **Both
    are assumed, and not shown.** The evidence lists them, and nothing else that the theorems assume
    is left over. `using` holds claims that help, and `example` names one state in which all that is
    assumed is true.

    **Why that is enough.** Each theorem is about every motion that obeys its rates and meets what
    it assumes. From any moment on, this motion is one of those, so what the theorem says is true
    of it.

    After one that used `settles`, the unknown that it names for a limit stands for that number, and
    for nothing else. So it may not be in the rates, nor stand for where two things settle. What is
    assumed of it counts only from there on, so that no limit is there only because something was
    assumed of it. Then some state has to fit all that is assumed and shown, and `example` can name
    one. Only another unknown, with no bound of its own, can be put in for it.

    As with `happens`, the motion may end before the moment comes. The evidence says what it waits
    for.

    **By a deadline.** `by=(t, T)` says when the moment comes. `t` is a clock, an unknown whose
    rate is exactly 1, and `T` does not change. Each theorem that waits is a `hits` with a clock
    and a deadline, or a `joined` with `by`. Its clock is `t` itself, and its deadline is shown to
    be at most `T` from what is given. The goal gets `T - t >= 0` as its last claim. Then this
    says: if the motion is still going on at the moment `t` is `T`, there is a moment, at the start
    or later, at which all of `once` is true and `t` is at most `T`. That may be the moment at
    which `t` is `T`. `throughout` is taken, as always: the motion is cut where it first fails.

    **The first moment of something.** `first=g >= 0`, or `g == 0`, says that `once` is true at
    the first moment, at the start or later, at which `g >= 0`, if there is such a moment. No
    theorem may wait. `g` has to be at most 0 at the start, from `given`, `throughout`, and
    `start`, and to have a value at every moment, from `given` and `throughout`. A `lasts`, or a
    `joined` that waits for nothing, whose `throughout` is exactly `g <= 0` is taken without that
    being shown: it holds up to the first moment. The claims of `once` are shown from what is true
    at every moment and from `g == 0`, and not from `start`, as the moment may be a later one.
    `always` after it is so from that moment on: see moments one after another, below.

    If `rates` is a `tangent`, each derivative in the start begins where that derivative of the
    start is, and what the rates lean on without a rate of its own is fixed. The statement then
    says that at each moment the derivatives are those of the state at the same time after a start
    moved so, which the second checker shows again by differentiating the rates (ADR 125).

    **Numbers that a motion defines** (ADR 126) may be in `start`, `throughout`, `always` and
    `once`, not in `by` or `first`. `using` may hold `ends(...)` and `at_end(...)` at the state,
    which give each claim's proof what they say at that moment. No case can work such a number
    out, so `example` names the start and `meets` the theorems that show its claims there, as for
    `lasts`.

    **Moments one after another** (ADR 130). `after=True`, with `first`, says the first moment
    after the start at which `g >= 0`, and not at it: the "if" holds no sign at the start, and the
    claims of `once` may take for true that the change of `g` is not below zero there.
    `then=[moment(...), ...]` says later moments, each from the one before, and `always` is so
    from the last one on, as it is also after a first moment alone. With `then`, `theorems` is one
    list for each stretch: those up to the first moment, those up to each later one, and those for
    `always`, which begin at the last moment. In a stretch up to a first moment no theorem waits,
    and one that takes for true at every moment only that `g` is not above zero holds up to it.
    A moment that is by a deadline, or neither, is one that a theorem of its stretch waits for.
    `comes=theorem`, with `first`, says that the moment comes, unless the motion ends first: the
    theorem waits, from the moment before, for a moment at which `g` is not below zero (above
    it, with `after`), and is put last in the stretch of the moment. Nothing else of what it says
    is used. With `after`, `g` is shown to leave the level first: below zero at the moment before,
    or not above zero and falling. `up_to=[...]`, with `first`, says what is so at every moment
    from the start up to that moment, and at it: each claim is shown from what is so at every
    moment and from then on, what the theorems that hold up to it say, and that `g` is not above
    zero; not from `g == 0`, which is so at the moment alone.
    """
    return _joined(
        sys._getframe(1).f_code,
        theorems,
        rates,
        always,
        once,
        start,
        throughout,
        using,
        example,
        by=by,
        first=first,
        meets=meets,
        after=after,
        then=then,
        comes=comes,
        up_to=up_to,
    )


def _joined(
    caller: CodeType,
    theorems: Sequence[object],
    rates: object,
    always: Sequence[object],
    once: Sequence[object],
    start: Sequence[object],
    throughout: Sequence[object],
    using: Sequence[object],
    example: Sequence[object],
    *,
    by: object = None,
    first: object = None,
    meets: Sequence[object] = (),
    after: object = False,
    then: Sequence[object] = (),
    comes: object = None,
    up_to: Sequence[object] = (),
) -> bool:
    """Join a chain for the caller of either public proof word."""
    # Imported here: what puts moments one after another together builds on this module.
    from totum.motions.moments import _COMES_IN_JOINED, _checked_chain, _stretches, put_in_turn

    changing = _rates(rates)
    if not changing:
        raise ChemError("`joined` is about a motion; for numbers, use `show(..., using=[...])`")
    deadline, moment = _by_the_deadline(by, changing), _the_first(first)
    if deadline is not None and moment is not None:
        raise ChemError("say `by` or `first`, and not both")
    wanted, at_last = _as_claims(always, "always"), _as_claims(once, "once")
    until = _as_claims(up_to, "up_to")
    if not wanted and not at_last and not until:
        raise ChemError("say what follows from all of it, as in always=[x > 0]")
    told_chain = _chain_of(
        at_last, moment, after, deadline, then, bool(wanted), comes or False, until
    )
    chain = _checked_chain(told_chain, changing)
    if comes is True or any(at.comes and at.theorem is None for at in chain):
        raise ChemError(_COMES_IN_JOINED)
    stretches = _stretches(theorems, chain, "theorems", _placed)
    # The theorem that shows that a moment comes is the last of its stretch, and the one that waits.
    named: list[Placed | None] = []
    for stretch, at in zip(stretches, chain, strict=False):
        coming = _placed(at.theorem) if at.theorem is not None else None
        named.append(coming)
        if coming is not None:
            stretch.append(coming)
    chain = tuple(replace(at, theorem=None) for at in chain)
    placed = [one for stretch in stretches for one in stretch]
    if moment is not None and not chain and not at_last:
        raise ChemError("with `first`, say in `once` what is so at that moment")
    begun, nature = _as_claims(start, "start"), _as_claims(throughout, "throughout")
    turned = rates if isinstance(rates, Tangent) else None
    if turned is not None:
        # Each derivative in the start begins at its direction: that is what makes it one.
        begun = [*turned.starts(begun), *begun]
        turned.note()
    _choices_hold("joined", changing, nature)
    assume(
        [
            *(f"at the start: '{claim}'" for claim in begun),
            *(f"at every moment: '{claim}'" for claim in nature),
        ],
        caller,
    )
    for one in placed:
        use_theorem(one.of.name, one.of.evidence, caller, assumed=False)
    what = "all claims of `start` and `throughout`"
    listed = _listed(using, "using", "claims")
    helps = [one for one in listed if isinstance(one, Help)]
    with meeting(meets, caller):
        _ask_for_a_start([*begun, *nature], _as_claims(example, "example"), changing, what)
        helpers = _as_claims([one for one in listed if not isinstance(one, Help)], "using")
        if chain:
            shown, said = put_in_turn(
                stretches,
                changing,
                begun,
                nature,
                wanted,
                chain,
                helpers,
                _as_claims(example, "example"),
                held=turned.held(begun) if turned is not None else (),
                helps=helps,
                caller=caller,
                named=named,
            )
        else:
            shown, said = put_together(
                placed,
                changing,
                begun,
                nature,
                wanted,
                at_last,
                helpers,
                _as_claims(example, "example"),
                by=deadline,
                first=moment,
                held=turned.held(begun) if turned is not None else (),
                helps=helps,
                caller=caller,
            )
    if turned is not None:
        shown = _as_checked(replace(shown, in_start=turned.record()))
    assume(said, caller)
    settle(_as_limits(shown.limits))
    keep_shown(shown)
    return True


def _by_the_deadline(by: object, changing: Mapping[int, Unknown]) -> tuple[Unknown, Unknown] | None:
    """The clock and the deadline of `by`: one unknown whose rate is 1, and what does not change."""
    if by is None:
        return None
    if not isinstance(by, tuple) or len(by) != 2:
        raise ChemError("`by` takes a clock and a deadline, as in by=(t, T)")
    clock, deadline = by
    late = _formula(deadline)
    name = _alone(clock) if isinstance(clock, Unknown) else None
    if late is None or name is None:
        raise ChemError("in `by`, the clock is one unknown, and the deadline a formula or a number")
    ticks = changing.get(name.number)
    if ticks is None or ticks.below or dict(ticks.top) != {ONE: Fraction(1)}:
        raise ChemError(f"'{clock}' is a clock only if its rate is exactly 1")
    if ticks.dimension != _PLAIN:
        raise ChemError(f"the rate of the clock '{clock}' is a number without a unit")
    if _mentions(late, changing):
        raise ChemError(f"'{late}' changes with time, and the deadline has to be fixed")
    timer = _itself(name)
    if late.dimension != timer.dimension:
        raise ChemError(f"the deadline has to have the unit of the clock '{clock}'")
    return timer, late


def _the_first(first: object) -> Claim | None:
    """The comparison of `first`: with >= or ==, as the moments of one with > may have no first."""
    if first is None:
        return None
    if not isinstance(first, Claim):
        raise ChemError(f"`first` takes one comparison, as in first=x <= 0, and not {first!r}")
    if first.kind not in (">=", "=="):
        raise ChemError(
            f"'{first}' may have no first moment at which it is true: the moments at which "
            "something is above zero, or not zero, may come ever closer to one without it. Say >= "
            "or ==, as in first=x >= 0"
        )
    return first


def _alone_number(one: Unknown) -> int:
    name = _alone(one)
    assert name is not None
    return name.number


@dataclass(frozen=True)
class Assumed:
    """One part of what `goes` assumes of its motion, to be taken for true in a chain.

    `which` is the assumption and its part, by their places, and `each` what is put in for each
    number of its `for_each`. `goes` makes these, and only its chains take them.
    """

    which: tuple[int, int]
    once: tuple[Claim, ...]
    always: tuple[Claim, ...]
    each: Mapping[int, Unknown]


def put_together(
    placed: Sequence[Placed | Assumed],
    changing: dict[int, Unknown],
    begun: Sequence[Claim],
    nature: Sequence[Claim],
    wanted: Sequence[Claim],
    at_last: Sequence[Claim],
    helpers: list[Claim],
    example: list[Claim] | None = None,
    *,
    by: tuple[Unknown, Unknown] | None = None,
    first: Claim | None = None,
    held: Sequence[Unknown] = (),
    helps: Sequence[Help] = (),
    caller: CodeType | None = None,
    so: Sequence[Claim] = (),
    when: Sequence[Claim] = (),
) -> tuple[Shown, list[str]]:
    """What `joined` does once it has read what it was told: what is shown, and what that assumes.

    What is given now is given of the motion too. `tells` asks for this as well, for each answer of
    a method, and has no `example` then: what is known of the numbers by then may fit no start, if
    the method never gets there. Then what is shown is true of no motion, and harms nothing. It
    also has only the claims that the answer says, and not all that is known of their moment.
    `tells` gives no `by` and no `first`.

    A part of an ending or a way may have `so` with `when`: each claim of `so` is shown, last, at
    each moment from the one reached on at which all of `when` is so (`_Told.need_when`).
    """
    before, was_moving, was_held = _now.given[:], _now.moving, _now.held[:]
    fixed = [claim for claim in before if not _mentions(claim.of, changing)]
    _now.moving = was_moving | changing.keys()
    zero = None if first is None else Claim(first.of, "==")
    try:
        _now.given[:] = fixed
        _take(nature, "throughout")
        ever = _now.given[:]
        # Both are shown before any theorem is used, so that none of what they say is taken.
        value = None if first is None else _valued(first, changing, helpers)
        _take(begun, "start")
        sign = None if first is None else _starts_below(first, helpers)
        if example is not None and not _has_a_case(example):
            raise ChemError(
                "no state was found that meets all claims of `start` and `throughout`. If there is "
                "one, name it with example=[x == 2, ...]"
            )
        told = _Told(
            changing, ever, _now.given[len(ever) :], helpers, by=by, first=first, given=fixed
        )
        told.helps, told.caller = helps, caller
        # What has no rate in these has to be fixed: a deadline, and what may not jump.
        if by is not None:
            told.followed.append(by[1])
        if first is not None:
            told.followed.append(first.of)
        told.waiting = {
            _limit_here(number, one).number
            for one in placed
            if isinstance(one, Placed)
            for shown in one.of.shown
            if isinstance(shown, Shown)
            for number in shown.limits
        }
        for number in told.waiting:
            _ask_for_a_limit(number, changing)
        said = [claim for claim in [*begun, *nature, *fixed] if _mentions(claim.of, told.waiting)]
        for claim in begun:
            if any(claim is one for one in said):
                raise ChemError(
                    f"'{claim}' is about where something settles, so say it in `given` or "
                    "`throughout`. What is so at the start is forgotten by then"
                )
        waited: list[Claim] = []
        for one in placed:
            waited += _assume(told, one) if isinstance(one, Assumed) else _follow(told, one)
        if by is not None and not told.later:
            raise ChemError(
                "with `by`, a theorem has to wait for the moment, and say by when: a `hits` with a "
                "clock and a deadline, or a `joined` with `by`"
            )
        # What was reached by waiting is a goal too. It is known, so showing it again is quick.
        goal = [*told.now, *at_last] if told.later and example is not None else [*at_last]
        if by is not None:
            clock, late = by
            goal.append(Claim(late - clock, ">="))
        if told.later and not goal:
            raise ChemError(
                "that is shown only from a later moment on, and it has to be so from the start on"
            )
        if told.limits and said and example is not None:
            _ask_for_a_case(told, example)
        why = "it is what is to be shown"
        proofs = [told.need(claim, Placed(Usable()), why, False) for claim in wanted]
        if zero is None:
            proofs += [told.need(claim, Placed(Usable()), why, True) for claim in goal]
        else:
            assert sign is not None and value is not None
            proofs += [told.need_at_first(claim, zero, why) for claim in goal]
            proofs += [sign, value]
        proofs += [told.need_when(claim, when, why) for claim in so]
    finally:
        # What was taken as so here is so of this motion alone (`_take`).
        _now.given[:], _now.moving, _now.held[:] = before, was_moving, was_held

    # What was given is about every moment, and so is each bound that an unknown is `above`.
    seen = [claim.of for claim in (*begun, *nature, *wanted, *at_last, *fixed, *so, *when)]
    # `held` has the rates of a motion with derivatives in its start: what they lean on is fixed.
    still = _taken_as_fixed(changing, [*told.followed, *held], seen)
    if by is not None:
        clock, late = by
        goes_on = [f"the motion goes on until: '{Claim(clock - late, '==')}'"]
    elif first is not None:
        goes_on = [f"the motion goes on until: '{first}'"]
    else:
        goes_on = [f"the motion goes on until: '{claim}'" for claim in waited]
    unnamed = [name for name in still if name.number not in told.limits]
    shown = _about_motion(
        "joined",
        changing,
        still,
        fixed,
        start=begun,
        throughout=nature,
        always=wanted,
        goal=goal,
        # The first moment at which something is so may be a later one.
        at_once=not told.later and first is None,
        proofs=proofs,
        links=told.links,
        limits=told.limits,
        by=by,
        first=None if first is None or zero is None else (first, zero),
        so_when=when,
        so=so,
    )
    return shown, [*_said_of_fixed(unnamed), *goes_on, *_said_of_limits(told.limits)]


def _valued(first: Claim, changing: Mapping[int, Unknown], helpers: Sequence[Claim]) -> Proof:
    """That `g` has a value at every moment, from what is given and what is so at every moment.

    So it has no jump, and the moments at which `g >= 0` have a first one, if there are any. That
    `g` is not above zero is not taken: it has to hold at that moment, where `g` is zero. And no
    integral in `g` whose value is not known may move, as it may jump.
    """
    if not _is_defined(first.of):
        raise ChemError(
            f"'{first.of}' may have no value at a moment, so say in `throughout` why it has. The "
            f"moments at which '{first}' is true have a first one only if it has a value at each"
        )
    _refuse_moving_integrals(first.of, changing)
    why = "it has to have a value at every moment, also where it is not below zero"
    return _need(Claim(first.of * first.of, ">="), why, helpers)


def _starts_below(first: Claim, helpers: Sequence[Claim]) -> Proof:
    """That `-g >= 0` at the start, from what is given, at every moment, and at the start alone."""
    why = (
        f"the first moment at which '{first}' is true has to be one at which '{first.of}' comes to "
        "zero, so it is not above zero at the start"
    )
    return _need(Claim(-first.of, ">="), why, helpers)


def handed_over(first: object, second: object) -> bool:
    """Put two motions with different rates together: the second goes on from where the first ends.

        @theorem
        def a_stone_falls_into_a_pond():
            return handed_over(it_falls, it_sinks)

    `first` and `second` are theorems by name, each of which used `reaches`, one after the other
    and in the same order if they used it several times. The motion that they show is: follow
    the rates of the first, from its start, to its goal; then follow the rates of the second from
    the state that has been reached, to its goal. A law that changes at a moment, as at a surface
    or a jump in density, is two laws, and each is followed by `reaches` as it is.

    What the second takes for its `start`, and for `given`, has to follow from the first. Each
    claim has to follow from *one* claim of the first's `goal`, or of what the first is given or
    starts at about what does not move in it: it is a number more than a positive multiple of it,
    as `x > 3` follows from `x > 4` and `x >= 3`, and `x == 2` from `x == 2`, and from nothing else.
    Nothing is searched for or combined, so write the goal of the first as the second wants its
    start. A claim of what the second is given, about unknowns that the first has nothing to do
    with, is not shown, and stays assumed. The evidence lists it, and no longer lists what is shown.

    The result is a motion with no rates of its own, that has the start and the given of the first,
    and the goal of the second. It can be the `second` of another `handed_over`, but not the first,
    and it is not for `joined`.

    It does not say that the hand-over is at the first moment at which the goal of the first is
    met, as `reaches` does not say that either: that is for a law that changes where something
    crosses a mark, and only holds where the motion crosses it once. See `docs/specs/orbits.md`.
    """
    caller = sys._getframe(1).f_code
    one, two = _placed(first), _placed(second)
    if one.by or two.by:
        raise ChemError("`handed_over` takes theorems as they are, without `where`")
    wanted = [(one, _HANDED_FIRST), (two, _HANDED_SECOND)]
    parts = []
    for placed, allowed in wanted:
        _builds_on_none(placed.of.name, placed.of.shown, "handed_over")
        found = [item for item in placed.of.shown if isinstance(item, Shown)]
        bad = [item.rule for item in found if item.rule not in allowed]
        if not found or bad:
            raise ChemError(
                f"theorem '{placed.of.name}' shows {', '.join(bad) or 'nothing about a motion'}, "
                f"and `handed_over` takes {' or '.join(f'`{word}`' for word in allowed)} there"
            )
        parts.append(found)
    if len(parts[0]) != len(parts[1]):
        raise ChemError(
            f"theorem '{one.of.name}' followed {len(parts[0])} motions and theorem "
            f"'{two.of.name}' {len(parts[1])}. They are put together one by one, in order"
        )
    from totum.prover.witness.book import Book

    results = [
        _hand_over(a, b, one.of.name, two.of.name, number)
        for number, (a, b) in enumerate(zip(*parts, strict=True))
    ]
    book = Book()
    for shown, _ in results:
        number = book.number(shown)
        book.theorems.append({"name": "it", "file": "", "shows": [number]})
    problems = check(book.data()).problems
    if problems:
        raise ChemError(f"these two do not fit together: {problems[0]}")
    use_theorem(one.of.name, one.of.evidence, caller, assumed=False)
    use_theorem(two.of.name, two.of.evidence, caller, assumed=False)
    discharged: set[str] = set()
    fresh: list[str] = []
    for (_, discharge), (a, b) in zip(results, zip(*parts, strict=True), strict=True):
        discharged |= discharge
        names = [n for n in b.fixed if n not in a.fixed and n not in (a.rates or {})]
        fresh += _said_of_fixed(_names[n] for n in names)
    lines = [
        *one.of.evidence.assumed,
        *(line for line in two.of.evidence.assumed if line not in discharged),
    ]
    assume([*lines, *(line for line in fresh if line not in lines)], caller)
    for shown, _ in results:
        keep_shown(shown)
    return True


def _hand_over(a: Shown, b: Shown, first: str, second: str, number: int) -> tuple[Shown, set[str]]:
    """Two motions as one that is handed over, and the lines of the evidence that it shows."""
    where = f"theorems '{first}' and '{second}', motion {number + 1}"
    for shown in (a, b):
        if shown.throughout or shown.section is not None:
            raise ChemError(
                f"{where}: a motion that is taken for true at every moment is not taken"
            )
        for claim in (*shown.given, *shown.start, *shown.goal):
            if not _is_polynomial(claim.of):
                raise ChemError(f"{where}: '{claim}' is not of plain unknowns")
    moving = set(a.rates or {})
    facts = [*a.goal]
    facts += [c for c in (*a.given, *a.start) if not _mentions(c.of, moving)]
    known = {
        name.number for claim in (*a.given, *a.start, *a.goal) for name in _unknowns_in([claim.of])
    }
    known |= set(a.rates or {}) | set(a.fixed)
    carried: list[Claim] = []
    discharged: set[str] = set()
    for word, claims in (("start", b.start), ("given", b.given)):
        for claim in claims:
            if any(
                _follows_from_one((f.kind, dict(f.of.top)), (claim.kind, dict(claim.of.top)))
                for f in facts
            ):
                discharged.add(
                    f"at the start: '{claim}'" if word == "start" else f"given: '{claim}'"
                )
                continue
            about = {name.number for name in _unknowns_in([claim.of])}
            if word == "given" and not about & known:
                carried.append(claim)
                continue
            raise ChemError(
                f"{where}: the second motion needs '{claim}' "
                f"{'at its start' if word == 'start' else 'of what it is given'}, and "
                f"the first does not give that. It gives: "
                f"{'; '.join(f"'{f}'" for f in facts) or 'nothing'}. Make its goal say it, "
                "with one claim, as the second wants it"
            )
    shown = Shown(
        "handover",
        given=(*a.given, *carried),
        start=a.start,
        goal=b.goal,
        parts=(a, b),
    )
    return shown, discharged


def _is_polynomial(formula: Unknown) -> bool:
    """Whether a formula is sums and products of plain unknowns and exact numbers."""
    return not formula.below and all(
        _is_ordinary_name(_names[number]) for monomial in formula.top for number, _ in monomial
    )


def _limit_here(number: int, placed: Placed) -> _Name:
    """The unknown that stands here for a limit that a theorem speaks of."""
    value = placed.by.get(number)
    name = _names[number] if value is None else _alone(value)
    if name is None:
        raise ChemError(
            f"{_names[number].text} is the number at which something settles, and not any number, "
            f"so only another unknown can be put in for it, and not '{value}'"
        )
    return name


def _ask_for_a_limit(number: int, changing: Mapping[int, Unknown]) -> None:
    """An unknown that stands for a limit is one that nothing is known of by itself."""
    name = _names[number]
    if name.above is not None:
        raise ChemError(
            f"{name.text} is above {name.above} by its own bound, so it cannot stand for the "
            "number at which something settles"
        )
    if number in changing or any(_mentions(rate, {number}) for rate in changing.values()):
        raise ChemError(
            f"{name.text} stands for where something settles, so it cannot change, or be in the "
            "rates"
        )


def _ask_for_a_case(told: _Told, example: list[Claim]) -> None:
    """Some state has to meet what was assumed of the limits, with all that was shown of them.

    Before they were shown, nothing was known of them, so any assumption fitted. If it says that a
    limit is below the floor, anything would follow from it.
    """
    with told.at(True):
        if not _has_a_case(example):
            names = ", ".join(sorted(_names[x].text for x in told.limits))
            raise ChemError(
                f"no state was found in which what is assumed of {names} fits what was shown of "
                "where it settles. If there is one, name it with example=[x == 2, ...]"
            )


def _settled(told: _Told, placed: Placed, limits: Mapping[int, Unknown]) -> dict[int, Unknown]:
    """What the limits of a theorem stand for here. Each can be told from those before it."""
    found = dict(told.limits)
    for number, of in limits.items():
        name = _limit_here(number, placed)
        here = _replaced(of, placed.by, True)
        early = told.waiting - found.keys()
        if _mentions(here, early):
            raise ChemError(f"'{here}' has a limit in it that was not shown to be there before")
        known = found.get(name.number)
        if known is not None and _written_out((known - here).top):
            raise ChemError(
                f"{name.text} already stands for where '{known}' settles, so give another name to "
                f"where '{here}' does, as in theorem.where([({name.text}, unknown(...))])"
            )
        found[name.number] = here
    return found


def _placed(one: object) -> Placed:
    if isinstance(one, Usable):
        return Placed(one)
    if not isinstance(one, Placed):
        raise ChemError(f"`joined` takes theorems by name, without calling them, and not {one!r}")
    return one


def _take(claims: Sequence[Claim], word: str) -> None:
    """Take claims as given, each of which may divide by what another says is not zero.

    Each is so at the moments that it speaks of, so a number that a motion defines in it has a
    value then (ADR 126), as the second checker takes such a claim whole.
    """
    held = [
        claim
        for claim in claims
        if any(name.follow is not None for name in _all_names_in(*_parts_of(claim.of)))
    ]
    _now.held.extend(held)
    _now.given.extend(claim for claim in held if not any(claim is one for one in _now.given))
    for _ in claims:
        _use_if_defined(claims)
    for claim in claims:
        if not _is_defined(claim.of):
            raise ChemError(f"'{claim}' may divide by zero, so say in `{word}` why it does not")


_NOT_FACTS = {
    "whether": (
        "asks a question, which is not a fact to build on; use the theorem that shows its side"
    ),
    "there_is": "shows a claim at one point, which is not a fact about every case",
    "there_is_by": "shows that there are numbers for a claim, which is not a fact about every case",
    "refutes": "shows that a claim fails at one point, which is not a fact about every case",
}
"""Some statements that `joined` refuses to build on, with why. The second checker takes none."""

_JOINED_LINKS = (*_MOTIONS, "encloses", "comes_back", "tells")
"""The statements about a motion that `joined` builds on: those the second checker takes as links
(`_check_joined`). Beside them it takes only claims about numbers (`NUMBER_PREMISES`), and refuses
the rest, so that a new rule is not followed until it is said to be a fact about a motion."""


def _follow(told: _Told, placed: Placed) -> list[Claim]:
    """Add what one theorem says to what is known. Gives the goals that it waits for."""
    waited: list[Claim] = []

    def one(shown: Shown) -> list[Claim]:
        if shown.rule in NUMBER_PREMISES:
            return _about_numbers(told, placed, shown)
        if shown.rule == "lasts_for":
            raise ChemError(
                f"theorem '{placed.of.name}' says how long a motion lasts, which only a method's "
                "step builds on (`moves_on`); use `lasts` here"
            )
        if shown.rule == "goes":
            raise ChemError(
                f"theorem '{placed.of.name}' says how each motion goes for the rest of its life, "
                "and only another `goes` builds on that, with `either` or `either_fixed`"
            )
        if shown.rule in _NOT_FACTS:
            # Their `always` is not true in every case: it holds at one point, for some numbers,
            # fails at one, or is the claim of a question, which may be answered no.
            raise ChemError(f"it {_NOT_FACTS[shown.rule]}")
        if shown.rule == "periodic_orbit":
            raise ChemError("an existential return cannot be used for every start")
        if shown.rule not in _JOINED_LINKS:
            raise ChemError(
                f"it shows a statement of the rule '{shown.rule}', which is not a fact about every "
                "motion or every case; `joined` builds on claims about numbers and on "
                f"{', '.join(f'`{rule}`' for rule in _JOINED_LINKS)}"
            )
        if shown.first is not None:
            raise ChemError(
                f"theorem '{placed.of.name}' is about the first moment at which "
                f"'{shown.first[0]}', if there is one, and nothing builds on that: it may not come"
            )
        if shown.moments:
            raise ChemError(
                f"theorem '{placed.of.name}' says moments one after another, and nothing builds "
                "on that: a later one may not come"
            )
        moves = shown.rule == "encloses" or (bool(shown.goal) and not shown.at_once)
        # In the stretch of a first moment that comes, one theorem waits, and shows that it comes.
        named = told.named is None or placed is told.named
        coming = moves and told.coming and told.came is None and named
        if told.coming and told.named is not None and placed is told.named and not moves:
            raise ChemError(
                f"theorem '{placed.of.name}' does not wait: the link that shows that the moment "
                "comes waits for a later moment"
            )
        if moves and told.first is not None and not coming:
            if told.coming:
                raise ChemError(
                    f"theorem '{placed.of.name}' waits for a later moment, and with `first` none "
                    "may but the one that shows that the moment comes"
                )
            raise ChemError(
                f"theorem '{placed.of.name}' waits for a later moment, and with `first` none may: "
                "the first moment is the first from the start of this motion"
            )
        deadline = _by_its_deadline(told, placed, shown) if moves and told.by is not None else None
        if shown.rule == "encloses" and told.later:
            raise ChemError(
                f"theorem '{placed.of.name}' encloses a motion from its exact start, so put "
                "it before any theorem that waits for a later moment"
            )
        try:
            goal, always = _about_this_motion(told, placed, shown, deadline)
        except ChemError as error:
            raise ChemError(f"{error}{_why_so_early(told, placed, shown)}") from error
        last = told.links[-1]
        if coming and isinstance(last, Link):
            # What it says is of a moment that may be later than the first one: only its goal is
            # used, to show that the first one comes. The theorems after it begin where it began.
            told.came = goal
            told.links[-1] = replace(last, comes=True)
            return [*goal, *always]
        if told.held is not None and isinstance(last, Link) and last.first:
            # It is so up to the first moment and at it, and of no later one. What it says at its
            # own start, the moment reached, is not kept.
            told.held += always
            return [*goal, *always]
        if shown.rule == "encloses":
            told.now.clear()
            told.later = True
            waited.extend(goal)
            # `always` includes the certified endpoint, but says nothing after it. Keep these
            # claims only at this moment so a following theorem may use them in its start.
            told.now += [*goal, *always]
            return [*goal, *always]
        if shown.goal and not shown.at_once:
            told.now.clear()  # That was true at an earlier moment.
            told.later = True
            if shown.rule != "settles":  # That comes, however soon the motion ends.
                waited.extend(goal)
        told.now += goal
        told.ever += always
        return [*goal, *always]

    _builds_on_none(placed.of.name, placed.of.shown, "joined")
    about = [one for one in placed.of.shown if isinstance(one, Shown)]
    if not about:
        raise ChemError(
            f"theorem '{placed.of.name}' keeps nothing to build on; "
            "state what it shows with `show`, `lasts`, `happens`, or `settles`"
        )
    _all_that_fit(placed, about, one)
    return waited


def _assume(told: _Told, one: Assumed) -> list[Claim]:
    """Take for true a part of what `goes` assumes. Gives what it waits for, as `_follow` does.

    Its `always` is true at every moment, so from here on. With `once`, it is so for a motion
    that does not end first, from a moment at which `once` is true. While nothing has been waited
    for, that is where the chain goes on. Once it has, that moment may be an earlier one: the chain
    goes on from the later of the two, at which only `always` is known (`_assume` in
    `certificates/rules_joined.py`).
    """
    with told.at(False):
        for number, value in one.each.items():
            text = _names[number].text
            if _mentions(value, told.rates.keys() | told.waiting):
                raise ChemError(
                    f"{text} is put in as '{value}', which may change. An assumption is put in for "
                    "with what never changes: the fixed numbers and those of the way"
                )
            if not _is_defined(value):
                raise ChemError(f"{text} is put in as '{value}', which may have no value there")
        known = tuple(told.known(False))
        goal = [Claim(_replaced(claim.of, one.each), claim.kind) for claim in one.once]
        always = [Claim(_replaced(claim.of, one.each), claim.kind) for claim in one.always]
    told.links.append(Assumption(one.which, dict(one.each), known))
    waited: list[Claim] = []
    if goal and told.held is not None:
        raise ChemError(
            "with moments one after another, no theorem waits for what is assumed, so far: an "
            "assumed moment comes only unless the motion ends first, and a moment of the chain "
            "may come before it"
        )
    if goal:
        told.now.clear()
        if not told.later:
            told.now += goal
            told.later = True
            waited = goal
    told.ever += always
    return waited


def _why_so_early(told: _Told, placed: Placed, shown: Shown) -> str:
    """A hint, where a theorem needs something of a limit that was not shown to be there yet."""
    instead = {x for x, value in placed.by.items() if _mentions(value, told.waiting)}
    needs = [claim.of for claim in (*shown.given, *shown.start, *shown.throughout)]
    if not any(_mentions(one, told.waiting | instead) for one in needs):
        return ""
    names = ", ".join(sorted(_names[x].text for x in told.waiting))
    return (
        f". What is assumed of {names} counts only after a theorem that shows that there is such a "
        "number, so put one first that needs nothing of it"
    )


def _about_numbers(told: _Told, placed: Placed, shown: Shown) -> list[Claim]:
    """What a theorem about numbers says: of every moment if it can, and otherwise of this one."""
    why: ChemError | None = None
    for moment, known in ((False, told.ever), (True, told.now)):
        try:
            with told.at(moment):
                found = _fitted(placed, shown, told.helpers)
        except ChemError as error:
            why = error
            continue
        known += found
        return found
    assert why is not None
    raise why


def _method_initial_claims(shown: Shown) -> list[Claim]:
    """The claims that every ending gives from the start, in the motion's own unknowns."""
    allowed = (shown.rates or {}).keys() | shown.fixed
    endings: list[dict[object, Claim]] = []
    for ending in shown.endings:
        claims: dict[object, Claim] = {}
        for part in ending.parts:
            # With moments, `always` is so from the last of them on, and not from the start.
            if part.once or part.moments:
                continue
            for claim in part.always:
                if all(name.number in allowed for name in _unknowns_in([claim.of])):
                    key = (
                        claim.kind,
                        frozenset(claim.of.top.items()),
                        frozenset(claim.of.below.items()),
                    )
                    claims.setdefault(key, claim)
        endings.append(claims)
    first, *others = endings
    return [claim for key, claim in first.items() if all(key in other for other in others)]


def _ask_premises_here(placed: Placed, shown: Shown) -> None:
    """Each premise at every point of a theorem that this builds on is taken for true here too.

    Else what that theorem shows of the fields that meet it would be said here of every field.
    """
    for premise in shown.everywhere:
        if not _taken_here(premise):
            raise ChemError(
                f"'{placed.of.name}' takes for true what holds at every point, which is not taken "
                "here: put this claim in the same `everywhere` block"
            )
        inside = {
            name.number for one in premise.formulas() for name in _all_names_in(*_parts_of(one))
        }
        if inside & placed.by.keys():
            raise ChemError(
                f"'{placed.of.name}' takes for true what holds at every point, and the formulas "
                "put in would change it"
            )


def _about_this_motion(
    told: _Told, placed: Placed, shown: Shown, deadline: Proof | None = None
) -> tuple[list[Claim], list[Claim]]:
    """What a theorem about a motion says of this one: its goal, and what is true from then on.

    `deadline` is the proof that its deadline is not after that of a join with `by`.
    """
    if shown.rule == "periodic_orbit" or (
        shown.rule == "comes_back"
        and shown.back is not None
        and shown.back.rule == "periodic_orbit"
    ):
        raise ChemError("an existential return cannot be used for every start")
    _ask_premises_here(placed, shown)
    _check_placement(placed, shown)
    if any(jump.level is not None for jump in shown.events):
        raise ChemError(
            f"theorem '{placed.of.name}' is about a motion with an event that has to happen, and "
            "`joined` follows the motion without it"
        )
    rates = shown.rates or {}
    # What follows only at some moments, by `when`, is not of every moment.
    lasting: Sequence[Claim] = shown.always[: len(shown.start)] if shown.so_when else shown.always
    if shown.rule == "tells":
        lasting = _method_initial_claims(shown)
        if not lasting:
            raise ChemError("the method's endings have no common claim that holds from the start")
        if any(_number_alone(_in_place_of(_names[n], placed)) is None for n in shown.fixed):
            raise ChemError("put an exact fraction in for each fixed unknown of the method")
    claims = (*shown.given, *shown.start, *shown.throughout, *lasting, *shown.goal)
    inside = _unknowns_in([*rates.values(), *(claim.of for claim in claims)])
    names = {name.number: name for name in (*inside, *(_names[x] for x in (*rates, *shown.fixed)))}
    followed, changes = [], {}
    with told.at(False):
        # A number that a motion defines in a formula put in has a value by what `ends` says.
        told._helped()
        # What the placement is checked with, which the writer gives a link with no proof.
        known = tuple(_now.given)
        # What it takes as fixed may be `above` a number. It never used that of what moves.
        bounds = _check_formulas(placed, names.values(), bounded=shown.fixed)
        for number, name in names.items():
            if number in rates or number in shown.fixed:
                value = _in_place_of(name, placed)
                followed.append(value)
                here = value.change(told.rates, _field_partial=True)
                there = _replaced(rates[number], placed.by, True) if number in rates else here * 0
                if not _is_one_formula(here, there):
                    why = _why_the_rate(name, number in rates)
                    changes[number] = _need(_same(here, there, name), why, told.helpers)
    given = [told.need(claim, placed, "it was given") for claim in shown.given]
    every = "it is taken for true at every moment"
    # One that takes only `g <= 0` for true at every moment holds up to the first moment.
    cut = _is_cut(told, placed, shown)
    throughout = [] if cut else [told.need(claim, placed, every) for claim in shown.throughout]
    begins = "it has to be true when that begins"
    start = [told.need(claim, placed, begins, moment=True) for claim in shown.start]
    if shown.rule == "encloses":
        # The independent enclosure checker proves these at the exact endpoint; they need not
        # already follow from facts at the start of the trajectory.
        goal = [_put_into(claim, placed.by) for claim in shown.goal]
        always = [_put_into(claim, placed.by) for claim in shown.always]
    else:
        goal = _known_from_then_on(told, placed, shown.goal)
        always = _known_from_then_on(told, placed, lasting)
    with told.at(False):
        limits = _settled(told, placed, shown.limits)
    told.limits = limits
    told.waiting -= limits.keys()
    told.followed += followed  # Only now is it sure that it fits.
    told.links.append(
        Link(
            shown,
            placed.by,
            rates=changes,
            bounds=bounds,
            given=tuple(given),
            throughout=tuple(throughout),
            start=tuple(start),
            always=tuple(always),
            goal=tuple(goal),
            known=known,
            first=cut,
            deadline=deadline,
        )
    )
    return goal, always


def _is_cut(told: _Told, placed: Placed, shown: Shown) -> bool:
    """Whether a theorem takes for true at every moment only `g <= 0`, in a join with `first`.

    That is so up to the first moment at which `g >= 0`, and at it, so what the theorem says holds
    there too. It is a `lasts`, or a `joined` that waits for nothing: none in such a join waits.
    """
    if told.first is None or shown.rule not in ("lasts", "joined") or len(shown.throughout) != 1:
        return False
    [claim] = shown.throughout
    here = _replaced(claim.of, placed.by, True)
    return claim.kind == ">=" and _is_one_formula(here, -told.first.of)


def _deadline_of(shown: Shown) -> tuple[Unknown, Unknown] | None:
    """The clock and the deadline by which the moment of a theorem comes, if it says one."""
    if shown.rule == "hits":
        return shown.clocked
    return shown.by if shown.rule == "joined" else None


def _by_its_deadline(told: _Told, placed: Placed, shown: Shown) -> Proof:
    """That a theorem that waits does so by a deadline that is not after that of `by`.

    Its clock has to be the clock of `by` itself, and not that plus a number, nor another clock:
    then the two deadlines are on one clock. Its deadline does not change, and is shown from what
    is given alone to be at most that of `by`.
    """
    found = _deadline_of(shown)
    if found is None or told.by is None:
        raise ChemError(
            f"theorem '{placed.of.name}' waits for a moment and does not say by when, and with "
            "`by` each one that waits does: use `hits` with a clock and a deadline, or `joined` "
            "with `by`"
        )
    clock, late = told.by
    here = _replaced(found[0], placed.by, True)
    if not _is_one_formula(here, clock):
        raise ChemError(
            f"the clock of theorem '{placed.of.name}' is '{here}' here, and it has to be the "
            f"clock '{clock}' itself"
        )
    due = _replaced(found[1], placed.by, True)
    if _mentions(due, told.rates):
        raise ChemError(
            f"the deadline of theorem '{placed.of.name}' is '{due}' here, which changes with time"
        )
    before = _now.given[:]
    _now.given[:] = told.given
    try:
        why = f"the deadline of theorem '{placed.of.name}' has to be at most '{late}'"
        return _need(Claim(late - due, ">="), why, told.helpers)
    finally:
        _now.given[:] = before


def _in_place_of(name: _Name, placed: Placed) -> Unknown:
    return placed.by.get(name.number, _itself(name))


def _is_one_formula(here: Unknown, there: Unknown) -> bool:
    """Whether both are written in the same way, so that they are the same wherever they mean it.

    That needs no proof that they have a value. The theorem showed that where it used its rate.
    """
    return (
        here.dimension == there.dimension
        and dict(here.below) == dict(there.below)
        and dict(here.top) == dict(there.top)
    )


def _same(here: Unknown, there: Unknown, name: _Name) -> Claim:
    if _is_plain_zero(here) or _is_plain_zero(there) or here.dimension == there.dimension:
        return here == there
    raise ChemError(f"{name.text} changes at '{there}' there, which has another unit here")


def _why_the_rate(name: _Name, moves: bool) -> str:
    if moves:
        return f"{name.text} changes at that rate there"
    return f"{name.text} is taken as fixed there"


def _known_from_then_on(told: _Told, placed: Placed, claims: Sequence[Claim]) -> list[Claim]:
    """Claims put in terms of this motion. One may say why another has a value."""
    found: list[Claim] = []
    waiting = list(claims)
    with told.at(False):
        # A number that a motion defines in them has a value by what `ends` says (ADR 126).
        told._helped()
        while waiting:
            left, why = [], None
            for claim in waiting:
                try:
                    found.append(_put_into(claim, placed.by))
                    _now.given.append(found[-1])
                except ChemError as error:
                    left.append(claim)
                    why = error
            if why is not None and len(left) == len(waiting):
                raise why
            waiting = left
    return found
