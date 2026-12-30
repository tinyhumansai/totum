"""`tells`: show that a method stops and that each answer is true when it is given.

`tells` takes a method written with the words of `methods.py` and checks it against a motion:
every start gets a place in the method, each question is answered by a theorem, each answer
holds, and what the method counts down by reaches zero. `_Going` carries what is needed on the
way through it. What has to be trusted is the prover, `joined`, and the rule in `tells`.
"""

import sys
from collections.abc import Iterable, Iterator, Mapping, Sequence, Set
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from types import CodeType

from totum.certificates.endings import _SURE_IN_A_WAY
from totum.certificates.rules_methods import _SAID_MATCHED
from totum.checking.evidence import assume, keep_shown, stating, use_theorem
from totum.errors import ChemError
from totum.motions.joins import (
    _by_the_deadline,
    _is_one_formula,
    _placed,
    put_together,
)
from totum.motions.methods import (
    Answered,
    Answers,
    Asked,
    Asks,
    Ending,
    GoesBy,
    GoesOn,
    Method,
    MovedOn,
    MovesOn,
    Place,
    Says,
    Step,
    Stepped,
    Went,
    WentBy,
    _ask_moments_in_all,
)
from totum.motions.moments import _checked_chain, _stretches, put_in_turn
from totum.prover import (
    Claim,
    Placed,
    Proof,
    Shown,
    Unknown,
    Usable,
    _alone,
    _as_claims,
    _ask_for_a_start,
    _choices_hold,
    _formula,
    _help_from,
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
    _pairs,
    _put_into,
    _rates,
    _replaced,
    _said_of_fixed,
    _unknowns_in,
    _wholes_in,
)
from totum.prover.core.placement import Help, _builds_on_none
from totum.prover.core.premises import _taken_here
from totum.prover.motions.tangents import (
    _as_checked,
    _in_the_start,
    _said_blocks,
    _said_directions,
)


@dataclass
class _Going:
    """What is needed on the way through a method."""

    changing: dict[int, Unknown]
    begun: list[Claim]
    endings: list[Ending]
    begins: dict[int, Unknown]
    keeps: list[Claim]
    count: tuple[Unknown, Unknown] | None
    known: set[int]
    """The unknowns that the method has: the exact numbers of the start, and what it keeps."""
    caller: CodeType
    waits: list[str]
    place: list[Claim] = field(default_factory=list)
    """Where the motion is at the method's own moment."""
    so_far: list[Claim] = field(default_factory=list)
    """What was so at every moment up to then."""
    tau: int | None = None

    def steps(self, node: Step, facts: list[Claim]) -> Place:
        """Go through a method from one place on, with what is known there."""
        if isinstance(node, Asks):
            return self._asked(node, facts)
        if isinstance(node, GoesOn):
            return self._went(node, facts)
        if isinstance(node, MovesOn):
            return self._moved(node, facts)
        if isinstance(node, GoesBy):
            return self._went_by(node, facts)
        return self._answered(node, facts)

    def _asked(self, node: Asks, facts: list[Claim]) -> Asked:
        what = f"it asks whether '{node.claim}'"
        self.has([node.claim.of], what)
        _ask_computable([node.claim.of], what)
        with _given(facts):
            if not _is_defined(node.claim.of):
                raise ChemError(
                    f"{what}, and that may divide by zero there. Ask first whether it would, or "
                    "say in `keeps` why it does not"
                )
            other = node.claim.opposite()
        yes = self.steps(node.yes, [*facts, node.claim])
        return Asked(tuple(facts), node.claim, yes, self.steps(node.no, [*facts, other]))

    def _went(self, node: GoesOn | MovesOn, facts: list[Claim]) -> Went:
        if isinstance(node, GoesOn) and self.tau is not None and self.tau in node.after:
            raise ChemError(
                f"{_names[self.tau].text} is the time of the method, so only `moves_on` changes it"
            )
        for number, value in node.after.items():
            name = _names[number]
            what = f"{name.text} becomes '{value}'"
            if number not in self.begins:
                raise ChemError(
                    f"{what}, and it is not a number that the method keeps in mind. Say in "
                    f"`begins` what it is at first, as in begins=[({name.text}, 0)]"
                )
            self.has([value], what)
            _ask_computable([value], what)
            _ask_unit(name, value)
        if self.count is None:
            raise ChemError(
                "a method that goes on has to stop some day. Say in `counts_down` what falls with "
                "each step, and in `by` how much at least, as in counts_down=n, by=1"
            )
        count, least = self.count
        with _given([*facts, *self.place]):
            known = self._with_help(node.using)
            for number, value in node.after.items():
                if not _is_defined(value):
                    raise ChemError(
                        f"{_names[number].text} may have no value after a step, as '{value}' may "
                        "divide by zero there"
                    )
            why = "each step has to keep it"
            kept = [
                _need(Claim(_replaced(one.of, node.after), one.kind), why) for one in self.keeps
            ]
            low = _need(Claim(count, ">="), "what counts down is not below zero")
            less = Claim(count - _replaced(count, node.after) - least, ">=")
            falls = _need(less, "what counts down has to fall by that much")
        if isinstance(node, MovesOn):
            return Went(tuple(known), node.after, tuple(kept), low, falls)
        # The motion is where it was, so the place and `so_far` follow from what they were.
        place = self._carried(self.place, [*facts, *self.place], node.after, "the place")
        so_far = self._carried(self.so_far, [*facts, *self.so_far], node.after, "so far")
        return Went(
            tuple(known),
            node.after,
            tuple(kept),
            low,
            falls,
            tuple(place),
            tuple(so_far),
            tuple([*facts, *self.place]),
            tuple([*facts, *self.so_far]),
        )

    def _carried(
        self, claims: Sequence[Claim], known: list[Claim], after: Mapping[int, Unknown], what: str
    ) -> list[Proof]:
        """That each claim follows from what is known, once the numbers are what `after` says."""
        found = []
        with _given(known):
            for claim in claims:
                new = Claim(_replaced(claim.of, after), claim.kind)
                found.append(_need(new, f"it is {what} after the step"))
        return found

    def _moved(self, node: MovesOn, facts: list[Claim]) -> MovedOn:
        """Follow the motion for a time, with the two theorems for it, to a new place."""
        if self.tau is None:
            raise ChemError(
                "a method that moves on says which of its numbers is its time, in `tau`"
            )
        tau = self.tau
        later = node.after.get(tau)
        if later is None or not _is_one_formula(later, _itself(_names[tau]) + node.by):
            raise ChemError(
                f"a step that moves on by '{node.by}' makes {_names[tau].text} "
                f"{_names[tau].text} + {node.by}"
            )
        self.has([node.by], f"it moves on by '{node.by}'")
        _ask_computable([node.by], f"it moves on by '{node.by}'")
        went = self._went(node, facts)
        here = [*facts, *self.place]
        stays, clock = self._stepped(node.stays, "lasts", node.by, facts, here, None)
        arrives, _ = self._stepped(node.arrives, "lasts_for", node.by, facts, here, clock)
        tick = _itself(_names[clock])
        arrived = [_put_into(claim, arrives.by) for claim in arrives.shown.goal]
        then = [*facts, *arrived, Claim(tick - node.by, "==")]
        place = self._carried(self.place, then, node.after, "the place")
        stayed = [_put_into(claim, stays.by) for claim in _at_every_moment(stays.shown)]
        before, during = [*facts, *self.so_far], [*facts, *stayed]
        old = self._carried(self.so_far, before, node.after, "so far, before the step")
        new = self._carried(self.so_far, during, node.after, "so far, while it moves on")
        whole = Went(went.known, node.after, went.keeps, went.count, went.falls, tuple(place))
        pairs = tuple(zip(old, new, strict=True))
        return MovedOn(
            whole, node.by, clock, stays, arrives, tuple(then), pairs, tuple(before), tuple(during)
        )

    def _stepped(
        self,
        theorem: object,
        rule: str,
        by: Unknown,
        facts: list[Claim],
        here: list[Claim],
        clock: int | None,
    ) -> tuple[Stepped, int]:
        """A theorem about every motion from the place, for the time `by`, put in here."""
        placed = _placed(theorem)
        name = placed.of.name
        found = [one for one in placed.of.shown if isinstance(one, Shown) and one.rule == rule]
        if len(found) != 1:
            word = "`lasts`" if rule == "lasts" else "`lasts_for`"
            raise ChemError(f"theorem '{name}' does not show one thing with {word}")
        [shown] = found
        rates = shown.rates or {}
        if shown.everywhere or any(rate.has_field for rate in rates.values()):
            raise ChemError(
                f"theorem '{name}' has a field in its rates, or takes for true what holds at every "
                "point, and a step that moves on takes neither yet"
            )

        def here_of(number: int) -> Unknown:
            return placed.by.get(number, _itself(_names[number]))

        ticks: list[_Name] = []
        moved: set[int] = set()
        for number, rate in rates.items():
            one = _alone(here_of(number))
            if one is None:
                raise ChemError(f"theorem '{name}' has to follow each unknown that moves as it is")
            if one.number in self.changing:
                moved.add(one.number)
                if not _is_one_formula(_replaced(rate, placed.by, True), self.changing[one.number]):
                    raise ChemError(
                        f"theorem '{name}' has {one.text} change in another way than here"
                    )
            else:
                ticks.append(one)
                if rate.below or dict(rate.top) != {(): 1}:
                    raise ChemError(
                        f"{one.text} is the clock of theorem '{name}', so its rate is 1"
                    )
        if moved != self.changing.keys() or len(ticks) != 1:
            raise ChemError(
                f"theorem '{name}' has to be about the same motion as here, with one clock "
                "beside it"
            )
        [tick] = ticks
        if clock is not None and tick.number != clock:
            raise ChemError(f"theorem '{name}' has another clock than the step that it goes with")
        spoken = {*self.known, *self.changing, *(n for e in self.endings for n in e.some)}
        spoken |= {n for e in self.endings for part in e.parts for n in part.for_each}
        if tick.number in spoken or not _is_ordinary_name(tick) or tick.above is not None:
            raise ChemError(
                f"{tick.text} is the clock of theorem '{name}', so it is an unknown of nothing else"
            )
        for other in shown.fixed:
            value = here_of(other)
            self.has([value], f"theorem '{name}' takes {_names[other].text} as fixed")
            if _names[other].above is not None and not _is_one_formula(
                value, _itself(_names[other])
            ):
                raise ChemError(
                    f"{_names[other].text} has a bound in theorem '{name}', so put nothing in "
                    "for it"
                )
        if rule == "lasts":
            left = [_put_into(claim, placed.by).of for claim in shown.throughout]
            if len(left) != 1 or not _is_one_formula(left[0], by - _itself(tick)):
                raise ChemError(
                    f"theorem '{name}' takes for true at every moment that {tick.text} <= {by}, "
                    "and nothing else"
                )
        else:
            assert shown.stretch is not None
            if not _is_one_formula(_replaced(shown.stretch.until, placed.by, True), by):
                raise ChemError(f"theorem '{name}' lasts for another time than {by}")
        use_theorem(name, placed.of.evidence, self.caller, assumed=False)
        with _given(here):
            given = [
                _need(_put_into(c, placed.by), f"theorem '{name}' was given it")
                for c in shown.given
            ]
        begun = [*here, Claim(_itself(tick), "==")]
        with _given(begun):
            start = [
                _need(_put_into(c, placed.by), f"theorem '{name}' starts from it")
                for c in shown.start
            ]
        stepped = Stepped(shown, placed.by, tuple(begun), tuple(given), tuple(start), tuple(facts))
        return stepped, tick.number

    def _went_by(self, node: GoesBy, facts: list[Claim]) -> WentBy:
        name = node.theorem.name
        _builds_on_none(name, node.theorem.shown, "goes_by")
        found = [one for one in node.theorem.shown if isinstance(one, Shown)]
        shown = next((one for one in found if one.rule == "tells"), None)
        if shown is None:
            raise ChemError(f"theorem '{name}' does not say that a method tells anything")
        # As `certificates/` asks by `_moves_alike` (ADR 155): its blocks have no rate.
        if shown.in_start is not None and shown.in_start.said:
            raise ChemError(_SAID_MATCHED)
        if not _is_one_motion(shown, self.changing, self.begun):
            raise ChemError(
                f"theorem '{name}' is about another motion, or another start. `goes_by` takes one "
                "with the same rates and the same `start`"
            )
        for one in shown.endings:
            if not any(_is_one_ending(one, other) for other in self.endings):
                raise ChemError(
                    f"theorem '{name}' may answer {one!r}, which is not in `endings` here"
                )
        if not all(_taken_here(one) for one in shown.everywhere):
            raise ChemError(
                f"theorem '{name}' takes for true what holds at every point, which is not taken "
                "here: put this claim in the same `everywhere` block"
            )
        use_theorem(name, node.theorem.evidence, self.caller, assumed=False)
        with _given(facts):
            known = self._with_help(node.using)
            given = [_need(claim, f"theorem '{name}' was given it") for claim in shown.given]
        return WentBy(tuple(known), shown, tuple(given))

    def _answered(self, node: Answers, facts: list[Claim]) -> Answered:
        which = next((n for n, one in enumerate(self.endings) if one is node.ending), None)
        if which is None:
            raise ChemError(f"the method answers {node.ending!r}, which is not in `endings`")
        what = f"for the answer '{node.ending.name}'"
        if node.some.keys() != set(node.ending.some):
            missing = [_names[n].text for n in node.ending.some if n not in node.some]
            more = [_names[n].text for n in node.some if n not in node.ending.some]
            raise ChemError(
                f"{what}, say in `some` which number each of these is: "
                f"{', '.join(missing or ['none'])}" + (f"; and not {', '.join(more)}" * bool(more))
            )
        named = []
        # `ends` and the like say what they say at the state, at each moment of the motion: they
        # help the proofs of what the ending says (ADR 126), and not those of the method.
        helps = [one for one in node.using if isinstance(one, Help)]
        with _given(facts):
            # What helps may say why a number of the ending has a value.
            known = self._with_help([one for one in node.using if not isinstance(one, Help)])
            for number, value in node.some.items():
                text = _names[number].text
                self.has([value], f"{what}, {text} is '{value}'")
                _ask_unit(_names[number], value)
                if not _is_defined(value):
                    raise ChemError(f"{what}, {text} is '{value}', which may have no value there")
                named.append(Claim(_itself(_names[number]) - value, "=="))
        parts = node.ending.parts
        nested = [isinstance(one, list | tuple) for one in node.because]
        # One part of moments one after another takes one list of theorems for each stretch, as
        # `joined` does, also with one moment; or, with one moment, one list, all before it.
        if len(parts) == 1 and parts[0].moments and len(nested) != 1:
            nested = [True]
            node = replace(node, because=(node.because,))
        if any(nested) and not (all(nested) and len(nested) == len(parts)):
            raise ChemError(
                f"{what}, give `because` a list of theorems for each of its {len(parts)} parts"
            )
        if len(parts) > 1 and not all(nested):
            raise ChemError(
                f"{what}, give `because` a list of theorems for each of its {len(parts)} parts"
            )
        each = node.because if any(nested) else (node.because,)
        _ask_from_later(node, what)
        start = self.place if node.later else self.begun
        shown = [
            self._part(part, why, [*known, *named], what, frozenset(node.some), start, helps)
            for part, why in zip(parts, each, strict=True)
        ]
        if not node.later:
            return Answered(tuple(known), which, node.some, tuple(named), tuple(shown))
        # What it says from the start on is so before the method's moment by `so_far`. With
        # moments, `always` is so from the last of them on, which is at the method's moment or
        # later: it needs nothing for before then, as the second checker asks.
        before_known = [*known, *named, *self.so_far]
        before = []
        with _given(before_known):
            for part in parts:
                why = f"{what}, it is so from the start on, so it has to follow from `so_far`"
                from_the_start = not part.once and not part.moments
                before.append(
                    tuple(_need(claim, why) for claim in part.always) if from_the_start else ()
                )
        return Answered(
            tuple(known),
            which,
            node.some,
            tuple(named),
            tuple(shown),
            True,
            tuple(before),
            tuple(before_known),
        )

    def _with_help(self, using: Sequence[object]) -> list[Claim]:
        """What is given now, with what helps, which is shown from that."""
        if _help_from(using, self.caller):
            raise ChemError("`using` takes claims and theorems here, and no formula by itself")
        return _now.given[:]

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
        """Show one thing that an ending says, from the theorems for it."""

        def placing(one: object) -> Placed:
            if not isinstance(one, Usable | Placed):
                raise ChemError(
                    f"{what}, `because` takes theorems by name, without calling them, and not "
                    f"{one!r}"
                )
            return _placed(one)

        try:
            chain = _checked_chain(part.moments, self.changing)
            stretches = _stretches(because, chain, "because", placing)
        except ChemError as error:
            raise ChemError(f"{what}: {error}") from error
        placed = [one for stretch in stretches for one in stretch]
        for one in placed:
            use_theorem(one.of.name, one.of.evidence, self.caller, assumed=False)
        with _given(facts):
            try:
                if chain:
                    shown, said = put_in_turn(
                        stretches,
                        self.changing,
                        start,
                        [],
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
                        [],
                        part.always,
                        part.once,
                        [],
                        by=_by_the_deadline(part.by, self.changing),
                        first=part.first,
                        so=part.so,
                        when=part.when,
                        helps=helps,
                        caller=self.caller,
                    )
            except ChemError as error:
                raise ChemError(f"{what}: {error}") from error
        taken = {_names[n].text for n in shown.limits if n in self.known}
        if taken:
            raise ChemError(
                f"{what}, {', '.join(sorted(taken))} stands for where something settles, so it "
                "cannot also be a number that the method has"
            )
        spoken = {*self.known, *part.for_each, *some, *shown.limits}
        loose = sorted(_names[n].text for n in shown.fixed if n not in spoken)
        if loose:
            raise ChemError(
                f"{what}, a theorem in `because` is about {', '.join(loose)}, of which neither the "
                f"ending nor the method speaks. Say which number it is, as in "
                f"theorem.where([({loose[0]}, 0)]), or leave that theorem out"
            )
        self.waits += [f"{what}, {one}" for one in said if one.startswith("the motion goes on")]
        return shown

    def has(self, formulas: Sequence[Unknown], what: str) -> None:
        """Refuse a formula with an unknown, or a whole number, that the method knows nothing of."""
        for one in [*_unknowns_in(formulas), *_wholes_in(formulas)]:
            if one.number not in self.known:
                why = (
                    "moves, and the method has only its start"
                    if one.number in self.changing
                    else "is no number that the method has"
                )
                raise ChemError(f"{what}, but {one.text} {why}")


def _is_one_claim(one: Claim, other: Claim) -> bool:
    return one is other or (one.kind == other.kind and _is_one_formula(one.of, other.of))


def _is_one_motion(shown: Shown, changing: Mapping[int, Unknown], begun: Sequence[Claim]) -> bool:
    """Whether a theorem is about this motion, from this start."""
    rates = shown.rates or {}
    return (
        rates.keys() == changing.keys()
        and all(_is_one_formula(rates[n], changing[n]) for n in changing)
        and all(any(_is_one_claim(one, other) for other in begun) for one in shown.start)
    )


def _ask_from_later(node: Answers, what: str) -> None:
    """An answer from later says no first moment of something, so far: it would be the first after
    the method's own moment, and one may have come before it, from the start. Nor anything at the
    moments of `when` alone: it would be shown from the method's moment on, and no proof from
    `so_far` is asked of it for the moments before."""
    firsts = [part.first for part in node.ending.parts]
    firsts += [one.first for part in node.ending.parts for one in part.moments]
    if node.later and any(first is not None for first in firsts):
        raise ChemError(
            f"{what}, an answer from later says no first moment of something, so far: it would "
            "be the first after the method's moment, and one may have come before it. Show it "
            "from the start"
        )
    if node.later and any(part.so for part in node.ending.parts):
        raise ChemError(
            f"{what}, an answer from later says nothing at the moments of `when` alone, so far: "
            "it would be shown from the method's moment on, and not of the moments before. Show "
            "it from the start"
        )


def _at_every_moment(shown: Shown) -> tuple[Claim, ...]:
    """What a `lasts` says at every moment: not what it says only at the moments of its `when`."""
    return shown.always[: len(shown.start)] if shown.so_when else shown.always


def _is_one_ending(one: Ending, other: Ending) -> bool:
    """Whether two endings have one name, and say the same in the same order."""
    if one is other:
        return True
    parts = [
        [
            (
                set(part.for_each),
                len(part.once),
                len(part.always),
                part.by is None,
                part.first is None,
                tuple(
                    (
                        (len(one.once), len(one.up_to)),
                        (one.first is None, one.after, one.comes, one.by is None),
                    )
                    for one in part.moments
                ),
                len(part.so),
                len(part.when),
                part.sure,
            )
            for part in ending.parts
        ]
        for ending in (one, other)
    ]
    if one.name != other.name or set(one.some) != set(other.some) or parts[0] != parts[1]:
        return False
    claims = [[c for part in e.parts for c in part.claims()] for e in (one, other)]
    return all(_is_one_claim(a, b) for a, b in zip(*claims, strict=True))


@contextmanager
def _given(facts: Iterable[Claim]) -> Iterator[None]:
    """Take these for given, and nothing else."""
    before = _now.given[:]
    _now.given[:] = list(facts)
    try:
        yield
    finally:
        _now.given[:] = before


def _ask_computable(formulas: Sequence[Unknown], what: str) -> None:
    """Refuse what cannot be worked out exactly with sums, products, and divisions.

    A whole number of the start can: it is a fraction that never changes.
    """
    for formula in formulas:
        parts = [formula.top, *(key.base for key in formula.below)]
        names = [_names[n] for part in parts for monomial in part for n, _ in monomial]
        for name in names:
            if not (_is_ordinary_name(name) or (name.whole and not name.whole_turn)):
                raise ChemError(
                    f"{what}, and a method cannot work out '{name.text}' exactly. It has only "
                    "sums, products, and divisions. Compare squares in place of a root"
                )


def _ask_unit(name: _Name, value: Unknown) -> None:
    if not _is_plain_zero(value) and value.dimension != name.dimension:
        raise ChemError(f"'{value}' has another unit than {name.text}")


def tells(
    rates: object,
    start: Sequence[object],
    endings: Sequence[object],
    method: object = None,
    begins: Sequence[object] = (),
    keeps: Sequence[object] = (),
    counts_down: object = None,
    by: object = None,
    example: Sequence[object] = (),
    place: Sequence[object] = (),
    so_far: Sequence[object] = (),
    tau: object = None,
) -> bool:
    """Show that one method tells how a motion ends, for every exact start.

    `rates` says how the unknowns change, as in `lasts`. `start` says where each of them begins,
    with one claim for each, as in `[r == a, v == u]`. Every unknown in `start`, in the rates, or
    given, that has no rate, is an exact number of the start: a fraction. `endings` holds each
    `ending` that the method may give as its answer. Then `method` is a tree:

        asks(u**2 * a >= 2 * g, answers(leaves, [it_gets_away]), answers(falls, [it_turns]))

    The method has only the exact numbers of the start, and what it keeps in mind. It can add,
    subtract, multiply, divide, and compare. `goes_on([(n, n - 1)])` changes what it keeps, and
    begins again at the top. `goes_by(theorem)` goes on as the method of another theorem does.
    `begins` says what each number that it keeps is at first. `keeps` holds
    claims that are so of them at first and after every step. `counts_down` is a formula that is
    never below zero where the method goes on, and falls by at least `by` each time. `by` is fixed,
    and above zero. `example` names one start, as it does for `given`.

    **What it shows.** There is one method, the same for every start of which all that is given is
    true. It always stops, and gives one of the endings, and what that ending says is true. What it
    says of a later moment is so unless the motion ends first, as for `happens`.

    **Why.** The method begins with fractions and makes only fractions, so each of its steps can be
    carried out exactly. What it keeps is so at first, and each step keeps it, so it is so at every
    step. What counts down cannot fall for ever, so the method gets to an answer. There, all that
    was given, kept, and answered on the way is true of its numbers, and the theorems in `because`
    show from that what the ending says. `certificates/` has the rule.

    What is given about what moves, or about what the method keeps, is not used.

    A motion chain can use a claim that holds from the start in every ending and is about the
    motion's own numbers. Put an exact rational constant in for each fixed unknown of the method.

    Inside `stated` it has no `method`, and nothing that a method keeps or counts: it says only that
    there is such a method, and shows nothing.

    **A method that follows the motion.** `place` holds claims about where the motion is at the
    method's own moment, made of what moves, the exact numbers, and what the method keeps, such as
    `x >= a1`. `so_far` holds claims of the same kind that were so at every moment up to then.
    `tau`, one of the numbers it keeps, is the time of that moment, and begins at 0. At first the
    moment is the start, so both are shown of it. `moves_on` follows the motion to a new place,
    and `answers(..., later=True)` shows an ending from the place. A proof about the numbers may
    take the place for true. A `goes_on` shows the place and `so_far` again with its new numbers.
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
    ways = [one for one in _listed(endings, "endings", "endings") if isinstance(one, Ending)]
    if not ways or len(ways) != len(list(endings)):
        raise ChemError("`endings` takes what `ending` makes, as in endings=[it_falls, it_leaves]")
    if len({one.name.lower() for one in ways}) != len(ways):
        raise ChemError("two endings have the same name")
    _ask_moments_in_all(ways)
    if any(part.sure for one in ways for part in one.parts):
        raise ChemError(_SURE_IN_A_WAY)
    following = bool(place or so_far) or tau is not None
    if open_why:
        if (
            method is not None
            or begins
            or keeps
            or counts_down is not None
            or by is not None
            or following
        ):
            raise ChemError(
                "a stated method has no method: give only the rates, `start`, `endings`, and an "
                "`example`, and show it later"
            )
    elif method is None:
        raise ChemError(
            "say how, in `method`, or state it without one inside `stated`, for others to show"
        )
    elif not isinstance(method, Asks | GoesOn | GoesBy | Answers):
        raise ChemError(
            f"a method is made of `asks`, `goes_on`, `goes_by`, and `answers`, and not {method!r}"
        )
    first = _pairs(begins, "begins")
    kept = _as_claims(keeps, "keeps")
    numbers = {n for one in ways for part in one.parts for n in part.for_each}
    named = {n for one in ways for n in one.some}
    _ask_for_one_part_each(changing, first, numbers, named)
    not_exact = {*changing, *first, *numbers, *named, *said}
    _choices_hold("tells", not_exact)
    fixed = [claim for claim in _now.given if not _mentions(claim.of, not_exact)]
    exact = _exact_numbers(changing, begun, ways, fixed, not_exact, said, _said_directions(tangent))
    _ask_for_one_start(changing, begun, not_exact)
    what = "all claims of `start`"
    _ask_for_a_start(begun, _as_claims(example, "example"), not_exact, what, checked_later=False)
    if open_why:
        assume(_said_of_fixed([_names[number] for number in sorted(exact)]), caller)
        keep_shown(
            _as_checked(
                Shown(
                    "tells",
                    given=tuple(fixed),
                    rates=dict(changing),
                    fixed=frozenset(exact),
                    start=tuple(begun),
                    endings=tuple(ways),
                    open=open_why,
                    in_start=tangent,
                )
            )
        )
        return True
    # Only a stated method is without one, and that has returned above.
    assert isinstance(method, Asks | GoesOn | GoesBy | Answers)
    count = _count(counts_down, by, first, exact)
    going = _Going(changing, begun, ways, first, kept, count, {*exact, *first}, caller, waits=[])
    for number, value in first.items():
        text = f"{_names[number].text} is '{value}' at first"
        for one in [*_unknowns_in([value]), *_wholes_in([value])]:
            if one.number not in exact:
                raise ChemError(f"{text}, but {one.text} is no exact number of the start")
        _ask_computable([value], text)
        _ask_unit(_names[number], value)
    going.has([claim.of for claim in kept], "the method keeps something in `keeps`")
    _where_it_is(going, place, so_far, tau)
    was_moving = _now.moving
    _now.moving = was_moving | not_exact
    try:
        with _given(fixed):
            for number, value in first.items():
                if not _is_defined(value):
                    raise ChemError(
                        f"{_names[number].text} may have no value at first, as '{value}' may "
                        "divide by zero"
                    )
            why = "the method keeps it, so it has to be so at first"
            begin = [_need(Claim(_replaced(one.of, first), one.kind), why) for one in kept]
            sure = None
            if count is not None:
                sure = _need(Claim(count[1], ">"), "`by` has to be above zero")
        placed_known = [*fixed, *begun]
        with _given(placed_known):
            why = "the method is there at first, so it has to be so of the start"
            placed = [
                _need(Claim(_replaced(one.of, first), one.kind), why)
                for one in [*going.place, *going.so_far]
            ]
        with _given([*fixed, *kept]):
            for claim in kept:
                if not _is_defined(claim.of):
                    raise ChemError(f"'{claim}' may divide by zero, so say in `keeps` why not")
        tree = going.steps(method, [*fixed, *kept])
    finally:
        _now.moving = was_moving
    names = [_names[number] for number in sorted(exact)]
    assume([*_said_of_fixed(names), *dict.fromkeys(going.waits)], caller)
    keep_shown(
        _as_checked(
            Shown(
                "tells",
                given=tuple(fixed),
                rates=dict(changing),
                fixed=frozenset(exact),
                start=tuple(begun),
                endings=tuple(ways),
                in_start=tangent,
                method=Method(
                    first,
                    tuple(kept),
                    tuple(begin),
                    count,
                    sure,
                    tree,
                    tuple(going.place),
                    tuple(going.so_far),
                    going.tau,
                    tuple(placed),
                    tuple(placed_known),
                ),
            )
        )
    )
    return True


def _where_it_is(
    going: _Going, place: Sequence[object], so_far: Sequence[object], tau: object
) -> None:
    """Read the place, `so_far`, and the time of a method that follows the motion."""
    going.place = _as_claims(place, "place")
    going.so_far = _as_claims(so_far, "so_far")
    for word, claims in (("place", going.place), ("so_far", going.so_far)):
        for claim in claims:
            for one in _unknowns_in([claim.of]):
                if one.number not in going.known and one.number not in going.changing:
                    raise ChemError(
                        f"'{claim}' in `{word}` speaks of {one.text}, which is neither a number "
                        "that the method has nor one that moves"
                    )
    if tau is None:
        return
    name = _alone(tau) if isinstance(tau, Unknown) else None
    if name is None or name.number not in going.begins:
        raise ChemError("`tau` is one of the numbers that the method keeps, as in tau=t0")
    if not _is_plain_zero(going.begins[name.number]):
        raise ChemError(f"{name.text} is the time of the method, so it begins at 0")
    going.tau = name.number


def _ask_for_one_part_each(
    changing: Mapping[int, Unknown],
    first: Mapping[int, Unknown],
    numbers: set[int],
    named: set[int],
) -> None:
    """No unknown may be two of these: what moves, what is kept, any number, or some number."""
    parts = (
        (set(changing), "it has a rate"),
        (set(first), "the method keeps it in mind"),
        (numbers, "it is any number in an ending"),
        (named, "it is some number in an ending"),
    )
    for n, (one, why) in enumerate(parts):
        for other, also in parts[n + 1 :]:
            for number in sorted(one & other):
                raise ChemError(f"{_names[number].text} cannot be both: {why}, and {also}")
    for number in sorted(first):
        name = _names[number]
        if not _is_ordinary_name(name) or name.above is not None:
            raise ChemError(
                f"{name.text} is kept in mind by the method, so it is an ordinary unknown with no "
                "bound. Say in `keeps` what is true of it"
            )


def _exact_numbers(
    changing: Mapping[int, Unknown],
    begun: Sequence[Claim],
    ways: Sequence[Ending],
    fixed: Sequence[Claim],
    not_exact: set[int],
    said: Set[int] = frozenset(),
    told: Sequence[Unknown] = (),
) -> set[int]:
    """The exact numbers of the start: every unknown that is spoken of and has no other part.

    A whole unknown is one too: a whole number is a fraction, and it never changes. The
    derivatives in the start that are said (`said`, ADR 155) have no rate and are no number of an
    ending. `told` holds other formulas that the statement speaks of: the directions of a said
    tangent, which no block start names.
    """
    spoken = [*changing.values(), *(claim.of for claim in (*begun, *fixed)), *told]
    spoken += [c.of for one in ways for part in one.parts for c in part.claims()]
    found = {one.number for one in _unknowns_in(spoken)} - not_exact
    for number in sorted(found):
        if not _is_ordinary_name(_names[number]):
            raise ChemError(f"{_names[number].text} is no plain unknown, so it is no exact number")
    found |= {one.number for one in _wholes_in(spoken)} - not_exact
    for one in ways:
        for part in one.parts:
            for claim in part.claims():
                for name in _unknowns_in([claim.of]):
                    free = name.number in not_exact and name.number not in (*changing, *said)
                    if free and name.number not in (*part.for_each, *one.some):
                        raise ChemError(
                            f"the ending '{one.name}' speaks of {name.text}, so put it in "
                            "`for_each` or in `some`"
                        )
    return found


def _ask_for_one_start(
    changing: Mapping[int, Unknown], begun: Sequence[Claim], not_exact: set[int]
) -> None:
    """`start` says exactly where each unknown begins, with one claim for each."""
    found: set[int] = set()
    for claim in begun:
        moves = [n for n in changing if ((n, 1),) in claim.of.top]
        rest = {m: c for m, c in claim.of.top.items() if m not in [((n, 1),) for n in moves]}
        others = Unknown(rest, {}, claim.of.dimension)
        one_of_them = claim.kind == "==" and len(moves) == 1 and not claim.of.below
        if not one_of_them or _mentions(others, not_exact) or moves[0] in found:
            raise ChemError(
                f"'{claim}' does not say where one unknown begins. `start` has one claim for each "
                "that moves, such as x == a, with a made of exact numbers of the start"
            )
        found.add(moves[0])
    for number in changing:
        if number not in found:
            raise ChemError(
                f"say in `start` where {_names[number].text} begins. A method has to have all of "
                "the start"
            )


def _count(
    counts_down: object, by: object, first: Mapping[int, Unknown], exact: set[int]
) -> tuple[Unknown, Unknown] | None:
    """What counts down, and by how much at least."""
    if counts_down is None and by is None:
        return None
    count, least = _formula(counts_down), _formula(by)
    if count is None or least is None:
        raise ChemError("`counts_down` and `by` go together, as in counts_down=n, by=1")
    for one in _unknowns_in([count]):
        if one.number not in exact and one.number not in first:
            raise ChemError(f"`counts_down` has {one.text} in it, which the method has not")
    for one in _unknowns_in([least]):
        if one.number not in exact:
            raise ChemError(
                f"`by` has {one.text} in it. How much a step counts down at least has to be the "
                "same at every step"
            )
    return count, least
