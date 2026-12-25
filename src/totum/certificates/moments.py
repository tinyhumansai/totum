"""Moments one after another in a "joined": the stretches from each moment to the next (ADR 130).

A "joined" with `moments` says, moment by moment, what is so at each: the first from the start,
each later one from the one before. Its links are gone through in order, as for any "joined", and
a marker `{"moment": k, ...}` ends the stretch of moment k, with the proofs of what is so at it.
The links after the last marker begin at the last moment, and `proofs` shows `always` from there
on. `_check_links` in `rules_joined.py` goes through the links; `_Chain` holds what is known from
one stretch to the next and checks each marker.

What it keeps across the links, beside what `_check_links` keeps (`ever`, what is true from the
moment reached on, `now`, what is true at it, and `begun`, the start):

- `held`: what the links that hold up to a first moment say. It is so at every moment up to that
  moment and at it, and of no later one. No run of a link reads it, so nothing that is so from a
  moment on rests on it.
- `known`: what was known at the moment that the stretch begins at, before any link of it. The
  sign of a first moment is shown from that alone.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Sequence

from .atoms import _atoms_in
from .core import Claim, Json, Polynomial, _ask, _only
from .endings import _ask_the_chain
from .formulas import _change
from .polynomials import _add, _times, _weight
from .rules_cases import _check_fixed
from .statements import Moment, Statement
from .steps import Run
from .witnesses import _allow, _run, _shows
from .work import _Kept


class _Chain:
    """The moments of a "joined", and what is known as its links reach each in turn.

    **Why it is enough.** Take one motion that the statement speaks of, cut where a claim of
    `throughout` first fails. Let τ be the moment reached: the start, and then each moment as its
    marker is passed. Each stretch shows, if τ is defined, that all of `now` is so at τ and all of
    `ever` at every moment from τ on, as long as the motion goes on; and that the moment of the
    stretch, if it is defined, is as the words say.

    - **Links from τ.** A link is about every motion that obeys its rates and meets what it takes
      for true at every moment, from a state that meets its start. The rates do not name the time,
      so the rest of this motion from τ is one of those, and its start is shown at τ. So its claims
      hold from τ on. Nothing in `held` is used to show that a link fits, so nothing that holds
      from τ on rests on what holds only up to a first moment.
    - **A first moment, without `after`.** g has a value at every moment and no jump (the value
      proof, `_ask_held_still`), and `-g >= 0` at τ (the sign, from what was known at τ and from no
      link of the stretch). If g >= 0 at some moment at τ or later, the least such moment τ' is
      there, as those moments are closed, with g < 0 between and g = 0 at τ'. So g <= 0 on
      [τ, τ'], and a held link, which takes only that for true at every moment, is about this
      motion on [τ, τ']: its claims hold there. What is so at τ' is shown from what is so at every
      moment, `ever`, `held` and g == 0, and not from `now` or `begun`, which are of τ alone.
    - **A first moment with `after`.** τ' is the least moment after τ at which g >= 0, if there
      is one. Then g < 0 on (τ, τ'), so g <= 0 at τ and g = 0 at τ', by continuity. g has a
      derivative at τ', its change, which has a value there (the value proof asks its atoms) and
      is not below zero, as g came up to 0 from below. Each unknown of g and of its change has a
      rate or is fixed (`_check_fixed`), so that the change is the derivative. No sign is needed:
      if g > 0 at τ, there is no first moment after it, and the words say "if". The rest is as
      above.
    - **A moment that a link waits for, and one by a deadline,** are as for a "joined" with a
      goal, or with `by` (ADR 68, ADR 109), from τ: the links of the stretch may wait, the moment
      is the one that the last of them reaches, and what is so there is shown from `now`, `ever`
      and what is so at every moment. By a deadline, each link that waits has the clock of the
      moment and a deadline that is not after it, and its start at τ puts the clock before it.
    - **`always`** is shown from what holds at every moment and `ever`, which are so from the last
      moment on, and not from `held` or `now`. No link after the last marker waits.

    There is no limit, no `at_once` and no link that waits for an assumption, and `sure` is false:
    each later moment may not come. Nothing builds on such a statement (`_check_links`).
    """

    def __init__(self, s: Statement) -> None:
        """Ask what the statement has to be, and begin at the start."""
        _ask_the_chain(s)
        self.s = s
        self.reached = 0
        """How many moments have been reached: the number of the moment of this stretch."""
        self.held: list[Claim] = []
        self.waited = False
        """Whether a link of this stretch waits for a later moment."""
        self.followed: list[Polynomial] = []
        """The formulas of first moments, and their changes, and the deadlines: what has no rate
        in them has to be fixed."""
        self.known: tuple[list[Claim], list[Claim], list[Claim]] = (list(s.start), [], [])
        """What was known at the moment that this stretch begins at: `begun`, `ever` and `now`."""
        self.came: list[Claim] | None = None
        """The goal of the link of this stretch that is marked `comes`, once it is gone through."""

    @property
    def moment(self) -> Moment | None:
        """The moment of this stretch, or None after the last one."""
        moments = self.s.moments
        return moments[self.reached] if self.reached < len(moments) else None

    def cut(self) -> Polynomial | None:
        """With a first moment, `-g`, which a link that holds up to it is cut at."""
        moment = self.moment
        return None if moment is None or moment.first is None else _add({}, moment.first[1], -1)

    def tick(self) -> int | None:
        """With a moment by a deadline, its clock."""
        moment = self.moment
        if moment is None or moment.by is None:
            return None
        (clock,) = _atoms_in(moment.by[0])
        return clock

    def deadline(self) -> Polynomial | None:
        """With a moment by a deadline, the deadline."""
        moment = self.moment
        return None if moment is None or moment.by is None else moment.by[1]

    def comes(self, link: Json, moves: bool, other: Statement, advanced: bool) -> bool:
        """Whether a link is the one that shows that the first moment of this stretch comes.

        Only a moment with `comes` has it, and one only. It waits for its goal: it has one and is
        not `at_once`, and an enclosure begins only at the start. It does not also hold up to the
        moment, as what it says is of a moment that may be later than the first one.
        """
        if "comes" not in link:
            return False
        moment = self.moment
        _ask(link["comes"] is True, "a field of a link is there only when it is so")
        _ask(
            moment is not None and moment.comes,
            "a link shows that a moment comes only in the stretch of a moment that comes",
        )
        _ask(self.came is None, "one link shows that the moment comes")
        _ask(
            link.get("first", False) is False,
            "the link that shows that the moment comes waits for it, and holds up to nothing",
        )
        _ask(moves, "the link that shows that the moment comes waits for a later moment")
        _ask(
            other.rule != "encloses" or not advanced,
            "an enclosure has to start at the exact start of the joined motion",
        )
        return True

    def link(self, moves: bool) -> None:
        """A link of this stretch that does or does not wait. After the last moment none waits,
        as `always` is said from it on."""
        _ask(
            not moves or self.moment is not None,
            "after the last moment, no link waits: what follows is so from that moment on",
        )
        self.waited |= moves

    def marked(
        self,
        link: Json,
        before: Sequence[Statement],
        at: Callable[[Json, bool], Run],
        ever: list[Claim],
        now: list[Claim],
        kept: _Kept,
    ) -> list[Claim]:
        """The marker that ends this stretch: what is so at its moment, shown. Gives what is so
        at that moment, the new `now`. `begun` is empty from then on."""
        moment = self.moment
        number = link["moment"]
        _ask(
            moment is not None and type(number) is int and number == self.reached,
            "each moment is marked once, in order",
        )
        assert moment is not None
        if moment.first is None:
            reached = self._waited(link, moment, at, now)
        else:
            reached = self._first(link, moment, before, ever)
        self.reached += 1
        self.waited = False
        self.came = None
        self.known = ([], list(ever), list(reached))
        kept.add(sum(_weight(of) for _, of in reached))
        return reached

    def _waited(
        self, link: Json, moment: Moment, at: Callable[[Json, bool], Run], now: list[Claim]
    ) -> list[Claim]:
        """A moment that a link waits for, or one by a deadline: as for a "joined" with a goal.
        What is so at it is shown from what is so at the moment reached, as there."""
        _only(link, ("moment", "goal"), "a moment has a proof that is not read")
        _ask(
            self.waited, "a moment that is not the first of something is one that a link waits for"
        )
        if moment.by is not None:
            self.followed += moment.by
        proofs = link["goal"]
        _ask(
            isinstance(proofs, list) and len(proofs) == len(moment.goal),
            "each claim needs a proof",
        )
        for (kind, of), steps in zip(moment.goal, proofs, strict=True):
            _shows(at(steps, True), kind, of)
        return [*now, *moment.goal]

    def _first(
        self, link: Json, moment: Moment, before: Sequence[Statement], ever: list[Claim]
    ) -> list[Claim]:
        """The first moment of something: its sign at the moment reached (without `after`), that
        its formula has a value at every moment, that it comes (with `comes`), and what is so at
        it."""
        s = self.s
        assert moment.first is not None
        _, g = moment.first
        whole = [*s.given, *s.throughout]
        fields = ("moment", "value", "goal", *(() if moment.after else ("sign",)))
        fields += ("comes", *(("leaves",) if moment.after else ())) if moment.comes else ()
        fields += ("up_to",) if moment.up_to else ()
        _only(link, fields, "a moment has a proof that is not read")
        _ask(all(word in link for word in fields), "a first moment shows that it is one")
        _ask(not self.waited, "with `first`, no link waits: the moment is the first one")
        if not moment.after:
            # At the moment reached, from what was known then, and from no link of the stretch:
            # one that is cut where `g <= 0` stops being true could say `-g >= 0` itself.
            begun, known, at_it = self.known
            run = _run(s, link["sign"], before)
            _allow(run, [*whole, *begun], [*known, *at_it])
            _shows(run, ">=", _add({}, g, -1))
        needed: set[int] = set()
        change = _change(s.atoms, g, s.rates, needed) if moment.after else None
        valued = _atoms_in(g) | (needed | _atoms_in(change) if change is not None else set())
        run = _run(s, link["value"], before)
        _allow(run, whole)
        _shows(run, ">=", _times(g, g), valued)
        self.followed += [g, *([change] if change is not None else [])]
        if moment.comes:
            self._comes(link, moment, before, ever, change)
        # Up to the moment, g <= 0: what is so at every moment up to it is shown from that, and
        # from what is so from the moment reached on. Not from `now`, of that moment alone, nor
        # from g == 0, which is so only at the moment.
        proofs = link.get("up_to", [])
        _ask(
            isinstance(proofs, list) and len(proofs) == len(moment.up_to),
            "each claim needs a proof",
        )
        for (kind, of), steps in zip(moment.up_to, proofs, strict=True):
            run = _run(s, steps, before)
            _allow(run, [*whole, (">=", _add({}, g, -1))], [*ever, *self.held])
            _shows(run, kind, of)
        # At the moment, g == 0; with `after` it came up to 0 from below, so its change is not
        # below zero. What is so at every moment up to it is so there; what was so at the moment
        # reached alone is not.
        then: list[Claim] = [("==", g), *([(">=", change)] if change is not None else [])]
        proofs = link["goal"]
        _ask(
            isinstance(proofs, list) and len(proofs) == len(moment.goal),
            "each claim needs a proof",
        )
        for (kind, of), steps in zip(moment.goal, proofs, strict=True):
            run = _run(s, steps, before)
            _allow(run, [*whole, *then, *moment.up_to], [*ever, *self.held])
            _shows(run, kind, of)
        reached = [*moment.goal, *moment.up_to, *self.held, *then]
        self.held = []
        return reached

    def _comes(
        self,
        link: Json,
        moment: Moment,
        before: Sequence[Statement],
        ever: list[Claim],
        change: Polynomial | None,
    ) -> None:
        """That the first moment comes: from the goal of the link marked `comes`, what is so at
        every moment and `ever`, the formula is above zero (with `after`) or not below it at a
        moment at the one reached or later. With `after`, `leaves` shows that it is below zero for
        a while after the moment reached: it is, or it is not above zero and falls, from what was
        known there and from no link of the stretch."""
        s = self.s
        assert moment.first is not None
        _, g = moment.first
        whole = [*s.given, *s.throughout]
        _ask(
            self.came is not None,
            "a moment that comes is shown to come by the one link of its stretch marked `comes`",
        )
        assert self.came is not None
        run = _run(s, link["comes"], before)
        _allow(run, whole, [*ever, *self.came])
        _shows(run, ">" if moment.after else ">=", g)
        if change is None:
            return
        leaves = link["leaves"]
        below, falls = _add({}, g, -1), _add({}, change, -1)
        goals: dict[int, list[Claim]] = {1: [(">", below)], 2: [(">=", below), (">", falls)]}
        _ask(
            type(leaves) is list and len(leaves) in goals,
            "a first moment after another that comes leaves the formula below zero first",
        )
        begun, known, at_it = self.known
        for steps, (kind, of) in zip(leaves, goals[len(leaves)], strict=True):
            run = _run(s, steps, before)
            _allow(run, [*whole, *begun], [*known, *at_it])
            _shows(run, kind, of)

    def ended(
        self,
        data: Json,
        at: Callable[[Json, bool], Run],
        followed: Sequence[Polynomial],
    ) -> None:
        """Each moment was reached, and `always` is shown from the last one on, from what is so
        at every moment and `ever` alone."""
        s = self.s
        _ask(self.reached == len(s.moments), "each moment is marked once, in order")
        proofs = data["proofs"]
        _ask(len(proofs) == len(s.always), "each claim needs a proof")
        for (kind, of), steps in zip(s.always, proofs, strict=True):
            _shows(at(steps, False), kind, of)
        _check_fixed(s, *followed, *self.followed)
        s.sure = False
