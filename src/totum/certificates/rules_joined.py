"""The rule `joined`: statements about one motion, one after another.

Each link is a statement about a motion, put into this one by `Placed`, and the links say together
what is so from the moment that they reach on. A link may also take for true a part of what a
"goes" assumes (`_assume`). A "joined" may say what is so at a moment by a deadline
(`_ask_by_a_deadline`), at the first moment of something (`_ask_the_first`), or at moments one
after another (`moments._Chain`, ADR 130). The docstrings of `_check_joined` and of each part argue
for it.

What it follows of each link, and what it knows from one link to the next, is kept by its weight
while it works, and each pass that `_carried` makes is charged before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Sequence

from .atoms import _atoms_in
from .core import _MOTIONS, Claim, Json, Polynomial, _ask, _only
from .endings import _CHAIN_SO
from .follows import _ask_none_defined
from .formulas import _ask_held_still, _change, _unknowns, _unknowns_and_wholes, _vanishes
from .moments import _Chain
from .placed import Placed
from .polynomials import _add, _atom, _number, _polynomial, _put_atoms, _times, _weight
from .rules_cases import _check_fixed
from .statement_reader import _ASSUMED_LINK, _PARTS
from .statements import Statement
from .steps import Run
from .witnesses import _allow, _run, _shows
from .work import _TERM, _keeping, _Kept, _spend


def _claims_weight(claims: Sequence[Claim]) -> int:
    """What a list of claims weighs, as what a rule keeps of them."""
    return sum(_weight(of) for _, of in claims)


def _carried(s: Statement, followed: set[int]) -> bool:
    """Whether each unknown that moves here is sure to go on up to the goal of one link.

    `followed` holds target coordinates mapped directly from source coordinates with a rate.
    The source shows that those coordinates continue to the goal. On their common interval,
    the joined proof equates their rates, so uniqueness identifies their paths. Their ambient
    rates must be polynomials in moving or fixed coordinates: an equality of rates on their
    common domain does not rule out a division that loses its value before the source goal.

    Any other unknown here is carried if its rate is a polynomial of plain unknowns each of which
    is carried or fixed, and which has no atom of itself in it: no root, no division, no `exp`, no
    unknown that has no rate and is not fixed. It is then the integral of a continuous function
    of time, over a finite time, so it has a value up to the goal. The sums are closed in steps, so
    an unknown that leans on another that is not carried is not carried either, nor two that lean
    on each other.

    If one is left over, it may end the motion first, as `w' = w^2` from 1 does at the moment
    `w = 1 / (1 - t)` has no value. It is not shown here that it does not, and "no" is the safe
    answer: `w' = w` goes on for ever, and is still left over.
    """
    carried = followed & s.rates.keys()
    state_and_parameters = s.rates.keys() | s.fixed
    if any(not _atoms_in(s.rates[atom]) <= state_and_parameters for atom in carried):
        return False
    # An unknown is carried once each atom of its rate is carried or fixed. Carried and fixed are
    # unknowns, so a root or a division in the rate is never among them, and an unknown that is
    # not carried yet is not either: that keeps out its own rate, and two that lean on each other.
    # Each rate waits for what it leans on, and is carried once that is: the same set as passes
    # over all the rates until none is added, in one pass over what leans on what.
    waiting: dict[int, set[int]] = {}
    leaning: dict[int, list[int]] = {}
    ready: list[int] = []
    for atom, rate in s.rates.items():
        if atom in carried:
            continue
        left = _atoms_in(rate) - carried - s.fixed
        _spend(_TERM * (1 + len(left)))
        if left:
            waiting[atom] = left
            for one in left:
                leaning.setdefault(one, []).append(atom)
        else:
            ready.append(atom)
    while ready:
        atom = ready.pop()
        carried.add(atom)
        for other in leaning.get(atom, ()):
            _spend(_TERM)
            left = waiting[other]
            left.discard(atom)
            if not left:
                ready.append(other)
    return carried >= s.rates.keys()


def _common_starting_claims(s: Statement) -> list[Claim]:
    """What every ending of a method says from the start, without its chosen numbers."""
    common: list[Claim] = []
    names = s.fixed | s.rates.keys()
    for number, ending in enumerate(s.endings):
        here = [
            (kind, of)
            for part in ending.says
            # With moments, `always` is so from the last of them on, and not from the start.
            if not part.goal and not part.moments
            for kind, of in part.always
            if _unknowns(s.atoms, of) <= names
        ]
        if number == 0:
            for claim in here:
                _spend(len(common) * (_TERM + len(claim[1])))
                if claim not in common:
                    common.append(claim)
        else:
            _spend(sum(len(here) * (_TERM + len(of)) for _, of in common))
            common = [claim for claim in common if claim in here]
    return common


def _assumed_claims(s: Statement, link: Json) -> tuple[list[Claim], list[Claim]]:
    """What a link takes for true of one part of an assumption, with its numbers put in."""
    which = link["assumed"]
    _ask(bool(s.assumed), "only what says how a motion goes may assume how it goes")
    _ask(
        isinstance(which, list) and len(which) == 2 and all(type(n) is int for n in which),
        "there is no such assumption",
    )
    first, second = which
    _ask(0 <= first < len(s.assumed), "there is no such assumption")
    _ask(0 <= second < len(s.assumed[first].says), "there is no such assumption")
    part = s.assumed[first].says[second]
    each = {atom: _polynomial(of, len(s.atoms)) for atom, of in link["each"]}
    _ask(len(each) == len(link["each"]), "a number of an assumption is put in twice")
    _ask(each.keys() == part.each, "each number of an assumption needs a value")
    goal = [(kind, _put_atoms(of, each, keep=True)) for kind, of in part.goal]
    always = [(kind, _put_atoms(of, each, keep=True)) for kind, of in part.always]
    _ask(
        not _unknowns(s.atoms, *(of for _, of in [*goal, *always])) & part.each,
        "a number of an assumption is inside a formula that it cannot be put in for",
    )
    return goal, always


def _assume(
    s: Statement,
    link: Json,
    at: Callable[[Json, bool], Run],
    settled: dict[int, Polynomial],
    advanced: bool,
) -> tuple[list[Claim] | None, list[Claim]]:
    """A link that takes for true one part of what a "goes" assumes of its motion.

    Each number of its `for_each` is a formula of what never changes here, as far as it is known
    by then: what is fixed, the numbers of the way, those that the assumptions say there are, and
    limits that were shown to be there. `value` shows that it has a value. The part is so with
    those numbers, as it is with any.

    A part with only `always` is true at every moment, so from the moment reached on. Each claim
    is taken for true where all in it has a value, as for any other link. This adds nothing that
    `throughout` would not, as each fact that a joined uses is true of each part of a motion: it
    says the same of fewer motions.

    A part with `once` holds for each motion that does not end first: there is a moment at which
    all of `once` is so, and from which all of `always` is. Gives what is so at that moment, if the
    joined then goes on from there, or None, and then what is so from the moment reached on. It
    waits for that moment only while nothing has advanced: then the moment comes at the start or
    later, and what was known from the start on is still so. Once a link has waited for a later
    moment, the assumed moment may come before that one. The joined then goes on from the later
    of the two, at which `always` is still so, and what was so only at the moment reached is
    forgotten. For a motion that ends first, nothing that it adds is used: a joined that waits has
    a goal, and that is met by the motion ending first. One that says only `always` cannot wait
    (`_check_joined`).

    A part with `sure` is read as one without it, and nothing here looks at the flag. It says more
    of each motion that is spoken of, so what is shown of all that meet the part without it is true
    of all that meet it (ADR 133). A fact taken from the flag would need an argument of its own.
    """
    _only(link, _ASSUMED_LINK, "a link has a field that is not read")
    goal, always = _assumed_claims(s, link)
    early = s.limits.keys() - settled.keys()
    each = [_polynomial(of, len(s.atoms)) for _, of in link["each"]]
    _ask_none_defined(
        s.atoms,
        "a number of an assumption is a formula of what never changes, and not of a number that "
        "a motion defines, so far",
        *each,
    )
    _ask(
        _unknowns_and_wholes(s.atoms, *each) <= s.fixed - early,
        "a number of an assumption is put in for what may change",
    )
    run = at(link["value"], False)
    _ask(
        all(_atoms_in(of) <= run.exist for of in each),
        "a number of an assumption may have no value",
    )
    if not goal:
        return None, always
    return ([] if advanced else goal), always


def _check_joined(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Statements about this motion, one after another. See `joined`.

    `ever` holds what is true from the moment that has been reached on, and `now` what is true at
    that moment. What other statements say may have no value here until that is shown.

    `sure` is set at the end. The goal comes, and the motion does not end first, if each link that
    waits for a goal has that goal sure, there is nothing in `throughout`, and each such link
    carries each unknown that moves here (`_carried` says what that takes). Nothing is refused
    for it: only the words change.

    What is taken for true of a limit does not count until a statement has shown that there is one.
    `settled` holds those that are there, each for the formula that settles at it.

    A method only answers for rational starts. With constant rational parameters and its start
    shown, a claim that holds from the start in every ending is true from the current moment on.

    No link may be a statement with `first`: its moment may never come, and nothing here would
    say so. A statement with `by` may be a link, as what it says is more than "or the motion ends
    first". See `_ask_by_a_deadline` and `_ask_the_first` for what a "joined" with one has to be.

    A link may also take a part of what a "goes" assumes of its motion for true (`_assume`), but
    only in the joined that `_check_goes` makes for one of its ways: no other has `assumed`.

    The joined that shows one part of an ending or a way may have `so`, said at each moment at
    which all of `so_when` is so, from the moment reached on. Its proofs end with one for each
    claim of `so`, from what is given, what holds at every moment, `ever` and `so_when`: at each
    such moment all of that is so, and so is the claim. Not from `begun` or `now`, which are so at
    the start, or at the moment reached, alone. It never has `first`, whose moment says nothing of
    the moments after it.

    What it follows of each link, and what it knows from one link to the next, is kept by its
    weight while it works.
    """
    with _keeping() as kept:
        _check_links(s, data, before, kept)


def _check_links(s: Statement, data: Json, before: Sequence[Statement], kept: _Kept) -> None:
    """The links and the proofs of a "joined" (`_check_joined`), with what it holds from one link
    to the next kept in `kept`."""
    whole = [*s.given, *s.throughout]
    ever: list[Claim] = []
    begun: list[Claim] = list(s.start)
    now: list[Claim] = []
    followed: list[Polynomial] = []
    waits = False
    sure = True
    settled: dict[int, Polynomial] = {}
    advanced = False
    _ask(s.by is None or s.first is None, "a moment is by a deadline, or the first of something")
    tick = _ask_by_a_deadline(s) if s.by is not None else None
    cut = _ask_the_first(s) if s.first is not None else None
    # Moments one after another: each stretch has the clock or the formula of its own moment.
    chain = _Chain(s) if s.moments else None
    if chain is not None:
        # Its stretches end in proofs of what is so at each moment and from the last one on, and
        # in none of what is so at the moments of `when`, which `_say` would ask of it otherwise.
        _ask(not s.so and not s.so_when, _CHAIN_SO)
        tick, cut = chain.tick(), chain.cut()

    def at(steps: Json, moment: bool) -> Run:
        run = _run(s, steps, before)
        early = s.limits.keys() - settled.keys()
        taken = [*whole, *(begun if moment else [])]
        taken = [claim for claim in taken if not _unknowns(s.atoms, claim[1]) & early]
        _allow(run, taken, [*ever, *(now if moment else [])])
        return run

    for link in data["links"]:
        if chain is not None and isinstance(link, dict) and "moment" in link:
            # The end of a stretch: its moment is reached, as at a link that waits.
            now = chain.marked(link, before, at, ever, now, kept)
            begun, advanced = [], True
            tick, cut = chain.tick(), chain.cut()
            continue
        if "assumed" in link:
            reached, always = _assume(s, link, at, settled, advanced)
            kept.add(_claims_weight(always) + (_claims_weight(reached) if reached else 0))
            if reached is not None:
                # As far as a proof knows, with `sure` or without (ADR 133), an assumed moment
                # comes only unless the motion ends first, and has no deadline;
                # and the first moment of something may come before it. ADR 109 argues for links
                # that are theorems with a deadline, and for no link that waits with `first`.
                _ask(
                    cut is None and tick is None,
                    "with `by` or `first`, no link waits for what is assumed, so far",
                )
                _ask(
                    chain is None,
                    "with moments one after another, no link waits for what is assumed, so far",
                )
                begun, now = [], reached
                waits = advanced = True
                sure = False  # No proof says that it comes, unless the motion goes on for ever.
            ever += always
            continue
        _only(link, _PARTS["joined"][1] - _ASSUMED_LINK, "a link has a field that is not read")
        number = link["statement"]
        _ask(type(number) is int and 0 <= number < len(before), "no such statement yet")
        other = before[number]
        _ask(other.section is None, "an existential return cannot be used for every start")
        _ask(
            other.rule in (*_MOTIONS, "encloses", "comes_back", "tells"),
            "it is not about a motion",
        )
        _ask(
            other.first is None, "nothing builds on the first moment of something: it may not come"
        )
        _ask(
            not other.moments,
            "nothing builds on moments one after another: a later one may not come",
        )
        run = at(link["fits"], False)
        placed = Placed(run, other, link["into"])
        # What is put in is what the link means: the rates, claims and premises there are all put
        # in by it, and a fixed unknown there is fixed here. So a premise there, put in, is one of
        # the motion here, and has to be one of its premises.
        placed.ask_for_premises(s.everywhere)
        moves = other.rule == "encloses" or (bool(other.goal) and not other.at_once)
        # In a chain, the one link marked `comes` shows that a first moment comes, as it waits.
        comes = chain is not None and chain.comes(link, moves, other, advanced)
        _ask(chain is not None or "comes" not in link, "a link has a field that is not read")
        _ask(
            cut is None or not moves or comes,
            "with `first`, no link waits: the moment is the first one",
        )
        if chain is not None:
            chain.link(moves and not comes)
        if tick is not None and moves:
            due = chain.deadline() if chain is not None else None
            _ask_its_deadline(s, link, other, placed, before, tick, due)
        else:
            _ask("deadline" not in link, "a link has a field that is not read")
        held = link.get("first", False)
        _ask(
            type(held) is bool and (cut is not None or not held),
            "a link has a field that is not read",
        )
        # Its claims are of the motion with its events, which has to have them.
        _ask(other.must is None, "it is about a motion with an event that this one does not have")
        # What follows only at some moments is not of every moment.
        always = other.always[: len(other.start)] if other.so_when else other.always
        if other.rule == "tells":
            always = _common_starting_claims(other)
            _ask(bool(always), "the endings share no claim from the start")
            _ask(
                all(set(placed.put(_atom(atom))) <= {()} for atom in other.fixed),
                "the method needs exact rational constants",
            )
        changes = dict(link["changes"])
        following: set[int] = set()  # What this link follows as it is: see `_carried`.
        for atom in {*other.rates, *other.fixed}:
            value = placed.put(_atom(atom))
            kept.add(_weight(value))
            followed.append(value)
            if atom in other.rates:
                following |= {one for one in _atoms_in(value) if value == _atom(one)}
            needed: set[int] = set()
            change = _change(s.atoms, value, s.rates, needed)
            gap = _add(change, placed.put(other.rates.get(atom, {})), -1)
            _ask(needed | _atoms_in(gap) <= run.exist, "a rate may have no value")
            if not _vanishes(s.atoms, gap):
                kind, shown = run.fact(changes.get(atom, -1))
                _ask(kind == "==" and run.same(shown, gap), "something moves in another way")
        placed.ask_for(other.given, link["given"])
        if held:
            # It holds up to the first moment, and at it, where `g <= 0` is still true. Its claims
            # are known only then, which is all that this statement speaks of.
            _ask(
                other.rule in ("lasts", "joined")
                and len(other.throughout) == 1
                and other.throughout[0][0] == ">="
                and placed.put(other.throughout[0][1]) == cut
                and link["throughout"] == [],
                "a link that holds up to the first moment takes for true at every moment only "
                "that the formula is not above zero",
            )
        else:
            placed.ask_for(other.throughout, link["throughout"])
        placed.ask_for_bounds(link["bounds"])
        placed.ask_for(other.start, link["start"], at(link["begins"], True))
        says: dict[str, list[Claim]] = {}
        for word, claims in (("goal", other.goal), ("always", always)):
            says[word] = [(kind, _polynomial(of, len(s.atoms))) for kind, of in link[word]]
            kept.add(_claims_weight(says[word]))
            _ask(len(says[word]) == len(claims), "it says something else")
            for (kind, here), (known, of) in zip(says[word], claims, strict=True):
                _ask(kind == known and run.same(here, placed.put(of)), "it says something else")
        for atom, formula in other.limits.items():
            here, value = placed.put(formula), placed.put(_atom(atom))
            limit = max(_atoms_in(value), default=-1)
            _ask(value == _atom(limit) and limit in s.limits, "a limit is not any number")
            early = s.limits.keys() - settled.keys()
            _ask(not _unknowns(s.atoms, here) & early, "a limit is told from one that comes later")
            known = s.limits[limit]
            _ask(_atoms_in(known) <= run.exist, "what settles may have no value")
            _ask(run.same(here, known), "a limit is where something else settles")
            settled[limit] = known
        if comes and chain is not None:
            # What it says is of a moment that may be later than the first: only its goal is used,
            # to show that the moment comes. Later links still begin at the moment reached.
            chain.came = says["goal"]
            continue
        if other.rule == "encloses":
            _ask(not advanced, "an enclosure has to start at the exact start of the joined motion")
            # `always` is proved on the closed time interval, so it holds at the endpoint. It
            # cannot be carried past that point. The exact endpoint facts are available only to
            # the next link's start checks.
            begun, now = [], [*says["goal"], *says["always"]]
            waits = advanced = True
            sure = sure and other.sure and _carried(s, following)
            continue
        if other.goal and not other.at_once:
            begun, now, waits = [], [], True
            advanced = True
            # The motion gets to the moment that this waits for only if it gets to each of them,
            # and if each unknown here goes on as long: each link has to show that by itself.
            sure = sure and other.sure and _carried(s, following)
        if held and chain is not None:
            # It is so up to the first moment and at it, and of no later one: no link reads it.
            # What it says at its own start, at the moment reached, is not kept.
            chain.held += says["always"]
            continue
        now += says["goal"]
        ever += says["always"]
    if chain is not None:
        chain.ended(data, at, followed)
        return
    # If it does not say so, `always` would be read as true from the first moment on.
    _ask([*settled] == [*s.limits], "nothing shows that there is such a limit")
    later = bool(s.goal) and not s.at_once
    _ask(tick is None or waits, "a moment by a deadline is one that a link waits for")
    # The first moment of something may be a later one, and no link waits for it.
    _ask(
        waits == later or cut is not None,
        "it has to say what it waits for, and to wait for what it says",
    )
    proofs = data["proofs"]
    more = 2 if s.first is not None else 0
    _ask(bool(s.so) == bool(s.so_when), "`so` and `when` go together, and neither is empty")
    _ask(not s.so or s.first is None, "the first moment of something says what is so then")
    _ask(len(proofs) == len(s.always) + len(s.goal) + more + len(s.so), "each claim needs a proof")
    claims = [*s.always, *s.goal]
    for number, ((kind, wanted), steps) in enumerate(zip(claims, proofs, strict=False)):
        if s.first is None:
            run = at(steps, number >= len(s.always))
        else:
            # At the first moment, `g == 0`. What is so at every moment is so there. What is so at
            # the start alone, or at a moment that was reached, is not.
            run = _run(s, steps, before)
            _allow(run, [*whole, ("==", s.first[1])], ever)
        _shows(run, kind, wanted)
    if s.first is not None:
        _ask_where_it_starts(s, proofs[len(claims) :], before)
    # At each moment from the one reached on at which all of `so_when` is so: from what is so at
    # every moment, from then on, and at that moment by `so_when`. Not from what was so at the start
    # alone, or at the moment reached alone. Every limit has been shown to be there by now.
    for (kind, wanted), steps in zip(s.so, proofs[len(claims) + more :], strict=True):
        run = _run(s, steps, before)
        _allow(run, [*whole, *s.so_when], ever)
        _shows(run, kind, wanted)
    # What has no rate in a deadline, or in what may not jump, has to be fixed too.
    _check_fixed(s, *followed, *(s.by or ()), *([s.first[1]] if s.first is not None else []))
    # A claim at every moment may stop being true first, and the motion ends there. What is given
    # is about nothing that moves (`_check_fixed`), so it cannot. Nor can an unknown that no link
    # follows: `_carried` asks for each link. With `by` or `first`, the words say when it comes.
    s.sure = waits and sure and not s.throughout and s.by is None and s.first is None


def _ask_by_a_deadline(s: Statement) -> int:
    """What a "joined" with `by` has to be. Gives the clock.

    The clock is one unknown whose rate is 1, and the deadline is made of what does not move. The
    moment is a later one, nothing settles by then, and the last claim of `goal` is that the clock
    is not past the deadline. `_ask_its_deadline` asks the rest of each link that waits.

    **Why it is enough.** Take a motion that is still going on at the moment the clock is at the
    deadline T, cut where a claim of `throughout` first fails. Each link that waits begins at a
    moment of it, and what it takes for true at every moment is so there from then on. Its own
    deadline D is on the same clock, and not after T. Its start puts D still ahead: a "hits" has
    `level < 0`, `rise > 0`, and `level + rise (D - t) >= 0`, and a "joined" with `by` has the same
    from its first link that waits. So the motion is still going on at the moment the clock is at
    D, and then its moment comes, by D. At the moment of the last one, all of `goal` is
    shown, and that moment is not after T. Nothing asks that the motion goes on as long as each
    link: a link is about every motion that obeys its rates and meets what it takes for true at
    every moment, and this one does, for as long as it goes on. So `_carried` is not asked.
    """
    assert s.by is not None
    clock, deadline = s.by
    ticks = _atoms_in(clock)
    _ask(len(ticks) == 1 and clock == _atom(next(iter(ticks))), "a clock is one unknown")
    (tick,) = ticks
    _ask(s.rates.get(tick) == _number(1), "a clock has the rate 1")
    _ask(not _unknowns(s.atoms, deadline) & s.rates.keys(), "the deadline has to be fixed")
    _ask(not s.at_once and not s.limits, "a moment by a deadline is a later one, with no limit")
    left = _add(deadline, clock, -1)
    _ask(
        bool(s.goal)
        and s.goal[-1][0] == ">="
        and _vanishes(s.atoms, _add(s.goal[-1][1], left, -1)),
        "the last claim of a moment by a deadline is that the clock is not past it",
    )
    return tick


def _ask_its_deadline(
    s: Statement,
    link: Json,
    other: Statement,
    placed: Placed,
    before: Sequence[Statement],
    tick: int,
    due_here: Polynomial | None = None,
) -> None:
    """A link that waits, in a "joined" with `by`, does so by a deadline that is not after it.

    It is a first hit with a clock and a deadline, or a "joined" with `by`. Its clock is the clock
    here itself, so that both deadlines are on one clock: not the clock and a number, nor another
    clock. Its deadline is made of what does not move here, and the proof `deadline` shows from
    what is given alone that it is not after the deadline here. A happening, a reach, an
    enclosure, and what settles have no deadline, so they are refused.

    `due_here` is the deadline of the moment of a chain that the link waits for, if it is one
    (ADR 130); else it is that of `by`.
    """
    assert s.by is not None or due_here is not None
    deadline_here = s.by[1] if due_here is None and s.by is not None else due_here
    assert deadline_here is not None
    _ask(
        other.by is not None,
        "with `by`, a link that waits is a first hit with a clock and a deadline, or a join with "
        "`by`",
    )
    assert other.by is not None
    clock, deadline = other.by
    _ask(placed.put(clock) == _atom(tick), "the clock of a link that waits is the clock itself")
    due = placed.put(deadline)
    _ask(not _unknowns(s.atoms, due) & s.rates.keys(), "the deadline of a link has to be fixed")
    _ask("deadline" in link, "a link that waits by a deadline shows that it is not too late")
    run = _run(s, link["deadline"], before)
    _allow(run, s.given)
    _shows(run, ">=", _add(deadline_here, due, -1))


def _ask_the_first(s: Statement) -> Polynomial:
    """What a "joined" with `first` has to be. Gives `-g`, which is what a link may be cut at.

    `first` is `g >= 0` or `g == 0`: the moments at which `g > 0` may have no first one. It says
    something of that moment alone, so it has no `always`, and its moment is not the start, as
    with `at_once`. No link waits (`_check_joined`). `_ask_where_it_starts` asks the rest.

    **Why it is enough.** At the start `g <= 0`. If `g >= 0` at some moment of the motion, cut
    where a claim of `throughout` first fails, let t* be the first such moment: `g` has a value at
    every moment and no jump, so the moments at which it is not below zero are closed, and have a
    first one. Before t*, `g < 0`, and at t* `g == 0`, as `g` has no jump, and also if t* is the
    start. No link waits, so each begins at the start. One that takes for true at every moment only
    `g <= 0` is about the motion up to t*, which is one that it speaks of, so its claims hold at
    t*. Each other link speaks of the motion as long as what it takes for true holds, and what that
    rests on holds up to t* too. So all that is in `ever` is so at t*, and with `g == 0` and what is
    given the claims of `goal` are shown. What is so at the start alone is not taken.
    """
    assert s.first is not None
    kind, g = s.first
    _ask(kind in (">=", "=="), "the first moment is of a claim with >= or ==")
    _ask(not s.always and bool(s.goal), "the first moment of something says what is so then")
    _ask(not s.at_once and not s.limits, "the first moment of something may be a later one")
    return _add({}, g, -1)


def _ask_where_it_starts(s: Statement, proofs: Json, before: Sequence[Statement]) -> None:
    """With `first`: that `-g >= 0` at the start, and that `g` has a value and no jump.

    The first is shown from what is given, at every moment, and at the start, and from no link:
    one that is cut where `g <= 0` stops being true could say `-g >= 0` itself. The second is shown
    from what is given and at every moment, as for `hits`: it may not take `g <= 0` for true, as it
    has to hold where `g >= 0` first is. And no integral in `g` whose value is not known moves.
    """
    assert s.first is not None
    _, g = s.first
    sign, value = proofs
    run = _run(s, sign, before)
    _allow(run, [*s.given, *s.throughout, *s.start])
    _shows(run, ">=", _add({}, g, -1))
    run = _run(s, value, before)
    _allow(run, [*s.given, *s.throughout])
    _shows(run, ">=", _times(g, g), _atoms_in(g))
    _ask_held_still(s.atoms, s.rates, g)
