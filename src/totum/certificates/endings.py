"""Reading the endings of a statement, and the moments that it speaks of.

The endings are the answers of `tells`, and the ways and the assumptions of `goes`: each has the
numbers that it says there are, and the things that it says. A thing that an ending says may be so
at a moment by a deadline, at the first moment of something, or at moments one after another (ADR
130), and so may a "joined". Each is read here, and asked what it has to be, whatever its proof is:
the rules ask the rest as they check the proofs.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import re
from collections.abc import Sequence

from .atoms import Atom, _atoms_in
from .core import _KINDS, Claim, Json, Polynomial, _ask, _only
from .formulas import _ask_held_still, _reachable, _unknowns, _unknowns_and_wholes, _vanishes
from .polynomials import _add, _ask_unknowns, _atom, _number, _polynomial
from .statements import Ending, Moment, Says, Statement

_MOMENT = frozenset(("goal", "first", "after", "comes", "up_to", "by"))
"""The fields of one moment of a chain (ADR 130). Each is there only when it says something."""


_MOST_MOMENTS = 16
"""The most moments that a statement holds in all its parts, so that what a chain is checked
for stays a fixed number of proofs for each moment (ADR 130). No text needs more than five."""


def _read_moment(data: Json, n: int) -> tuple[tuple[Polynomial, Polynomial] | None, Claim | None]:
    """For "joined": the clock and the deadline of `by`, and the comparison of `first`, if any.

    `_check_joined` asks what each has to be. Here they are only read.
    """
    pair, claim = data.get("by"), data.get("first")
    by: tuple[Polynomial, Polynomial] | None = None
    first: Claim | None = None
    if pair is not None:
        _ask(isinstance(pair, list) and len(pair) == 2, "a deadline is a clock and a time")
        by = (_polynomial(pair[0], n), _polynomial(pair[1], n))
    if claim is not None:
        _ask(isinstance(claim, list) and len(claim) == 2, "the first moment is of one claim")
        _ask(claim[0] in _KINDS, "a claim is of no known kind")
        first = (claim[0], _polynomial(claim[1], n))
    return by, first


def _read_moments(found: Json, n: int) -> list[Moment]:
    """The moments of a chain, in order (ADR 130). What each has to be is asked once the
    statement is read (`_ask_its_moments`). A field is there only when it says something: one
    that is false or empty is refused, so that a statement has one way to be written."""
    _ask(
        isinstance(found, list) and 1 <= len(found) <= _MOST_MOMENTS,
        f"moments one after another are 1 to {_MOST_MOMENTS}",
    )
    moments = []
    for one in found:
        _ask(isinstance(one, dict), "a moment is written as its fields")
        _only(one, _MOMENT, "a moment has a field that is not read")
        _ask(isinstance(one.get("goal"), list), "a moment says what is so at it in `goal`")
        goal = [(kind, _polynomial(of, n)) for kind, of in one["goal"]]
        _ask(all(kind in _KINDS for kind, _ in goal), "a claim is of no known kind")
        _ask(
            all(one.get(word, True) is True for word in ("after", "comes")),
            "a field of a moment is there only when it is so",
        )
        _ask(
            all(one.get(word, True) is not None for word in ("by", "first")),
            "a field of a moment is there only when it is so",
        )
        up_to = one.get("up_to", [None])
        _ask(
            isinstance(up_to, list) and bool(up_to),
            "a field of a moment is there only when it is so",
        )
        up = [(kind, _polynomial(of, n)) for kind, of in one.get("up_to", [])]
        _ask(all(kind in _KINDS for kind, _ in up), "a claim is of no known kind")
        by, first = _read_moment(one, n)
        moments.append(Moment(goal, first, "after" in one, by, "comes" in one, up))
    return moments


_ENDING = re.compile(r"[A-Za-z][A-Za-z0-9]*( [A-Za-z0-9]+)*", re.ASCII)
"""The name of an ending: plain words. It is printed, so it has no sign, quote, or line break."""


_SURE_IN_A_WAY = (
    "a way of goes, or an ending of tells, says that a moment comes only unless the motion ends "
    "first, so far: `sure` is for what goes assumes"
)
_SURE_OF_NOTHING = "`sure` says that the moment of `once` comes: say in `once` what is so then"
"""Where `sure` is not taken (ADR 133). The prover says these words too."""


def _read_says(data: Json, atoms: Sequence[Atom]) -> tuple[set[int], list[Says]]:
    """The numbers that an ending says there are, and each thing that it says."""

    def claims(found: Json) -> list[Claim]:
        read = [(kind, _polynomial(of, len(atoms))) for kind, of in found]
        _ask(all(kind in _KINDS for kind, _ in read), "a claim is of no known kind")
        return read

    def names(found: Json) -> set[int]:
        _ask(isinstance(found, list), "the numbers that an ending speaks of are not a list")
        _ask_unknowns(atoms, found)
        _ask(len(set(found)) == len(found), "an ending names a number twice")
        return set(found)

    says = []
    for part in data["says"]:
        _only(
            part,
            ("each", "goal", "always", "by", "first", "moments", "so", "when", "sure"),
            "an ending has a field that is not read",
        )
        by, first = _read_moment(part, len(atoms))
        one = Says(names(part["each"]), claims(part["goal"]), claims(part["always"]), by, first)
        if "moments" in part:
            one.moments = _read_moments(part["moments"], len(atoms))
        if "so" in part or "when" in part:
            # Each is there with the other, and neither is empty: so a part has one file form.
            so, when = part.get("so"), part.get("when")
            _ask(
                isinstance(so, list) and isinstance(when, list) and bool(so) and bool(when),
                _SO_WHEN,
            )
            one.so, one.when = claims(so), claims(when)
            # As for `always`: that moment says nothing of the moments after it.
            _ask(first is None, "the first moment of something says what is so then")
            # Nor are they said after moments one after another: no joined shows them there.
            _ask(not one.moments, _CHAIN_SO)
        # Written only when it is true, as the fields of a moment are: so a part has one form.
        _ask(part.get("sure", True) is True, "a field of an ending is there only when it is so")
        one.sure = "sure" in part
        says.append(one)
    return names(data["some"]), says


_SO_WHEN = "`so` and `when` go together, and neither is empty"
"""Why a part with only one of `so` and `when`, or with an empty one, is refused."""


_CHAIN_SO = "with moments one after another, nothing is said at the moments of `when`, so far"
"""Why a part with both moments one after another and `so` is refused, by the checker and the
prover alike: the joined that shows a chain has no proof of what is so at those moments."""


def _read_endings(data: Json, atoms: Sequence[Atom]) -> list[Ending]:
    """What a method may answer, or the ways a motion may go, each with a name of its own."""
    _ask(isinstance(data, list) and bool(data), "there is no ending to tell")
    endings = []
    for one in data:
        _only(one, ("name", "some", "says"), "an ending has a field that is not read")
        name = one["name"]
        _ask(
            type(name) is str and len(name) <= 80 and _ENDING.fullmatch(name) is not None,
            "the name of an ending is plain words",
        )
        some, says = _read_says(one, atoms)
        _ask(not any(part.sure for part in says), _SURE_IN_A_WAY)
        endings.append(Ending(name, some, says))
    _ask(len({one.name.lower() for one in endings}) == len(endings), "two endings have one name")
    return endings


def _read_assumed(data: Json, atoms: Sequence[Atom], what: str = "an assumption") -> list[Ending]:
    """What "goes" assumes of each motion that it speaks of. An assumption has no name. `what`
    names such a part in the refusals: "what was before the start" for a part of the past
    (ADR 141), which is read the same way."""
    _ask(isinstance(data, list), "the assumptions are not a list")
    assumed = []
    for one in data:
        _only(one, ("some", "says"), f"{what} has a field that is not read")
        some, says = _read_says(one, atoms)
        # `_assume` has no argument for a moment by a deadline, or for the first one, yet.
        _ask(
            all(part.by is None and part.first is None for part in says),
            f"{what} has no deadline and no first moment, so far",
        )
        _ask(
            all(not part.moments for part in says),
            f"{what} has no moments one after another, so far",
        )
        # A link that takes an assumption for true gives its proofs what is so at every moment
        # from one on, and a claim said only at some moments is no such fact.
        _ask(
            all(not part.so for part in says),
            f"{what} says nothing only at the moments of `when`, so far",
        )
        assumed.append(Ending("", some, says))
    return assumed


def _read_past(data: Json, atoms: Sequence[Atom]) -> list[Ending]:
    """What "goes" says of the past of each motion that it speaks of (ADR 141), as the file's
    `before` writes it: parts of the motion from the start with each rate times minus one, each
    read as an assumption is, with the same refusals. Absent when it says nothing, so a file has
    one way to write a motion with no past."""
    _ask(
        isinstance(data, list) and bool(data),
        "nothing is said of what was before the start: leave `before` out",
    )
    return _read_assumed(data, atoms, "what was before the start")


def _ask_what_it_tells(s: Statement) -> None:
    """The words of "tells" have to mean something, whatever its method is.

    - Each unknown has one part: it moves, it is an exact number of the start, or it is a number
      that an ending speaks of. No other is in any formula.
    - What is given is about the exact numbers alone, so that it says for which starts the method
      has to work, and nothing of what then happens.
    - `start` has one claim `x == f` for each `x` that moves, with `f` made of the exact numbers.
      So the exact numbers say which state it is, and a method that has them has all of it.
    - Each ending says something, and each number that it speaks of is in what it says.
    """
    moving, exact = s.rates.keys(), s.fixed
    # The blocks of derivatives in the start that are said, which `_check_said_in_start` holds to
    # the goal, always and so of the endings (ADR 155).
    said = _said_blocks(s)
    _ask(bool(moving), "nothing moves")
    _ask(not (s.always or s.goal or s.throughout), "what a method tells is in its endings")
    _ask(_unknowns(s.atoms, *s.rates.values()) <= exact | moving, "a rate is not all of the start")
    given = _unknowns(s.atoms, *(of for _, of in s.given))
    _ask(given <= exact, "what is given is not about the exact numbers of the start alone")
    begins: set[int] = set()
    for kind, of in s.start:
        here = _atoms_in(of) & moving
        _ask(kind == "==" and len(here) == 1, "the start does not say where each unknown begins")
        [atom] = here
        alone = ((atom, 1),)
        rest = {monomial: number for monomial, number in of.items() if monomial != alone}
        _ask(
            alone in of and _unknowns(s.atoms, rest) <= exact,
            "the start does not say where each unknown begins",
        )
        _ask(atom not in begins, "an unknown begins twice")
        begins.add(atom)
    _ask(begins == set(moving), "an unknown that moves has no start")
    some = {atom for ending in s.endings for atom in ending.some}
    each = {atom for ending in s.endings for part in ending.says for atom in part.each}
    _ask(not (some | each) & (exact | moving), "an ending chooses a number that is not free")
    _ask(not some & each, "one unknown is both some number and any number")
    _ask(all(s.atoms[n].above is None for n in some | each), "a number of an ending has a bound")
    for ending in s.endings:
        _ask(bool(ending.says), "an ending says nothing")
        spoken: set[int] = set()
        for part in ending.says:
            _ask(
                bool(part.goal or part.always or part.moments or part.so), "an ending says nothing"
            )
            _ask_its_moment(s, part, ending.some | part.each)
            _ask_its_chain(s, part, ending.some | part.each)
            inside = _unknowns(s.atoms, *(of for _, of in _part_claims(part)))
            _ask(
                inside <= exact | moving | ending.some | part.each | said,
                "an ending has a free unknown",
            )
            _ask(part.each <= inside, "an ending chooses a number that it does not speak of")
            spoken |= inside
        _ask(ending.some <= spoken, "an ending chooses a number that it does not speak of")


def _said_blocks(s: Statement) -> set[int]:
    """The unknowns of the blocks of derivatives in the start that are said (ADR 155), or none."""
    found = s.in_start
    return set(found.derivatives()) if found is not None and found.said else set()


def _ask_how_it_goes(s: Statement) -> None:
    """The words of "goes" have to mean something, whatever its proof is.

    - Each unknown has one part: it moves, it is fixed, or it is a number that a way or an
      assumption speaks of. No other is in any formula.
    - What is given is about the fixed numbers alone. The start and what holds at every moment are
      about what moves and what is fixed.
    - Each way and each assumption says something, and each number that it speaks of is in what it
      says.
    - No number of an assumption is a number of a way, so no way speaks of one: what a way says is
      the same for each motion that meets the assumptions. Two assumptions have no `some` number in
      common, as each is there for its own assumption, and may be another number for another.
    - What is said of the past (ADR 141) counts as more assumptions here, for these numbers alone:
      a `some` of the past is a number of no other part, nor a `for_each` of one, and no way
      speaks of a number of the past. A `for_each` may be named again in a part of the past and
      one from the start on, as each part binds its own. Every reader that compares a past keeps
      it in a list of its own (`_ask_its_past`).
    """
    moving, fixed = s.rates.keys(), s.fixed
    # The blocks of derivatives in the start that are said, which `_check_said_in_start` holds to
    # the goal, always and so of the ways (ADR 155).
    said = _said_blocks(s)
    _ask(bool(moving), "nothing moves")
    _ask(not (s.always or s.goal), "what a motion does is in its ways")
    _ask(
        _unknowns_and_wholes(s.atoms, *s.rates.values()) <= fixed | moving,
        "a rate is not all of the start",
    )
    given = _unknowns_and_wholes(s.atoms, *(of for _, of in s.given))
    _ask(given <= fixed, "what is given is not about the fixed numbers alone")
    told = _unknowns_and_wholes(s.atoms, *(of for _, of in [*s.start, *s.throughout]))
    _ask(told <= fixed | moving, "the start, or what holds at every moment, has a free unknown")
    way_some = {atom for way in s.endings for atom in way.some}
    way_each = {atom for way in s.endings for part in way.says for atom in part.each}
    own_some = [atom for one in [*s.assumed, *s.past] for atom in one.some]
    own_each = {atom for one in [*s.assumed, *s.past] for part in one.says for atom in part.each}
    numbers = way_some | way_each | set(own_some) | own_each
    _ask(not numbers & (fixed | moving), "an ending chooses a number that is not free")
    _ask(not way_some & way_each, "one unknown is both some number and any number")
    _ask(
        len(set(own_some)) == len(own_some) and not set(own_some) & own_each,
        "two assumptions speak of one number",
    )
    _ask(
        not (set(own_some) | own_each) & (way_some | way_each),
        "an assumption and a way speak of one number",
    )
    _ask(
        all(s.atoms[n].above is None and s.atoms[n].below is None for n in numbers)
        and all(s.atoms[n].range is None for n in numbers),
        "a number of an ending has a bound",
    )
    for one in [*s.endings, *s.assumed, *s.past]:
        _ask(bool(one.says), "an ending says nothing")
        spoken: set[int] = set()
        for part in one.says:
            _ask(
                bool(part.goal or part.always or part.moments or part.so), "an ending says nothing"
            )
            _ask(bool(part.goal) or not part.sure, _SURE_OF_NOTHING)
            _ask_its_moment(s, part, one.some | part.each)
            _ask_its_chain(s, part, one.some | part.each)
            inside = _unknowns_and_wholes(s.atoms, *(of for _, of in _part_claims(part)))
            _ask(
                inside <= fixed | moving | one.some | part.each | said,
                "an ending has a free unknown",
            )
            _ask(part.each <= inside, "an ending chooses a number that it does not speak of")
            spoken |= inside
        _ask(one.some <= spoken, "an ending chooses a number that it does not speak of")
    if s.past:
        _ask_its_past(s)


def _ask_its_past(s: Statement) -> None:
    """What a "goes" with a past does not take, so far (ADR 141).

    No premise at every point, and no derivative in the start, which is read into `in_start`
    from `tangent` as from `in_start`: so this asks the statement, not the file. No event (ADR
    143), whose steps the past would have to undo. And no field in
    what is said of the past. Each reader of those would have to read the past too, and no text
    needs them. A number that a motion defines in the past is refused where ADR 126 asks it
    (`follows._without_held` leaves the past in), and in the rates as there.
    """
    _ask(not s.everywhere, "a motion with a past takes no premise at every point, so far")
    _ask(s.in_start is None, "a motion with a past has no derivatives in the start, so far")
    # The event is the first moment after the start at which its level is reached (ADR 143), and
    # no reader of the past says what the motion run back does there.
    _ask(
        not s.events,
        "a motion with a past has no event, so far: its event comes at the first moment after the "
        "start, and the past would need each of its steps undone",
    )
    said = [of for one in s.past for part in one.says for _, of in _part_claims(part)]
    _ask(
        all(s.atoms[atom].jet is None for atom in _reachable(s.atoms, *said)),
        "what was before the start names no field, so far",
    )


def _part_claims(part: Says) -> list[Claim]:
    """Every claim of one thing that an ending says, also of its moments: `goal`, `always`, `so`,
    `when`, the comparison of `first`, and of each moment of a chain what is so at it and up to
    it, and the comparison of its `first`. The deadline of a moment is the last claim of its goal.
    Each names only what moves, what is fixed, and the ending's own numbers, and the printed words
    name each: so a number of the ending that one of them names is one that the ending speaks of,
    as the prover's `Says.claims` counts it."""
    found = [*part.goal, *part.always, *part.so, *part.when]
    found += [part.first] if part.first is not None else []
    for one in part.moments:
        found += [*one.goal, *one.up_to, *([one.first] if one.first is not None else [])]
    return found


def _ask_its_moment(s: Statement, part: Says, own: set[int]) -> None:
    """What `by` and `first` of one thing that an ending says have to be, whatever its proof is.

    They are what `_ask_by_a_deadline` and `_ask_the_first` ask of a "joined" that is not about its
    proof: the clock is one unknown with the rate 1, the deadline is made of what never changes
    and of the ending's own numbers (`own`), and the last claim of `goal` is that the clock is not
    past it. `first` is `>=` or `==`, with a `goal` and no `always`, and its formula has no jump.
    The rest is asked of the "joined" that shows it (`_say`).
    """
    if part.by is None and part.first is None:
        return
    _ask(
        part.by is None or part.first is None,
        "a moment is by a deadline, or the first of something",
    )
    _ask(bool(part.goal), "the first moment of something says what is so then")
    if part.by is not None:
        clock, deadline = part.by
        ticks = _atoms_in(clock)
        _ask(len(ticks) == 1 and clock == _atom(next(iter(ticks))), "a clock is one unknown")
        (tick,) = ticks
        _ask(s.rates.get(tick) == _number(1), "a clock has the rate 1")
        _ask(
            _unknowns_and_wholes(s.atoms, deadline) <= s.fixed | own,
            "the deadline has to be fixed",
        )
        last = part.goal[-1]
        _ask(
            last[0] == ">=" and _vanishes(s.atoms, _add(last[1], _add(deadline, clock, -1), -1)),
            "the last claim of a moment by a deadline is that the clock is not past it",
        )
    else:
        assert part.first is not None
        kind, g = part.first
        _ask(kind in (">=", "=="), "the first moment is of a claim with >= or ==")
        _ask(not part.always, "the first moment of something says what is so then")
        _ask(
            _unknowns_and_wholes(s.atoms, g) <= s.fixed | s.rates.keys() | own,
            "an ending has a free unknown",
        )
        _ask_held_still(s.atoms, s.rates, g)


def _ask_its_chain(s: Statement, part: Says, own: set[int]) -> None:
    """What the moments of one thing that an ending says have to be, whatever its proof is (ADR
    130): with them, `goal`, `by` and `first` are empty, as each moment says what is so at it;
    and each moment is as `_ask_its_moments` asks, with the ending's own numbers (`own`)."""
    if not part.moments:
        return
    _ask(
        not part.goal and part.by is None and part.first is None,
        "with moments one after another, what is so at each is in its moment",
    )
    _ask_its_moments(s, part.moments, part.always, own)


def _ask_the_chain(s: Statement) -> None:
    """What a "joined" with moments has to be, whatever its proof is (ADR 130): no `goal`, `by`,
    `first`, `at_once` or limit of its own, as its moments say when, and each moment as
    `_ask_its_moments` asks. `_check_chain` asks this again of the "joined" that shows a part of
    an ending, which `_say` makes and no reader reads."""
    _ask(
        not s.goal and s.by is None and s.first is None and not s.at_once,
        "with moments one after another, what is so at each is in its moment",
    )
    _ask(not s.limits, "with moments one after another, nothing settles, so far")
    _ask_its_moments(s, s.moments, s.always, set())


def _ask_its_moments(
    s: Statement, moments: Sequence[Moment], always: Sequence[Claim], own: set[int]
) -> None:
    """What each moment of a chain has to be, whatever its proof is (ADR 130).

    - Each says something at it, and is by a deadline, the first of something, or a moment that
      a link waits for: a first moment may say something only up to it, in `up_to`. `after`,
      `comes` and `up_to` are only for the first of something.
    - By a deadline, as for a part (`_ask_its_moment`): the clock is one unknown with the rate 1,
      the deadline is made of what never changes and of the ending's own numbers (`own`), and the
      last claim of `goal` is that the clock is not past it.
    - The first of something: `g >= 0` or `g == 0`, made of what moves, what is fixed and `own`,
      and with no integral that may jump in it (`_ask_held_still`). With `after` or `comes`, `>=`
      only: from above zero, `g == 0` may first come from either side. With `after`, no field is in
      it, as in the level of an event (ADR 117): its change would need an argument of its own that
      it has no jump.
    - One way to write each statement: a single moment that says what `goal`, `by` and `first`
      say is written with them. That is one moment without `after`, `comes` and `up_to`, and
      with no `always` after it if it is the first of something.
    """
    _ask(
        1 <= len(moments) <= _MOST_MOMENTS,
        f"moments one after another are 1 to {_MOST_MOMENTS}",
    )
    for one in moments:
        _ask(
            one.by is None or one.first is None,
            "a moment is by a deadline, or the first of something",
        )
        _ask(
            bool(one.goal) or (one.first is not None and bool(one.up_to)),
            "a moment says what is so at it",
        )
        _ask(not one.after or one.first is not None, "`after` is for the first moment of something")
        _ask(not one.comes or one.first is not None, "`comes` is for the first moment of something")
        _ask(not one.up_to or one.first is not None, "`up_to` is for the first moment of something")
        if one.by is not None:
            clock, deadline = one.by
            ticks = _atoms_in(clock)
            _ask(len(ticks) == 1 and clock == _atom(next(iter(ticks))), "a clock is one unknown")
            (tick,) = ticks
            _ask(s.rates.get(tick) == _number(1), "a clock has the rate 1")
            _ask(
                _unknowns_and_wholes(s.atoms, deadline) <= s.fixed | own,
                "the deadline has to be fixed",
            )
            last = one.goal[-1]
            _ask(
                last[0] == ">="
                and _vanishes(s.atoms, _add(last[1], _add(deadline, clock, -1), -1)),
                "the last claim of a moment by a deadline is that the clock is not past it",
            )
        if one.first is not None:
            kind, g = one.first
            _ask(kind in (">=", "=="), "the first moment is of a claim with >= or ==")
            _ask(
                kind == ">=" or not (one.after or one.comes),
                "the first moment after another, or one that comes, is of a claim with >=: from "
                "above zero, one with == may first come from either side",
            )
            _ask(
                _unknowns_and_wholes(s.atoms, g) <= s.fixed | s.rates.keys() | own,
                "the first moment of something is of what moves, what is fixed, and the numbers "
                "of its ending",
            )
            _ask_held_still(s.atoms, s.rates, g)
            _ask(
                not one.after or all(s.atoms[atom].jet is None for atom in _reachable(s.atoms, g)),
                "a field is not in the formula of the first moment after another, as in the level "
                "of an event: its change would need its own argument that it has no jump",
            )
    alone = len(moments) == 1 and not (moments[0].after or moments[0].comes or moments[0].up_to)
    _ask(
        not alone or (moments[0].first is not None and bool(always)),
        "one moment of these kinds is written with `goal`, and `by` or `first`, and not as moments",
    )
