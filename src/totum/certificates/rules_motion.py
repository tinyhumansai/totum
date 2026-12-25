"""The rules about how something moves: `lasts`, `happens`, `hits`, `settles`, and more.

Each rule reads a motion as rates of atoms and a clock, and shows what it says about every start in
a range: that a claim lasts, that an event happens, that a value is first hit, that a motion
settles or repeats, that a root lies between two ends. The rates are polynomials, and every step
is checked by `Run`. `joined`, which joins statements about one motion, is in `rules_joined`.

What a rule holds across its proofs (the shares of `lasts`) is kept by its weight while the rule
works, and each claim that it compares with others, and each number of an integral over a cycle,
is charged before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from dataclasses import replace
from fractions import Fraction

from .atoms import _atoms_in
from .core import _KINDS, _OPPOSITE, Claim, Json, Polynomial, _ask, _only
from .follows import _ask_in_rates_alone
from .formulas import (
    _ask_held_still,
    _at,
    _change,
    _has_a_value,
    _is_smooth,
    _reachable,
    _unknowns,
    _unknowns_and_wholes,
    _vanishes,
)
from .placed import Placed
from .polynomials import (
    _add,
    _ask_unknowns,
    _atom,
    _number,
    _polynomial,
    _put_atoms,
    _times,
    _weight,
)
from .rules_cases import _check_fixed
from .statement_reader import _read_given_witness
from .statements import Statement
from .steps import Run
from .witnesses import _allow, _check_witness, _run, _shows
from .work import _TERM, _add_numbers, _divide_numbers, _keeping, _pass_work, _spend


def _check_lasts(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Two things, as in `lasts`, one more for each event, and that what is `>` keeps its value.

    1. While all of `start` that is `>` is true, each of the others does not fall.
    2. At the first moment at which one is only just true, if there is one, each that is `>` is
       still above zero. Either it follows from all of them with `>=`, or it changes in proportion
       to itself, as `_check_in_proportion` asks. Each may use those shown before it.
    3. If all of `start` is true just before an event, with all of its `when`, then all of `start`
       is true of what the event makes of the state.
    4. `values` has a proof for each claim of `start` that is `>`, in their order. It gives each
       atom of the claim a value, from `given`, `throughout`, and the claims with `>` before it,
       taken as true. One whose atoms have a value whatever is true needs no steps. And no integral
       in it whose value is not known moves, nor in a share.

    **Why 4 is needed.** Let T be the first moment at which a claim fails, or has no value. 2 shows
    them true at T. That says nothing of a moment later, unless each claim with `>` has a value
    then too, and changes without a jump: `1 + sqrt(-x^2) > 0` is true where x is 0, and has no
    value at any other x. By 4, the first claim with `>` has a value at every moment. Each atom has
    a value near T and is continuous there, as each kind is where it has one. So the claim is still
    above zero for a while after T. Then the next one has a value there, and so on. Then each with
    `>=` has a value just after T, and does not fall there, by 1. So all of them are true for a
    while after T, and there is no first moment at which one fails. No claim gives a value to itself
    or to one before it, so no two lean on each other. A claim with `>=` gives none, as it may hold
    at T only, as `-x^2 >= 0` does. The same holds from the start of each flight after an event.

    The rest of `always`, after `start`, follows at each moment from `start`, without its proofs.
    With `when`, it follows only at the moments at which all of `when` is true, and from it too.

    An event with `first` has to happen, at the first moment at which its level is not below
    zero: `_check_first` says what that adds. In each flight the level is then not above zero, so
    each proof about a flight may take that for true, as it takes `throughout`.
    """
    lasting = s.start
    strict = [claim for claim in lasting if claim[0] == ">"]
    weak = [claim for claim in lasting if claim[0] == ">="]
    first = bool(lasting) and s.always[: len(lasting)] == lasting
    _ask(not s.goal and first, "it has to be so at first")
    _ask(len(strict) + len(weak) == len(lasting), "only > and >= can last")
    follows = s.always[len(lasting) :]
    proofs = data["proofs"]
    _ask(len(proofs) == len(s.always), "each claim needs a proof")
    s.so_when = _claims_of(data.get("when", []), len(s.atoms), "`when`")
    _ask_in_rates_alone(s.atoms, *(of for _, of in s.so_when))
    _ask(not s.so_when or bool(follows), "`when` says when what follows is true, and nothing does")
    # Read here, after `_ask_wholes_fixed`: a whole number in it is fixed, as in what is said.
    _ask(
        all(
            s.atoms[atom].kind != "whole" or atom in s.fixed
            for atom in _reachable(s.atoms, *(of for _, of in s.so_when))
        ),
        "a whole number of a motion is fixed: it never changes",
    )
    events = data.get("events", [])
    listed = events if type(events) is list else []
    # The exact witness of an event meets what is given, what holds at every moment, the start and
    # when it happens (`_check_event`), and it cannot work such a number out (ADR 126).
    _ask(
        not listed
        or all(
            s.atoms[atom].kind != "follow"
            for atom in _reachable(s.atoms, *(of for _, of in [*s.start, *s.throughout]))
        ),
        "a number that a motion defines is not in the start, or in what holds at every moment, of "
        "a motion with events, so far",
    )
    musts = [event for event in listed if isinstance(event, dict) and "first" in event]
    _ask(not musts or len(listed) == 1, "an event that has to happen is the only one of a motion")
    if musts:
        s.must = _polynomial(musts[0]["first"], len(s.atoms))
        # A field in the level would need its own argument that the level has no jump.
        _ask(
            all(s.atoms[atom].jet is None for atom in _reachable(s.atoms, s.must)),
            "a field is not in what an event makes, or in when it happens, yet",
        )
        _ask_in_rates_alone(s.atoms, s.must)
        # Before any proof takes it for true: the level has no jump, and it has a change.
        _ask_held_still(s.atoms, s.rates, s.must)
        _change(s.atoms, s.must, s.rates, set())
    nature = [*s.throughout, *_in_flight(s)]
    always_so = [*s.given, *nature]
    for n, ((_, goal), steps) in enumerate(zip(weak, proofs[: len(weak)], strict=True)):
        run = _run(s, steps, before)
        _allow(run, [*always_so, *strict, *weak[:n]])
        needed: set[int] = set()
        _shows(run, ">=", _change(s.atoms, goal, s.rates, needed), needed)
    # At the first moment at which one fails, if there is one. Those that only last until then may
    # have no value at it, so that has to be shown.
    waiting = strict[:]
    just = [(">=", goal) for _, goal in strict]
    shown: list[Claim] = []
    shares: list[Polynomial] = []
    with _keeping() as kept:
        for steps in proofs[len(weak) : len(lasting)]:
            if isinstance(steps, dict):
                then = [*shown, *just, *weak]
                claim, share = _check_in_proportion(s, steps, before, then, nature)
                kept.add(_weight(share))
                shares.append(share)
            else:
                run = _run(s, steps, before)
                _allow(run, always_so, [*shown, *just, *weak])
                claim = run.last()
            # Each claim still waiting is compared with what the proof showed.
            _spend(len(waiting) * (_TERM + len(claim[1])))
            _ask(claim in waiting, "a proof shows something else")
            waiting.remove(claim)
            shown.append(claim)
        _ask(not waiting, "each claim needs a proof")
        _check_values(s, data, before, strict, nature)
        for (kind, goal), steps in zip(follows, proofs[len(lasting) :], strict=True):
            run = _run(s, steps, before)
            _allow(run, [*always_so, *lasting, *s.so_when])
            _shows(run, kind, goal)
        for index, event in enumerate(events):
            _check_event(s, event, before, nature, index)
        _check_fixed(s, *(goal for _, goal in lasting), *shares)


def _claims_of(data: Json, n: int, what: str) -> list[Claim]:
    """Claims as a file writes them, each of a known kind."""
    _ask(type(data) is list, f"{what} is a list of claims")
    found = []
    for one in data:
        _ask(
            type(one) is list and len(one) == 2 and one[0] in _KINDS, "a claim is of no known kind"
        )
        found.append((one[0], _polynomial(one[1], n)))
    return found


def _in_flight(s: Statement) -> list[Claim]:
    """What is true at every moment of a flight, beside `throughout`: the level of an event that
    has to happen is not above zero. See `_check_first`."""
    return [] if s.must is None else [(">=", _add({}, s.must, -1))]


def _check_values(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    strict: Sequence[Claim],
    nature: Sequence[Claim],
) -> None:
    """Each claim with `>` has a value at every moment at which those before it are true.

    See 4 in `_check_lasts`. A file without `values` has no steps for any of them. `nature` is
    what is true at every moment of a flight: `throughout`, and what `_in_flight` adds.
    """
    values = data.get("values", [[] for _ in strict])
    _ask(
        type(values) is list and len(values) == len(strict),
        "`values` has one proof for each claim with >",
    )
    always_so = [*s.given, *nature]
    for n, ((_, goal), steps) in enumerate(zip(strict, values, strict=True)):
        _ask_held_still(s.atoms, s.rates, goal)
        run = _run(s, steps, before)
        _allow(run, [*always_so, *strict[:n]])
        _ask(
            all(
                atom in run.exist or _has_a_value(s.atoms, atom, s.values)
                for atom in _atoms_in(goal)
            ),
            "`values` does not show that a claim with > has a value at every moment",
        )


def _check_in_proportion(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    then: Sequence[Claim],
    nature: Sequence[Claim],
) -> tuple[Claim, Polynomial]:
    """That `p > 0` lasts, as its change is at least g times p, with g the `share`. It gives both.

    - `rest`: while all of `start` is true, the change of p, less g times p, is not below zero.
    - `value`: g has a value where the claims of `start` are only just true. `then` is what may be
      taken for true there.

    Up to that moment, p times e to the minus the integral of g does not fall. And g has a value
    all the way and changes without a jump, so it is bounded, that integral is a number, and p is
    still above zero then. A g that has no value there, such as -1 / p, would let p reach 0, as for
    p' = -1. So would a g with an unknown in it that may be any number at each moment: p = (1 - t)^2
    has p' = -d p for d = 2 / (1 - t). So `_check_lasts` asks that each in g has a rate or is fixed.
    And so would an integral in g whose value is not known, and that moves: it may jump, and grow
    without bound. That p itself has a value at that moment, and just after it, is asked by 4 in
    `_check_lasts`, as for any claim with `>`. `nature` is what is true at every moment of a flight.
    """
    _ask(type(data.get("lasts")) is list and len(data["lasts"]) == 2, "it says not what lasts")
    kind, p = data["lasts"][0], _polynomial(data["lasts"][1], len(s.atoms))
    _ask(kind == ">", "only what is above zero lasts in proportion to itself")
    share = _polynomial(data["share"], len(s.atoms))
    _ask_in_rates_alone(s.atoms, share)
    _ask_held_still(s.atoms, s.rates, share)
    always_so = [*s.given, *nature]
    rest = _run(s, data["rest"], before)
    _allow(rest, [*always_so, *s.start])
    needed: set[int] = set()
    change = _change(s.atoms, p, s.rates, needed)
    _shows(rest, ">=", _add(change, _times(share, p), -1), needed | _atoms_in(share))
    value = _run(s, data["value"], before)
    _allow(value, always_so, then)
    _ask(_atoms_in(share) <= value.exist, "a share may have no value")
    return (kind, p), share


def _check_event(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    nature: Sequence[Claim],
    index: int,
) -> None:
    """At the last moment of a flight, all that holds at each moment holds, and the event's `when`.

    So, if each claim of `start` is shown of what the event makes of that state, the next flight
    starts with all of them true, as the first one did. `nature` is what holds at every moment of
    a flight. An event with `first` has to happen: `_check_first` asks more of it.
    """
    n = len(s.atoms)
    _ask(type(data) is dict, "an event is written as its fields")
    steps = {atom: _polynomial(of, n) for atom, of in data["steps"]}
    _ask_unknowns(s.atoms, steps)
    _ask(bool(steps) and steps.keys() <= s.rates.keys(), "only what has a rate jumps at an event")
    when = [(kind, _polynomial(of, n)) for kind, of in data["when"]]
    _ask(all(kind in _KINDS for kind, _ in when), "a claim is of no known kind")
    if "first" in data:
        # What the checker makes, and not what the file wrote: a term that is zero only where an
        # atom has a value would give that atom one, and nothing prints it.
        when = _check_first(s, data, before, steps, nature)
    else:
        _ask(not {"value", "leaves"} & data.keys(), "only an event that has to happen leaves")
    wholes = _reachable(s.atoms, *steps.values(), *(of for _, of in when))
    _ask(
        all(s.atoms[atom].kind != "whole" or atom in s.fixed for atom in wholes),
        "a whole number of a motion is fixed: it never changes",
    )
    _ask(
        all(
            s.atoms[atom].jet is None
            for atom in _reachable(s.atoms, *steps.values(), *(f for _, f in when))
        ),
        "a field is not in what an event makes, or in when it happens, yet",
    )
    _ask(
        all(
            s.atoms[atom].kind != "follow"
            for atom in _reachable(s.atoms, *steps.values(), *(f for _, f in when))
        ),
        "a number that a motion defines is not in what an event makes, or in when it happens, yet",
    )
    _check_witness(
        s.atoms,
        [*s.given, *nature, *s.start, *when],
        _read_given_witness(data.get("witness", [])),
        s.rates,
    )
    # The statement was read with its events (`_read_events`), so what was checked here takes the
    # place of what was read: an event with `first` is held to a `when` that the checker makes.
    s.events[index] = (steps, when)
    proofs = data["proofs"]
    _ask(len(proofs) == len(s.start), "each claim needs a proof that the event keeps it")
    for (kind, goal), proof in zip(s.start, proofs, strict=True):
        _shown_after(s, proof, before, steps, [*s.given, *nature, *s.start, *when], (kind, goal))


def _shown_after(
    s: Statement,
    proof: Json,
    before: Sequence[Statement],
    steps: dict[int, Polynomial],
    whole: Sequence[Claim],
    claim: Claim,
) -> None:
    """A claim is true of what an event makes of a state in which all of `whole` is true."""
    kind, goal = claim
    _ask(type(proof) is dict, "a proof about an event is written as its fields")
    run = _run(s, proof["steps"], before)
    _allow(run, whole)
    placed = Placed(run, s, proof["into"])
    for atom in _unknowns_and_wholes(s.atoms, goal):
        _ask(placed.by[atom] == steps.get(atom, _atom(atom)), "an event makes another state")
    needed = {atom for one in steps.values() for atom in _atoms_in(one)}
    _shows(run, kind, placed.put(goal), needed)


def _check_first(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    steps: dict[int, Polynomial],
    nature: Sequence[Claim],
) -> list[Claim]:
    """An event that has to happen: at the first moment at which its level g is not below zero,
    after the start and after each event, and at no other moment. g is below zero at the start.

    1. g has no jump, and a proof from `given` and `throughout` alone (`value`) shows that g and
       its change have a value at every moment of every flight. If every atom of them has a value
       whatever is true, as a plain unknown does, it has no steps.
    2. Each unknown in g and in its change has a rate or is fixed (`_check_fixed`), so that g has
       a derivative at each moment of a flight, and it is its change.
    3. `when` is g == 0 and change(g) >= 0, made here, and nothing more. The file has to say the
       same, and what is made here, and not what the file wrote, is what the event takes for true.
    4. `leaves`: of what the event makes of the state, g is below zero; or it is not above zero
       and its change is below zero. Each is shown from all that is true just before.

    It gives the `when` that it made.

    **Why that is enough.** Take a flight that starts with g below zero, or at zero with a change
    below zero, as the first does by `start` and each later one does by 4. By 1 and 2, g is below
    zero for a while after its start, and the moments of the flight at which g >= 0 are a closed
    set. So if there are any, there is a first, a while after the start, at which g is 0, and g is
    below zero before it. So g <= 0 at every moment of the flight up to that one, and what is
    shown of a flight with g <= 0 in `throughout` holds there. At that moment g is 0 and was below
    zero just before, so its derivative is not below zero, and `when` is true. Then the event keeps
    each claim of `start`, and 4 starts the next flight as this one started. The events do not pile
    up within one flight. If they pile up at a moment across flights, nothing is said from then on.
    """
    n = len(s.atoms)
    level = s.must
    assert level is not None
    _ask(_polynomial(data["first"], n) == level, "a motion has one event that has to happen")
    _ask(
        "value" in data and "leaves" in data,
        "an event that has to happen shows that its level has a value, and what it leaves",
    )
    needed: set[int] = set()
    change = _change(s.atoms, level, s.rates, needed)
    made: list[Claim] = [("==", level), (">=", change)]
    when = [(kind, _polynomial(of, n)) for kind, of in data["when"]]
    _ask(
        len(when) == len(made)
        and all(
            a[0] == b[0] and _vanishes(s.atoms, _add(a[1], b[1], -1))
            for a, b in zip(when, made, strict=True)
        ),
        "an event that has to happen happens where its level comes to zero, and nothing else is so",
    )
    valued = _atoms_in(level) | _atoms_in(change) | needed
    # Atoms that have a value whatever is true need no steps, as in `values`.
    if data["value"] != [] or not all(_has_a_value(s.atoms, atom, s.values) for atom in valued):
        run = _run(s, data["value"], before)
        _allow(run, [*s.given, *s.throughout])
        _shows(run, ">=", _times(level, level), valued)
    _check_fixed(s, level, change)
    leaves = data["leaves"]
    below, falls = _add({}, level, -1), _add({}, change, -1)
    goals = {1: [(">", below)], 2: [(">=", below), (">", falls)]}
    _ask(type(leaves) is list and len(leaves) in goals, "an event leaves its level below zero")
    whole = [*s.given, *nature, *s.start, *made]
    for proof, claim in zip(leaves, goals[len(leaves)], strict=True):
        _shown_after(s, proof, before, steps, whole, claim)
    return made


def _check_eventually(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Until the goal is met, the distance to it falls at a fixed rate, and it stays met."""
    _ask(
        len(s.goal) == 1 and not s.always and not s.start,
        "one goal eventually becomes true and stays true",
    )
    [(kind, goal)] = s.goal
    opposite = {"==": ("!=", goal), "!=": ("==", goal)}.get(
        kind, (_OPPOSITE.get(kind, ""), _add({}, goal, -1))
    )
    needed: set[int] = set()
    # The gap is the amount by which the goal is not yet met.
    # For f >= 0: gap = -f (positive when f < 0).
    # For f <= 0: gap = f (positive when f > 0).
    if kind == ">=" or kind == ">":
        gap = _add({}, goal, -1)  # -f
    elif kind == "<=" or kind == "<":
        gap = goal  # f
    else:
        _ask(False, f"eventually takes >=, <=, > or <, not {kind!r}")
    count, rate = (_polynomial(one, len(s.atoms)) for one in data["counts"])
    _ask_in_rates_alone(s.atoms, count, rate)
    # The file names the distance it counts down, and it has to be the one the goal gives.
    _ask(not _add(count, gap, -1), "the distance to the goal is the one the goal gives")
    _ask(not _unknowns(s.atoms, rate) & s.rates.keys(), "the rate has to be fixed")
    # Falling alone is not enough (x' = -x never reaches 0): -change(gap) - rate >= 0, rate > 0.
    falls = _add(_add({}, _change(s.atoms, gap, s.rates, needed), -1), rate, -1)
    _ask(len(data["proofs"]) == 2, "two things have to be shown")
    for steps, (wanted, of), more in zip(
        data["proofs"],
        ((">", rate), (">=", falls)),
        (set(), needed),
        strict=True,
    ):
        run = _run(s, steps, before)
        _allow(run, [*s.given, *s.throughout], [opposite])
        _shows(run, wanted, of, more)
    _check_fixed(s, goal, rate)


def _check_happens(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Until the goal is met, what counts down is not below zero, and falls at a fixed rate."""
    _ask(len(s.goal) == 1 and not s.always and not s.start, "one goal comes true in the end")
    count, rate = (_polynomial(one, len(s.atoms)) for one in data["counts"])
    _ask_in_rates_alone(s.atoms, count, rate)
    _ask(not _unknowns(s.atoms, rate) & s.rates.keys(), "the rate has to be fixed")
    [(kind, goal)] = s.goal
    opposite = {"==": ("!=", goal), "!=": ("==", goal)}.get(
        kind, (_OPPOSITE.get(kind, ""), _add({}, goal, -1))
    )
    needed: set[int] = set()
    falls = _add(_add({}, _change(s.atoms, count, s.rates, needed), -1), rate, -1)
    _ask(len(data["proofs"]) == 3, "three things have to be shown")
    # The second shows that the count has a value too, at every moment until the goal is met, as
    # each proof does for the formula it is about. The first is about the rate, and only about it.
    for steps, (wanted, of), more in zip(
        data["proofs"],
        ((">", rate), (">=", count), (">=", falls)),
        (set(), _atoms_in(count), needed),
        strict=True,
    ):
        run = _run(s, steps, before)
        _allow(run, [*s.given, *s.throughout], [opposite])
        _shows(run, wanted, of, more)
    _check_fixed(s, count, rate)


def _only_atom(one: Polynomial, what: str) -> int:
    """The atom of a formula that is one unknown and nothing else."""
    _ask(len(one) == 1, f"`{what}` is one unknown")
    [(monomial, number)] = one.items()
    _ask(number == 1 and len(monomial) == 1, f"`{what}` is one unknown")
    _ask(monomial[0][1] == 1, f"`{what}` is one unknown")
    return monomial[0][0]


def _integral_over_cycle(rate: Polynomial, cycle: int, upper: int) -> Polynomial:
    """Integrate a formula over `cycle`, from zero to `upper`.

    Each term `a q^n rest` gives `a/(n+1) upper^(n+1) rest`. It is worked out here, from the
    rates of the motion, and not read from anything the prover wrote down.
    """
    _spend(_pass_work(rate))
    total: Polynomial = {}
    for monomial, number in rate.items():
        powers = dict(monomial)
        power = powers.pop(cycle, 0)
        powers[upper] = powers.get(upper, 0) + power + 1
        made = tuple(sorted((atom, each) for atom, each in powers.items() if each))
        share = _divide_numbers(number, power + 1)
        total[made] = _add_numbers(total.get(made, Fraction(0)), share)
    return {monomial: number for monomial, number in total.items() if number}


def _check_returns(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A formula is back where it began after a cycle, because its net change over one is zero.

    See `returns` in `prover/motions/eventually.py`. The cycle variable counts down to zero from
    `by` at rate -1, so the net change of the formula is the integral of its rate over that
    variable, from zero to `by`. Both the rate and the integral are worked out again here from the
    rates of the motion, so nothing rests on what the search found.
    """
    _ask(len(s.goal) == 2 and not s.always, "one formula comes back at the end of the cycle")
    cycle_end, (kind, goal) = s.goal
    _ask(kind == "==", "a formula that comes back is equal to what it was")
    cycle, by = (_polynomial(one, len(s.atoms)) for one in data["counts"])
    turning, length = _only_atom(cycle, "cycles"), _only_atom(by, "by")
    _ask(turning in s.rates, "the cycle variable has to change")
    _ask(s.rates[turning] == {(): Fraction(-1)}, "the cycle variable counts down at the rate -1")
    _ask(
        s.atoms[length].kind == "unknown" and length not in s.rates,
        "the cycle length is a fixed unknown",
    )
    _ask(turning != length, "the cycle variable is not its own length")
    _ask(
        s.start == [("==", _add(cycle, by, -1)), (">=", by), (kind, goal)],
        "the cycle starts at its length, with the goal equal to its starting value",
    )
    _ask(cycle_end == ("==", cycle), "the cycle ends at zero")
    needed: set[int] = set()
    rate = _change(s.atoms, goal, s.rates, needed)
    coefficients = _atoms_in(rate) - {turning}
    fixed_dependencies = _unknowns(s.atoms, *(_atom(atom) for atom in coefficients))
    _ask(turning not in fixed_dependencies, "the rate is a polynomial in the cycle variable")
    _ask(
        not any(s.rates.get(atom) for atom in fixed_dependencies),
        "the rate depends on another moving unknown",
    )
    _check_fixed(s, goal, by, rate)
    net = _integral_over_cycle(rate, turning, length)
    _ask(len(data["proofs"]) == 1, "one thing has to be shown")
    [steps] = data["proofs"]
    run = _run(s, steps, before)
    _allow(run, [*s.given, *s.throughout], [])
    _shows(run, "==", net, needed | _atoms_in(rate))


def _check_hits(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A first hit: what starts below zero, and rises at a fixed rate, comes to zero.

    Three things are shown. While `level` is below zero, the rise is above zero, and `level`
    rises at least so fast. And `level` has a value at every moment, without taking it that it is
    below zero, so that it has no jump where it first is not. Then, if the motion goes on for
    `-level / rise` from the start, `level` is not below zero by then. The first moment at which it
    is not has `level` at zero, as it was below zero just before, and has no jump.

    With a clock, whose rate is exactly 1, and a deadline that never changes, `start` also has
    `level + rise * (deadline - clock) >= 0`. That makes `-level / rise` at most the time to the
    deadline, so `deadline - clock >= 0` is true at that moment too. The statement is made here
    from `counts` and `clocked`, and has to be the one that the file has.

    So if the motion is still going on at the moment the clock is at the deadline, the hit has come
    by then. The clock and the deadline are kept in `by`, so that a "joined" with `by` can wait
    for it.
    """
    n = len(s.atoms)
    _ask(
        bool(s.rates) and not s.always,
        "a first hit is about a motion, and it says nothing from then on",
    )
    level, rise = (_polynomial(one, n) for one in data["counts"])
    _ask_in_rates_alone(s.atoms, level, rise)
    _ask(not _unknowns(s.atoms, rise) & s.rates.keys(), "the rate has to be fixed")
    unmet: Claim = (">", _add({}, level, -1))
    starts: list[Claim] = [unmet]
    goals: list[Claim] = [("==", level)]
    deadline: Polynomial = {}
    clocked = data["clocked"]
    if clocked is not None:
        _ask(type(clocked) is list and len(clocked) == 2, "a clock has a deadline")
        clock, deadline = (_polynomial(one, n) for one in clocked)
        ticks = _atoms_in(clock)
        _ask(len(ticks) == 1 and clock == _atom(next(iter(ticks))), "a clock is one unknown")
        (tick,) = ticks
        _ask(tick in s.rates, "a clock has a rate")
        _ask(_vanishes(s.atoms, _add(s.rates[tick], _number(1), -1)), "a clock has the rate 1")
        _ask(not _unknowns(s.atoms, deadline) & s.rates.keys(), "the deadline has to be fixed")
        left = _add(deadline, clock, -1)
        starts.append((">=", _add(level, _times(rise, left))))
        goals.append((">=", left))
        s.by = clock, deadline
    for said, shown in ((s.start, starts), (s.goal, goals)):
        _ask(
            len(said) == len(shown)
            and all(
                a[0] == b[0] and _vanishes(s.atoms, _add(a[1], b[1], -1))
                for a, b in zip(said, shown, strict=True)
            ),
            "a first hit says something else than it shows",
        )
    _ask(len(data["proofs"]) == 3, "three things have to be shown")
    needed: set[int] = set()
    rises = _add(_change(s.atoms, level, s.rates, needed), rise, -1)
    # The last proof may not take it for true that `level` is below zero: it has to hold at the hit.
    for steps, (wanted, of), taken, more in zip(
        data["proofs"],
        ((">", rise), (">=", rises), (">=", _times(level, level))),
        ([unmet], [unmet], []),
        (set(), needed, _atoms_in(level) | _atoms_in(deadline)),
        strict=True,
    ):
        run = _run(s, steps, before)
        _allow(run, [*s.given, *s.throughout], taken)
        _shows(run, wanted, of, more)
    _check_fixed(s, level, rise, deadline)


def _check_root(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A formula that is rising has one root between two ends, if it is below zero at the first
    and not below zero at the last.

    The statement is: for every number of which `given` is true, there is a number `at`, with
    `start <= at <= end` and the formula zero at `at`, and no other number from `start` to `end`
    has the formula at zero. The statement is made here from the fields, and has to be the one that
    the file has. Five things are shown, each by a proof of its own:

    1. `start <= end`.
    2. The formula is not above zero at `start`.
    3. The formula is not below zero at `end`.
    4. `rise` is above zero.
    5. The formula less `rise` times `by` does not fall from `start` to `end`, by an `increases`
       step that this checks is of that very formula and of those ends.

    **Why that is enough.** By the step of 5, the formula has a value at each number from `start`
    to `end`, and a rate there, so it is continuous there. The rate of the formula less `rise`
    times `by` is not below zero at any point between, so the rate of the formula is at least
    `rise`. By 2 and 3 the formula goes from not above zero to not below zero, so by the
    intermediate value theorem it is zero at some `at` between. For two numbers x < y between the
    ends, the mean value theorem gives that the formula at y less that at x is at least `rise`
    times y - x, which by 4 is above zero. So there is no second root. The formula at `at` has a
    value, as `at` is between the ends.

    `at` and `by` are no number that anything else says a word of: not what is given, the ends, the
    rise, and, for `at`, not the formula. Else `at` would be any number, and the proofs say nothing
    of the number that `at` stands for. Nothing builds on a "root" statement, as the rule is not
    among those that other rules use.
    """
    n = len(s.atoms)
    _ask(not any((s.rates, s.fixed, s.start, s.throughout, s.always, s.limits)), "not for this")
    by, at = data["by"], data["at"]
    _ask_unknowns(s.atoms, [by, at])
    _ask(by != at, "the unknown that runs is not the root")
    _ask(s.atoms[by].above is None and s.atoms[at].above is None, "the root or runner has a bound")
    poly, low, high, rise = (_polynomial(data[word], n) for word in ("of", "low", "high", "rise"))
    _ask(_is_smooth(s.atoms, poly), "a root is only of a formula that has a rate")
    ends = _unknowns(s.atoms, low, high, rise)
    _ask(by not in ends and at not in ends, "an end or the rise is about the runner or the root")
    _ask(at not in _unknowns(s.atoms, poly), "the formula is about the root")
    _ask(
        not {by, at} & _unknowns(s.atoms, *(of for _, of in s.given)),
        "what is given is about the runner or the root",
    )
    place = _atom(at)
    wanted = [
        (">=", _add(place, low, -1)),
        (">=", _add(high, place, -1)),
        ("==", _at(s.atoms, poly, by, place)),
    ]
    _ask(
        len(s.goal) == 3
        and all(
            a[0] == b[0] and _vanishes(s.atoms, _add(a[1], b[1], -1))
            for a, b in zip(s.goal, wanted, strict=True)
        ),
        "a root says something else than it shows",
    )
    rising = _add(poly, _times(rise, _atom(by)), -1)
    at_low, at_high = _at(s.atoms, poly, by, low), _at(s.atoms, poly, by, high)
    gap = _add(_at(s.atoms, rising, by, high), _at(s.atoms, rising, by, low), -1)
    _ask(len(data["proofs"]) == 5, "five things have to be shown")
    for number, (steps, (kind, goal)) in enumerate(
        zip(
            data["proofs"],
            (
                (">=", _add(high, low, -1)),
                (">=", _add({}, at_low, -1)),
                (">=", at_high),
                (">", rise),
                (">=", gap),
            ),
            strict=True,
        )
    ):
        run = _run(s, steps, before)
        _allow(run, s.given)
        _shows(run, kind, goal)
        if number == 4:
            _ask(
                any(
                    done[0] == by
                    and run.same(done[1], low)
                    and run.same(done[2], high)
                    and run.same(done[3], rising)
                    for done in run.increased
                ),
                "nothing shows that the formula rises between the ends",
            )


def _check_settles(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """What never rises, and never passes a floor that is fixed, has a greatest floor L.

    1. The formula, less `bound`, is not below zero at any moment.
    2. Its change is not above zero at any moment.

    By 1 and as the real numbers have no gaps, there is an L, and L is at least `bound`. For a
    margin above zero, L and the margin together are no floor, so the formula is below that at some
    moment, and by 2 from then on. If `falls` is false, all of it is the other way round.

    The margin is any number, and L does not depend on it. So neither may be in anything that is
    taken for true, or in what they are said of.
    """
    n = len(s.atoms)
    margin, falls, bound = data["margin"], data["falls"], _polynomial(data["bound"], n)
    _ask(len(s.limits) == 1 and not s.start, "one formula settles at one number")
    [(limit, of)] = s.limits.items()
    _ask_unknowns(s.atoms, [margin])
    above = s.atoms[margin].above
    _ask(above is not None and above >= 0 and margin != limit, "a margin has to be above zero")
    _ask(type(falls) is bool, "it says not which way it goes")
    said = [of, bound, *s.rates.values(), *(one for _, one in [*s.given, *s.throughout])]
    inside = _unknowns(s.atoms, *said) | s.rates.keys()
    _ask(not {limit, margin} & inside, "a limit or a margin is not any number there")
    _ask(not _unknowns(s.atoms, bound) & s.rates.keys(), "the bound has to be fixed")
    way = 1 if falls else -1
    over = _add({}, _add(of, _atom(limit), -1), way)
    near = _add(_atom(margin), over, -1)
    beyond = _add({}, _add(_atom(limit), bound, -1), way)
    says = [(">", near), (">=", over), (">", near), (">=", beyond)]
    _ask(len(s.goal) == 1 and len(s.always) == 3, "it says something else")
    for (kind, shown), (wanted, formula) in zip([*s.goal, *s.always], says, strict=True):
        _ask(
            kind == wanted and _vanishes(s.atoms, _add(shown, formula, -1)), "it says another thing"
        )
    needed: set[int] = set()
    back = _add({}, _change(s.atoms, of, s.rates, needed), -way)
    gap = _add({}, _add(of, bound, -1), way)
    _ask(len(data["proofs"]) == 2, "two things have to be shown")
    for steps, goal, atoms in zip(
        data["proofs"], (gap, back), (_atoms_in(of) | _atoms_in(bound), needed), strict=True
    ):
        run = _run(s, steps, before)
        _allow(run, [*s.given, *s.throughout])
        _shows(run, ">=", goal, atoms)
    s.bounds.add(margin)
    _check_fixed(s, of, bound, _atom(limit), _atom(margin))


def _check_settles_at(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Every maximal forward solution stays in a compact box and tends to the named point.

    Replay `lasts` without any conditions on the evolution besides the autonomous polynomial
    rates. Its closed box bounds every moving coordinate, so local existence and uniqueness
    for smooth fields extends the solution to every finite forward time. Its omega-limit set
    is nonempty, compact and invariant. The Lyapunov polynomial decreases to a finite value
    and is constant at that value on the omega-limit set. Consequently its first derivative
    and each successive derivative vanish there. The checked zero conditions force every
    point of this set to be the named point. Compactness then gives convergence to that point.

    Each comparison of `at_limit` holds along the solution and defines a closed set, so it holds
    at the limit as well. No assertion about an exact finite time or a strict limiting inequality
    follows from this passage to the limit.
    """
    n = len(s.atoms)
    margin, order = data["margin"], data["order"]
    _ask_unknowns(s.atoms, [margin])
    atom = s.atoms[margin]
    _ask(
        atom.above == 0 and atom.below is None and atom.range is None,
        "the margin must range over every positive number",
    )
    _ask(type(order) is int and 0 <= order <= 4, "the derivative order must be from 0 through 4")
    _ask(bool(s.rates) and not s.throughout, "convergence needs an autonomous motion")
    box = {a: (_polynomial(lo, n), _polynomial(hi, n)) for a, lo, hi in data["box"]}
    point = {a: _polynomial(of, n) for a, of in data["point"]}
    _ask_unknowns(s.atoms, [*box, *point])
    _ask(
        box.keys() == point.keys() == s.rates.keys()
        and len(box) == len(data["box"])
        and len(point) == len(data["point"]),
        "the box and point must cover each moving coordinate exactly once",
    )
    formula = _polynomial(data["formula"], n)
    energy = _polynomial(data["lyapunov"], n)
    closed = [(kind, _polynomial(of, n)) for kind, of in data["at_limit"]]
    _ask(
        all(kind in (">=", "==") for kind, _ in closed), "only closed comparisons pass to the limit"
    )
    endpoints = [*point.values(), *(bound for pair in box.values() for bound in pair)]
    _ask(
        not {a for of in endpoints for a in _atoms_in(of)} & s.rates.keys(),
        "bounds and targets must be fixed",
    )
    polynomials = [
        *s.rates.values(),
        *endpoints,
        formula,
        energy,
        *(of for _, of in [*s.given, *s.start, *closed]),
    ]
    atoms = {a for of in polynomials for a in _atoms_in(of)}
    _ask_unknowns(s.atoms, atoms)
    _ask(margin not in atoms and margin not in s.rates, "the margin must be fresh")
    faces = [
        face
        for a in s.rates
        for face in ((">=", _add(_atom(a), box[a][0], -1)), (">=", _add(box[a][1], _atom(a), -1)))
    ]
    for steps in data["invariant"]:
        _only(steps, ("lasts", "share", "rest", "value"), "an invariant proof has an unread field")
    invariant = replace(s, rule="lasts", always=[*s.start, *faces, *closed], goal=[])
    _check_lasts(invariant, {"proofs": data["invariant"]}, before)
    s.bounds |= invariant.bounds

    def at_point(of: Polynomial) -> Polynomial:
        return _put_atoms(of, point, keep=True)

    rate = _change(s.atoms, energy, s.rates, set())
    decrease = (">=", _add({}, rate, -1))
    zeros = [("==", rate)]
    for _ in range(order):
        rate = _change(s.atoms, rate, s.rates, set())
        zeros.append(("==", rate))
    in_box = [*s.given, *faces]
    obligations = [
        *((("==", at_point(rate)), s.given) for rate in s.rates.values()),
        ((">=", _add(energy, at_point(energy), -1)), in_box),
        (decrease, in_box),
        *((("==", _add(_atom(a), point[a], -1)), [*in_box, *zeros]) for a in s.rates),
    ]
    _ask(len(data["proofs"]) == len(obligations), "each convergence claim needs a proof")
    for steps, ((kind, of), premises) in zip(data["proofs"], obligations, strict=True):
        run = _run(s, steps, before)
        _allow(run, premises)
        _shows(run, kind, of)
    delta = _add(formula, at_point(formula), -1)
    near = [(">", _add(_atom(margin), delta, sign)) for sign in (-1, 1)]
    _ask(
        s.goal == near and s.always == [*near, *((kind, at_point(of)) for kind, of in closed)],
        "it says something other than convergence to the named value",
    )
    s.bounds.add(margin)
    _check_fixed(s, *polynomials, _atom(margin))
    s.sure = True


def _check_no_closed_orbit(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """No path of the motion closes inside the region: Bendixson and Dulac, with Green's theorem.

    The statement has two rates, for two unknowns `x` and `y` that have no bound of their own, and
    a weight `B`. The region is `throughout`: each claim is `>` or `>=` and linear in `x` and `y`
    with only unknowns besides, so it is a half-plane and the region is convex. Nothing given is
    about `x` or `y`. Suppose that a path closed in the region. It bounds a patch, which is in the
    region as the region is convex. The field `(B p, B q)` is along the path wherever `(p, q)` is,
    so its flux out of the patch is zero. By Green's theorem that flux is the integral over the
    patch of the divergence, the slope of `B p` in `x` plus the slope of `B q` in `y`, which
    is above zero everywhere in the region, or below it everywhere, so the integral is not zero.
    That is a contradiction. It needs `B`, `p`, and `q` to be smooth, and `_is_smooth` takes only
    atoms that are, where they have a value. They are asked to have a value in the whole region.

    The divergence is worked out here from the formulas, and the one claim of `always` is it, or
    its opposite, above zero. One proof shows that claim from `given` and `throughout`, and that
    each atom of the three formulas and of the divergence has a value. `B` is not asked to be
    above zero: the path goes along `(p, q)`, so it goes along any multiple `(B p, B q)` too, and
    the flux of that is zero whatever `B` is.
    """
    _ask(not s.fixed and not s.start and not s.goal, "this is not about a moment")
    _ask(len(s.rates) == 2, "it needs the rates of two unknowns")
    x, y = sorted(s.rates)
    plane = {x, y}
    _ask(
        all(s.atoms[atom].kind == "unknown" and s.atoms[atom].above is None for atom in plane),
        "a place of the plane is an unknown with no bound of its own",
    )
    _ask(s.weight is not None, "it needs a weight")
    assert s.weight is not None
    for kind, of in s.throughout:
        _ask(kind in (">", ">="), "the region is made of half-planes")
        _ask(
            all(s.atoms[atom].kind == "unknown" for atom in _atoms_in(of)),
            "a half-plane is a formula in unknowns",
        )
        _ask(
            all(sum(p for atom, p in monomial if atom in plane) <= 1 for monomial in of),
            "the region is made of half-planes, so each claim is linear in the two places",
        )
    _ask(
        not _unknowns(s.atoms, *(of for _, of in s.given)) & plane,
        "what is given is about the places",
    )
    _ask(
        len(s.always) == 1 and s.always[0][0] == ">", "one claim says that the divergence is above"
    )
    formulas = (s.weight, *s.rates.values())
    _ask(
        all(_is_smooth(s.atoms, one) for one in formulas),
        "a weight and a rate are of unknowns, roots, one over, e, logs, and waves only",
    )
    needed = {atom for one in formulas for atom in _atoms_in(one)}
    spread: Polynomial = {}
    for place in (x, y):
        slope = _change(s.atoms, _times(s.weight, s.rates[place]), {place: _number(1)}, needed)
        spread = _add(spread, slope)
    proofs = data["proofs"]
    _ask(len(proofs) == 1, "one claim needs one proof")
    run = Run(s.atoms, before, set())
    run.go(proofs[0])
    s.bounds |= run.bounds
    _ask("moving" not in {step[0] for step in proofs[0]}, "nothing moves here")
    _allow(run, [*s.given, *s.throughout])
    goal = s.always[0][1]
    _ask(
        run.same(goal, spread) or run.same(goal, _times(_number(-1), spread)),
        "it is not the divergence",
    )
    _shows(run, ">", goal, needed)


def _check_repeats(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Each claim is so for what each unknown starts at, and is kept by one step of them all.

    A "use" step reuses the checked initial claim. It has only the premises of the initial
    proof, so it does not treat what is assumed at each step as a fact about ordinary numbers.
    """
    n = len(s.atoms)
    first = {atom: _polynomial(of, n) for atom, of in data["first"]}
    after = {atom: _polynomial(of, n) for atom, of in data["after"]}
    new = set(data["new"])
    _ask(first.keys() == after.keys() and not new & after.keys(), "each needs a start and a step")
    _ask_unknowns(s.atoms, {*new, *after})
    changing = new | after.keys()
    fixed = [*first.values(), *(of for _, of in s.given)]
    _ask(not _unknowns(s.atoms, *fixed) & changing, "what is fixed depends on what changes")
    _ask(not _unknowns(s.atoms, *(of for _, of in s.always)) & new, "a claim is about what is new")
    _ask(not s.rates and not s.start and not s.goal and bool(s.always), "it is not about a motion")
    s.steps, s.fresh = {atom: (first[atom], after[atom]) for atom in first}, new
    if "indexed" in data:
        _check_indexed(s, data["indexed"], first, after, new)
    proofs = data["proofs"]
    _ask(len(proofs) == 2 * len(s.always), "each claim needs two proofs")
    for number, proof in enumerate(proofs):
        begins = number < len(s.always)
        kind, goal = s.always[number % len(s.always)]
        run = _run(s, proof["steps"], before, "start" if begins else "step")
        _ask("moving" not in {step[0] for step in proof["steps"]}, "nothing moves here")
        _allow(run, s.given if begins else [*s.given, *s.always, *s.throughout])
        placed, values = Placed(run, s, proof["into"]), first if begins else after
        for atom in _unknowns(s.atoms, goal):
            _ask(placed.by[atom] == values.get(atom, _atom(atom)), "a step is another one")
        # All of them need a value, and not only those that this claim is about.
        result = placed.put(goal)
        _shows(run, kind, result, {a for one in values.values() for a in _atoms_in(one)})
        if begins:
            s.initial.append((kind, result))
    _ask(not s.bounds & after.keys(), "a bound is used of what changes")


def _check_indexed(
    s: Statement,
    data: Json,
    first: dict[int, Polynomial],
    after: dict[int, Polynomial],
    new: set[int],
) -> None:
    """Check that these induction states describe the claimed folds of arbitrary families."""
    _ask(
        isinstance(data, dict) and set(data) == {"position", "families", "folds"},
        "indexed induction needs a position, families, and folds",
    )
    position, families, folds = (data[key] for key in ("position", "families", "folds"))
    _ask(
        isinstance(families, list) and isinstance(folds, list) and bool(folds),
        "indexed induction needs a list of families and at least one fold",
    )
    _ask(not s.throughout, "indexed induction makes no assumptions at each step")
    used: set[int] = set()

    def bind(*numbers: int) -> None:
        _ask_unknowns(s.atoms, numbers)
        for number in numbers:
            atom = s.atoms[number]
            _ask(
                number not in used
                and atom.above is None
                and atom.below is None
                and atom.range is None,
                "indexed induction requires distinct, unrestricted unknowns",
            )
            used.add(number)

    bind(position)
    _ask(
        first.get(position) == {} and after.get(position) == _add(_atom(position), _number(1)),
        "the index starts at zero and advances by one",
    )
    current = {position}
    seeds: set[int] = set()
    fresh: set[int] = set()
    for row in families:
        _ask(
            isinstance(row, list) and len(row) == 3,
            "an indexed family needs a current, first and next value",
        )
        member, seed, following = row
        bind(member, seed, following)
        _ask(
            first.get(member) == _atom(seed) and after.get(member) == _atom(following),
            "an indexed family advances to an arbitrary next value",
        )
        current.add(member)
        seeds.add(seed)
        fresh.add(following)
    totals: set[int] = set()
    parsed = []
    for row in folds:
        _ask(
            isinstance(row, list) and len(row) == 3,
            "an indexed fold needs an operation, total and term",
        )
        kind, total, formula = row
        _ask(kind in ("sum", "product"), "an indexed fold is a sum or product")
        bind(total)
        totals.add(total)
        term = _polynomial(formula, len(s.atoms))
        _ask(
            all(s.atoms[atom].kind == "unknown" for atom in _atoms_in(term)),
            "an indexed term is a polynomial in ordinary unknowns",
        )
        if kind == "sum":
            empty, step = {}, _add(_atom(total), term)
        else:
            empty, step = _number(1), _times(_atom(total), term)
        _ask(
            first.get(total) == empty and after.get(total) == step,
            "an indexed fold must start empty and append its term",
        )
        parsed.append((kind, total, term))
    _ask(
        first.keys() == current | totals and new == fresh,
        "indexed induction has only its position, families, and fold states",
    )
    hidden = seeds | fresh
    _ask(
        not any(_atoms_in(term) & (hidden | totals) for _, _, term in parsed),
        "indexed terms cannot depend on fold totals or hidden family values",
    )
    _ask(
        not _unknowns(s.atoms, *(of for _, of in [*s.given, *s.always])) & hidden,
        "an indexed claim cannot use hidden family values",
    )
    s.indexed = position, sorted(current - {position}), parsed
