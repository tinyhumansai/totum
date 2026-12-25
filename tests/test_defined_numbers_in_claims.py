"""Numbers that a motion defines in what a motion says, and in `goes`, `tells`, `same_for_all`.

`top` is the free flight of a ball thrown up, with no air, from (y1, v1) until it stops rising:
`top.y(y1, v1)` is how high it gets. With air, a ball at (p, w) going up never gets higher than
the top that a free ball from there would reach, so `H - top.y(p, w) >= 0` lasts (ADR 126,
Decision 2: the chain rule with the moving end). `drift` ends at the time `sqrt(k1)`, a root of
its argument (Decision 3). Each way to break it that was found is a refusal of the second
checker here, on a file that was written and then changed, with its exact message.
"""

import copy
import json
from collections.abc import Callable
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates import rules_methods, witnesses
from totum.certificates.core import Refused
from totum.certificates.steps import Run
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# The programs are proved once, in one process, for all the tests that change what they wrote.
pytestmark = pytest.mark.xdist_group("defined_numbers_in_claims")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "top.totum.py")


def problem(program: str) -> str:
    result = ran(program)
    assert result.problems, "it was accepted"
    return result.problems[0].message


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def said(data: Data) -> dict[str, list[str]]:
    """What the second checker prints for each theorem, which shows one statement."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return {name: lines for name, [lines] in checked.theorems}


def words_of(data: Data, name: str) -> list[str]:
    """What the second checker prints for one theorem, which it takes."""
    checked = certificates.check(data)
    assert not [one for one in checked.problems if one.startswith(f"{name}: ")], checked.problems
    [lines] = [lines for theirs, [lines] in checked.theorems if theirs == name]
    return lines


def number_of(data: Data, name: str) -> int:
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: int = number
    return found


def forged(data: Data, name: str, change: Callable[[Data, Data], None]) -> str:
    """What the second checker says of one theorem in a copy of the file whose statement changed."""
    data = copy.deepcopy(data)
    change(data["statements"][number_of(data, name)], data)
    problems = certificates.check(data).problems
    found = [one.removeprefix(f"{name}: ") for one in problems if one.startswith(f"{name}: ")]
    assert found, f"it was accepted: {problems}"
    return found[0]


def atom(statement: Data, name: str) -> int:
    """An unknown of a statement, by its name."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


def follow(statement: Data, unknown: int, by: int | None, *arguments: str) -> int:
    """The number of a definition's unknown at plain unknowns, or its derivative in one argument."""
    at = [[["1", [[atom(statement, one), 1]]]] for one in arguments]
    [found] = [
        n for n, one in enumerate(statement["atoms"]) if one.get("follow") == [0, unknown, at, by]
    ]
    return found


def alone(number: int) -> list[Any]:
    """An atom by itself, as the file writes a formula."""
    return [["1", [[number, 1]]]]


def less(first: int, second: int) -> list[Any]:
    """One atom less another, as the file writes a formula."""
    return [["1", [[first, 1]]], ["-1", [[second, 1]]]]


def trivially(statement: Data) -> None:
    """Every proof shows `0 >= 0`, so that the checker's own change of a claim is what is asked."""
    statement["proofs"] = [[["sum", ">=", [], []]] for _ in statement["proofs"]]


TOP = """
y, v, s = unknown("y"), unknown("v"), unknown("s")
a1, b1, a2, b2 = unknown("a1"), unknown("b1"), unknown("a2"), unknown("b2")
y1, v1 = unknown("y1"), unknown("v1")
top = follow(
    "top",
    [(y, v), (v, -1), (s, 1)],
    of=[y1, v1],
    start=[(y, y1), (v, v1), (s, 0)],
    clock=s,
    until=-v >= 0,
    along=[(y1, [(y, a1), (v, b1)]), (v1, [(y, a2), (v, b2)])],
)
kept = [
    s >= 0,
    v - v1 + s >= 0,
    v1 - s - v >= 0,
    y - y1 - v1 * s + s**2 / 2 >= 0,
    y1 + v1 * s - s**2 / 2 - y >= 0,
]


@theorem
def it_keeps_its_speed_and_height():
    return lasts(top.motion, always=[], never_falls=kept)


@theorem
def where_it_turns():
    \"\"\"If it gets to the top, it is this high then, and still: -v crosses zero.\"\"\"
    with given(v1 > 0):
        return joined(
            [it_keeps_its_speed_and_height],
            top.motion,
            once=[v == 0, s - v1 == 0, y - y1 - v1**2 / 2 == 0],
            start=top.starts(),
            first=-v >= 0,
        )


@theorem
def it_turns_in_time():
    late = v1 + 1
    with given(v1 > 0):
        return lasts_for(
            late,
            top.motion,
            clock=s,
            box=[(y, y1 - late**2, y1 + v1 * late), (v, v1 - late, v1)],
            always=[],
            never_falls=kept,
            at_end=[-v >= 0],
        )


@theorem
def how_it_moves_with_the_start():
    return lasts(
        top.moving,
        always=[],
        never_falls=[
            *kept,
            b1 >= 0, -b1 >= 0, a1 - 1 >= 0, 1 - a1 >= 0,
            b2 - 1 >= 0, 1 - b2 >= 0, a2 - s >= 0, s - a2 >= 0,
        ],
    )


@theorem
def where_it_turns_with_the_start():
    with given(v1 > 0):
        return joined(
            [how_it_moves_with_the_start],
            top.moving,
            once=[a1 - 1 == 0, b1 == 0, a2 - s == 0, b2 - 1 == 0, y - y1 - v1**2 / 2 == 0],
            start=top.starts(tangents=True),
            first=-v >= 0,
        )


p, w, c, H = unknown("p"), unknown("w"), unknown("c"), unknown("H")
ends_here = ends(top, at=[p, w], first=where_it_turns, goes=it_turns_in_time)


@theorem
def a_free_ball_from_here_goes_that_high():
    \"\"\"The top of a free ball from 0 at the speed 1 is 1/2, so 1 - top.y(0, 1) >= 0.\"\"\"
    return show(
        1 - top.end(y)(0, 1) >= 0,
        using=[ends(top, at=[0, 1], first=where_it_turns, goes=it_turns_in_time)],
    )


@theorem
def the_top_with_no_air_never_rises():
    \"\"\"With air, the top that the ball would reach with no air from here never rises.\"\"\"
    with given(c >= 0):
        return lasts(
            [(p, w), (w, -c * w**2 - 1)],
            always=[],
            never_falls=[H - top.end(y)(p, w) >= 0],
            throughout=[w > 0],
            using=[ends_here, at_end(top, at=[p, w], first=where_it_turns_with_the_start)],
            example=[p == 0, w == 1, c == 0, H == 1],
            meets=[a_free_ball_from_here_goes_that_high],
        )


stays_low = ending("stays low", says(always=[H - top.end(y)(p, w) >= 0]))


@theorem
def a_ball_with_air_stays_below_its_no_air_top():
    with given(c >= 0):
        return goes(
            [(p, w), (w, -c * w**2 - 1)],
            start=[H - top.end(y)(p, w) >= 0],
            throughout=[w > 0],
            ways=[stays_low],
            by=answers(stays_low, [the_top_with_no_air_never_rises], using=[ends_here]),
            example=[p == 0, w == 1, c == 0, H == 1],
            meets=[a_free_ball_from_here_goes_that_high],
        )


p0, w0 = unknown("p0"), unknown("w0")
at_once = ending("at once", says(once=[top.end(s)(p, w) - w0 == 0]))


@theorem
def the_time_to_the_top_is_told():
    \"\"\"The time that a free ball from the start takes to its top is its speed then.\"\"\"
    with given(w0 > 0):
        return tells(
            [(p, w), (w, -c * w**2 - 1)],
            start=[p == p0, w == w0],
            endings=[at_once],
            method=answers(at_once, [], using=[ends_here]),
            example=[p0 == 0, w0 == 1, c == 0, p == 0, w == 1],
        )


C = unknown("C")


@theorem
def one_number_for_the_time_to_the_top():
    \"\"\"There is a number C, the same for all, with which the time to the top is at most C w.
    \"\"\"
    with given(w > 0):
        return same_for_all(
            [(C, 1)],
            of=[],
            show=lambda: show(C * w - top.end(s)(p, w) >= 0, using=[ends_here]),
        )
"""


DRIFT = """
x, s, dx = unknown("x"), unknown("s"), unknown("dx")
k1, k = unknown("k1"), unknown("k")
drift = follow(
    "drift",
    [(x, 1), (s, 1)],
    of=[k1],
    start=[(x, 0), (s, 0)],
    clock=s,
    at_time=lambda: sqrt(k1),
    along=[(k1, [(x, dx)])],
    where=[k1 > 0],
)
kept = [s >= 0, x - s >= 0, s - x >= 0]


@theorem
def it_drifts():
    return lasts(drift.motion, always=[], never_falls=kept)


@theorem
def where_it_stops():
    with given(k1 > 0):
        return joined(
            [it_drifts], drift.motion, once=[x - sqrt(k1) == 0, s - sqrt(k1) == 0],
            start=drift.starts(),
            first=s - sqrt(k1) >= 0,
        )


@theorem
def it_stops_in_time():
    with given(k1 > 0):
        return lasts_for(
            k1 + 1, drift.motion, clock=s, box=[(x, 0, k1 + 1)], always=[], never_falls=kept,
            at_end=[s - sqrt(k1) >= 0],
        )


@theorem
def how_it_drifts_with_k():
    return lasts(drift.moving, always=[], never_falls=[*kept, dx >= 0, -dx >= 0])


@theorem
def where_it_stops_with_k():
    with given(k1 > 0):
        return joined(
            [how_it_drifts_with_k], drift.moving, once=[x - sqrt(k1) == 0, dx == 0],
            start=drift.starts(tangents=True), first=s - sqrt(k1) >= 0,
        )


@theorem
def its_mean_rate_is_one():
    with given(k > 0):
        return show(
            drift.end(x)(k) - drift.end(s)(k) == 0,
            using=[ends(drift, at=[k], first=where_it_stops, goes=it_stops_in_time)],
        )


@theorem
def how_far_it_goes_changes_with_k():
    with given(k > 0):
        return show(
            2 * drift.end(x, by=k1)(k) * sqrt(k) - 1 == 0,
            using=[
                ends(drift, at=[k], first=where_it_stops, goes=it_stops_in_time),
                at_end(drift, at=[k], first=where_it_stops_with_k),
            ],
        )
"""


@pytest.fixture(scope="module")
def ball() -> Data:
    return written(TOP)


@pytest.fixture(scope="module")
def drifting() -> Data:
    return written(DRIFT)


LASTS = "the_top_with_no_air_never_rises"
GOES = "a_ball_with_air_stays_below_its_no_air_top"
TELLS = "the_time_to_the_top_is_told"
SAME = "one_number_for_the_time_to_the_top"
DRIFTS = "how_far_it_goes_changes_with_k"
DEFINITION = [
    "motion top of (y1, v1): y changes at the rate v, v changes at the rate -1, s changes at the "
    "rate 1 (its clock), a1 changes at the rate b1, b1 changes at the rate 0, a2 changes at the "
    "rate b2, b2 changes at the rate 0; at first: y - y1 == 0 and v - v1 == 0 and s == 0 and "
    "a1 - 1 == 0 and b1 == 0 and a2 == 0 and b2 - 1 == 0; it ends at the first moment at which "
    "-v >= 0",
    "a1, b1 are how y, v change with y1: the derivatives of y, v, at the same time after the "
    "start, as y1 moves from where it is, with all else as it was",
    "a2, b2 are how y, v change with v1: the derivatives of y, v, at the same time after the "
    "start, as v1 moves from where it is, with all else as it was",
    "top.y, top.v, top.s, top.a1, top.b1, top.a2, top.b2 of (y1, v1) are y, v, s, a1, b1, a2, b2 "
    "at that moment; each has a value only where -v is below 0 at the start, the motion goes on "
    "until that moment, and the rate of -v is above 0 then",
]
JETS = [
    "[jet y1=1] after a number of top is its derivative in its argument y1, with the moment at "
    "which the motion ends moving too, and it has a value wherever the number does",
    "[jet v1=1] after a number of top is its derivative in its argument v1, with the moment at "
    "which the motion ends moving too, and it has a value wherever the number does",
]
WITH_AIR = ["p changes at the rate w", "w changes at the rate -w**2 * c - 1"]
MOVED = "the change of a number that a motion defines needs its derivative in each argument"


# --- 1. The chain rule, from the prover through the second checker. ---


def test_the_top_with_no_air_never_rises_along_a_flight_with_air(ball: Data) -> None:
    assert said(ball)[LASTS] == [
        *DEFINITION,
        *JETS,
        *WITH_AIR,
        "c, H never change",
        "given: c >= 0",
        "at every moment: w > 0",
        "at first: H - top.y(p, w) >= 0",
        "so, from then on: H - top.y(p, w) >= 0",
    ]
    statement = ball["statements"][number_of(ball, LASTS)]
    [steps] = statement["proofs"]
    words = [step[0] for step in steps]
    assert words.count("ends") == 1 and words.count("at_end") == 1 and words.count("jet") == 4
    # An `ends` with a start that is a polynomial has ten parts, as before ADR 126.
    assert all(len(step) == 11 for step in steps if step[0] == "ends")


# --- 2. What the chain rule refuses. ---


def test_refuses_a_derivative_at_arguments_that_are_the_same_only_where_they_have_a_value(
    ball: Data,
) -> None:
    """The derivative in y1 at p (p - 1) / (p - 1), and not at p, is not taken."""

    def change(statement: Data, data: Data) -> None:
        atoms = statement["atoms"]
        p, at = atom(statement, "p"), follow(statement, 0, 0, "p", "w")
        atoms.append({"inverse": [["1", [[p, 1]]], ["-1", []]]})
        over = len(atoms) - 1
        member = [["1", [[p, 2], [over, 1]]], ["-1", [[p, 1], [over, 1]]]]
        atoms.append({"follow": [0, 0, [member, alone(atom(statement, "w"))], 0]})
        atoms[at]["follow"][3] = 1
        trivially(statement)

    assert forged(ball, LASTS, change) == (
        f"{MOVED} that moves, at the same arguments, among the atoms"
    )


@pytest.mark.parametrize(
    ("place", "value"), [(1, 2), (3, 1)], ids=["another unknown", "another argument"]
)
def test_refuses_a_change_without_its_own_derivative(ball: Data, place: int, value: int) -> None:
    """The derivative of top.y in y1 at (p, w) is another number, or there is none."""

    def change(statement: Data, data: Data) -> None:
        statement["atoms"][follow(statement, 0, 0, "p", "w")]["follow"][place] = value
        trivially(statement)

    assert forged(ball, LASTS, change) == (
        f"{MOVED} that moves, at the same arguments, among the atoms"
    )


def test_refuses_the_derivative_of_another_definition_with_the_same_unknown(ball: Data) -> None:
    """A copy of the definition, `climb`, with its own unknowns: its derivative is not top's."""

    def change(statement: Data, data: Data) -> None:
        atoms = statement["atoms"]
        [top] = statement["follows"]
        own = [*top["unknowns"], *top["of"]]
        new = {}
        for one in own:
            atoms.append({"name": atoms[one]["name"] + "_2"})
            new[one] = len(atoms) - 1

        def moved(formula: list[Any]) -> list[Any]:
            return [[n, [[new.get(a, a), k] for a, k in powers]] for n, powers in formula]

        climb = {
            "name": "climb",
            "unknowns": [new[one] for one in top["unknowns"]],
            "of": [new[one] for one in top["of"]],
            "rates": [moved(one) for one in top["rates"]],
            "start": [moved(one) for one in top["start"]],
            "clock": new[top["clock"]],
            "until": moved(top["until"]),
            "tangents": [[new[x], i, new[d]] for x, i, d in top["tangents"]],
        }
        statement["follows"].append(climb)
        statement["atoms"][follow(statement, 0, 0, "p", "w")]["follow"][0] = 1
        trivially(statement)

    assert forged(ball, LASTS, change) == (
        f"{MOVED} that moves, at the same arguments, among the atoms"
    )


def test_refuses_a_number_of_a_derivative_of_the_motion_at_arguments_that_move(
    ball: Data,
) -> None:
    def change(statement: Data, data: Data) -> None:
        a1 = follow(statement, 3, None, "p", "w")
        number = follow(statement, 0, None, "p", "w")
        for word in ("start", "always"):
            [[kind, _]] = statement[word]
            statement[word] = [[kind, less(atom(statement, "H"), a1)]]
        assert number != a1
        trivially(statement)

    assert forged(ball, LASTS, change) == (
        "a number of a derivative of a motion that defines numbers changes by a second "
        "derivative, and a definition has order 1, so far"
    )


def test_refuses_a_derivative_in_a_claim_whose_arguments_move(ball: Data) -> None:
    """Its change would be a second derivative."""

    def change(statement: Data, data: Data) -> None:
        jet = follow(statement, 0, 0, "p", "w")
        for word in ("start", "always"):
            [[kind, _]] = statement[word]
            statement[word] = [[kind, less(atom(statement, "H"), jet)]]
        trivially(statement)

    assert forged(ball, LASTS, change) == (
        "the change of a derivative of a number that a motion defines is a second derivative, "
        "and a definition has order 1, so far"
    )


def test_refuses_the_number_of_the_motion_s_own_future_without_derivatives(ball: Data) -> None:
    """Rule 2a of the design is not built: along the free flight itself, top.y(p, w) does not
    change, but nothing here argues that, so it needs its derivatives like any other."""

    def change(statement: Data, data: Data) -> None:
        [top] = statement["follows"]
        del top["tangents"]
        for one in statement["atoms"]:
            if "follow" in one:
                one["follow"][3] = None
        statement["rates"][1][1] = [["-1", []]]
        trivially(statement)

    assert forged(ball, LASTS, change) == (
        f"{MOVED} that moves: give the definition its derivatives along it"
    )


# --- 3. Each number that a change needs has a value. ---


def test_refuses_a_claim_whose_proof_gives_the_number_no_value(ball: Data) -> None:
    """At (c, H) nothing moves, so the change is 0, but the number still needs a value."""

    def change(statement: Data, data: Data) -> None:
        number = follow(statement, 0, None, "p", "w")
        fixed = [alone(atom(statement, "c")), alone(atom(statement, "H"))]
        statement["atoms"][number]["follow"][2] = fixed
        trivially(statement)

    assert forged(ball, LASTS, change) == "a formula may have no value"


def test_refuses_a_link_whose_unknown_is_such_a_number_with_no_value(ball: Data) -> None:
    """The way's link moves its p as top.y(p, w) here: nothing in `fits` gives that a value."""

    def change(statement: Data, data: Data) -> None:
        [link] = statement["by"]["says"][0]["links"]
        link["into"][atom(statement, "p")] = alone(follow(statement, 0, None, "p", "w"))

    assert forged(ball, GOES, change) == "it uses what may have no value"


def strictly(statement: Data, values: bool) -> None:
    """`top.s(p, w) > 0` lasts: at the state, `ends` says the clock at the end is above 0."""
    number = follow(statement, 2, None, "p", "w")
    for word in ("start", "always"):
        statement[word] = [[">", alone(number)]]
    [steps] = statement["proofs"]
    known = next(n for n, step in enumerate(steps) if step[0] == "ends")
    statement["proofs"] = [[*steps[: known + 1], ["sum", ">", alone(number), [["1", [known], []]]]]]
    statement["construction"] = [
        one for one in statement["construction"] if one[0] not in ("start", "always")
    ]
    statement["construction"] += [
        [word, 0, [["normalized", alone(number)]]] for word in ("always", "start")
    ]
    if values:
        statement["values"] = [steps[: known + 1]]


def test_a_claim_above_zero_with_such_a_number_needs_values(ball: Data) -> None:
    assert forged(ball, LASTS, lambda statement, _: strictly(statement, False)) == (
        "`values` does not show that a claim with > has a value at every moment"
    )
    data = copy.deepcopy(ball)
    strictly(data["statements"][number_of(data, LASTS)], True)
    # The way of `goes` that builds on it no longer fits: only what is before it is kept.
    data["theorems"] = data["theorems"][
        : data["theorems"].index(next(one for one in data["theorems"] if one["name"] == LASTS)) + 1
    ]
    data["statements"] = data["statements"][: number_of(data, LASTS) + 1]
    assert said(data)[LASTS][-2:] == [
        "at first: top.s(p, w) > 0",
        "so, from then on: top.s(p, w) > 0",
    ]


# --- 4. A start and a time with roots, one over and logs (Decision 3). ---


VALUES = (
    "the start or the time may have no value at these arguments: show that each root and log "
    "there is of what is above zero, and each one over something of what is not zero"
)
COUNT = (
    "`values` has one fact for each root, one over something and log of the start and the time, "
    "in their order"
)


def ending_step(statement: Data) -> list[Any]:
    [steps] = statement["proofs"]
    [found] = [step for step in steps if step[0] == "ends"]
    step: list[Any] = found
    return step


def test_a_time_with_a_root_is_shown_to_have_a_value_where_it_ends(drifting: Data) -> None:
    lines = said(drifting)[DRIFTS]
    assert lines[2] == (
        "drift.x, drift.s, drift.dx of (k1) are x, s, dx at that moment; each has a value only "
        "where each root and log in the start and the time, and in their derivatives in the "
        "arguments with tangents, is of what is above 0, each one over something there of what "
        "is not 0, sqrt(k1) is above 0, and the motion goes on until that moment"
    )
    assert lines[-1] == "so: 2 * drift.x(k) [jet k1=1] * sqrt(k) - 1 == 0"
    statement = drifting["statements"][number_of(drifting, DRIFTS)]
    # The root sqrt(k1), and one over it for the derivative of the time: two facts.
    assert len(ending_step(statement)) == 12 and len(ending_step(statement)[11]) == 2


ROOT_IN_A_START = """
x, s, z = unknown("x"), unknown("s"), unknown("z")
k1, k2 = unknown("k1"), unknown("k2")
drift = follow(
    "drift", [(x, 1), (s, 1), (z, 0)], of=[k1, k2], start=lambda: [(x, 0), (s, 0), (z, sqrt(k2))],
    clock=s, at_time=lambda: sqrt(k1), where=[k1 > 0, k2 > 0],
)


def kept():
    return [s >= 0, x - s >= 0, s - x >= 0, z - sqrt(k2) >= 0, sqrt(k2) - z >= 0]


@theorem
def it_drifts():
    with given(k2 > 0):
        return lasts(drift.motion, always=[], never_falls=kept())


@theorem
def where_it_stops():
    with given(k1 > 0, k2 > 0):
        return joined(
            [it_drifts], drift.motion, once=[x - sqrt(k1) == 0, s - sqrt(k1) == 0],
            start=drift.starts(), first=s - sqrt(k1) >= 0,
        )


@theorem
def it_stops_in_time():
    with given(k1 > 0, k2 > 0):
        return lasts_for(
            k1 + 1, drift.motion, clock=s, box=[(x, 0, k1 + 1), (z, 0, k2 + 1)], always=[],
            never_falls=kept(), at_end=[s - sqrt(k1) >= 0],
        )


a, b = unknown("a"), unknown("b")


@theorem
def it_ends_where_it_drifted():
    with given(a > 0, b > 0):
        return show(
            drift.end(x)(a, b) - drift.end(s)(a, b) == 0,
            using=[ends(drift, at=[a, b], first=where_it_stops, goes=it_stops_in_time)],
        )
"""


def test_ends_writes_the_start_of_each_unknown_at_the_arguments() -> None:
    """z starts at sqrt(k2), which `ends` at (a, b) works out as sqrt(b), with the start of each
    unknown, though no fact here has it: z - sqrt(k2) at the start is 0."""
    data = written(ROOT_IN_A_START)
    assert (
        words_of(data, "it_ends_where_it_drifted")[-1] == "so: drift.x(a, b) - drift.s(a, b) == 0"
    )


ONE_OVER_IN_A_START = (
    ROOT_IN_A_START.replace("sqrt(k2)", "1 / (1 + k2**2)")
    .replace(
        "never_falls=kept())",
        "never_falls=kept(), example=EXAMPLE)",
    )
    .replace("first=s - sqrt(k1) >= 0,", "first=s - sqrt(k1) >= 0, example=EXAMPLE,")
    .replace("at_end=[s - sqrt(k1) >= 0],", "at_end=[s - sqrt(k1) >= 0], example=EXAMPLE,")
    .replace("EXAMPLE", "[x == 0, s == 0, z == 1 / 2, k1 == 1, k2 == 1]")
)


def test_the_start_that_ends_cites_is_one_over_something_as_the_definition_writes_it() -> None:
    """z starts at 1 / (1 + k2^2). `drift.starts()` says z - 1 / (1 + k2^2) == 0 with one over
    1 + k2^2 as one atom, as the definition writes its start, and not multiplied out, which the
    checker would not read as that start."""
    data = written(ONE_OVER_IN_A_START)
    assert (
        words_of(data, "it_ends_where_it_drifted")[-1] == "so: drift.x(a, b) - drift.s(a, b) == 0"
    )


def test_refuses_a_root_of_what_is_only_not_below_zero(drifting: Data) -> None:
    """A root of what may be 0 has a value and no derivative there, so `>=` does not do."""

    def change(statement: Data, data: Data) -> None:
        [steps] = statement["proofs"]
        k = alone(atom(statement, "k"))
        steps.insert(0, ["given", ">=", k, False])
        for step in steps[1:]:
            _shift_facts(step)
        ending_step(statement)[11][0] = 0

    assert forged(drifting, DRIFTS, change) == VALUES


def _shift_facts(step: list[Any]) -> None:
    """A step after one more fact at the start: each fact that it names is one later."""
    word = step[0]
    if word in ("sum", "absurd"):
        step[3] = [
            [n, [one + 1 if one >= 0 else one for one in facts], *rest]
            for n, facts, *rest in step[3]
        ]
    elif word == "exists":
        step[2] += 1
    elif word == "equal":
        step[2] += 1
        step[3] += 1
    elif word == "ends":
        for place in (5, 8):
            step[place] = [one + 1 for one in step[place]]
        step[9] = [one + 1 for one in step[9]]
        step[10] += 1
        step[11] = [one + 1 for one in step[11]]
    elif word == "at_end":
        step[5] = [one + 1 for one in step[5]]


@pytest.mark.parametrize(
    "values",
    [lambda found: found[:1], lambda found: found[::-1], None],
    ids=["one short", "out of order", "none"],
)
def test_refuses_values_that_are_not_one_fact_for_each_in_order(
    drifting: Data, values: Callable[[list[int]], list[int]] | None
) -> None:
    """One short: one over the root, which the derivative of the time needs for the clock's jet."""

    def change(statement: Data, data: Data) -> None:
        step = ending_step(statement)
        if values is None:
            del step[11]
        else:
            step[11] = values(step[11])

    assert forged(drifting, DRIFTS, change) == (
        VALUES if values and len(values([1, 2])) == 2 else COUNT
    )


def test_refuses_a_root_of_the_exact_number_zero(drifting: Data) -> None:
    """At k1 = 0 the root folds to 0, and what it is of is 0: no fact `0 > 0` is there."""

    def change(statement: Data, data: Data) -> None:
        ending_step(statement)[2] = [[]]

    assert forged(drifting, DRIFTS, change) == VALUES


def test_refuses_a_tangent_that_starts_at_what_is_one_only_where_it_has_a_value(
    drifting: Data,
) -> None:
    """dx starts at (k1 - 1) / (k1 - 1) - 1, which is 0 where it has a value, and has none at
    k1 = 1: what is written is listed, and not the derivative alone."""

    def change(statement: Data, data: Data) -> None:
        atoms = statement["atoms"]
        k1 = atom(statement, "k1")
        atoms.append({"inverse": [["1", [[k1, 1]]], ["-1", []]]})
        over = len(atoms) - 1
        [drift] = statement["follows"]
        drift["start"][2] = [["1", [[k1, 1], [over, 1]]], ["-1", [[over, 1]]], ["-1", []]]

    assert forged(drifting, DRIFTS, change) == COUNT


# --- 5. A number stands only for one of the same definition, in every new reader. ---


def test_a_way_takes_a_number_only_of_the_same_definition(ball: Data) -> None:
    """The way's joined puts the lasts in, whose `top` falls at the rate 1, not 2."""

    def change(statement: Data, data: Data) -> None:
        statement["follows"][0]["rates"][1] = [["-2", []]]

    assert forged(ball, GOES, change) == (
        "a number that a motion defines may stand only for the same number of the same motion, "
        "as written"
    )


# --- 6. Numbers the same for all. ---


def test_numbers_the_same_for_all_print_the_definition_first(ball: Data) -> None:
    assert said(ball)[SAME] == [
        *DEFINITION,
        "there is a number C, the same for all of this, with which all that follows is so",
        "given: w > 0",
        "so: w * C - top.s(p, w) >= 0",
    ]


def around(statement: Data, *, listed: list[int] | None = None) -> Data:
    """The lasts of Example 1 inside numbers the same for all, with C, the formula 1/2, given."""
    inner = {key: value for key, value in copy.deepcopy(statement).items() if key != "atoms"}
    atoms = copy.deepcopy(statement["atoms"])
    atoms.append({"name": "C"})
    chosen = len(atoms) - 1
    inner["given"].append(["==", [["1", [[chosen, 1]]], ["-1/2", []]]])
    inner["construction"].append(
        ["given", len(inner["given"]) - 1, [["normalized", inner["given"][-1][1]]]]
    )
    inner["fixed"].append(chosen)
    return {
        "rule": "same_for_all",
        "atoms": atoms,
        "inner": inner,
        "chosen": [[chosen, listed or []]],
        "choice": [[[["1/2", []]], len(inner["given"]) - 1]],
        "defined": [[]],
        "claimed": [],
        "construction": [],
    }


def test_refuses_a_chosen_number_in_a_number_that_a_hypothesis_holds(ball: Data) -> None:
    """With `H - top.y(p + C, w) >= 0` taken at first, C could be chosen to leave it no value,
    and then no motion meets it, whatever the claim."""

    def change(statement: Data, data: Data) -> None:
        wrapped = around(statement)
        atoms, chosen = wrapped["atoms"], wrapped["chosen"][0][0]
        p, w = atom(statement, "p"), atom(statement, "w")
        atoms.append({"follow": [0, 0, [[["1", [[p, 1]]], ["1", [[chosen, 1]]]], alone(w)], None]})
        moved = len(atoms) - 1
        claim = less(atom(statement, "H"), moved)
        inner = wrapped["inner"]
        for word in ("start", "always"):
            inner[word] = [[">=", claim]]
        inner["construction"] = [
            one if one[0] not in ("start", "always") else [one[0], 0, [["normalized", claim]]]
            for one in inner["construction"]
        ]
        statement.clear()
        statement.update(wrapped)

    assert forged(ball, LASTS, change) == (
        "a number that a motion defines, in what is taken for true of the motion, is at a number "
        "or a field that is chosen: a bad choice would leave it no value, and the statement would "
        "say nothing. Say it in what is shown"
    )


def test_refuses_an_argument_of_a_definition_in_a_list(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        wrapped = around(statement, listed=[atom(statement, "v1")])
        statement.clear()
        statement.update(wrapped)

    assert forged(ball, LASTS, change) == (
        "an unknown or an argument of a motion that defines numbers is a number the same for all, "
        "or in a list"
    )


def test_refuses_such_a_number_in_the_formula_of_a_number(ball: Data) -> None:
    """A formula is made of its list by sums, products and divisions alone."""

    def change(statement: Data, data: Data) -> None:
        wrapped = around(statement, listed=[atom(statement, "p"), atom(statement, "w")])
        wrapped["choice"][0][0] = alone(follow(statement, 2, None, "p", "w"))
        statement.clear()
        statement.update(wrapped)

    assert forged(ball, LASTS, change) == (
        "a number is made of sums, products, and divisions of its list alone, so far: not of a "
        "root, pi, e to a power, a log, a wave, a field, a floor, a least, or an integral"
    )


# --- 7. A method, and the proofs that have no motion at hand. ---


WORKED_OUT = (
    "a method works out exact fractions, and a number that a motion defines is none: it is not in "
    "what a method keeps, asks, works out, counts, or where it is, so far"
)


def number_at_the_state(statement: Data) -> list[Any]:
    return alone(follow(statement, 2, None, "p", "w"))


@pytest.mark.parametrize("word", ["keeps", "place", "so_far", "count", "ask", "starts"])
def test_a_method_works_out_no_such_number(ball: Data, word: str) -> None:
    """Such a number in a method's start or place, taken whole by a proof about its numbers or by
    an answer from later, would have a value where it has none."""

    def change(statement: Data, data: Data) -> None:
        method, number = statement["method"], number_at_the_state(statement)
        if word == "count":
            method["count"] = [number, [["1", []]]]
        elif word == "ask":
            method["tree"] = {
                "ask": [">", number],
                "value": [],
                "yes": method["tree"],
                "no": method["tree"],
            }
        elif word == "starts":
            method["starts"] = [[atom(statement, "y"), number]]
        else:
            method[word] = [[">=", number]]

    assert forged(ball, TELLS, change) == WORKED_OUT


def test_a_split_on_fixed_numbers_is_about_no_such_number(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        statement["by"] = {
            "either_fixed": [">", alone(follow(statement, 2, None, "p", "w"))],
            "value": [],
            "sides": [0, 0],
        }

    assert forged(ball, GOES, change) == (
        "a split on fixed numbers is about no number that a motion defines, so far"
    )


def test_the_proofs_about_a_method_s_numbers_have_no_definitions(
    ball: Data, monkeypatch: pytest.MonkeyPatch
) -> None:
    """They are safe only so: pinned, so that a later change that gives them definitions breaks
    this test, and not the checker. The joined of each answer has them, so that `ends` runs."""
    seen: dict[str, list[bool]] = {"method": [], "joined": []}

    class Method(Run):
        def go(self, steps: Any) -> Run:
            seen["method"].append(bool(self.definitions))
            return super().go(steps)

    class Joined(Run):
        def go(self, steps: Any) -> Run:
            seen["joined"].append(bool(self.definitions))
            return super().go(steps)

    monkeypatch.setattr(rules_methods, "Run", Method)
    monkeypatch.setattr(witnesses, "Run", Joined)
    said(ball)
    assert seen["method"] and not any(seen["method"])
    assert any(seen["joined"])


# --- 8. Where each rule takes such a number, part by part (Decision 1). ---


def other_part(rule: str) -> str:
    return (
        f"a number that a motion defines is not in this part of what the rule {rule} says, so far"
    )


def as_rule(rule: str, **parts: Any) -> Callable[[Data, Data], None]:
    """The lasts of Example 1 as another rule, with such a number in one part."""

    def change(statement: Data, data: Data) -> None:
        claim = statement["start"][0]
        for word in ("events", "values"):
            statement.pop(word, None)
        statement.update({"rule": rule, "start": [], "always": [], "goal": []})
        for word, where in parts.items():
            statement[word] = [claim] if where == "claim" else where(statement, claim)

    return change


@pytest.mark.parametrize(
    ("rule", "parts"),
    [
        ("happens", {"goal": "claim"}),
        ("eventually", {"goal": "claim"}),
        ("hits", {"start": "claim"}),
        ("joined", {"always": "claim", "first": lambda s, c: c}),
        ("joined", {"always": "claim", "by": lambda s, c: [alone(atom(s, "p")), c[1]]}),
    ],
    ids=["the goal of happens", "the goal of eventually", "the start of hits", "first", "by"],
)
def test_refuses_such_a_number_in_a_part_that_its_rule_does_not_take(
    ball: Data, rule: str, parts: dict[str, Any]
) -> None:
    why = forged(ball, LASTS, as_rule(rule, **parts))
    assert why == other_part(rule)


def test_refuses_such_a_number_in_the_moment_of_a_way(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        [part] = statement["ways"][0]["says"]
        part.update(
            {
                "goal": part.pop("always"),
                "always": [],
                "first": [">=", number_at_the_state(statement)],
            }
        )

    assert forged(ball, GOES, change) == other_part("goes")


def test_refuses_such_a_number_in_the_rates_of_goes(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        statement["rates"][0][1] = number_at_the_state(statement)

    assert forged(ball, GOES, change) == (
        "a number that a motion defines is in the rates of lasts, happens, hits, eventually, "
        "joined alone, so far"
    )


def test_refuses_such_a_number_in_the_direction_of_a_derivative(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        p, w = atom(statement, "p"), atom(statement, "w")
        statement["tangent"] = [[p, w, number_at_the_state(statement)]]

    assert forged(ball, GOES, change) == (
        "a number that a motion defines is not in the direction of a derivative in the start, so "
        "far"
    )


@pytest.mark.parametrize("first", ["a direction", "a moved number"])
def test_refuses_such_a_number_in_a_later_move_of_derivatives_in_the_start(
    ball: Data, first: str
) -> None:
    """The newer field of derivatives in the start (ADR 125) has several moves: such a number is
    refused in the direction of the second, after a direction or after a moved number, with the
    words for the older field."""

    def change(statement: Data, data: Data) -> None:
        p, w = atom(statement, "p"), atom(statement, "w")
        before = (
            {"unknown": atom(statement, "c")}
            if first == "a moved number"
            else {"along": [[p, [["1", []]]], [w, []]]}
        )
        statement["in_start"] = {
            "moves": [before, {"along": [[p, []], [w, number_at_the_state(statement)]]}],
            "blocks": [[[1, 0], [[p, p], [w, w]]], [[0, 1], [[p, p], [w, w]]]],
        }

    assert forged(ball, GOES, change) == (
        "a number that a motion defines is not in the direction of a derivative in the start, so "
        "far"
    )


def test_refuses_such_a_number_in_when(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        statement["when"] = [[">=", number_at_the_state(statement)]]

    assert forged(ball, LASTS, change) == (
        "a number that a motion defines is not in what a rule reads beside its rates and claims, "
        "such as what counts down, a share, the level of an event or when, so far"
    )


def test_refuses_such_a_number_in_a_motion_with_events(ball: Data) -> None:
    """An event's exact witness meets the start and what holds at every moment."""

    def change(statement: Data, data: Data) -> None:
        statement["events"] = [{"steps": [], "when": [], "proofs": []}]

    assert forged(ball, LASTS, change) == (
        "a number that a motion defines is not in the start, or in what holds at every moment, of "
        "a motion with events, so far"
    )


# --- 9. A split on the whole life of a claim with such a number. ---


def test_a_split_on_a_claim_with_such_a_number_shows_that_it_has_a_value(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        statement["by"] = {
            "either": [">", number_at_the_state(statement)],
            "form": "always",
            "number": None,
            "clock": None,
            "after": None,
            "value": [],
            "sides": [0, 0],
        }

    assert forged(ball, GOES, change) == "the claim may have no value at some moment"


# --- 7, again: the ways of goes and the endings of tells, with `ends` at the state. ---


def test_a_way_and_an_ending_say_what_a_motion_defines(ball: Data) -> None:
    words = said(ball)
    assert words[GOES][len(DEFINITION) :] == [
        *WITH_AIR,
        "c, H never change",
        "given: c >= 0",
        "at every moment: w > 0",
        "at first: H - top.y(p, w) >= 0",
        "for each motion from such a start, it goes one of these ways, which is then true of it:",
        "the way 'stays low' says that all of this is so",
        "from the start on: H - top.y(p, w) >= 0",
    ]
    assert words[TELLS][-2:] == [
        "the answer 'at once' says that all of this is so",
        "at the start or later, unless the motion ends first: -w0 + top.s(p, w) == 0",
    ]


PUT_IN = (
    TOP
    + """

p0, w0 = unknown("p0"), unknown("w0")
ends_there = ends(top, at=[p0, w0], first=where_it_turns, goes=it_turns_in_time)


@theorem
def its_energy_never_rises():
    with given(c >= 0):
        return lasts(
            [(p, w), (w, -c * w**2 - 1)], always=[], never_falls=[H - p - w**2 / 2 >= 0],
            throughout=[w >= 0],
        )


@theorem
def it_stays_below_the_top_from_its_start():
    with given(c >= 0, w0 > 0):
        return joined(
            [its_energy_never_rises.where([(H, top.end(y)(p0, w0))])],
            [(p, w), (w, -c * w**2 - 1)],
            always=[top.end(y)(p0, w0) - p >= 0],
            start=[p == p0, w == w0],
            throughout=[w >= 0],
            using=[ends_there],
        )
"""
)


def test_a_theorem_put_in_with_such_a_number_in_joined_takes_what_ends_says() -> None:
    """The top from the start, top.y(p0, w0), has a value by `ends` at (p0, w0), so it may stand for
    the fixed H of a theorem about the motion: the formula put in is asked to have a value with
    what `ends` says, as each claim that the theorem needs is."""
    lines = words_of(written(PUT_IN), "it_stays_below_the_top_from_its_start")
    assert lines[-1] == "so, from then on: -p + top.y(p0, w0) >= 0"


@pytest.mark.parametrize("said", ["once", "up_to"])
def test_what_is_so_up_to_a_moment_keeps_to_the_unknowns_of_a_defined_number(said: str) -> None:
    """A defined number in what is so up to a first moment is read as in what is so at it: so an
    argument of the motion that defines it may not be in what is given too."""
    program = PUT_IN.replace(
        "always=[top.end(y)(p0, w0) - p >= 0],",
        f"{said}=[top.end(y)(p0, w0) - p >= 0], first=-w >= 0, after=True,",
    ).replace("with given(c >= 0, w0 > 0):", "with given(c >= 0, w0 > 0, y1 >= 0):")
    assert problem(program).startswith(
        "the unknowns and arguments of a motion that defines numbers are its own"
    )


PUT_IN_WITH_NOTHING_TO_SHOW = (
    TOP
    + """

p0, w0 = unknown("p0"), unknown("w0")
ends_there = ends(top, at=[p0, w0], first=where_it_turns, goes=it_turns_in_time)


@theorem
def its_square_never_falls():
    return lasts([(p, w), (w, -c * w**2 - 1)], always=[], never_falls=[H**2 >= 0])


@theorem
def the_square_of_the_top_never_falls():
    with given(c >= 0, w0 > 0):
        return joined(
            [its_square_never_falls.where([(H, top.end(y)(p0, w0))])],
            [(p, w), (w, -c * w**2 - 1)],
            always=[top.end(y)(p0, w0) ** 2 >= 0],
            using=[ends_there],
        )
"""
)


def test_a_link_with_nothing_to_show_keeps_what_ends_said_where_it_was_put_in() -> None:
    """The theorem is given nothing, takes nothing for true at every moment, has the same rates
    and no bound: the link has no proof of its own, and the writer gives it what was true when it
    was reached. That holds what `ends` said too, with which the placement was checked."""
    data = written(PUT_IN_WITH_NOTHING_TO_SHOW)
    lines = words_of(data, "the_square_of_the_top_never_falls")
    assert lines[-1] == "so, from then on: top.y(p0, w0)**2 >= 0"


# --- 10. The new change, at the places that refused it before. ---


def test_the_prover_asks_for_derivatives_where_a_number_s_arguments_move() -> None:
    head, tail = TOP.split("@theorem\ndef how_it_moves_with_the_start")
    free_ball = "@theorem\ndef a_free_ball" + tail.split("@theorem\ndef a_free_ball")[1]
    free_ball = free_ball.split("@theorem\ndef the_top_with_no_air")[0]
    program = (
        head.replace("    along=[(y1, [(y, a1), (v, b1)]), (v1, [(y, a2), (v, b2)])],\n", "")
        + 'p, w, H = unknown("p"), unknown("w"), unknown("H")\n'
        + free_ball
        + """
@theorem
def it_needs_them():
    return lasts(
        [(p, w), (w, -1)],
        always=[],
        never_falls=[H - top.end(y)(p, w) >= 0],
        throughout=[w > 0],
        using=[ends(top, at=[p, w], first=where_it_turns, goes=it_turns_in_time)],
        example=[p == 0, w == 1, H == 1],
        meets=[a_free_ball_from_here_goes_that_high],
    )
"""
    )
    assert problem(program) == (
        "top.y(p, w) changes as y1 does here, and that needs its derivative in y1: give top its "
        "derivatives along it, as along=[(y1, [(x, dx), ...])]"
    )


def test_a_partial_derivative_of_such_a_number_is_still_refused() -> None:
    """The chain rule is for a motion's change; `partial` still takes smooth formulas alone."""
    program = TOP.split("@theorem\ndef it_keeps_its_speed_and_height")[0] + dedent("""
        p, w = unknown("p"), unknown("w")


        @theorem
        def a_partial():
            return show(partial(top.end(y)(p, w), p) == 0)
        """)
    assert problem(program) == "partial needs a smooth formula in real unknowns"


FOLLOWS_IN_LASTS = (
    TOP
    + """

@theorem
def the_ball_stays_below():
    with given(c >= 0):
        return lasts(
            [(p, w), (w, -c * w**2 - 1)],
            always=[],
            never_falls=[H - top.end(y)(p, w) >= 0],
            throughout=[w > 0],
            using=[ends_here, at_end(top, at=[p, w], first=where_it_turns_with_the_start)],
            example=[p == 0, w == 1, c == 0, H == 1],
            meets=[a_free_ball_from_here_goes_that_high],
            so=WHAT_FOLLOWS,
        )
"""
)


@pytest.mark.parametrize(
    ("what_follows", "said_as"),
    [
        ("[H - p >= 0]", "so, from then on: H - top.y(p, w) >= 0 and -p + H >= 0"),
        (
            "[top.end(y)(p, w) - p >= 0]",
            "so, from then on: H - top.y(p, w) >= 0 and -p + top.y(p, w) >= 0",
        ),
    ],
    ids=["of plain unknowns", "of such a number"],
)
def test_what_follows_in_lasts_is_shown_with_what_ends_says(
    what_follows: str, said_as: str
) -> None:
    """H >= top.y(p, w) lasts, and `ends` says that top.y(p, w) is p + w^2/2 at the state, so
    H >= p and top.y(p, w) >= p follow at each moment: their proofs get what `ends` says then,
    as the proofs of what lasts do."""
    data = written(FOLLOWS_IN_LASTS.replace("WHAT_FOLLOWS", what_follows))
    assert words_of(data, "the_ball_stays_below")[-1] == said_as


def test_the_prover_refuses_such_a_number_in_when() -> None:
    program = (
        TOP
        + """

@theorem
def not_when():
    with given(c >= 0):
        return lasts(
            [(p, w), (w, -c * w**2 - 1)],
            always=[],
            never_falls=[w >= 0],
            so=[w >= 0],
            when=[H - top.end(y)(p, w) >= 0],
        )
"""
    )
    assert problem(program) == (
        "a number that a motion defines is not in this part of what the rule says, so far"
    )


def test_a_way_says_such_a_number_in_so_and_not_in_when(ball: Data) -> None:
    """`so` is said, as `always` is, and its proof gets what `ends` says at the state then. `when`
    is taken for true at its moments, as in `lasts`, so it holds none."""
    way = """

when_up = ending("stays low when up", says(SAYS))


@theorem
def a_ball_with_air_stays_below_its_no_air_top_when_up():
    with given(c >= 0):
        return goes(
            [(p, w), (w, -c * w**2 - 1)],
            start=[H - top.end(y)(p, w) >= 0],
            throughout=[w > 0],
            ways=[when_up],
            by=answers(when_up, BECAUSE),
            example=[p == 0, w == 1, c == 0, H == 1],
            meets=[a_free_ball_from_here_goes_that_high],
        )
"""
    in_so = way.replace("SAYS", "so=[H - top.end(y)(p, w) >= 0], when=[w - 1 >= 0]").replace(
        "BECAUSE", "[the_top_with_no_air_never_rises], using=[ends_here]"
    )
    assert words_of(written(TOP + in_so), "a_ball_with_air_stays_below_its_no_air_top_when_up")[
        -1
    ] == ("from the start on, at each moment at which w - 1 >= 0: H - top.y(p, w) >= 0")
    in_when = way.replace("SAYS", "so=[w > 0], when=[H - top.end(y)(p, w) >= 0]")
    assert problem(TOP + in_when.replace("BECAUSE", "[]")) == (
        "a number that a motion defines is not in this part of what the rule says, so far"
    )

    def change(statement: Data, data: Data) -> None:
        [part] = statement["ways"][0]["says"]
        part["so"], part["when"] = [[">=", [["1", []]]]], part["always"]

    assert forged(ball, GOES, change) == other_part("goes")


# --- 11. Means and changes over one turn are formulas of one definition (Decision 4). ---


def test_a_mean_over_the_motion_prints_as_the_formula_that_it_is(drifting: Data) -> None:
    """x gathers its rate 1 over the drift, so its mean rate x / s is 1: said as x - s == 0. The
    words say what the formula is, and never "mean"."""
    lines = said(drifting)["its_mean_rate_is_one"]
    assert lines[-1] == "so: drift.x(k) - drift.s(k) == 0"
    assert "mean" not in " ".join(lines)


# --- What a chosen number reaches in a rate (ADR 126, rule 2). ---


CHOSEN_INSIDE = (
    "a root, one over something, a log, or another atom that may have no value, in the rates or in "
    "what is taken for true of the motion, is of a number or a field that is chosen: a bad choice "
    "would leave it no value, and the statement would say nothing. Say it in what is shown"
)
CHOSEN_NUMBER = (
    "a number that a motion defines, in what is taken for true of the motion, is at a number or a "
    "field that is chosen: a bad choice would leave it no value, and the statement would say "
    "nothing. Say it in what is shown"
)


def chosen_in_a_rate(
    statement: Data, value: str, made: Callable[[list[Any], int, Data], list[Any]]
) -> None:
    """Example 1's lasts inside numbers the same for all, with C := `value`, given C - value == 0,
    and one more unknown z, whose rate `made` makes of C."""
    wrapped = around(statement)
    atoms, chosen = wrapped["atoms"], wrapped["chosen"][0][0]
    inner = wrapped["inner"]
    wrapped["choice"][0][0] = [[value, []]] if value != "0" else []
    rest = [] if value == "0" else [[str(-Fraction(value)), []]]
    inner["given"][-1] = ["==", [["1", [[chosen, 1]]], *rest]]
    inner["construction"][-1] = [
        "given",
        len(inner["given"]) - 1,
        [["normalized", inner["given"][-1][1]]],
    ]
    rate = made(atoms, chosen, statement)
    atoms.append({"name": "z"})
    inner["rates"].append([len(atoms) - 1, rate])
    statement.clear()
    statement.update(wrapped)


def the_top_s_time_at(atoms: list[Any], chosen: int, statement: Data) -> list[Any]:
    """top.s(w, C), which at C = -1 has no value anywhere: v1 = -1 starts at the top."""
    atoms.append({"follow": [0, 2, [alone(atom(statement, "w")), alone(chosen)], None]})
    return alone(len(atoms) - 1)


def a_root(atoms: list[Any], chosen: int, statement: Data) -> list[Any]:
    atoms.append({"root": [["1", [[chosen, 1]]], ["-2", []]]})
    return alone(len(atoms) - 1)


def one_over(atoms: list[Any], chosen: int, statement: Data) -> list[Any]:
    atoms.append({"inverse": [["1", [[chosen, 1]]]]})
    return alone(len(atoms) - 1)


def a_log(atoms: list[Any], chosen: int, statement: Data) -> list[Any]:
    atoms.append({"inverse": [["1", [[chosen, 1]]], ["-2", []]]})
    atoms.append({"log": [["1", [[chosen, 1]]], ["-2", []]]})
    return alone(len(atoms) - 1)


def test_refuses_a_number_that_a_motion_defines_at_a_chosen_number_in_a_rate(ball: Data) -> None:
    """A motion obeys its rates only where they have a value, so a rate is taken for true, as
    `throughout` is: with C := -1, z' = top.s(w, C) has no value, no motion is spoken of, and the
    statement says nothing."""
    change = lambda statement, _: chosen_in_a_rate(statement, "-1", the_top_s_time_at)  # noqa: E731
    assert forged(ball, LASTS, change) == CHOSEN_NUMBER


@pytest.mark.parametrize("made", [a_root, one_over, a_log], ids=["root", "one over", "log"])
def test_refuses_what_has_a_value_only_somewhere_of_a_chosen_number_in_a_rate(
    ball: Data, made: Callable[[list[Any], int, Data], list[Any]]
) -> None:
    """ADR 110 did not refuse these: with C := 0, sqrt(C - 2), 1 / C or log(C - 2) has no value."""
    assert forged(ball, LASTS, lambda statement, _: chosen_in_a_rate(statement, "0", made)) == (
        CHOSEN_INSIDE
    )


def test_the_prover_refuses_a_root_of_a_chosen_number_in_a_rate() -> None:
    program = """
    x, C = unknown("x"), unknown("C")


    @theorem
    def a_root_in_a_rate():
        return same_for_all(
            [(C, 3)],
            of=[],
            show=lambda: lasts([(x, sqrt(C - 2))], always=[], never_falls=[x >= 0]),
        )
    """
    assert problem(program) == CHOSEN_INSIDE


CHOSEN_FIELD = (
    TOP
    + """
q, z, k = unknown("q"), unknown("z"), unknown("k")
U = field("U", "1", of=[q], order=2)


@theorem
def a_chosen_field_in_a_rate():
    with given(k > 0, w > 0):
        return same_for_all(
            [(U, k * q**2 / 2)],
            of=[k],
            show=lambda: lasts(
                [(p, 0), (z, top.end(s)(U(p), w))], always=[], never_falls=[p >= 0]
            ),
        )
"""
)


def test_refuses_a_chosen_field_in_a_number_that_a_motion_defines(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The prover refuses it, and so does the second checker, given the file that the prover
    writes when it does not ask."""
    assert [one.message for one in ran(CHOSEN_FIELD).problems] == [CHOSEN_NUMBER]
    from totum.language import theorems

    monkeypatch.setattr(theorems, "_ask_no_defined_numbers", lambda *_: None)
    data = written(CHOSEN_FIELD)
    monkeypatch.undo()
    problems = certificates.check(data).problems
    assert problems == [f"a_chosen_field_in_a_rate: {CHOSEN_NUMBER}"]


# --- What the writer puts in for a time, and a time with a division. ---


NO_TANGENTS = (
    DRIFT.split("@theorem\ndef how_it_drifts_with_k")[0].replace(
        "    along=[(k1, [(x, dx)])],\n", ""
    )
    + """
@theorem
def its_mean_rate_is_one():
    with given(k > 0):
        return show(
            drift.end(x)(k) - drift.end(s)(k) == 0,
            using=[ends(drift, at=[k], first=where_it_stops, goes=it_stops_in_time)],
        )
"""
)


def test_a_time_with_a_root_and_no_tangents_is_written_and_checked() -> None:
    """The checker differentiates the time along each argument, tangents or not."""
    lines = said(written(NO_TANGENTS))["its_mean_rate_is_one"]
    assert lines[0].endswith("it ends at the moment s is sqrt(k1)")
    assert lines[-1] == "so: drift.x(k) - drift.s(k) == 0"


TIMED = """
x, s, w, z = unknown("x"), unknown("s"), unknown("w"), unknown("z")
k1 = unknown("k1")
drift = follow("drift", [(x, 1), (s, 1)], of=[k1], start=[(x, 0), (s, 0)], clock=s, at_time=TIME)


@theorem
def it_takes_its_time():
    return lasts([(z, drift.end(s)(w)), (w, 0)], always=[], never_falls=[w - 1 >= 0])
"""


@pytest.mark.parametrize(
    ("time", "said_as"),
    [
        ("atan(k1) + 1", "atan(k1) + 1"),
        (
            "erf(k1) + 2",
            "2 * erf_integral(k1) * (1 / (sqrt(pi))) + 2 * sqrt(pi) * (1 / (sqrt(pi)))",
        ),
        ("sin(k1) + 2", "sin(k1) + 2"),
        ("1 / (1 + k1**2)", "(1 / (k1**2 + 1))"),
    ],
    ids=["atan", "erf", "a wave", "one over"],
)
def test_a_time_of_any_kind_that_a_definition_takes_is_written_and_checked(
    time: str, said_as: str
) -> None:
    """Its derivatives ask for one over 1 + p^2, e to the -p^2, the other wave, or one over what it
    divides by, which the writer puts in. erf(k1) is 2/sqrt(pi) times erf's integral, so `until`
    is written with the clock times sqrt(pi)/sqrt(pi), which is 1 wherever the time has a value,
    and the time is said as it is written."""
    lines = said(written(TIMED.replace("TIME", time)))["it_takes_its_time"]
    assert lines[0].endswith(f"it ends at the moment s is {said_as}")


RATIO = """
x, s = unknown("x"), unknown("s")
k1, k = unknown("k1"), unknown("k")
ratio = follow(
    "ratio", [(x, 1), (s, 1)], of=[k1], start=[(x, 0), (s, 0)], clock=s,
    at_time=k1 / (1 + k1**2),
)
kept = [s >= 0, x - s >= 0, s - x >= 0]


@theorem
def it_drifts():
    return lasts(ratio.motion, always=[], never_falls=kept)


@theorem
def where_it_stops():
    with given(k1 > 0):
        return joined(
            [it_drifts], ratio.motion, once=[x - k1 / (1 + k1**2) == 0], start=ratio.starts(),
            first=s - k1 / (1 + k1**2) >= 0,
        )


@theorem
def it_stops_in_time():
    with given(k1 > 0):
        return lasts_for(
            1, ratio.motion, clock=s, box=[(x, 0, 1)], always=[], never_falls=kept,
            at_end=[s - k1 / (1 + k1**2) >= 0],
        )


@theorem
def where_it_ends():
    with given(k > 0):
        return show(
            ratio.end(x)(k) * (1 + k**2) - k == 0,
            using=[ends(ratio, at=[k], first=where_it_stops, goes=it_stops_in_time)],
        )
"""


def test_a_time_with_a_division_ends_where_the_time_has_a_value() -> None:
    """The prover writes `until` as one fraction, the clock times (k1^2 + 1) / (k1^2 + 1). It
    rises at the rate 1 wherever the time has a value, which `values` shows at the arguments."""
    data = written(RATIO)
    statement = data["statements"][number_of(data, "where_it_ends")]
    assert len(ending_step(statement)) == 12
    lines = said(data)["where_it_ends"]
    assert lines[0].endswith("it ends at the moment s is k1 * (1 / (k1**2 + 1))")
    assert lines[-1] == "so: -k + k**2 * ratio.x(k) + ratio.x(k) == 0"


GROWS = """
x, s = unknown("x"), unknown("s")
k1 = unknown("k1")
grow = follow(
    "grow", [(x, 1), (s, 1)], of=[k1], start=[(x, 0), (s, 0)], clock=s,
    at_time=lambda: log(1 + k1**2) + 1,
)
kept = [s >= 0, x - s >= 0, s - x >= 0]


@theorem
def it_drifts():
    return lasts(grow.motion, always=[], never_falls=kept)


@theorem
def where_it_stops():
    return joined(
        [it_drifts], grow.motion, once=[x - log(1 + k1**2) - 1 == 0], start=grow.starts(),
        first=s - log(1 + k1**2) - 1 >= 0,
    )


@theorem
def it_stops_in_time():
    return lasts_for(
        k1**2 + 2, grow.motion, clock=s, box=[(x, 0, k1**2 + 2)], always=[], never_falls=kept,
        at_end=[s - log(1 + k1**2) - 1 >= 0],
    )
"""


@pytest.mark.parametrize(
    ("program", "definition", "at", "claim", "said_as"),
    [
        (DRIFT, "drift", "4", "drift.end(x)(4) - 2 == 0", "so: drift.x(4) - 2 == 0"),
        (RATIO, "ratio", "1", "2 * ratio.end(x)(1) - 1 == 0", "so: 2 * ratio.x(1) - 1 == 0"),
        (GROWS, "grow", "0", "grow.end(x)(0) - 1 == 0", "so: grow.x(0) - 1 == 0"),
    ],
    ids=["a root of a square", "one over a number", "the log of one"],
)
def test_ends_at_numbers_shows_a_value_of_each_root_one_over_and_log_as_written(
    program: str, definition: str, at: str, claim: str, said_as: str
) -> None:
    """sqrt(k1) at 4 is 2, 1 / (1 + k1^2) at 1 is 1/2, and log(1 + k1^2) at 0 is 0, so none of
    them is in the start or the time at those numbers. The checker still asks a fact of each as
    written, at the numbers: 4 > 0, 2 != 0 and 1 > 0."""
    data = written(
        program
        + f"""

@theorem
def at_a_number():
    return show(
        {claim},
        using=[ends({definition}, at=[{at}], first=where_it_stops, goes=it_stops_in_time)],
    )
"""
    )
    assert words_of(data, "at_a_number")[-1] == said_as


TWO_ROOTS = """
x, s = unknown("x"), unknown("s")
k1, k2 = unknown("k1"), unknown("k2")
drift = follow(
    "drift", [(x, 1), (s, 1)], of=[k1, k2], start=[(x, 0), (s, 0)], clock=s,
    at_time=lambda: sqrt(k1) * sqrt(k2), where=[k1 > 0, k2 > 0],
)
kept = [s >= 0, x - s >= 0, s - x >= 0]


@theorem
def it_drifts():
    return lasts(drift.motion, always=[], never_falls=kept)


@theorem
def where_it_stops():
    with given(k1 > 0, k2 > 0):
        return joined(
            [it_drifts], drift.motion,
            once=[x - sqrt(k1) * sqrt(k2) == 0, s - sqrt(k1) * sqrt(k2) == 0],
            start=drift.starts(), first=s - sqrt(k1) * sqrt(k2) >= 0,
        )


@theorem
def it_stops_in_time():
    with given(k1 > 0, k2 > 0):
        return lasts_for(
            k1 + k2 + 1, drift.motion, clock=s, box=[(x, 0, k1 + k2 + 1)], always=[],
            never_falls=kept, at_end=[s - sqrt(k1) * sqrt(k2) >= 0],
        )


a, b = unknown("a"), unknown(SECOND)


@theorem
def it_ends_where_it_drifted():
    with given(a > 0, b > 0):
        return show(
            drift.end(x)(a, b) - drift.end(s)(a, b) == 0,
            using=[ends(drift, at=[a, b], first=where_it_stops, goes=it_stops_in_time)],
        )
"""


@pytest.mark.parametrize(
    ("second", "said_as"),
    [
        ('"b"', "so: drift.x(a, b) - drift.s(a, b) == 0"),
        ('"a"', "so: drift.x(a, (a #2)) - drift.s(a, (a #2)) == 0"),
    ],
    ids=["two names", "one name"],
)
def test_ends_keeps_a_fact_of_each_root_also_of_two_unknowns_of_one_name(
    second: str, said_as: str
) -> None:
    """sqrt(k1) sqrt(k2) at (a, b) has a value as a > 0 and b > 0: two facts, which print alike
    when a and b are both named a. The checker asks one of each root."""
    data = written(TWO_ROOTS.replace("SECOND", second))
    assert words_of(data, "it_ends_where_it_drifted")[-1] == said_as


def test_refuses_a_timed_end_whose_clock_is_times_what_is_not_one(drifting: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        [drift] = statement["follows"]
        clock, k1 = drift["clock"], atom(statement, "k1")
        root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
        drift["until"] = [["2", [[clock, 1]]], ["-1", [[root, 1]]]]
        assert k1 >= 0

    assert forged(drifting, DRIFTS, change) == (
        "with `timed`, the formula at which a motion that defines numbers ends is its clock less "
        "the time, as written: the clock is times 1, or times what is 1 wherever the time has a "
        "value"
    )


def test_a_rate_may_lean_on_the_time_for_what_its_derivative_needs() -> None:
    """With the time sqrt(k1), `values` shows k1 > 0, so one over sqrt(k1), which the derivative
    of the rate sqrt(k1) x in k1 asks for, has a value at every moment of the motion. With the
    time k1 nothing shows that, and it is refused when the statement is read."""
    from totum.certificates.statement_reader import _read_statement

    data = written(NO_TANGENTS)
    statement = data["statements"][number_of(data, "its_mean_rate_is_one")]
    [drift] = statement["follows"]
    x, root = (
        drift["unknowns"][0],
        next(n for n, one in enumerate(statement["atoms"]) if "root" in one),
    )
    drift["rates"][0] = [["1", [[x, 1], [root, 1]]]]
    _read_statement(copy.deepcopy(statement))
    drift["until"] = [["1", [[drift["clock"], 1]]], ["-1", [[drift["of"][0], 1]]]]
    with pytest.raises(Refused) as refused:
        _read_statement(statement)
    assert str(refused.value) == (
        "the rates, or the formula at which it ends, may have no derivative where the motion "
        "goes: what that needs is not in the rates of the motion itself"
    )


# --- Refusals by name that no other test here reaches. ---


def test_a_way_s_some_holds_no_such_number(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        atoms = statement["atoms"]
        atoms.append({"name": "m"})
        m = len(atoms) - 1
        statement["ways"][0]["some"] = [m]
        [part] = statement["ways"][0]["says"]
        part["always"] = [[">=", [["1", [[atom(statement, "H"), 1]]], ["-1", [[m, 1]]]]]]
        statement["by"]["some"] = [[m, number_at_the_state(statement), [["1", [[m, 1]]]]]]

    assert forged(ball, GOES, change) == (
        "a number of an ending, or of a way, is a formula of exact numbers, and not of a number "
        "that a motion defines, so far"
    )


def split_on_c(ball: Data, rename: str | None = None, rate: Any = None) -> list[str]:
    """A goes split on c > 0, whose two sides are Example 1's goes, perhaps with the definition
    of its own renamed, or with another rate under the same name."""
    data = copy.deepcopy(ball)
    statements = data["statements"]
    side = number_of(data, GOES)
    here = copy.deepcopy(statements[side])
    if rename is not None:
        here["follows"][0]["name"] = rename
    if rate is not None:
        here["follows"][0]["rates"][1] = rate
    c = alone(atom(here, "c"))
    here["by"] = {"either_fixed": [">", c], "value": [], "sides": [side, side]}
    statements.append(here)
    data["theorems"].append({"name": "split_here", "file": "", "shows": [len(statements) - 1]})
    return [
        one.removeprefix("split_here: ")
        for one in certificates.check(data).problems
        if one.startswith("split_here: ")
    ]


def test_a_split_takes_sides_only_with_the_same_definition(ball: Data) -> None:
    assert split_on_c(ball) == []
    assert split_on_c(ball, rename="climb") == ["a side is about another motion"]
    assert split_on_c(ball, rate=[["-2", []]]) == ["a side is about another motion"]


def test_an_increase_of_such_a_number_is_refused(drifting: Data) -> None:
    """The chain rule is open in `_change` now; `increases` still takes smooth formulas alone."""

    def change(statement: Data, data: Data) -> None:
        [steps] = statement["proofs"]
        number = follow(statement, 0, None, "k")
        steps.insert(
            0, ["increases", atom(statement, "k"), [["1", []]], [["2", []]], alone(number), 0, []]
        )

    assert forged(drifting, "its_mean_rate_is_one", change) == (
        "an increase is only of a polynomial in unknowns, waves, roots, one over a polynomial of "
        "these, e to a power, and logs"
    )


def test_a_number_of_an_assumption_is_no_such_number(ball: Data) -> None:
    """Way's joined takes an assumption for each R; R is put in as top.s(p, w): refused by name."""

    def change(statement: Data, data: Data) -> None:
        atoms = statement["atoms"]
        atoms.append({"name": "R"})
        r = len(atoms) - 1
        statement["assuming"] = [
            {
                "some": [],
                "says": [
                    {"each": [r], "goal": [], "always": [[">=", less(atom(statement, "H"), r)]]}
                ],
            }
        ]
        [link] = statement["by"]["says"][0]["links"]
        statement["by"]["says"][0]["links"] = [
            {"assumed": [0, 0], "each": [[r, number_at_the_state(statement)]], "value": []},
            link,
        ]

    why = forged(ball, GOES, change)
    assert why == (
        "a number of an assumption is a formula of what never changes, and not of a number that "
        "a motion defines, so far"
    ), why


def test_a_method_goes_by_another_only_of_the_same_definition(ball: Data) -> None:
    """`goes_by` compares the endings by the whole definition, as written."""

    def by_another(data: Data, rename: str | None) -> list[str]:
        data = copy.deepcopy(data)
        statements = data["statements"]
        mine = statements[number_of(data, TELLS)]
        other = copy.deepcopy(mine)
        if rename is not None:
            other["follows"][0]["name"] = rename
        statements.append(other)
        here = copy.deepcopy(mine)
        w0 = atom(here, "w0")
        into: list[Any] = [
            alone(n) if "name" in one else None for n, one in enumerate(here["atoms"])
        ]
        here["method"]["tree"] = {
            "statement": len(statements) - 1,
            "into": into,
            "given": [0],
            "bounds": [],
            "steps": [["given", ">", alone(w0), False]],
        }
        statements.append(here)
        data["theorems"].append({"name": "by_another", "file": "", "shows": [len(statements) - 1]})
        return [
            one.removeprefix("by_another: ")
            for one in certificates.check(data).problems
            if one.startswith("by_another: ")
        ]

    assert by_another(ball, None) == []
    assert by_another(ball, "climb") == ["that method gives an answer that is not one here"]


MEETS = (
    TOP
    + """

@theorem(example=[p == 0, w == 1, H == 1], meets=[a_free_ball_from_here_goes_that_high])
def from_here_it_stays_below_h():
    with stated("a free ball from (p, w) gets no higher than H"):
        return show(H - top.end(y)(p, w) >= 0)


@theorem(example=[p == 0, w == 1, H == 1])
def with_no_theorem_that_meets_it():
    with stated("a free ball from (p, w) gets no higher than H"):
        return show(H - top.end(y)(p, w) >= 0)


@theorem
def a_theorem_that_meets_nothing():
    with given(c >= 0):
        return lasts(
            [(p, w), (w, -c * w**2 - 1)],
            always=[],
            never_falls=[H - top.end(y)(p, w) >= 0],
            throughout=[w > 0],
            using=[ends_here, at_end(top, at=[p, w], first=where_it_turns_with_the_start)],
            example=[p == 0, w == 1, c == 0, H == 1],
            meets=[where_it_turns],
        )
"""
)


def test_meets_names_the_theorem_that_says_a_claim_at_the_example() -> None:
    """Only a guard against a theorem about no case at all: no case can work such a number out."""
    result = ran(MEETS)
    assert [one.message for one in result.problems] == [
        "theorem 'with_no_theorem_that_meets_it' fails at its example: the example p = 0, w = 1, "
        "H = 1, as no theorem of `meets` shows it there",
        "theorem 'where_it_turns' in `meets` shows no claim about numbers with nothing given, at "
        "the example's numbers",
    ]
    assert "from_here_it_stays_below_h" in [one.name for one in result.theorems]


@pytest.mark.parametrize(
    "meets",
    ["[a_free_ball_from_here_goes_that_high]", "iter([a_free_ball_from_here_goes_that_high])"],
    ids=["a list", "what gives them once"],
)
def test_meets_holds_for_each_statement_that_a_theorem_shows(meets: str) -> None:
    """`meets` may give its theorems one at a time: they are listed once, and the second statement
    gets them after the first was checked at the example."""
    program = (
        TOP
        + f"""

@theorem(example=[p == 0, w == 1, H == 1], meets={meets})
def two_shown():
    with stated("H squared is not below zero"):
        first = show(H**2 >= 0)
    with stated("a free ball from (p, w) gets no higher than H"):
        return first and show(H - top.end(y)(p, w) >= 0)
"""
    )
    assert ran(program).problems == []


def test_the_prover_takes_no_gamma_in_a_definition() -> None:
    """Gamma has poles, and the second checker takes it in no definition: nor does the prover."""
    program = TIMED.replace("[(x, 1), (s, 1)]", "[(x, gamma(1 + x**2)), (s, 1)]").replace(
        "TIME", "k1"
    )
    assert problem(program) == (
        "a motion that defines numbers has rates made of sums, products, roots, one over, waves, "
        "e, logs, atan and erf"
    )


# --- A root that is written as a square, and the prover's own check of it. ---


ABS = """
x, t, g, C = unknown("x"), unknown("t"), unknown("g"), unknown("C")


@theorem
def an_abs_of_a_chosen_number_has_a_value():
    return same_for_all(
        [(C, 1)],
        of=[],
        show=lambda: lasts(
            [(x, 1)], always=[], never_falls=[x >= 0], throughout=[abs(x - C) + x >= 0]
        ),
    )


@theorem
def until_the_moment_that_is_chosen():
    \"\"\"max(1 - g, t - C) >= 0, the window of a goal whose end is chosen, as abs writes it.\"\"\"
    late = t - C
    return same_for_all(
        [(C, 1)],
        of=[],
        show=lambda: lasts(
            [(t, 1), (g, 0)],
            always=[],
            never_falls=[t >= 0],
            throughout=[(1 - g) + late + abs((1 - g) - late) >= 0],
        ),
    )
"""


@pytest.fixture(scope="module")
def absolute() -> Data:
    return written(ABS)


def test_a_root_written_as_a_square_keeps_a_value_whatever_is_chosen(absolute: Data) -> None:
    """|x - C| is the root of (x - C)^2, which has a value wherever x - C has one, for every C
    alike: the prover and the second checker take it."""
    words = said(absolute)
    assert words["an_abs_of_a_chosen_number_has_a_value"][2] == (
        "at every moment: x + sqrt(-2 * x * C + x**2 + C**2) >= 0"
    )
    assert "until_the_moment_that_is_chosen" in words


def root_of(statement: Data) -> int:
    [found] = [n for n, one in enumerate(statement["atoms"]) if "root" in one]
    return found


@pytest.mark.parametrize(
    ("kind", "of"),
    [("root", "x - C"), ("root", "1 + C^2"), ("inverse", "1 + C^2")],
    ids=["sqrt(x - C)", "sqrt(1 + C^2)", "1 / (1 + C^2)"],
)
def test_refuses_what_is_not_written_as_a_square(absolute: Data, kind: str, of: str) -> None:
    """Only a square as written is read: sqrt(1 + C^2) and 1 / (1 + C^2) have a value for every C
    too, and are still refused, as a limit (docs/specs/language/limits.md)."""

    def change(statement: Data, data: Data) -> None:
        x, chosen = atom(statement, "x"), atom(statement, "C")
        written = {
            "x - C": [["1", [[x, 1]]], ["-1", [[chosen, 1]]]],
            "1 + C^2": [["1", []], ["1", [[chosen, 2]]]],
        }[of]
        statement["atoms"][root_of(statement)] = {kind: written}
        inner = statement["inner"]
        [[_, claim]] = inner["throughout"]
        inner["construction"] = [
            one if one[0] != "throughout" else ["throughout", 0, [["normalized", claim]]]
            for one in inner["construction"]
        ]

    assert forged(absolute, "an_abs_of_a_chosen_number_has_a_value", change) == CHOSEN_INSIDE


@pytest.mark.parametrize("claim", ["sqrt(1 + C**2) + x >= 0", "1 / (1 + C**2) + x >= 0"])
def test_the_prover_refuses_what_is_not_written_as_a_square(claim: str) -> None:
    program = ABS.split("@theorem\ndef until_the_moment")[0].replace("abs(x - C) + x >= 0", claim)
    assert problem(program) == CHOSEN_INSIDE


def poly(*terms: tuple[Any, dict[int, int]]) -> dict[Any, Fraction]:
    """A polynomial in atoms 0, 1, 2 (x, y, z), from its terms: a number and the powers."""
    from totum.certificates.polynomials import _add

    found: dict[Any, Fraction] = {}
    for number, powers in terms:
        found = _add(
            found, {tuple(sorted((a, n) for a, n in powers.items() if n)): Fraction(number)}
        )
    return found


def squared(a: dict[Any, Fraction]) -> dict[Any, Fraction]:
    from totum.certificates.polynomials import _times

    return _times(a, a)


X, Y, Z = 0, 1, 2
SQUARES = {
    "4x^2": poly((4, {X: 2})),
    "x^2/4": poly((Fraction(1, 4), {X: 2})),
    "x^2 - 2xy + y^2": poly((1, {X: 2}), (-2, {X: 1, Y: 1}), (1, {Y: 2})),
    "x^2 + 2x + 1": poly((1, {X: 2}), (2, {X: 1}), (1, {})),
    "x^2 y^2": poly((1, {X: 2, Y: 2})),
    "9/4": poly((Fraction(9, 4), {})),
    "0": {},
    "(x - y + z/3)^2": squared(poly((1, {X: 1}), (-1, {Y: 1}), (Fraction(1, 3), {Z: 1}))),
    "(x^3 - 2xy^2 + 5)^2": squared(poly((1, {X: 3}), (-2, {X: 1, Y: 2}), (5, {}))),
    "((x - 1)(x + 1))^2": squared(poly((1, {X: 2}), (-1, {}))),
    "(1 + x + ... + x^59)^2": squared(poly(*((1, {X: k}) for k in range(60)))),
}
NOT_SQUARES = {
    "2x^2": poly((2, {X: 2})),
    "x^2/2": poly((Fraction(1, 2), {X: 2})),
    "-x^2": poly((-1, {X: 2})),
    "x^2 + y^2": poly((1, {X: 2}), (1, {Y: 2})),
    "x^2 + 2xy + 2y^2": poly((1, {X: 2}), (2, {X: 1, Y: 1}), (2, {Y: 2})),
    "x^2 + 2x + 2": poly((1, {X: 2}), (2, {X: 1}), (2, {})),
    "x^2 + x": poly((1, {X: 2}), (1, {X: 1})),
    "x^3": poly((1, {X: 3})),
    "2": poly((2, {})),
    "-1": poly((-1, {})),
    "(x^3 - 2xy^2 + 5)^2 + 1": {
        **squared(poly((1, {X: 3}), (-2, {X: 1, Y: 2}), (5, {}))),
        (): Fraction(26),
    },
    "-(x + y)^2": {
        monomial: -number for monomial, number in squared(poly((1, {X: 1}), (1, {Y: 1}))).items()
    },
    "x^4 - 2x^2 + 1 + x": {**squared(poly((1, {X: 2}), (-1, {}))), ((X, 1),): Fraction(1)},
}


@pytest.mark.parametrize("name", list(SQUARES))
def test_a_square_gives_its_root_exactly(name: str) -> None:
    """Atoms are names: what is written as a square of a polynomial in them, and only that."""
    from totum.certificates.polynomials import _square_root

    found = _square_root(SQUARES[name])
    assert found is not None and squared(found) == SQUARES[name]


@pytest.mark.parametrize("name", list(NOT_SQUARES))
def test_what_is_not_written_as_a_square_has_no_root(name: str) -> None:
    from totum.certificates.polynomials import _square_root

    assert _square_root(NOT_SQUARES[name]) is None


def hostile(low: int, high: int) -> dict[Any, Fraction]:
    """1 + x + ... + x^(low - 1) + x^(2 high - 1) + x^(2 high): no square, and its digits of a
    root grow as those of sqrt(1 + x) do."""
    found = poly(*((1, {X: k}) for k in range(low)))
    return {**found, ((X, 2 * high - 1),): Fraction(1), ((X, 2 * high),): Fraction(1)}


def mended(low: int, high: int) -> dict[Any, Fraction]:
    """The same, mended at three middle powers so that its values at x = 1, -1 and 2 are squares:
    it passes each cheap check, and the steps run until they are bounded."""
    from math import isqrt

    found = hostile(low, high)
    points, powers = (1, -1, 2), (high - 1, high, high + 1)
    rows = [[Fraction(t) ** j for j in powers] for t in points]
    wanted = []
    for t in points:
        value = sum(n * Fraction(t) ** sum(p for _, p in m) for m, n in found.items())
        wanted.append(Fraction((isqrt(int(value)) + 1) ** 2) - value)

    def determinant(m: list[list[Fraction]]) -> Fraction:
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )

    for k, power in enumerate(powers):
        column = [[*row[:k], wanted[i], *row[k + 1 :]] for i, row in enumerate(rows)]
        found[((X, power),)] = found.get(((X, power),), Fraction(0)) + (
            determinant(column) / determinant(rows)
        )
    return found


@pytest.mark.parametrize(
    "radicand",
    [hostile(50, 200), hostile(198, 792), mended(50, 200)],
    ids=["52 terms", "200 terms", "55 terms that pass the cheap checks"],
)
def test_a_hostile_radicand_is_refused_quickly(radicand: dict[Any, Fraction]) -> None:
    """The work is bounded by the size of what is written: at 2e1d5175 the 52-term one cost 22 s."""
    import time

    from totum.certificates.polynomials import _square_root

    start = time.perf_counter()
    assert _square_root(radicand) is None
    assert time.perf_counter() - start < 1


def test_a_forged_split_on_a_hostile_root_is_refused_in_well_under_a_second(ball: Data) -> None:
    """`either`'s claim as the root of the 52-term radicand: 23.9 s before the fix, now refused
    at once."""
    import time

    def change(statement: Data, data: Data) -> None:
        atoms, p = statement["atoms"], atom(statement, "p")
        terms = [["1", []], *(["1", [[p, k]]] for k in range(1, 50))]
        atoms.append({"root": [*terms, ["1", [[p, 399]]], ["1", [[p, 400]]]]})
        statement["by"] = {
            "either": [">", alone(len(atoms) - 1)],
            "form": "always",
            "number": None,
            "clock": None,
            "after": None,
            "value": [],
            "sides": [0, 0],
        }

    start = time.perf_counter()
    assert forged(ball, GOES, change) == "the claim may have no value at some moment"
    assert time.perf_counter() - start < 1


INTEGRAL = """
x, u, C = unknown("x"), unknown("u"), unknown("C")


@theorem
def an_integral_of_a_chosen_number_in_a_rate():
    return same_for_all(
        [(C, 1)],
        of=[],
        show=lambda: lasts(
            [(x, integral(C * u**2 / 2, [(u, 1)], by=u, start=0, end=1))],
            always=[],
            never_falls=[x >= 0],
        ),
    )
"""


def test_the_prover_refuses_what_the_second_checker_refuses(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """An integral of a chosen number in a rate has no value that `_has_a_value` takes: the prover
    asks the second checker's own question of its table, so the two refuse it alike."""
    assert problem(INTEGRAL) == CHOSEN_INSIDE
    from totum.language import theorems

    monkeypatch.setattr(theorems, "_ask_no_defined_numbers", lambda *_: None)
    data = written(INTEGRAL)
    monkeypatch.undo()
    assert certificates.check(data).problems == [
        f"an_integral_of_a_chosen_number_in_a_rate: {CHOSEN_INSIDE}"
    ]


# --- Whether an atom has a value whatever is true, asked once for each atom. --------------------


def then_square_root(a: dict[Any, Fraction]) -> dict[Any, Fraction] | None:
    """`_square_root` as it was when its order put a tuple over every atom of the formula on each
    term: the one that `_square_root` is held to, step for step."""
    from heapq import heapify, heappop, heappush

    from totum.certificates.polynomials import _add, _divided, _half, _multiplied, _times

    if not a:
        return {}
    variables = sorted({atom for monomial in a for atom, _ in monomial})
    keys: dict[Any, Any] = {}

    def order(monomial: Any) -> Any:
        if monomial not in keys:
            powers = dict(monomial)
            keys[monomial] = sum(powers.values()), tuple(powers.get(one, 0) for one in variables)
        return keys[monomial]

    def first_in_a_heap(monomial: Any) -> Any:
        degree, powers = order(monomial)
        return (-degree, tuple(-power for power in powers)), monomial

    first, last = max(a, key=order), min(a, key=order)
    lead, root = _half(first, a[first])
    lowest, _ = _half(last, a[last])
    if lead is None or lowest is None or root is None:
        return None
    for point in (1, -1, 2):
        value = sum(
            (number * point ** sum(power for _, power in one) for one, number in a.items()),
            Fraction(0),
        )
        if value and _half((), value)[1] is None:
            return None
    floor = order(lowest)
    found: dict[Any, Fraction] = {lead: root}
    left = {monomial: number for monomial, number in a.items() if monomial != first}
    waiting = [first_in_a_heap(monomial) for monomial in left]
    heapify(waiting)
    while left:
        if len(found) > len(a):
            return None
        top = heappop(waiting)[1]
        if top not in left:
            continue
        term = _divided(top, lead)
        if term is None or order(term) < floor:
            return None
        number = left[top] / (2 * root)
        for monomial, have in [*found.items(), (term, number / 2)]:
            made = _multiplied(monomial, term)
            value = left.get(made, Fraction(0)) - 2 * have * number
            if value:
                left[made] = value
                heappush(waiting, first_in_a_heap(made))
            else:
                left.pop(made, None)
        found[term] = number
    if _add(a, _times(found, found), -1):
        return None
    return found


def then_has_a_value(atoms: Any, atom: int) -> bool:
    """`_has_a_value` as it was: each atom asked again for each way down to it."""
    from totum.certificates.atoms import _atoms_in, _jet_dependencies
    from totum.certificates.formulas import _VALUED

    one = atoms[atom]
    if one.kind in ("sin", "cos", "exp", "atan", "erf_integral"):
        return all(then_has_a_value(atoms, part) for part in _atoms_in(one.of))
    if one.kind == "root" and then_square_root(one.of) is not None:
        return all(then_has_a_value(atoms, part) for part in _atoms_in(one.of))
    if one.kind == "jet":
        return all(then_has_a_value(atoms, part) for part in _jet_dependencies(one))
    return one.kind in _VALUED


def random_polynomial(numbers: Any, atoms: list[int], terms: int, degree: int) -> Any:
    """Up to `terms` terms, each a whole number times atoms of the list, of degree `degree` at
    most."""
    from totum.certificates.polynomials import _add

    found: dict[Any, Fraction] = {}
    for _ in range(numbers.randint(1, terms)):
        powers: dict[int, int] = {}
        for _ in range(numbers.randint(0, degree)):
            one = numbers.choice(atoms)
            powers[one] = powers.get(one, 0) + 1
        term = {tuple(sorted(powers.items())): Fraction(numbers.choice((-3, -2, -1, 1, 2, 5)))}
        found = _add(found, term)
    return found


_LEAVES = ("unknown", "pi", "whole", "whole_turn", "open", "box_root", "follow", "floor")
_MADE = ("sin", "cos", "exp", "atan", "erf_integral", "root", "inverse", "log", "jet")


def random_atoms(numbers: Any, size: int) -> list[Any]:
    """A list of atoms, each made of a few of the ones just before it, so that many share parts:
    of every kind that `_has_a_value` reads, and roots of what is a square, and of what is not."""
    from totum.certificates.atoms import Atom
    from totum.certificates.polynomials import _add, _times

    atoms = [Atom("unknown", name="x0"), Atom("unknown", name="x1")]
    while len(atoms) < size:
        near = list(range(max(0, len(atoms) - 4), len(atoms)))
        kind = numbers.choice(_LEAVES if numbers.random() < 0.15 else _MADE)
        if kind in _LEAVES:
            atoms.append(Atom(kind, name=f"a{len(atoms)}"))
            continue
        of = random_polynomial(numbers, near, 3, 2)
        if kind == "root" and numbers.random() < 0.7:
            of = _times(of, of)
            if numbers.random() < 0.2:
                of = _add(of, random_polynomial(numbers, near, 1, 2))
        if kind == "jet":
            atoms.append(Atom("jet", name="f", members=(of,)))
        else:
            atoms.append(Atom(kind, of=of))
    return atoms


@pytest.mark.parametrize("seed", range(4))
def test_whether_an_atom_has_a_value_is_answered_as_before(seed: int) -> None:
    """On random lists of atoms that share parts, each atom gets the answer that it got when each
    was asked again for each way down to it: alone, and with one record for the whole list."""
    import random

    from totum.certificates.formulas import _has_a_value

    numbers = random.Random(seed)
    for _ in range(120):
        atoms = random_atoms(numbers, 16)
        before = [then_has_a_value(atoms, n) for n in range(len(atoms))]
        assert [_has_a_value(atoms, n) for n in range(len(atoms))] == before
        places = list(range(len(atoms)))
        numbers.shuffle(places)
        known: dict[int, bool] = {}
        assert [_has_a_value(atoms, n, known) for n in places] == [before[n] for n in places]


@pytest.mark.parametrize("seed", range(3))
def test_a_square_root_is_found_as_before(seed: int) -> None:
    """The order of terms, read from each monomial's own atoms, is the one that the tuple over every
    atom gave: each square gives the same root, and each other polynomial none, as before."""
    import random

    from totum.certificates.polynomials import _add, _square_root, _times

    numbers = random.Random(seed)
    for _ in range(300):
        atoms = numbers.sample(range(12), numbers.randint(1, 5))
        p = random_polynomial(numbers, atoms, 6, 3)
        for a in (
            _times(p, p),
            _add(_times(p, p), random_polynomial(numbers, atoms, 1, 3)),
            random_polynomial(numbers, atoms, 8, 4),
        ):
            assert _square_root(a) == then_square_root(a)


def roots_of_squares(depth: int) -> list[Any]:
    """D_k = sqrt((D + E)^2) and E_k = sqrt((D - E)^2) of the two before them, over x and y: each
    root is read again for each way down to it if nothing is kept, 2^depth times."""
    from totum.certificates.atoms import Atom

    atoms = [Atom("unknown", name="x"), Atom("unknown", name="y")]
    left, right = 0, 1
    for _ in range(depth):
        n = len(atoms)
        plus = poly((1, {left: 2}), (2, {left: 1, right: 1}), (1, {right: 2}))
        minus = poly((1, {left: 2}), (-2, {left: 1, right: 1}), (1, {right: 2}))
        atoms += [Atom("root", of=plus), Atom("root", of=minus)]
        left, right = n, n + 1
    return atoms


def test_each_root_of_a_dag_of_roots_of_squares_is_read_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """40 levels: once the root of each square is read, the next level asks for its answer."""
    from totum.certificates import formulas
    from totum.certificates.polynomials import _square_root

    atoms = roots_of_squares(40)
    read = []

    def counted(of: Any, spend: Any = None) -> Any:
        read.append(of)
        return _square_root(of, spend)

    monkeypatch.setattr(formulas, "_square_root", counted)
    assert formulas._has_a_value(atoms, len(atoms) - 1)
    # The last root reaches every root below it, and not the one beside it.
    assert len(read) == len(atoms) - 3


def test_a_dag_of_waves_has_a_value_at_once() -> None:
    """sin and cos of the sum of the two before them, 60 levels deep: each wave once, not 2^60."""
    import time

    from totum.certificates.atoms import Atom
    from totum.certificates.formulas import _has_a_value

    atoms = [Atom("unknown", name="x"), Atom("unknown", name="y")]
    for _ in range(60):
        n = len(atoms)
        angle = poly((1, {n - 2: 1}), (1, {n - 1: 1}))
        atoms += [Atom("sin", of=angle), Atom("cos", of=angle)]
    start = time.perf_counter()
    assert _has_a_value(atoms, len(atoms) - 1)
    assert time.perf_counter() - start < 1


def test_a_long_chain_of_waves_has_a_value_with_no_call_in_a_call() -> None:
    """5,000 sines, each of the one before: no answer waits on a call of Python's, so the depth of
    a chain is not bounded by how deep Python may call."""
    from totum.certificates.atoms import Atom
    from totum.certificates.formulas import _has_a_value

    atoms = [Atom("unknown", name="x")]
    for n in range(5000):
        atoms.append(Atom("sin", of=poly((1, {n: 1}))))
    assert _has_a_value(atoms, len(atoms) - 1)


def test_the_work_of_reading_a_root_as_a_square_is_spent_from_a_budget() -> None:
    from totum.certificates.atoms import Atom
    from totum.certificates.formulas import _Budget, _has_a_value

    atoms = [
        Atom("unknown", name="x"),
        Atom("unknown", name="y"),
        Atom("root", of=squared(poly((1, {X: 1}), (1, {Y: 1})))),
    ]
    budget = _Budget(1000, "too much")
    assert _has_a_value(atoms, 2, budget=budget)
    assert 0 < 1000 - budget.left < 100
    with pytest.raises(Refused) as refusal:
        _has_a_value(atoms, 2, budget=_Budget(10, "too much"))
    assert str(refusal.value) == "too much"


def same_for_all_over_a_dag_of_roots(depth: int) -> Data:
    """Numbers the same for all around a stated `goes` whose rates hold sin(q + D), D the top of a
    DAG of roots of squares over two fixed numbers, and q / C with C chosen: rule 2 asks each atom
    of the rates, the roots too, and refuses one over C."""
    atoms: list[Any] = [{"name": n} for n in ("q", "w", "c1", "c2", "C")]
    q, w, c1, c2, c = 0, 1, 2, 3, 4
    left, right = c1, c2
    for _ in range(depth):
        n = len(atoms)
        atoms.append(
            {"root": [["1", [[left, 2]]], ["2", [[left, 1], [right, 1]]], ["1", [[right, 2]]]]}
        )
        atoms.append(
            {"root": [["1", [[left, 2]]], ["-2", [[left, 1], [right, 1]]], ["1", [[right, 2]]]]}
        )
        left, right = n, n + 1
    sine, over = len(atoms), len(atoms) + 1
    atoms += [{"sin": [["1", [[q, 1]]], ["1", [[left, 1]]]]}, {"inverse": [["1", [[c, 1]]]]}]
    rates = [[q, [["1", [[w, 1]]]]], [w, [["-1", [[sine, 1]]], ["-1", [[q, 1], [over, 1]]]]]]
    says = [{"each": [], "goal": [], "always": [[">=", [["1", [[q, 2]]]]]]}]
    inner = {
        "rule": "goes",
        "open": "how it moves",
        "rates": rates,
        "fixed": [c1, c2, c],
        "ways": [{"name": "it moves", "some": [], "says": says}],
        "given": [],
        "always": [],
        "throughout": [],
        "goal": [],
        "start": [["==", [["1", [[q, 1]]]]]],
        "construction": [["start", 0, [["atom", q], ["number", "0"], ["+", 0, 1]]]],
        "witness": [],
    }
    statement = {
        "rule": "same_for_all",
        "open": "how it moves",
        "inner": inner,
        "chosen": [[c, [c1]]],
        "given": [],
        "always": [],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [],
        "witness": [],
        "atoms": atoms,
    }
    return {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }


def test_rule_two_asks_each_root_of_a_dag_once() -> None:
    """24 levels, 4.5 KB: each root is read once for the statement, and one over C is refused at
    once. With each root read again for each way down to it, 16 levels took 12 s."""
    import time

    start = time.perf_counter()
    assert certificates.check(same_for_all_over_a_dag_of_roots(24)).problems == [
        f"it: {CHOSEN_INSIDE}"
    ]
    assert time.perf_counter() - start < 2


def test_rule_two_reads_each_root_of_a_dag_once_in_the_whole_check(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The file of the test above: the whole check, the statement inside too, reads each of the
    47 roots below the top as a square once, and refuses one over C in under a second."""
    import time

    from totum.certificates import formulas
    from totum.certificates.polynomials import _square_root

    asked = []

    def counted(of: Any, spend: Any = None) -> Any:
        asked.append(of)
        return _square_root(of, spend)

    monkeypatch.setattr(formulas, "_square_root", counted)
    began = time.perf_counter()
    assert certificates.check(same_for_all_over_a_dag_of_roots(24)).problems == [
        f"it: {CHOSEN_INSIDE}"
    ]
    assert time.perf_counter() - began < 1
    assert len(asked) == 2 * 24 - 1


def test_which_atoms_have_a_value_is_a_record_and_no_part_of_what_a_statement_says(
    ball: Data,
) -> None:
    """`Statement.values` keeps what `_has_a_value` found of each atom, for the rules that ask
    next, and reading the definitions fills it. Two statements that differ only in it are equal
    and print the same words, and checking a file leaves the file as it was."""
    from dataclasses import replace

    from totum.certificates.statement_reader import _read_statement
    from totum.certificates.words import in_words

    one = _read_statement(ball["statements"][number_of(ball, GOES)])
    assert one.values
    other = replace(one, values={})
    assert one == other
    assert in_words(one) == in_words(other)
    before = json.dumps(ball, sort_keys=True)
    assert not certificates.check(ball).problems
    assert json.dumps(ball, sort_keys=True) == before


IN_A_DIRECTION = """
q, u, a, b, t = unknown("q"), unknown("u"), unknown("a"), unknown("b"), unknown("t")
swing = tangent([(q, u), (u, -q), (t, 1)], along=[(q, a), (u, b)], direction=[top.end(y)(0, 1), 0])


@theorem
def a_direction_with_a_defined_number():
    return joined([], swing, always=[a**2 + b**2 >= 0], start=[t == 0],
                  using=[ends(top, at=[0, 1], first=where_it_turns, goes=it_turns_in_time)])
"""

IN_A_MOVED_START = """
q, u, a, b, t = unknown("q"), unknown("u"), unknown("a"), unknown("b"), unknown("t")
L = unknown("L")
swing = tangent([(q, u), (u, -L * q), (t, 1)], along=[(q, a), (u, b)], moving=L)


@theorem
def a_moved_start_with_a_defined_number():
    at_first = [q == top.end(y)(0, 1), u == 0, t == 0]
    return joined([], swing, always=[a**2 + b**2 >= 0], start=at_first,
                  using=[ends(top, at=[0, 1], first=where_it_turns, goes=it_turns_in_time)])
"""


def test_the_prover_refuses_such_a_number_in_a_direction_in_the_words_of_the_checker() -> None:
    """Not as a start that no state meets, which it said when an example was given too."""
    assert problem(TOP + IN_A_DIRECTION) == (
        "a number that a motion defines is not in the direction of a derivative in the start, so "
        "far"
    )


def test_the_prover_refuses_such_a_number_in_a_moved_start_in_the_words_of_the_checker() -> None:
    assert problem(TOP + IN_A_MOVED_START) == (
        "the start of a tracked unknown, when a number is moved, is made of what never changes, "
        "with sums, products, roots, one over, waves, e, logs, atan, erf, Gamma of what never "
        "changes, and whole numbers"
    )
