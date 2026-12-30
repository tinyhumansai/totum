"""Numbers that a motion defines: `follow`, and the proof steps `ends`, `at_end` and `jet`.

A ball is thrown up at the speed u from the height h, under a gravity of 1. `flight.end(s)(u, h)` is
how long it is in the air: the clock at the first moment at which it is down. The flight time, the
landing speed, and how both change with u are proved, and checked again by the second checker,
with the words that it prints. Every hole that a review found in the design is a refusal here: of
the second checker, given a file that was written and then changed, and of the prover.
"""

import copy
import json
import re
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates.atoms import Atom
from totum.certificates.core import Refused
from totum.certificates.follow_keys import _carried
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# The examples are proved once, in one process, for all the tests that change them.
pytestmark = pytest.mark.xdist_group("numbers_a_motion_defines")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "flight.totum.py")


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


def number_of(data: Data, name: str) -> int:
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: int = number
    return found


def atom(statement: Data, name: str) -> int:
    """An atom of a statement, by the name of its unknown."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


def plain(*terms: tuple[str, list[list[int]]]) -> list[Any]:
    """A polynomial as the file writes it: each term is a number and powers of atoms."""
    return [[number, powers] for number, powers in terms]


def forged(data: Data, name: str, change: Callable[[Data, Data], None]) -> list[str]:
    """What is wrong with a copy of the file, in which the statement of a theorem was changed."""
    data = copy.deepcopy(data)
    change(data["statements"][number_of(data, name)], data)
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems


def why(problems: list[str], name: str) -> str:
    """What is wrong with the statement of one theorem."""
    [found] = [one for one in problems if one.startswith(f"{name}: ")]
    return found.removeprefix(f"{name}: ")


BALL = """
y, v, s, dy, dv = (unknown(n) for n in ("y", "v", "s", "dy", "dv"))
u1, h1, u, h = unknown("u1"), unknown("h1"), unknown("u"), unknown("h")
flight = follow(
    "flight",
    [(y, v), (v, -1), (s, 1)],
    of=[u1, h1],
    start=[(y, h1), (v, u1), (s, 0)],
    clock=s,
    until=-y >= 0,
    along=[(u1, [(y, dy), (v, dv)])],
)
falls = flight.motion
kept = [
    s >= 0,
    v - u1 + s >= 0,
    u1 - s - v >= 0,
    y - h1 - u1 * s + s**2 / 2 >= 0,
    h1 + u1 * s - s**2 / 2 - y >= 0,
]


@theorem
def it_keeps_its_speed_and_height():
    return lasts(falls, always=[], never_falls=kept)


@theorem
def where_it_lands():
    \"\"\"If it gets down, then it is this fast then, and falling: -y crosses zero.\"\"\"
    with given(u1 >= 0, h1 > 0):
        return joined(
            [it_keeps_its_speed_and_height],
            falls,
            once=[s**2 - 2 * u1 * s - 2 * h1 == 0, v - u1 + s == 0, -v > 0],
            start=flight.starts(),
            first=-y >= 0,
        )


@theorem
def it_is_down_in_time():
    \"\"\"It is still in the air, in a box, until it has come down below the floor.\"\"\"
    late = 2 * u1 + h1 + 1
    with given(u1 >= 0, h1 > 0):
        return lasts_for(
            late,
            falls,
            clock=s,
            box=[(y, -(late**2), h1 + u1 * late), (v, u1 - late, u1)],
            always=[],
            never_falls=kept,
            at_end=[-y >= 0],
        )


@theorem
def it_is_slower_in_time():
    \"\"\"The same, and what it says at the end is not that it is down.\"\"\"
    late = 2 * u1 + h1 + 1
    with given(u1 >= 0, h1 > 0):
        return lasts_for(
            late,
            falls,
            clock=s,
            box=[(y, -(late**2), h1 + u1 * late), (v, u1 - late, u1)],
            always=[],
            never_falls=kept,
            at_end=[u1 - v >= 0],
        )


@theorem
def how_it_moves_with_the_throw():
    return lasts(
        flight.moving, always=[], never_falls=[dv - 1 >= 0, 1 - dv >= 0, dy - s >= 0, s - dy >= 0]
    )


@theorem
def where_it_lands_with_the_throw():
    with given(u1 >= 0, h1 > 0):
        return joined(
            [how_it_moves_with_the_throw],
            flight.moving,
            once=[dy - s == 0, dv - 1 == 0],
            start=flight.starts(tangents=True),
            first=-y >= 0,
        )


T, V = flight.end(s)(u, h), flight.end(v)(u, h)
down = ends(flight, at=[u, h], first=where_it_lands, goes=it_is_down_in_time)
along = at_end(flight, at=[u, h], first=where_it_lands_with_the_throw)


@theorem
def the_flight_time():
    with given(u >= 0, h > 0):
        return show(T**2 - 2 * u * T - 2 * h == 0, using=[down])


@theorem
def the_landing_speed():
    with given(u >= 0, h > 0):
        return show(V + T - u == 0, using=[down])


@theorem
def how_the_flight_time_changes_with_the_throw():
    with given(u >= 0, h > 0):
        return show(flight.end(s, by=u1)(u, h) * (T - u) - T == 0, using=[down, along])


@theorem
def the_landing_height_does_not_change_with_the_throw():
    with given(u >= 0, h > 0):
        return show(flight.end(y, by=u1)(u, h) == 0, using=[down, along])


C = unknown("C")


@theorem
def one_number_for_every_height():
    with given(h > 0):
        return same_for_all([(C, 1)], of=[h], show=lambda: show(C * h > 0))


@theorem
def it_is_longer_in_the_air_than_up():
    with given(u >= 0, h > 0):
        return show(T**2 - 2 * u * T > 0, using=[the_flight_time])
"""


# The height of a ball at a time t1 after it is thrown: there the moment does not move with u1.
RISE = """
z, w, c, dz, dw = (unknown(n) for n in ("z", "w", "c", "dz", "dw"))
u2, t2, t = unknown("u2"), unknown("t2"), unknown("t")
rise = follow(
    "rise",
    [(z, w), (w, -1), (c, 1)],
    of=[u2, t2],
    start=[(z, 0), (w, u2), (c, 0)],
    clock=c,
    at_time=t2,
    along=[(u2, [(z, dz), (w, dw)])],
)
held = [c >= 0, w - u2 + c >= 0, u2 - c - w >= 0]
held += [z - u2 * c + c**2 / 2 >= 0, u2 * c - c**2 / 2 - z >= 0]


@theorem
def it_keeps_its_speed_and_height_from_the_floor():
    return lasts(rise.motion, always=[], never_falls=held)


@theorem
def where_it_is_then():
    with given(u2 >= 0, t2 > 0):
        return joined(
            [it_keeps_its_speed_and_height_from_the_floor],
            rise.motion,
            once=[z - u2 * c + c**2 / 2 == 0, c - t2 == 0],
            start=rise.starts(),
            first=c - t2 >= 0,
        )


@theorem
def it_goes_on_until_then():
    with given(u2 >= 0, t2 > 0):
        return lasts_for(
            t2,
            rise.motion,
            clock=c,
            box=[(z, -(t2**2), u2 * t2), (w, u2 - t2, u2)],
            always=[],
            never_falls=held,
            at_end=[c - t2 >= 0],
        )


@theorem
def how_it_moves_then_with_the_throw():
    turned = [dw - 1 >= 0, 1 - dw >= 0, dz - c >= 0, c - dz >= 0]
    return lasts(rise.moving, always=[], never_falls=turned)


@theorem
def where_it_is_then_with_the_throw():
    with given(u2 >= 0, t2 > 0):
        return joined(
            [how_it_moves_then_with_the_throw],
            rise.moving,
            once=[dz - c == 0],
            start=rise.starts(tangents=True),
            first=c - t2 >= 0,
        )


then = ends(rise, at=[u, t], first=where_it_is_then, goes=it_goes_on_until_then)


@theorem
def the_height_at_a_time_grows_with_the_throw():
    with given(u >= 0, t > 0):
        return show(
            rise.end(z, by=u2)(u, t) - t == 0,
            using=[then, at_end(rise, at=[u, t], first=where_it_is_then_with_the_throw)],
        )
"""


# A theorem that `ends` cites holds fixed exactly the arguments that are in it, as the checker asks.
NOT_HELD = """
z, c, u2, t2, u, t = (unknown(n) for n in ("z", "c", "u2", "t2", "u", "t"))
rest = follow(
    "rest", [(z, 0), (c, 1)], of=[u2, t2], start=[(z, u2), (c, 0)], clock=c, at_time=t2
)


@theorem
def the_clock_runs():
    return lasts(rest.motion, always=[], never_falls=[c >= 0])


@theorem
def the_clock_gets_there():
    \"\"\"Its start speaks of u2 at one moment, and nothing holds u2 fixed.\"\"\"
    with given(t2 > 0):
        return joined(
            [the_clock_runs], rest.motion, once=[c - t2 == 0], start=rest.starts(),
            first=c - t2 >= 0,
        )


@theorem
def it_goes_on_until_then():
    with given(t2 > 0):
        return lasts_for(
            t2, rest.motion, clock=c, box=[(z, u2 - 1, u2 + 1)], always=[],
            never_falls=[z - u2 >= 0, u2 - z >= 0, c >= 0], at_end=[c - t2 >= 0],
        )


@theorem
def the_clock_is_there_at_the_end():
    with given(t > 0):
        return show(
            rest.end(c)(u, t) - t == 0,
            using=[ends(rest, at=[u, t], first=the_clock_gets_there, goes=it_goes_on_until_then)],
        )
"""


def test_a_cited_theorem_that_does_not_hold_an_argument_fixed_is_refused_by_the_prover() -> None:
    """The checker asks the fixed numbers of what `ends` cites to be the arguments that are in it
    (`follow_steps._cited`); the prover asks the same, in its words, before it writes the file."""
    assert problem(NOT_HELD) == (
        "what `ends` cites holds other numbers fixed than the arguments of the motion"
    )


# Decision 5: such a number in the rates of another motion, with facts at each moment from `ends`.
ADDS_UP = """
w, z = unknown("w"), unknown("z")


@theorem
def the_time_in_the_air_adds_up():
    \"\"\"z adds up the flight time of a throw at w, as w grows: it never falls.\"\"\"
    with given(h > 0):
        return lasts(
            [(w, 1), (z, flight.end(s)(w, h))],
            always=[],
            never_falls=[w >= 0, z >= 0],
            using=[ends(flight, at=[w, h], first=where_it_lands, goes=it_is_down_in_time)],
        )


waved = [(w, 1), (z, sin(flight.end(s)(w, h)) ** 2)]


@theorem
def a_wave_of_the_time_in_the_air_adds_up():
    return lasts(waved, always=[], never_falls=[z >= 0])


@theorem
def it_adds_up_from_nothing():
    return joined([a_wave_of_the_time_in_the_air_adds_up], waved, always=[z >= 0], start=[z == 0])
"""


@pytest.fixture(scope="module")
def ball() -> Data:
    return written(BALL + RISE + ADDS_UP)


DEFINITION = (
    "motion flight of (u1, h1): y changes at the rate v, v changes at the rate -1, s changes at "
    "the rate 1 (its clock), dy changes at the rate dv, dv changes at the rate 0; at first: "
    "y - h1 == 0 and v - u1 == 0 and s == 0 and dy == 0 and dv - 1 == 0; it ends at the first "
    "moment at which -y >= 0"
)
TANGENTS = (
    "dy, dv are how y, v change with u1: the derivatives of y, v, at the same time after the "
    "start, as u1 moves from where it is, with all else as it was"
)
VALUES = (
    "flight.y, flight.v, flight.s, flight.dy, flight.dv of (u1, h1) are y, v, s, dy, dv at that "
    "moment; each has a value only where -y is below 0 at the start, the motion goes on until "
    "that moment, and the rate of -y is above 0 then"
)
JETS = (
    "[jet u1=1] after a number of flight is its derivative in its argument u1, with the moment at "
    "which the motion ends moving too, and it has a value wherever the number does"
)


def test_a_ball_is_in_the_air_for_a_time_that_its_throw_defines(ball: Data) -> None:
    words = said(ball)
    assert words["the_flight_time"] == [
        DEFINITION,
        TANGENTS,
        VALUES,
        "given: u >= 0 and h > 0",
        "so: -2 * u * flight.s(u, h) - 2 * h + flight.s(u, h)**2 == 0",
    ]
    assert words["the_landing_speed"][-1] == "so: -u + flight.s(u, h) + flight.v(u, h) == 0"


def test_the_landing_height_does_not_change_with_the_throw(ball: Data) -> None:
    """The height at a time grows with u, but the moment moves too, and the two cancel."""
    words = said(ball)
    assert words["the_landing_height_does_not_change_with_the_throw"] == [
        DEFINITION,
        TANGENTS,
        VALUES,
        JETS,
        "given: u >= 0 and h > 0",
        "so: flight.y(u, h) [jet u1=1] == 0",
    ]
    assert words["how_the_flight_time_changes_with_the_throw"][-1] == (
        "so: -u * flight.s(u, h) [jet u1=1] - flight.s(u, h) + flight.s(u, h) * flight.s(u, h) "
        "[jet u1=1] == 0"
    )


def test_a_claim_about_the_numbers_is_used_with_them(ball: Data) -> None:
    words = said(ball)["it_is_longer_in_the_air_than_up"]
    assert words[0] == DEFINITION
    assert words[-1] == "so: -2 * u * flight.s(u, h) + flight.s(u, h)**2 > 0"


def test_what_the_numbers_rest_on_is_shown() -> None:
    result = ran(BALL)
    [theorem] = [one for one in result.theorems if one.name == "the_flight_time"]
    assert all(line.startswith("given: ") for line in theorem.evidence.assumed)


def test_the_height_at_a_time_grows_with_the_throw_and_the_moment_holds(ball: Data) -> None:
    assert said(ball)["the_height_at_a_time_grows_with_the_throw"] == [
        "motion rise of (u2, t2): z changes at the rate w, w changes at the rate -1, c changes at "
        "the rate 1 (its clock), dz changes at the rate dw, dw changes at the rate 0; at first: "
        "z == 0 and w - u2 == 0 and c == 0 and dz == 0 and dw - 1 == 0; it ends at the moment c "
        "is t2",
        "dz, dw are how z, w change with u2: the derivatives of z, w, at the same time after the "
        "start, as u2 moves from where it is, with all else as it was",
        "rise.z, rise.w, rise.c, rise.dz, rise.dw of (u2, t2) are z, w, c, dz, dw at that moment; "
        "each has a value only where t2 is above 0, and the motion goes on until that moment",
        "[jet u2=1] after a number of rise is its derivative in its argument u2, with the moment "
        "at which the motion ends moving too, and it has a value wherever the number does",
        "given: u >= 0 and t > 0",
        "so: -t + rise.z(u, t) [jet u2=1] == 0",
    ]


def test_refuses_a_time_that_may_not_be_above_zero() -> None:
    """tau = 0 at A: the motion ends at its start, and the number would be a corner."""
    program = (
        BALL
        + RISE
        + dedent("""
        @theorem
        def it():
            with given(u >= 0, t >= 0):
                down = ends(rise, at=[u, t], first=where_it_is_then, goes=it_goes_on_until_then)
                return show(rise.end(c)(u, t) >= 0, using=[down])
        """)
    )
    assert "cannot show" in problem(program)


def test_the_page_shows_what_the_checker_prints() -> None:
    page = Path(__file__).parents[1] / "docs/specs/every-case/numbers-a-motion-defines.md"
    text = page.read_text(encoding="utf-8")
    [program, that_divides] = re.findall(r"^```python totum\n(.*?)^```", text, re.M | re.S)
    printed = re.findall(r"^```text\n(.*?)^```", text, re.M | re.S)[0]
    assert said(written(program))["the_flight_time"] == printed.splitlines()
    # The other program of the page is shown and checked too.
    assert said(written(that_divides)).keys() == {"it_grows", "where_it_has_doubled"}


def test_the_definition_is_printed_whole_and_once(ball: Data) -> None:
    lines = said(ball)["how_the_flight_time_changes_with_the_throw"]
    assert sum(line.startswith("motion flight of") for line in lines) == 1


# --- What the second checker refuses: a file that was written, and then changed. ---


def numbers(data: Data, name: str) -> Data:
    statement: Data = data["statements"][number_of(data, name)]
    return statement


def defined(statement: Data) -> Data:
    [definition] = statement["follows"]
    found: Data = definition
    return found


def the_step(statement: Data, word: str) -> list[Any]:
    [steps] = statement["proofs"]
    [found] = [step for step in steps if step[0] == word]
    return list(found)


def test_the_second_checker_compares_the_motion_as_written(ball: Data) -> None:
    """Review B1: y' = v (v - 5) / (v - 5) is v wherever both have a value, and it is not v.

    With it, the motion from u = 10 ends at v = 5, before it gets down, and has no flight time.
    A theorem written with y' = v would say that it lands, if the two were compared where both
    have a value.
    """

    def change(statement: Data, _: Data) -> None:
        v = atom(statement, "v")
        over = len(statement["atoms"])
        statement["atoms"].append({"inverse": plain(("1", [[v, 1]]), ("-5", []))})
        defined(statement)["rates"][0] = plain(
            ("1", [[v, 2], [over, 1]]), ("-5", [[v, 1], [over, 1]])
        )

    problems = forged(ball, "the_flight_time", change)
    assert why(problems, "the_flight_time") == (
        "what `ends` cites is about another motion, as written: the rate of y is another"
    )


def test_the_second_checker_refuses_another_definition_of_the_same_name(ball: Data) -> None:
    """Review B2: a theorem about flight with v' = -1 says nothing of a flight with v' = -2."""

    def change(statement: Data, _: Data) -> None:
        defined(statement)["rates"][1] = plain(("-2", []))

    problems = forged(ball, "it_is_longer_in_the_air_than_up", change)
    assert why(problems, "it_is_longer_in_the_air_than_up") == (
        "a number that a motion defines may stand only for the same number of the same motion, "
        "as written"
    )


def test_the_second_checker_refuses_a_number_at_other_arguments_in_a_use(ball: Data) -> None:
    def change(statement: Data, _: Data) -> None:
        for one in statement["atoms"]:
            if "follow" in one:
                one["follow"][2] = list(reversed(one["follow"][2]))

    problems = forged(ball, "it_is_longer_in_the_air_than_up", change)
    assert why(problems, "it_is_longer_in_the_air_than_up") == (
        "a number that a motion defines is put in at other arguments"
    )


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (
            lambda statement, d: statement["atoms"][d["of"][0]].update(above="0"),
            "an unknown or an argument of a motion that defines numbers has no bound: say it in "
            "what is given",
        ),
        (
            lambda statement, d: d["rates"].__setitem__(1, plain(("-1", [[0, 1]]))),
            "a motion that defines numbers is made of its unknowns and arguments alone",
        ),
        (
            lambda statement, d: d["rates"].__setitem__(2, plain(("2", []))),
            "the clock of a motion that defines numbers has the rate 1",
        ),
        (
            lambda statement, d: d["start"].__setitem__(2, plain(("1", []))),
            "the clock of a motion that defines numbers starts at 0",
        ),
        (
            lambda statement, d: d["rates"].__setitem__(1, plain(("-1", [[d["clock"], 1]]))),
            "the clock is in no other rate",
        ),
        (
            lambda statement, d: d["rates"].__setitem__(4, plain(("1", []))),
            "the rate of a derivative in an argument is not the derivative of the rates along it",
        ),
        (
            lambda statement, d: d["start"].__setitem__(4, plain(("2", []))),
            "a derivative in an argument does not start at the derivative of the start",
        ),
        (
            lambda statement, d: d["tangents"].pop(),
            "a derivative in an argument is of each unknown of the motion, but the clock",
        ),
        (
            lambda statement, d: d["start"].__setitem__(0, plain(("2", [[d["of"][1], 1]]))),
            "what `ends` cites starts somewhere else than the motion",
        ),
        (
            lambda statement, d: d.update(name="flight.y"),
            "a motion that defines numbers has a plain name of letters, digits and _",
        ),
        (
            lambda statement, d: statement["follows"].append(copy.deepcopy(d)),
            "two motions that define numbers have one name",
        ),
        (
            lambda statement, d: statement["given"].append([">", plain(("1", [[d["of"][0], 1]]))]),
            "an unknown or an argument of a motion that defines numbers is in another part of the "
            "statement",
        ),
    ],
)
def test_the_second_checker_asks_what_a_definition_is(
    ball: Data, change: Callable[[Data, Data], Any], message: str
) -> None:
    def changed(statement: Data, _: Data) -> None:
        change(statement, defined(statement))

    problems = forged(ball, "the_landing_height_does_not_change_with_the_throw", changed)
    assert why(problems, "the_landing_height_does_not_change_with_the_throw") == message


def test_the_second_checker_refuses_a_start_with_a_root_and_no_values(ball: Data) -> None:
    """From y = sqrt(a), the numbers have a value at a = 0 and no derivative there. A
    start with a root is read (ADR 126), and `ends` then shows `values`, which this file has not."""

    def change(statement: Data, _: Data) -> None:
        h1 = defined(statement)["of"][1]
        root = len(statement["atoms"])
        statement["atoms"].append({"root": plain(("1", [[h1, 1]]))})
        defined(statement)["start"][0] = plain(("1", [[root, 1]]))

    problems = forged(ball, "the_flight_time", change)
    assert why(problems, "the_flight_time") == (
        "`values` has one fact for each root, one over something and log of the start and the "
        "time, in their order"
    )


def test_the_second_checker_refuses_gamma_in_a_rate(ball: Data) -> None:
    def change(statement: Data, _: Data) -> None:
        v = atom(statement, "v")
        gamma = len(statement["atoms"])
        statement["atoms"].append({"gamma": plain(("1", [[v, 2]]), ("1", []))})
        defined(statement)["rates"][0] = plain(("1", [[gamma, 1]]))

    problems = forged(ball, "the_flight_time", change)
    assert why(problems, "the_flight_time") == (
        "a motion that defines numbers has rates made of sums, products, roots, one over, waves, "
        "e, logs, atan and erf"
    )


def test_the_second_checker_takes_nothing_given_of_the_numbers(ball: Data) -> None:
    """Review M2: no exact case of what is given can work such a number out."""

    def change(statement: Data, _: Data) -> None:
        [number] = [n for n, one in enumerate(statement["atoms"]) if "follow" in one][:1]
        statement["given"].append([">", plain(("1", [[number, 1]]))])
        statement["construction"].append(
            ["given", len(statement["given"]) - 1, [["normalized", plain(("1", [[number, 1]]))]]]
        )

    problems = forged(ball, "the_flight_time", change)
    assert why(problems, "the_flight_time") == (
        "what is given speaks of no number that a motion defines: say it in the claim"
    )


def test_the_second_checker_takes_these_numbers_only_in_claims_and_some_rates(ball: Data) -> None:
    def change(statement: Data, data: Data) -> None:
        mine = numbers(data, "the_flight_time")
        statement["atoms"].append(copy.deepcopy(mine["atoms"][-1]))

    problems = forged(ball, "it_is_down_in_time", change)
    assert why(problems, "it_is_down_in_time") == (
        "a number that a motion defines is only for a claim about numbers, the rates of lasts, "
        "happens, hits, eventually, joined, goes, and what a motion, a way of goes or an ending of "
        "tells says, so far"
    )
    problems = forged(
        ball, "it_is_down_in_time", lambda statement, data: statement.update(follows=[])
    )
    assert why(problems, "it_is_down_in_time") == (
        "a statement has a field that its rule does not read"
    )
    problems = forged(ball, "it_keeps_its_speed_and_height", change)
    assert why(problems, "it_keeps_its_speed_and_height") == (
        "a number is defined by no motion of the statement"
    )


@pytest.mark.parametrize(
    ("place", "value", "message"),
    [
        (
            4,
            [0, 1, 2, None, None, None, 4],
            "what `ends` cites holds other numbers fixed than the arguments of the motion",
        ),
        (
            4,
            [0, 1, None, None, None, 3, 4],
            "what `ends` cites is about the motion itself, or about it with its derivatives",
        ),
        (
            4,
            [1, 0, 2, None, None, 3, 4],
            "what `ends` cites is about another motion, as written: the rate of y is another",
        ),
        (3, 0, "`ends` cites a joined with first=g >= 0 about the moment at which the motion ends"),
        (6, 1, "`goes` cites a lasts_for, that the motion goes on for a time"),
        (10, 0, "a claim that is needed is missing"),
    ],
)
def test_the_second_checker_asks_what_ends_cites(
    ball: Data, place: int, value: Any, message: str
) -> None:
    def change(statement: Data, _: Data) -> None:
        [steps] = statement["proofs"]
        [index] = [n for n, step in enumerate(steps) if step[0] == "ends"]
        steps[index][place] = value

    problems = forged(ball, "the_flight_time", change)
    assert why(problems, "the_flight_time") == message


def test_the_second_checker_asks_that_the_first_moment_is_a_crossing(ball: Data) -> None:
    """A level that only touches zero has a first moment that jumps as the start moves."""

    def change(statement: Data, _: Data) -> None:
        # It says less: the claim that -y rises there, and its proof, are taken out.
        statement["goal"].pop()
        statement["proofs"].pop(len(statement["goal"]))
        statement["construction"] = [
            one for one in statement["construction"] if one[:2] != ["goal", 2]
        ]

    problems = forged(ball, "where_it_lands", change)
    assert why(problems, "the_flight_time") == (
        "the first moment has to be a crossing: say in `once` that the rate of the formula is "
        "above zero then"
    )


def test_the_second_checker_refuses_a_first_moment_that_takes_something_at_every_moment(
    ball: Data,
) -> None:
    """A claim at every moment may stop being true first, and cut the motion there."""

    def change(statement: Data, _: Data) -> None:
        statement["throughout"] = [[">", plain(("1", []))]]
        statement["construction"].append(["throughout", 0, [["normalized", plain(("1", []))]]])

    problems = forged(ball, "where_it_lands", change)
    assert not any(one.startswith("where_it_lands: ") for one in problems)
    assert why(problems, "the_flight_time") == (
        "what `ends` cites takes something for true at every moment"
    )


def test_the_second_checker_asks_that_the_motion_gets_down_by_its_time(ball: Data) -> None:
    """A motion that goes on for a while but is not shown down then gives no flight time."""

    def change(statement: Data, data: Data) -> None:
        number = number_of(data, "it_is_slower_in_time")
        other = data["statements"][number]
        [steps] = statement["proofs"]
        [index] = [n for n, step in enumerate(steps) if step[0] == "ends"]
        names = ["y", "v", "s", None, None, "u1", "h1"]
        steps[index][6] = number
        steps[index][7] = [None if one is None else atom(other, one) for one in names]

    problems = forged(ball, "the_flight_time", change)
    assert why(problems, "the_flight_time") == (
        "what `goes` cites says that the formula at which the motion ends is not below zero when "
        "the clock is its time"
    )


def test_the_second_checker_asks_for_the_start_below_the_level(ball: Data) -> None:
    def change(statement: Data, _: Data) -> None:
        [steps] = statement["proofs"]
        [index] = [n for n, step in enumerate(steps) if step[0] == "ends"]
        steps[index][-1] = 0

    problems = forged(ball, "the_flight_time", change)
    assert why(problems, "the_flight_time") == "a claim that is needed is missing"


def test_the_second_checker_asks_that_the_numbers_have_a_value_first(ball: Data) -> None:
    def change(statement: Data, _: Data) -> None:
        [steps] = statement["proofs"]
        [index] = [n for n, step in enumerate(steps) if step[0] == "ends"]
        steps[index] = ["sum", "==", [], []]

    problems = forged(ball, "the_landing_height_does_not_change_with_the_throw", change)
    assert why(problems, "the_landing_height_does_not_change_with_the_throw") == (
        "the numbers of the motion at these arguments have no value: show that it ends first"
    )


def test_the_second_checker_asks_for_the_derivative_of_the_moment_first(ball: Data) -> None:
    def change(statement: Data, _: Data) -> None:
        [steps] = statement["proofs"]
        jets = [n for n, step in enumerate(steps) if step[0] == "jet"]
        steps[jets[0]], steps[jets[1]] = steps[jets[1]], steps[jets[0]]

    problems = forged(ball, "the_landing_height_does_not_change_with_the_throw", change)
    assert why(problems, "the_landing_height_does_not_change_with_the_throw") == (
        "the derivative of a number needs that of the moment at which it ends first"
    )


def test_the_second_checker_refuses_a_claim_of_a_kind_that_it_cannot_carry() -> None:
    """Review M3: a whole number, an integral or a jet of the cited statement means nothing here."""
    there = [Atom("unknown", "x"), Atom("whole", "n")]
    here = [Atom("unknown", "x")]
    with pytest.raises(Refused, match="of a kind that the motion does not take"):
        _carried(there, here, {((0, 1), (1, 1)): Fraction(1)}, {0: {((0, 1),): Fraction(1)}})
    with pytest.raises(Refused, match="not of the motion"):
        _carried(
            [Atom("unknown", "x"), Atom("unknown", "z")], here, {((1, 1),): Fraction(1)}, {0: {}}
        )


# --- In the rates of another motion (Decision 5). ---


def test_a_rate_may_be_a_number_that_a_motion_defines(ball: Data) -> None:
    assert said(ball)["the_time_in_the_air_adds_up"] == [
        DEFINITION,
        TANGENTS,
        VALUES,
        "w changes at the rate 1",
        "z changes at the rate flight.s(w, h)",
        "h never changes",
        "given: h > 0",
        "at first: w >= 0 and z >= 0",
        "so, from then on: w >= 0 and z >= 0",
    ]


def test_the_second_checker_compares_the_motion_as_written_at_each_moment(ball: Data) -> None:
    """Review B2 at a moment: the rate is the flight time of a motion with v' = -2, here."""

    def change(statement: Data, _: Data) -> None:
        defined(statement)["rates"][1] = plain(("-2", []))

    problems = forged(ball, "the_time_in_the_air_adds_up", change)
    assert why(problems, "the_time_in_the_air_adds_up") == (
        "what `ends` cites is about another motion, as written: the rate of v is another"
    )


def test_the_second_checker_takes_no_such_number_in_a_part_that_lasts_does_not_take(
    ball: Data,
) -> None:
    """What a motion says may hold one, part by part (ADR 126): the goal of a lasts may not."""

    def change(statement: Data, _: Data) -> None:
        number = next(n for n, one in enumerate(statement["atoms"]) if "follow" in one)
        statement["goal"].append([">=", plain(("1", [[number, 1]]))])

    problems = forged(ball, "the_time_in_the_air_adds_up", change)
    assert why(problems, "the_time_in_the_air_adds_up") == (
        "a number that a motion defines is not in this part of what the rule lasts says, so far"
    )


def test_the_second_checker_takes_no_derivative_in_a_rate(ball: Data) -> None:
    """A derivative in a rate needs one more order, so that the motion from a start is one."""

    def change(statement: Data, _: Data) -> None:
        number = next(n for n, one in enumerate(statement["atoms"]) if "follow" in one)
        statement["atoms"][number]["follow"][3] = 0

    problems = forged(ball, "the_time_in_the_air_adds_up", change)
    assert why(problems, "the_time_in_the_air_adds_up") == (
        "a derivative of a number that a motion defines is in no rate: it needs a motion of "
        "order 2, so far"
    )


def test_the_second_checker_asks_for_facts_at_the_moment(ball: Data) -> None:
    """Without `ends` there, nothing says that the flight time is not below zero."""

    def change(statement: Data, _: Data) -> None:
        steps = statement["proofs"][1]
        for n, step in enumerate(steps):
            if step[0] == "ends":
                steps[n] = ["sum", "==", [], []]

    problems = forged(ball, "the_time_in_the_air_adds_up", change)
    assert why(problems, "the_time_in_the_air_adds_up") == "the parts do not add up to the goal"


def a_number(statement: Data, unknown: int, by: int | None = None) -> int:
    """The atom of the number of the definition's unknown at that place, in a statement."""
    [found] = [
        n
        for n, one in enumerate(statement["atoms"])
        if "follow" in one and one["follow"][1] == unknown and one["follow"][3] == by
    ]
    return found


def test_the_second_checker_takes_a_wave_of_a_number_only_for_one_of_the_same(ball: Data) -> None:
    """Review K1: cos(flight.s(u, h)) there may not stand for cos(flight.y(u, h)) here.

    A shows sin(T)^2 + cos(T)^2 == 1, which is true. B uses it with cos(flight.s) put in for
    cos(flight.y): it would say sin(T)^2 + cos(Y)^2 == 1, and Y is 0 at the landing, so sin(T) == 0,
    which is false at u = 0 and h = 2, where T = 2.
    """
    data = copy.deepcopy(ball)
    base = numbers(data, "the_flight_time")
    flown, height = a_number(base, 2), a_number(base, 0)
    [steps] = base["proofs"]
    ended = next(n for n, step in enumerate(steps) if step[0] == "ends")

    def with_waves(sine: int, cosine: int) -> tuple[Data, list[Any]]:
        statement = copy.deepcopy(base)
        statement["atoms"] += [
            {"sin": plain(("1", [[sine, 1]]))},
            {"cos": plain(("1", [[cosine, 1]]))},
        ]
        last = len(statement["atoms"]) - 1
        claim = plain(("1", [[last - 1, 2]]), ("1", [[last, 2]]), ("-1", []))
        statement["always"] = [["==", claim]]
        statement["construction"] = [
            *statement["construction"][:2],
            ["always", 0, [["normalized", claim]]],
        ]
        return statement, claim

    circle, claim = with_waves(flown, flown)
    circle["proofs"] = [[*steps[: ended + 1], ["sum", "==", claim, []]]]
    wrong, _ = with_waves(flown, height)
    into: list[Any] = [None] * len(circle["atoms"])
    into[atom(base, "u")], into[atom(base, "h")] = (
        plain(("1", [[atom(base, "u"), 1]])),
        plain(("1", [[atom(base, "h"), 1]])),
    )
    into[-2] = plain(("1", [[len(wrong["atoms"]) - 2, 1]]))
    into[-1] = plain(("1", [[len(wrong["atoms"]) - 1, 1]]))
    number = len(data["statements"])
    wrong["proofs"] = [[*steps[: ended + 1], ["use", number, 0, into, steps[ended][5], []]]]
    data["statements"] += [circle, wrong]
    data["theorems"] += [
        {"name": "circle", "file": "", "shows": [number]},
        {"name": "false_circle", "file": "", "shows": [number + 1]},
    ]
    problems = certificates.check(data).problems
    assert not any(one.startswith("circle: ") for one in problems)
    assert why(problems, "false_circle") == "a cosine may stand only for itself"


def test_the_second_checker_takes_a_wave_in_a_link_only_for_one_of_the_same(ball: Data) -> None:
    """Review K1 in a link: cos(flight.s(w, h)) there may not stand for cos(flight.y(w, h))."""

    def change(statement: Data, _: Data) -> None:
        w, h, z = atom(statement, "w"), atom(statement, "h"), atom(statement, "z")
        at = [plain(("1", [[w, 1]])), plain(("1", [[h, 1]]))]
        statement["atoms"].append({"follow": [0, 0, at, None]})
        statement["atoms"].append({"cos": plain(("1", [[len(statement["atoms"]) - 1, 1]]))})
        wave = len(statement["atoms"]) - 1
        rate = plain(("1", []), ("-1", [[wave, 2]]))
        statement["rates"] = [[x, rate if x == z else of] for x, of in statement["rates"]]
        [link] = statement["links"]
        there = numbers(ball, "a_wave_of_the_time_in_the_air_adds_up")
        [old] = [n for n, one in enumerate(there["atoms"]) if "cos" in one]
        link["into"][old] = plain(("1", [[wave, 1]]))

    problems = forged(ball, "it_adds_up_from_nothing", change)
    assert why(problems, "it_adds_up_from_nothing") == "a cosine may stand only for itself"


def test_the_second_checker_takes_no_unknown_of_a_definition_that_moves_or_is_fixed(
    ball: Data,
) -> None:
    """Review m1: a motion that moved y would print y with two rates."""

    def moves(statement: Data, _: Data) -> None:
        statement["rates"].append([defined(statement)["unknowns"][0], plain(("1", []))])

    def fixed(statement: Data, _: Data) -> None:
        statement["fixed"].append(defined(statement)["of"][0])

    for change in (moves, fixed):
        problems = forged(ball, "the_time_in_the_air_adds_up", change)
        assert why(problems, "the_time_in_the_air_adds_up") == (
            "an unknown or an argument of a motion that defines numbers is in another part of the "
            "statement"
        )


def test_the_second_checker_takes_no_such_number_in_the_level_of_an_event(ball: Data) -> None:
    """Review m2: what a rule reads beside its rates and words, such as a level, takes none."""

    def change(statement: Data, _: Data) -> None:
        statement["events"] = [{"first": plain(("1", [[a_number(statement, 2), 1]]))}]

    problems = forged(ball, "the_time_in_the_air_adds_up", change)
    assert why(problems, "the_time_in_the_air_adds_up") == (
        "a number that a motion defines is not in what a rule reads beside its rates and claims, "
        "such as what counts down, a share, the level of an event or when, so far"
    )


def test_the_second_checker_reads_an_argument_out_of_range_with_a_message(ball: Data) -> None:
    """Review m4."""

    def change(statement: Data, _: Data) -> None:
        defined(statement)["of"][0] = 999

    problems = forged(ball, "how_the_flight_time_changes_with_the_throw", change)
    assert why(problems, "how_the_flight_time_changes_with_the_throw") == (
        "the unknowns and arguments of a motion that defines numbers are unknowns"
    )


def test_refuses_such_a_number_in_a_claim_with_no_start_that_meets_it() -> None:
    """No case can work such a number out, so a claim with one needs `example` and `meets`."""
    program = (
        BALL
        + ADDS_UP
        + dedent("""
        @theorem
        def it():
            with given(h > 0):
                return lasts([(w, 1)], always=[], never_falls=[T - w >= 0])
        """)
    )
    assert problem(program) == (
        "no state was found that meets all claims of `always`, `never_falls`, and `throughout`. "
        "If there is one, name it with example=[x == 2, ...]"
    )


def test_refuses_a_rate_without_facts_about_the_number() -> None:
    program = BALL + ADDS_UP.replace(
        "using=[ends(flight, at=[w, h], first=where_it_lands, goes=it_is_down_in_time)],", ""
    )
    assert problem(program) == (
        "cannot show that 'z >= 0' does not fall: its change is flight.s(w, h)"
    )


def test_the_second_checker_takes_such_a_number_only_with_its_definition_inside(
    ball: Data,
) -> None:
    """Numbers the same for all read the definitions in the statement inside (ADR 126)."""

    def change(statement: Data, data: Data) -> None:
        statement["atoms"].append(copy.deepcopy(numbers(data, "the_flight_time")["atoms"][-1]))

    problems = forged(ball, "one_number_for_every_height", change)
    assert why(problems, "one_number_for_every_height") == (
        "a number is defined by no motion of the statement"
    )


def test_takes_such_a_number_in_numbers_the_same_for_all() -> None:
    """ADR 126: in a claim, a chosen number may be beside such a number."""
    program = BALL + dedent("""
        @theorem
        def it():
            with given(u >= 0, h > 0):
                return same_for_all([(C, 1)], of=[h], show=lambda: show(T + C > 0, using=[down]))
        """)
    result = ran(program)
    assert result.ok, result.problems


# --- What the prover refuses. ---


def test_refuses_what_is_given_of_the_numbers() -> None:
    message = problem(
        BALL + "\n@theorem\ndef it():\n    with given(T > 0):\n        return show(T > 0)\n"
    )
    assert message.startswith(
        "'flight.s(u, h) > 0' cannot be given: what is given speaks of no number that a motion "
        "defines"
    )


def test_refuses_a_claim_about_the_numbers_without_ends() -> None:
    message = problem(BALL + "\n@theorem\ndef it():\n    return show(T**2 >= 0)\n")
    assert message == (
        "'flight.s(u, h)^2 >= 0' speaks of flight.s(u, h), a number that a motion defines, which "
        "has a value only where the motion gets to its end: show that with `ends` in `using` of "
        "`show`"
    )


def test_refuses_the_motion_s_own_unknowns_in_a_claim() -> None:
    program = BALL + dedent("""
        @theorem
        def it():
            with given(u1 >= 0, h1 > 0):
                return show(
                    flight.end(s)(u1, h1) > 0,
                    using=[
                        ends(flight, at=[u1, h1], first=where_it_lands, goes=it_is_down_in_time)
                    ],
                )
        """)
    assert problem(program).startswith(
        "the unknowns and arguments of a motion that defines numbers are its own"
    )


@pytest.mark.parametrize(
    ("definition", "message"),
    [
        (
            "follow('f', [(y, v), (v, -1), (s, 2)], of=[u1], start=[(y, 0), (v, u1), (s, 0)], "
            "clock=s, until=-y >= 0)",
            "s is the clock, so give it the rate 1",
        ),
        (
            "follow('f', [(y, v), (v, -1), (s, 1)], of=[u1], start=[(y, 0), (v, u1), (s, 1)], "
            "clock=s, until=-y >= 0)",
            "the clock starts at 0",
        ),
        (
            "follow('f', [(y, v * s), (v, -1), (s, 1)], of=[u1], start=[(y, 0), (v, u1), (s, 0)],"
            " clock=s, until=-y >= 0)",
            "s is the clock, so it is in no other rate",
        ),
        (
            "follow('f', [(y, v), (v, -u), (s, 1)], of=[u1], start=[(y, 0), (v, u1), (s, 0)], "
            "clock=s, until=-y >= 0)",
            "u is not of the motion",
        ),
        (
            "follow('f', [(y, v), (v, -1), (s, 1)], of=[u1], start=[(y, u1 + v), (v, u1), "
            "(s, 0)], clock=s, until=-y >= 0)",
            "the start of y is made of sums, products, roots, one over, waves, e, logs, atan and "
            "erf of the arguments",
        ),
        (
            "follow('f', [(y, v), (v, -1), (s, 1)], of=[unknown('b', above=0)], start=[(y, 0), "
            "(v, 1), (s, 0)], clock=s, until=-y >= 0)",
            "an unknown or an argument of a motion that defines numbers has no bound: say it in "
            "what is given",
        ),
        (
            "follow('f', [(y, v), (v, -1), (s, 1)], of=[u1], start=[(y, 0), (v, u1), (s, 0)], "
            "clock=s, until=-y > 0)",
            "it ends at the first moment at which a claim g >= 0 is so",
        ),
        (
            "follow('f', [(y, v), (v, -1), (s, 1)], of=[u1], start=[(y, 0), (v, u1), (s, 0)], "
            "clock=s, until=-y >= 0, along=[(u1, [(y, dy)])])",
            "give a derivative in u1 of each unknown but the clock",
        ),
        (
            "follow('f.g', [(y, v), (v, -1), (s, 1)], of=[u1], start=[(y, 0), (v, u1), (s, 0)], "
            "clock=s, until=-y >= 0)",
            "a motion that defines numbers has a plain name of letters, digits and _",
        ),
    ],
)
def test_refuses_what_is_no_definition(definition: str, message: str) -> None:
    head = "y, v, s, dy = unknown('y'), unknown('v'), unknown('s'), unknown('dy')\n"
    head += "u1, u = unknown('u1'), unknown('u')\n"
    assert message in problem(
        head + f"@theorem\ndef it():\n    {definition}\n    return show(u**2 >= 0)\n"
    )


NO_ALONG = BALL.replace("along=[(u1, [(y, dy), (v, dv)])],", "").split(
    "@theorem\ndef how_it_moves"
)[0]
"""The ball with no `along`: its numbers have no tangents in u1."""
TANGENTS_WORDS = (
    "a derivative in u1 needs the derivatives of the motion in it: give them in `along`, as "
    "along=[(u1, [(x, dx), ...])]"
)


def test_refuses_a_derivative_without_the_derivatives_of_the_motion() -> None:
    """Without `along` in u1 a first derivative in u1 is taken as it is built, as an open statement
    may say it (ADR 155). The prover refuses it in every claim that a proof is asked to show, with
    `ends` or without: only `jet` gives it a value, from the tangents, and `ends` gives it none."""
    for using in ("", ", using=[down]"):
        program = NO_ALONG + dedent(
            f"""
            down = ends(flight, at=[u, h], first=where_it_lands, goes=it_is_down_in_time)


            @theorem
            def it():
                with given(u >= 0, h > 0):
                    return show(flight.end(y, by=u1)(u, h) ** 2 >= 0{using})
            """
        )
        assert problem(program) == TANGENTS_WORDS


def test_ends_gives_no_fact_of_a_derivative_with_no_tangents() -> None:
    """A false claim of the time's derivative, dt*/du1 = 0, is refused (review W8-T F1): `ends`
    once gave it the fact J (G . f) + dg/du1 = 0 with the state held, as if it had tangents. The
    derivative is 1 + u1 / sqrt(u1^2 + 2 h1), at least 1."""
    program = NO_ALONG + dedent(
        """
        down = ends(flight, at=[u, h], first=where_it_lands, goes=it_is_down_in_time)


        @theorem
        def a_false_lemma():
            with given(u >= 0, h > 0):
                return show(flight.end(s, by=u1)(u, h) == 0, using=[down])
        """
    )
    assert problem(program) == TANGENTS_WORDS


def test_a_said_derivative_does_not_stop_ends_at_the_same_arguments() -> None:
    """An open goal that says a first derivative with no tangents, then a shown lemma that uses
    `ends` at the same arguments and never speaks of the derivative: `ends` gives the numbers
    their facts and none of the derivative, so the lemma is shown (review W8-T F1, once a
    `KeyError`)."""
    program = NO_ALONG + dedent(
        """
        @theorem
        def a_goal():
            with stated("how the landing place moves with the throw"):
                return goes([(u, 0), (h, 0)], [u >= 0, h > 0],
                    [ending("it is", says(always=[flight.end(y, by=u1)(u, h) ** 2 >= 0]))],
                    example=[u == 1, h == 1])


        down = ends(flight, at=[u, h], first=where_it_lands, goes=it_is_down_in_time)


        @theorem
        def a_lemma():
            with given(u >= 0, h > 0):
                return show(flight.end(s)(u, h) >= 0, using=[down])
        """
    )
    result = ran(program)
    assert result.ok, [one.message for one in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data = json.loads(json.dumps(book.data()))
    assert certificates.check(data).problems == []


def test_refuses_at_end_before_ends() -> None:
    program = BALL + dedent("""
        @theorem
        def it():
            with given(u >= 0, h > 0):
                return show(flight.end(dy)(u, h) >= 0, using=[along, down])
        """)
    assert problem(program).startswith("the numbers of flight at these arguments have no value yet")


# --- With a field that `same_for_all` chooses (ADR 121) -------------------------------------------

CHOSEN = (
    BALL.split("@theorem")[0]
    + """
T = flight.end(s)(u, h)
q, z = unknown("q"), unknown("z")
U = field("U", "1", of=[q], order=2)
"""
)


@pytest.mark.parametrize(
    ("body", "message"),
    [
        (
            "same_for_all([(U, q**2)], of=[h], show=lambda: claimed_everywhere("
            "[U(z) + T >= 0], at=[z], show=lambda: show(U(h) >= 0)))",
            "what is claimed at every point names flight.s(u, h), which is not in the list of what "
            "it is claimed of, nor one of its points",
        ),
        (
            "same_for_all([(U, T * q**2)], of=[h], show=lambda: show(U(h) >= 0))",
            "the witness of field U is a polynomial in its coordinates and its list, so far, with "
            "no division, root, field, or other function, and not 'flight.s(u, h) q^2'",
        ),
        (
            "same_for_all([(U, q**2)], of=[T], show=lambda: show(U(h) >= 0))",
            "a list of `of` holds plain unknowns and whole numbers, not flight.s(u, h)",
        ),
    ],
)
def test_a_chosen_field_is_made_of_no_number_that_a_motion_defines(body: str, message: str) -> None:
    """Not in what is claimed of it, its witness, or its list: such a number rests on a motion,
    and the second checker takes none in numbers the same for all."""
    program = (
        CHOSEN
        + f"""
@theorem
def it():
    with given(u >= 0, h > 0):
        return {body}
"""
    )
    assert problem(program) == message


def test_a_number_that_a_motion_defines_stands_for_none_in_a_run_without_definitions() -> None:
    """A run inside another proof, such as one of `increases`, has no definitions of its own. A
    number put in there says so, and does not fail with an index out of range."""
    from totum.certificates.atoms import Follow
    from totum.certificates.follow_keys import _same_number
    from totum.certificates.statements import Statement
    from totum.certificates.steps import Run

    flight = Atom("follow", members=(), follow=Follow(0, 0))
    atoms = [Atom("unknown", "u"), flight]
    run = Run(atoms, [])
    there = Statement("numbers", atoms, [], [], [], [], [], {}, set())
    with pytest.raises(Refused) as refusal:
        _same_number(run, there, flight, {((1, 1),): Fraction(1)})
    assert str(refusal.value) == (
        "a number that a motion defines stands for one whose motion is not defined here"
    )
