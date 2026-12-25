"""Moments that a motion defines: one by a deadline, `by`, and the first one of something, `first`.

Each example is proved, and checked again by the second checker, with the words that it prints.
Each hole that a review found in the design is a refusal here, by the prover and by the second
checker, which is given a file that was written and then changed.
"""

import copy
import json
import re
from collections.abc import Callable
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# The examples are proved once, in one process, for all the tests that change them.
pytestmark = pytest.mark.xdist_group("moments")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "moments.totum.py")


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
    """The number of the one statement that a theorem shows."""
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: int = number
    return found


def atom(statement: Data, name: str) -> int:
    """An atom of a statement, by the name of its unknown."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


def poly(*terms: tuple[str, list[list[int]]]) -> list[Any]:
    """A polynomial as the file writes it: each term is a number and powers of atoms."""
    return [[number, powers] for number, powers in terms]


def forged(data: Data, name: str, change: Callable[[Data, Data], None]) -> str:
    """The first problem of a copy of the file, in which the statement of a theorem was changed.

    The change is given that statement, and the whole file.
    """
    data = copy.deepcopy(data)
    change(data["statements"][number_of(data, name)], data)
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


# --- By a deadline. ---

BALL = """
y, v, t = unknown("y"), unknown("v"), unknown("t")
g, h, T = unknown("g", above=0), unknown("h", above=0), unknown("T", above=0)
falls = [(y, v), (v, -g), (t, 1)]


@theorem
def it_keeps_its_energy():
    return lasts(falls, always=[], never_falls=[2 * g * h - 2 * g * y - v**2 >= 0])


@theorem
def it_is_as_fast_as_g_T():
    \"\"\"-v - g T rises at the rate g. It is zero when the ball is as fast as g T.\"\"\"
    return hits(-v - g * T, falls, rising_by=g, clock=t, deadline=T)


@theorem
def it_is_down_in_time():
    with given(g * T**2 - 2 * h >= 0):
        return joined(
            [it_keeps_its_energy, it_is_as_fast_as_g_T],
            falls,
            once=[y <= 0],
            start=[y == h, v == 0, t == 0],
            by=(t, T),
        )
"""

CAPACITOR = """
q, t = unknown("q"), unknown("t")
R, C, V = unknown("R", above=0), unknown("C", above=0), unknown("V", above=0)
charges = [(q, (V - q / C) / R), (t, 1)]


@theorem
def it_is_not_full():
    \"\"\"What is left to fill falls in proportion to itself, so it never comes to zero.\"\"\"
    return lasts(charges, always=[C * V - q > 0])


@theorem
def it_fills_by_the_deadline():
    \"\"\"log(C V / 10) - log(C V - q) rises at exactly 1 / (R C).\"\"\"
    with given(C * V - q > 0):
        return hits(
            log(C * V / 10) - log(C * V - q),
            charges,
            rising_by=1 / (R * C),
            clock=t,
            deadline=R * C * exact_log(10),
            throughout=[C * V - q > 0],
        )


@theorem
def it_is_nine_tenths_full_in_time():
    return joined(
        [it_is_not_full, it_fills_by_the_deadline],
        charges,
        once=[q >= 9 * C * V / 10],
        start=[q == 0, t == 0],
        by=(t, R * C * exact_log(10)),
    )
"""

WINDOW = """
y, v, t, p = unknown("y"), unknown("v"), unknown("t"), unknown("p")
g, h, T = unknown("g", above=0), unknown("h", above=0), unknown("T", above=0)
pushed = [(y, v), (v, -g + p), (t, 1)]


@theorem
def it_falls_at_least_so_fast():
    \"\"\"While the push p is at most g / 2, the ball falls at least as fast as with g / 2.\"\"\"
    return lasts(
        pushed,
        always=[],
        never_falls=[-v - g * t / 2 >= 0, h - y - g * t**2 / 4 >= 0],
        throughout=[g - 2 * p >= 0],
    )


@theorem
def the_window_ends():
    return hits(t - T, pushed, rising_by=1, clock=t, deadline=T)


@theorem
def it_is_down_by_the_end():
    with given(g * T**2 - 4 * h >= 0):
        return joined(
            [it_falls_at_least_so_fast, the_window_ends],
            pushed,
            once=[y <= 0],
            start=[y == h, v == 0, t == 0],
            throughout=[g - 2 * p >= 0],
            by=(t, T),
        )
"""

LATER = """

@theorem
def it_is_down_by_twice_the_end():
    with given(g * T**2 - 4 * h >= 0):
        return joined(
            [it_is_down_by_the_end],
            pushed,
            once=[y <= 0],
            start=[y == h, v == 0, t == 0],
            throughout=[g - 2 * p >= 0],
            by=(t, 2 * T),
        )


@theorem
def it_is_down_in_the_end():
    with given(g * T**2 - 4 * h >= 0):
        return joined(
            [it_is_down_by_the_end],
            pushed,
            once=[y <= 0],
            start=[y == h, v == 0, t == 0],
            throughout=[g - 2 * p >= 0],
        )
"""

# x gets to 1 in the end, and the motion is cut at t = 1: so t <= 1 at the moment, but not by
# `happens`, which says no time.
HAPPENS = """
x, t = unknown("x"), unknown("t")
rates = [(x, 1), (t, 1)]


@theorem
def it_gets_there():
    return happens(x >= 1, rates, counts_down=1 - x, by=1)


@theorem
def it_is_there_in_time():
    return joined(
        [it_gets_there],
        rates,
        once=[x >= 1, t <= 1],
        start=[x == 0, t == 0],
        throughout=[1 - t >= 0],
    )
"""


@pytest.fixture(scope="module")
def ball() -> Data:
    return written(BALL)


@pytest.fixture(scope="module")
def window() -> Data:
    return written(WINDOW + LATER)


def test_a_ball_is_at_the_floor_by_the_deadline(ball: Data) -> None:
    """y' = v, v' = -g from rest at h: by T, with g T^2 >= 2 h, it was at the floor."""
    assert said(ball)["it_is_down_in_time"] == [
        "y changes at the rate v",
        "v changes at the rate -g",
        "t changes at the rate 1",
        "g, h, T never change",
        "given: g * T**2 - 2 * h >= 0 and g > 0 and h > 0 and T > 0",
        "at first: y - h == 0 and v == 0 and t == 0",
        "so, if the motion is still going on at the moment t is T, then at a moment, at the start "
        "or later: -v - g * T == 0 and -t + T >= 0 and -y >= 0",
    ]


def test_what_a_deadline_rests_on_is_that_the_motion_gets_to_it() -> None:
    [*_, whole] = ran(BALL).theorems
    assert whole.evidence.assumed[-2:] == [
        "taken as fixed, having no rate: T, g, h",
        "the motion goes on until: 't - T == 0'",
    ]


def test_a_capacitor_is_nine_tenths_full_by_its_deadline() -> None:
    """q' = (V - q / C) / R from 0: by t = R C log(10), q was 9/10 of C V."""
    assert said(written(CAPACITOR))["it_is_nine_tenths_full_in_time"] == [
        "q changes at the rate -q * (1 / (R)) * (1 / (C)) + C * V * (1 / (R)) * (1 / (C))",
        "t changes at the rate 1",
        "C, V, R never change",
        "given: C > 0 and V > 0 and R > 0",
        "at first: q == 0 and t == 0",
        "so, if the motion is still going on at the moment t is C * R * log(10), then at a "
        "moment, at the start or later: -log(-q + C * V) + log((1/10) * C * V) == 0 and "
        "C * R * log(10) - t >= 0 and q - (9/10) * C * V >= 0",
    ]


def test_a_hit_at_the_end_of_a_window_counts(window: Data) -> None:
    """The moment found is the one at which the clock is at the deadline, and it is in the window.

    What holds in the window, that the push is at most g / 2, is in `throughout`, so the claim
    says nothing of a motion in which it fails first.
    """
    assert said(window)["it_is_down_by_the_end"] == [
        "y changes at the rate v",
        "v changes at the rate p - g",
        "t changes at the rate 1",
        "g, h, T never change",
        "given: g * T**2 - 4 * h >= 0 and g > 0 and h > 0 and T > 0",
        "at every moment: -2 * p + g >= 0",
        "at first: y - h == 0 and v == 0 and t == 0",
        "so, if the motion is still going on at the moment t is T, then at a moment, at the start "
        "or later: t - T == 0 and -t + T >= 0 and -y >= 0",
    ]


def test_a_join_by_a_deadline_may_wait_for_one_by_an_earlier_deadline(window: Data) -> None:
    assert said(window)["it_is_down_by_twice_the_end"][-1] == (
        "so, if the motion is still going on at the moment t is 2 * T, then at a moment, at the "
        "start or later: t - T == 0 and -t + T >= 0 and -y >= 0 and -t + 2 * T >= 0"
    )


def test_a_join_without_a_deadline_may_wait_for_one_with_it(window: Data) -> None:
    """A moment by a deadline comes, or the motion ends first, which is all that it then says."""
    assert said(window)["it_is_down_in_the_end"][-1] == (
        "so, at the start or later, unless the motion ends first: t - T == 0 and -t + T >= 0 and "
        "-y >= 0"
    )


def test_refuses_a_deadline_on_a_link_with_no_deadline() -> None:
    """`happens` says no time by which its goal comes, nor do `settles`, `reaches`, `encloses`."""
    on = HAPPENS.replace("throughout=[1 - t >= 0],", "by=(t, 1),")
    assert "'it_gets_there' waits for a moment and does not say by when" in problem(on)
    hit = WINDOW.replace("clock=t, deadline=T", "")
    assert "'the_window_ends' waits for a moment and does not say by when" in problem(hit)


def test_refuses_a_link_deadline_after_the_deadline() -> None:
    later = WINDOW.replace("deadline=T)", "deadline=T + 1)")
    assert "the deadline of theorem 'the_window_ends' has to be at most 'T'" in problem(later)


def test_refuses_a_link_whose_clock_is_the_clock_and_a_number() -> None:
    """t + 1 rises at the rate 1 too, but its deadline is on another clock: one that is 1 ahead."""
    ahead = WINDOW.replace(
        "[it_falls_at_least_so_fast, the_window_ends]",
        "[it_falls_at_least_so_fast, the_window_ends.where([(t, t + 1)])]",
    )
    assert "it has to be the clock 't' itself" in problem(ahead)


def test_refuses_a_link_whose_throughout_does_not_follow() -> None:
    """Each link speaks of the motion for as long as what it takes for true holds, and no longer."""
    loose = WINDOW.replace("throughout=[g - 2 * p >= 0],\n            by", "by")
    assert "it is taken for true at every moment" in problem(loose)


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ("", "with `by`, a theorem has to wait for the moment"),
        ("by=(t, y)", "changes with time, and the deadline has to be fixed"),
        ("by=(y, T)", "'y' is a clock only if its rate is exactly 1"),
        ("by=(t + 1, T)", "the clock is one unknown"),
        ("by=t", "`by` takes a clock and a deadline"),
    ],
)
def test_refuses_a_deadline_that_is_not_one(change: str, message: str) -> None:
    """A deadline with nothing that waits for it would say nothing of when."""
    links = "[it_falls_at_least_so_fast, the_window_ends]"
    program = WINDOW.replace(links, "[it_falls_at_least_so_fast]") if not change else WINDOW
    assert message in problem(program.replace("by=(t, T)", change or "by=(t, T)"))


# --- The first moment of something. ---

# A pendulum of length 1, with g = 1, written by where its bob is: X across and Y up from the
# pivot, and w the rate of its angle. It is let go at rest at X0 > 0, on the circle, below the top.
PENDULUM = """
X, Y, w = unknown("X"), unknown("Y"), unknown("w")
X0, Y0 = unknown("X0", above=0), unknown("Y0")
swings = [(X, -Y * w), (Y, X * w), (w, -X)]


@theorem
def it_swings_down():
    \"\"\"On the side it starts on, it swings down, and keeps its energy and its circle.\"\"\"
    with given(X0**2 + Y0**2 == 1, 1 - Y0 > 0):
        return lasts(
            swings,
            always=[],
            never_falls=[
                -w >= 0,
                w**2 + 2 * Y - 2 * Y0 >= 0,
                -(w**2) - 2 * Y + 2 * Y0 >= 0,
                X**2 + Y**2 - 1 >= 0,
                1 - X**2 - Y**2 >= 0,
            ],
            throughout=[X >= 0],
        )


@theorem
def its_speed_at_the_bottom():
    with given(X0**2 + Y0**2 == 1, 1 - Y0 > 0):
        return joined(
            [it_swings_down],
            swings,
            once=[w**2 == 2 * (1 + Y0), w <= 0],
            start=[X == X0, Y == Y0, w == 0],
            first=X <= 0,
            using=[1 - Y > 0, Y + 1 == 0],
        )


@theorem
def it_keeps_its_circle():
    \"\"\"The same link, in a join that waits for nothing. A forgery points it elsewhere.\"\"\"
    with given(X0**2 + Y0**2 == 1, 1 - Y0 > 0):
        return joined(
            [it_swings_down],
            swings,
            always=[X**2 + Y**2 - 1 >= 0],
            start=[X == X0, Y == Y0, w == 0],
            throughout=[X >= 0],
        )
"""

# x' = 1, and what is not above zero as long as it is not. The link lists that from `throughout`.
RISING = """
x, t = unknown("x"), unknown("t")
rates = [(x, 1), (t, 1)]


@theorem
def it_is_not_above_zero():
    return lasts(rates, always=[], never_falls=[t >= 0], throughout=[x <= 0], so=[x <= 0])


@theorem
def it_comes_to_zero():
    return joined(
        [it_is_not_above_zero], rates, once=[x == 0], start=[x == -1, t == 0], first=x >= 0
    )
"""

# An integral by parts left open has a value at each state, but nothing says how it changes.
JUMPS = """
s, e, edot, ea, eb, a, b, x = (unknown(n) for n in ("s", "e", "edot", "ea", "eb", "a", "b", "x"))
M, _ = by_parts(
    e, s, [(s, 1), (e, edot)], by=s, start=a, end=b, at_start=[(e, ea)], at_end=[(e, eb)]
)


@theorem
def it_meets_the_integral():
    return joined([], [(x, 1)], once=[x == M**2 + 1], start=[x == -1], first=x >= M**2 + 1)
"""


@pytest.fixture(scope="module")
def pendulum() -> Data:
    return written(PENDULUM)


@pytest.fixture(scope="module")
def rising() -> Data:
    return written(RISING)


def test_a_pendulum_is_as_fast_at_the_bottom_as_its_energy_says(pendulum: Data) -> None:
    """The words say "if": nothing shows that it gets to the bottom, and at the top it rests."""
    assert said(pendulum)["its_speed_at_the_bottom"] == [
        "X changes at the rate -Y * w",
        "Y changes at the rate X * w",
        "w changes at the rate -X",
        "X0, Y0 never change",
        "given: X0**2 + Y0**2 - 1 == 0 and -Y0 + 1 > 0 and X0 > 0",
        "at first: X - X0 == 0 and Y - Y0 == 0 and w == 0",
        "so, if at some moment, at the start or later, -X >= 0, then at the first such moment: "
        "w**2 - 2 * Y0 - 2 == 0 and -w >= 0",
    ]


def test_what_a_first_moment_rests_on_is_that_the_motion_gets_to_it() -> None:
    [_, whole] = ran(RISING).theorems
    assert whole.evidence.assumed[-1] == "the motion goes on until: 'x >= 0'"


def test_the_first_moment_of_an_equality_is_reached_from_below(rising: Data) -> None:
    """With `==`, only `-g >= 0` is taken at the start. From above, it is the other sign."""
    assert said(rising)["it_comes_to_zero"][-1] == (
        "so, if at some moment, at the start or later, x >= 0, then at the first such moment: "
        "x == 0"
    )
    falls = "\n@theorem\ndef it_falls():\n    return joined([], [(x, -1)], once=[x == 0], "
    falls += "start=[x == 1], first={})\n"
    assert said(written(RISING + falls.format("-x == 0")))["it_falls"][-1] == (
        "so, if at some moment, at the start or later, -x == 0, then at the first such moment: "
        "x == 0"
    )
    assert "so it is not above zero at the start" in problem(RISING + falls.format("x == 0"))


def test_a_join_that_waits_for_nothing_may_hold_up_to_the_first_moment() -> None:
    program = (
        RISING
        + """

@theorem
def a_join_of_it():
    return joined(
        [it_is_not_above_zero], rates, always=[t >= 0], start=[t == 0], throughout=[x <= 0]
    )


@theorem
def it_comes_to_zero_after_a_while():
    return joined(
        [a_join_of_it], rates, once=[x == 0, t >= 0], start=[x == -1, t == 0], first=x >= 0
    )
"""
    )
    data = written(program)
    [link] = data["statements"][number_of(data, "it_comes_to_zero_after_a_while")]["links"]
    assert link["first"] is True and link["throughout"] == []
    assert said(data)["it_comes_to_zero_after_a_while"][-1] == (
        "so, if at some moment, at the start or later, x >= 0, then at the first such moment: "
        "x == 0 and t >= 0"
    )


def test_refuses_a_first_moment_that_starts_above_zero() -> None:
    """The link lists x <= 0 from `throughout`. Without the sign at the start, x == 0 would follow
    at the first moment, which is the start, where x is 1."""
    message = problem(RISING.replace("start=[x == -1, t == 0]", "start=[x == 1, t == 0]"))
    assert "cannot show '- x >= 0' here" in message
    assert "so it is not above zero at the start" in message


def test_refuses_a_first_moment_of_what_is_above_zero() -> None:
    """From x < 0 the moments with x > 0 have no first one: they come ever closer to x == 0."""
    message = problem(RISING.replace("first=x >= 0", "first=x > 0"))
    assert "'x > 0' may have no first moment at which it is true" in message
    assert "may have no first moment" in problem(RISING.replace("first=x >= 0", "first=x != 0"))


@pytest.mark.parametrize(
    "links", ["[it_hits_one, it_is_not_above_zero]", "[it_is_not_above_zero, it_hits_one]"]
)
def test_refuses_a_link_that_waits_before_or_after_the_first_moment(links: str) -> None:
    """The first moment is the first from the start. After a link that waited, it is not."""
    program = (
        RISING
        + f"""

@theorem
def it_hits_one():
    return hits(t - 1, rates, rising_by=1)


@theorem
def after_one():
    return joined({links}, rates, once=[x == 0], start=[x == -1, t == 0], first=x >= 0)
"""
    )
    assert "'it_hits_one' waits for a later moment, and with `first` none may" in problem(program)


def test_refuses_a_join_inside_that_waits() -> None:
    """Its claims hold only from its goal on, so they say nothing of the moments before it."""
    program = (
        RISING
        + """

@theorem
def it_hits_one():
    return hits(t - 1, rates, rising_by=1)


@theorem
def a_join_that_waits():
    return joined(
        [it_is_not_above_zero, it_hits_one],
        rates,
        once=[t == 1],
        start=[t == 0],
        throughout=[x <= 0],
    )


@theorem
def after_one():
    return joined([a_join_that_waits], rates, once=[t >= 0], start=[x == -1, t == 0], first=x >= 0)
"""
    )
    message = problem(program)
    assert "'a_join_that_waits' waits for a later moment, and with `first` none may" in message


def test_refuses_a_first_moment_of_what_may_jump() -> None:
    """An integral whose value is not known is a number for each state, and may jump as a name in
    it moves. Then the moments at which a formula of it is not below zero may have no first one."""
    assert ran(JUMPS).ok
    assert "how it changes is not known" in problem(JUMPS.replace("[(x, 1)]", "[(x, 1), (a, 1)]"))


def test_what_is_said_from_a_first_moment_on_rests_on_no_link_that_holds_up_to_it() -> None:
    """`always` after a first moment is so from that moment on (ADR 130). The one link holds up to
    the moment, as it takes for true at every moment only that x is not above zero, so what it says
    is not so later, and nothing else shows that t >= 0 then."""
    always = RISING.replace("once=[x == 0],", "once=[x == 0], always=[t >= 0],")
    assert problem(always).startswith("cannot show 't >= 0' here, and it is what is to be shown")


def test_refuses_a_deadline_and_a_first_moment_together() -> None:
    both = RISING.replace("first=x >= 0", "first=x >= 0, by=(t, 1)")
    assert "say `by` or `first`, and not both" in problem(both)


def test_nothing_builds_on_a_first_moment() -> None:
    """It may never come, and a join or a motion that goes round would read as if it did."""
    on = (
        RISING
        + """

@theorem
def it_is_on():
    return joined([it_comes_to_zero], rates, once=[x == 0], start=[x == -1, t == 0])
"""
    )
    assert "'it_comes_to_zero' is about the first moment at which 'x >= 0'" in problem(on)
    back = """
    x, t = unknown("x"), unknown("t")
    rates = [(x, 0), (t, 1)]

    @theorem
    def it_stays():
        return lasts(rates, always=[], never_falls=[x - 1 >= 0, 1 - x >= 0])

    @theorem
    def it_is_back():
        return joined([it_stays], rates, once=[x == 1, t > 0], start=[x == 1, t == 0], first=t >= 1)

    @theorem
    def it_goes_round():
        return comes_back(it_is_back, rates, clock=t)
    """
    assert "'it_is_back' is about the first moment at which" in problem(back)


def test_the_page_on_joining_shows_what_the_checker_prints() -> None:
    """The programs of the page are proved, and the page shows the last line of each join."""
    page = Path(__file__).parent.parent / "docs/specs/every-case/joining.md"
    text = page.read_text(encoding="utf-8")
    [section] = re.findall(r"^## By a deadline.*?(?=^## )", text, re.M | re.S)
    [program] = re.findall(r"^```python totum\n(.*?)^```", section, re.M | re.S)
    [shown] = re.findall(r"^```text\n(.*?)^```", section, re.M | re.S)
    lines = said(written(program))
    last = [lines[name][-1] for name in ("it_is_down_by_the_end", "its_speed_in_the_middle")]
    assert last == shown.splitlines()


# --- The second checker refuses what was written and then changed. ---


def test_the_second_checker_asks_for_the_sign_at_the_start(rising: Data) -> None:
    """At the start x is 1. The link says x <= 0, as it takes that for true: it may not be used."""

    def above(one: Data, _: Data) -> None:
        one["start"][0] = ["==", poly(("1", [[atom(one, "x"), 1]]), ("-1", []))]

    def from_the_link(one: Data, _: Data) -> None:
        # -x >= 0 is what the link says, from the start on. The proof of the sign may not take it.
        one["proofs"][-2] = [["given", ">=", poly(("-1", [[atom(one, "x"), 1]])), False]]

    def both(one: Data, data: Data) -> None:
        above(one, data)
        from_the_link(one, data)

    for change in (above, from_the_link, both):
        assert forged(rising, "it_comes_to_zero", change) == (
            "it_comes_to_zero: a proof assumes what it may not"
        )


def test_the_second_checker_takes_no_first_moment_of_what_is_above_zero(rising: Data) -> None:
    def above(one: Data, _: Data) -> None:
        one["first"][0] = ">"

    assert forged(rising, "it_comes_to_zero", above) == (
        "it_comes_to_zero: the first moment is of a claim with >= or =="
    )


@pytest.mark.parametrize("swap", [False, True])
def test_the_second_checker_refuses_a_link_that_waits_with_a_first_moment(
    ball: Data, swap: bool
) -> None:
    """The join by a deadline, made into one of the first moment at which y <= 0."""

    def first(one: Data, _: Data) -> None:
        del one["by"]
        one["first"] = [">=", poly(("-1", [[atom(one, "y"), 1]]))]
        if swap:
            one["links"].reverse()

    assert forged(ball, "it_is_down_in_time", first) == (
        "it_is_down_in_time: with `first`, no link waits: the moment is the first one"
    )


def test_the_second_checker_refuses_a_deadline_on_what_happens() -> None:
    """The motion is cut at t = 1, so the claims hold, but `happens` says nothing of when."""
    data = written(HAPPENS)
    assert said(data)["it_is_there_in_time"][-1] == (
        "so, at the start or later, unless the motion ends first: x - 1 >= 0 and -t + 1 >= 0"
    )

    def by(one: Data, _: Data) -> None:
        one["by"] = [poly(("1", [[atom(one, "t"), 1]])), poly(("1", []))]

    assert forged(data, "it_is_there_in_time", by) == (
        "it_is_there_in_time: with `by`, a link that waits is a first hit with a clock and a "
        "deadline, or a join with `by`"
    )


def test_the_second_checker_refuses_a_link_deadline_after_the_deadline(ball: Data) -> None:
    """The hit is by T. A deadline of T - 1 is earlier, and nothing shows that it is by then."""

    def earlier(one: Data, _: Data) -> None:
        T = atom(one, "T")
        one["by"][1] = poly(("1", [[T, 1]]), ("-1", []))
        kind, last = one["goal"][-1]
        one["goal"][-1] = [kind, [*last, ["-1", []]]]

    def unshown(one: Data, _: Data) -> None:
        del one["links"][1]["deadline"]

    assert forged(ball, "it_is_down_in_time", earlier) == (
        "it_is_down_in_time: a proof shows something else"
    )
    assert forged(ball, "it_is_down_in_time", unshown) == (
        "it_is_down_in_time: a link that waits by a deadline shows that it is not too late"
    )


def test_the_second_checker_refuses_a_link_clock_that_is_the_clock_and_a_number(
    window: Data,
) -> None:
    def ahead(one: Data, data: Data) -> None:
        link = one["links"][1]
        hit = data["statements"][link["statement"]]
        link["into"][atom(hit, "t")] = poly(("1", [[atom(one, "t"), 1]]), ("1", []))

    assert forged(window, "it_is_down_by_the_end", ahead) == (
        "it_is_down_by_the_end: the clock of a link that waits is the clock itself"
    )


def test_the_second_checker_asks_that_what_a_link_takes_for_true_follows(window: Data) -> None:
    def loose(one: Data, _: Data) -> None:
        one["throughout"] = []
        one["construction"] = [part for part in one["construction"] if part[0] != "throughout"]

    assert forged(window, "it_is_down_by_the_end", loose) == (
        "it_is_down_by_the_end: a proof assumes what it may not"
    )


def test_the_second_checker_refuses_a_first_moment_of_what_may_jump() -> None:
    """The same file, but a name of the open integral moves: it may then jump."""

    def moves(one: Data, _: Data) -> None:
        a = atom(one, "a")
        one["fixed"].remove(a)
        one["rates"].append([a, poly(("1", []))])

    assert forged(written(JUMPS), "it_meets_the_integral", moves) == (
        "it_meets_the_integral: an open integral depends on a name that changes in this motion"
    )


def at_once(one: Data) -> None:
    one["at_once"] = True


def no_link_waits(one: Data) -> None:
    one["links"].pop()  # The hit.


def also_a_first_moment(one: Data) -> None:
    one["first"] = [">=", poly(("1", [[atom(one, "y"), 1]]))]


def a_link_held_up_to_a_first_moment(one: Data) -> None:
    one["links"][0]["first"] = True


def a_deadline_for_a_link_that_does_not_wait(one: Data) -> None:
    one["links"][0]["deadline"] = []


def a_clock_and_a_number(one: Data) -> None:
    one["by"][0] = poly(("1", [[atom(one, "t"), 1]]), ("1", []))


def a_clock_that_runs_fast(one: Data) -> None:
    for pair in one["rates"]:
        if pair[0] == atom(one, "t"):
            pair[1] = poly(("2", []))


def a_deadline_that_moves(one: Data) -> None:
    one["by"][1] = poly(("1", [[atom(one, "y"), 1]]))


def no_word_of_the_deadline(one: Data) -> None:
    one["goal"].pop()


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (at_once, "a moment by a deadline is a later one, with no limit"),
        (no_link_waits, "a moment by a deadline is one that a link waits for"),
        (also_a_first_moment, "a moment is by a deadline, or the first of something"),
        (a_link_held_up_to_a_first_moment, "a link has a field that is not read"),
        (a_deadline_for_a_link_that_does_not_wait, "a link has a field that is not read"),
        (a_clock_and_a_number, "a clock is one unknown"),
        (a_clock_that_runs_fast, "a clock has the rate 1"),
        (a_deadline_that_moves, "the deadline has to be fixed"),
        (
            no_word_of_the_deadline,
            "the last claim of a moment by a deadline is that the clock is not past it",
        ),
    ],
)
def test_the_second_checker_asks_what_a_moment_by_a_deadline_is(
    ball: Data, change: Callable[[Data], None], message: str
) -> None:
    assert forged(ball, "it_is_down_in_time", lambda one, _: change(one)) == (
        f"it_is_down_in_time: {message}"
    )


def test_the_second_checker_asks_that_a_cut_link_takes_only_that_for_true(pendulum: Data) -> None:
    """A link holds up to the first moment only if all it takes for true at every moment is -g >= 0.

    Here the first moment is made that of X <= 1, and the link takes X >= 0. The checker makes the
    claim from `first`, and asks for it as it is: it searches for nothing that follows from it.
    """

    def other(one: Data, _: Data) -> None:
        one["first"][1] = poly(("-1", [[atom(one, "X"), 1]]), ("1", []))

    assert forged(pendulum, "its_speed_at_the_bottom", other) == (
        "its_speed_at_the_bottom: a link that holds up to the first moment takes for true at "
        "every moment only that the formula is not above zero"
    )


def test_the_second_checker_builds_on_no_first_moment(pendulum: Data) -> None:
    def elsewhere(one: Data, data: Data) -> None:
        one["links"][0]["statement"] = number_of(data, "its_speed_at_the_bottom")

    assert forged(pendulum, "it_keeps_its_circle", elsewhere) == (
        "it_keeps_its_circle: nothing builds on the first moment of something: it may not come"
    )


def test_the_second_checker_does_not_take_the_start_at_the_first_moment(pendulum: Data) -> None:
    """The first moment may be a later one, so what is so at the start alone is not so there."""

    def at_the_start(one: Data, _: Data) -> None:
        Y, Y0 = atom(one, "Y"), atom(one, "Y0")
        one["proofs"][0].append(["given", "==", poly(("1", [[Y, 1]]), ("-1", [[Y0, 1]])), True])

    assert forged(pendulum, "its_speed_at_the_bottom", at_the_start) == (
        "its_speed_at_the_bottom: a proof assumes what it may not"
    )


def test_the_second_checker_asks_for_a_value_without_the_sign(pendulum: Data) -> None:
    """That -X has a value is shown without X >= 0, as it has to hold where X is first 0."""

    def leaning(one: Data, _: Data) -> None:
        X = atom(one, "X")
        one["proofs"][-1] = [
            ["given", ">=", poly(("1", [[X, 1]])), False],
            ["sum", ">=", poly(("1", [[X, 2]])), [["1", [0, 0], []]]],
        ]

    assert forged(pendulum, "its_speed_at_the_bottom", leaning) == (
        "its_speed_at_the_bottom: a proof assumes what it may not"
    )


@pytest.mark.parametrize("name", ["it_keeps_its_energy", "it_is_as_fast_as_g_T"])
@pytest.mark.parametrize("field", ["by", "first"])
def test_the_second_checker_reads_a_deadline_and_a_first_moment_of_a_join_alone(
    ball: Data, name: str, field: str
) -> None:
    def written_in(one: Data, data: Data) -> None:
        one[field] = [poly(("1", [])), poly(("1", []))]

    assert forged(ball, name, written_in) == (
        f"{name}: a statement has a field that its rule does not read"
    )


def test_the_second_checker_takes_nothing_from_then_on_with_a_first_moment(rising: Data) -> None:
    """With `always`, each claim would be shown with g == 0 taken for true at every moment."""

    def always(one: Data, _: Data) -> None:
        x = atom(one, "x")
        one["always"] = [["==", poly(("1", [[x, 1]]))]]
        one["proofs"].insert(0, [["given", "==", poly(("1", [[x, 1]])), False]])

    def at_once(one: Data, _: Data) -> None:
        one["at_once"] = True

    assert forged(rising, "it_comes_to_zero", always) == (
        "it_comes_to_zero: the first moment of something says what is so then"
    )
    assert forged(rising, "it_comes_to_zero", at_once) == (
        "it_comes_to_zero: the first moment of something may be a later one"
    )


def test_the_second_checker_asks_that_a_link_deadline_is_fixed_and_shown_from_given(
    window: Data,
) -> None:
    def moves(one: Data, data: Data) -> None:
        link = one["links"][1]
        hit = data["statements"][link["statement"]]
        link["into"][atom(hit, "T")] = poly(("1", [[atom(one, "y"), 1]]))

    def from_throughout(one: Data, _: Data) -> None:
        g, p = atom(one, "g"), atom(one, "p")
        one["links"][1]["deadline"] = [
            ["given", ">=", poly(("1", [[g, 1]]), ("-2", [[p, 1]])), False]
        ]

    assert forged(window, "it_is_down_by_the_end", moves) == (
        "it_is_down_by_the_end: the deadline of a link has to be fixed"
    )
    assert forged(window, "it_is_down_by_the_end", from_throughout) == (
        "it_is_down_by_the_end: a proof assumes what it may not"
    )


def test_the_second_checker_asks_what_a_held_link_is(rising: Data) -> None:
    def not_a_bool(one: Data, _: Data) -> None:
        one["links"][0]["first"] = 1

    def with_a_throughout_proof(one: Data, _: Data) -> None:
        one["links"][0]["throughout"] = [[]]

    assert forged(rising, "it_comes_to_zero", not_a_bool) == (
        "it_comes_to_zero: a link has a field that is not read"
    )
    assert forged(rising, "it_comes_to_zero", with_a_throughout_proof) == (
        "it_comes_to_zero: a link that holds up to the first moment takes for true at every "
        "moment only that the formula is not above zero"
    )


@pytest.mark.parametrize(
    ("field", "value", "message"),
    [
        ("by", [[]], "a deadline is a clock and a time"),
        ("by", "t", "a deadline is a clock and a time"),
        ("first", [">="], "the first moment is of one claim"),
        ("first", [">>", []], "a claim is of no known kind"),
    ],
)
def test_the_second_checker_reads_a_deadline_and_a_first_moment_as_they_are_written(
    rising: Data, field: str, value: Any, message: str
) -> None:
    def written_so(one: Data, _: Data) -> None:
        one[field] = value

    assert forged(rising, "it_comes_to_zero", written_so) == f"it_comes_to_zero: {message}"


BACK_BY = """
x, t = unknown("x"), unknown("t")
rates = [(x, 0), (t, 1)]


@theorem
def it_stays():
    return lasts(rates, always=[], never_falls=[x - 1 >= 0, 1 - x >= 0])


@theorem
def the_clock_gets_there():
    return hits(t - 1, rates, rising_by=1, clock=t, deadline=1)


@theorem
def it_is_back():
    return joined(
        [it_stays, the_clock_gets_there],
        rates,
        once=[x == 1, t > 0],
        start=[x == 1, t == 0],
        by=(t, 1),
    )


@theorem
def it_goes_round():
    return comes_back(it_is_back, rates, clock=t)
"""


def test_what_goes_round_on_a_join_by_a_deadline_keeps_its_if() -> None:
    """What a moment by a deadline says is more than "unless the motion ends first"."""
    assert said(written(BACK_BY))["it_goes_round"][-3:] == [
        "so, at some later moment, unless the motion ends first: t - 1 == 0 and -t + 1 >= 0 and "
        "x - 1 == 0 and t > 0",
        "if it gets there, then from that moment on: x is what it was one turn before, where a "
        "turn is as long as it took to that moment by the clock t",
        "and if it gets there, nothing ends it: one motion from that start goes on for ever",
    ]


# --- In the endings of `tells` and the ways of `goes` ---------------------------------------------

LANDS = """
y, v, t = unknown("y"), unknown("v"), unknown("t")
g, h, T = unknown("g", above=0), unknown("h", above=0), unknown("T", above=0)
falls = [(y, v), (v, -g), (t, 1)]
lands = ending("it lands by 2 T", says(once=[y <= 0], by=(t, 2 * T)))


@theorem
def it_keeps_its_energy():
    return lasts(falls, always=[], never_falls=[2 * g * h - 2 * g * y - v**2 >= 0])


@theorem
def it_is_as_fast_as_g_T():
    return hits(-v - g * T, falls, rising_by=g, clock=t, deadline=T)


@theorem
def it_lands():
    with given(g * T**2 - 2 * h >= 0):
        return goes(
            falls,
            [y == h, v == 0, t == 0],
            [lands],
            by=answers(lands, [it_keeps_its_energy, it_is_as_fast_as_g_T]),
        )


@theorem
def a_method_to_find():
    with given(g * T**2 - 2 * h >= 0):
        with stated("a method that tells it"):
            return tells(falls, [y == h, v == 0, t == 0], [lands])
"""

BY_LINE = (
    "if the motion is still going on at the moment t is 2 * T, then at a moment, at the start or "
    "later: -y >= 0 and -t + 2 * T >= 0"
)

MEETS = """
x = unknown("x")
meets = ending("it meets five", says(once=[x == 5], first=x - 5 >= 0))


@theorem
def at_five():
    return goes([(x, 1)], [x == -1], [meets], by=answers(meets, []))
"""


def test_a_way_and_an_answer_say_a_moment_by_a_deadline() -> None:
    data = written(LANDS)
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    shown = {name: lines for name, [lines] in checked.theorems}
    resting = {name: lines for name, [lines], _ in checked.resting}
    assert shown["it_lands"][-2:] == [
        "the way 'it lands by 2 T' says that all of this is so",
        BY_LINE,
    ]
    assert resting["a_method_to_find"][-2:] == [
        "the answer 'it lands by 2 T' says that all of this is so",
        BY_LINE,
    ]


def test_a_way_says_what_is_so_at_the_first_moment_of_something() -> None:
    assert said(written(MEETS))["at_five"] == [
        "x changes at the rate 1",
        "at first: x + 1 == 0",
        "for each motion from such a start, it goes one of these ways, which is then true of it:",
        "the way 'it meets five' says that all of this is so",
        "if at some moment, at the start or later, x - 5 >= 0, then at the first such moment: "
        "x - 5 == 0",
    ]


def _part(statement: Data) -> Data:
    """The one thing that the one way, or answer, of a statement says."""
    [ending] = statement["ways"] if "ways" in statement else statement["endings"]
    [part] = ending["says"]
    found: Data = part
    return found


def test_the_checker_asks_what_a_deadline_of_a_way_is() -> None:
    data = written(LANDS)
    t = atom(data["statements"][number_of(data, "it_lands")], "t")
    y = atom(data["statements"][number_of(data, "it_lands")], "y")

    def later(statement: Data, _: Data) -> None:
        _part(statement)["by"][1] = [*_part(statement)["by"][1], ["1", []]]

    def clock(statement: Data, _: Data) -> None:
        _part(statement)["by"][0] = poly(("1", [[y, 1]]))

    def moving(statement: Data, _: Data) -> None:
        _part(statement)["by"][1] = poly(("1", [[y, 1]]))

    def both(statement: Data, _: Data) -> None:
        _part(statement)["first"] = [">=", poly(("1", [[t, 1]]))]

    assert forged(data, "it_lands", later) == (
        "it_lands: the last claim of a moment by a deadline is that the clock is not past it"
    )
    assert forged(data, "it_lands", clock) == "it_lands: a clock has the rate 1"
    assert forged(data, "it_lands", moving) == "it_lands: the deadline has to be fixed"
    assert forged(data, "it_lands", both) == (
        "it_lands: a moment is by a deadline, or the first of something"
    )


def test_the_checker_asks_what_a_first_moment_of_a_way_is() -> None:
    data = written(MEETS)
    x = atom(data["statements"][number_of(data, "at_five")], "x")

    def strict(statement: Data, _: Data) -> None:
        _part(statement)["first"][0] = ">"

    def always(statement: Data, _: Data) -> None:
        _part(statement)["always"] = [[">=", poly(("1", [[x, 2]]))]]

    def other(statement: Data, _: Data) -> None:
        _part(statement)["first"][1] = poly(("1", [[x, 1]]), ("-4", []))

    def assumed(statement: Data, _: Data) -> None:
        statement["assuming"] = [{"some": [], "says": [copy.deepcopy(_part(statement))]}]

    assert forged(data, "at_five", strict) == (
        "at_five: the first moment is of a claim with >= or =="
    )
    assert forged(data, "at_five", always) == (
        "at_five: the first moment of something says what is so then"
    )
    # Its joined is shown at the first moment of x - 5 >= 0, and not of x - 4 >= 0.
    assert forged(data, "at_five", other) == "at_five: a proof assumes what it may not"
    assert forged(data, "at_five", assumed) == (
        "at_five: an assumption has no deadline and no first moment, so far"
    )


def test_a_way_with_a_deadline_is_not_one_without() -> None:
    """`_ending_key` holds the deadline: a method or a side that goes by another one is matched
    by it, and one without it says less."""
    from totum.certificates.rules_methods import _ending_key
    from totum.certificates.shapes import _Keys
    from totum.certificates.statement_reader import _read_statement

    data = written(LANDS)
    with_it = _read_statement(data["statements"][number_of(data, "it_lands")])
    del _part(data["statements"][number_of(data, "it_lands")])["by"]
    without = _read_statement(data["statements"][number_of(data, "it_lands")])
    assert _ending_key(_Keys(with_it.atoms), with_it.endings[0]) != _ending_key(
        _Keys(without.atoms), without.endings[0]
    )


def test_the_prover_asks_what_a_moment_of_an_ending_is() -> None:
    assert problem('x = unknown("x")\nsays(always=[x >= 5], first=x - 5 >= 0)') == (
        "with `by` or `first`, say in `once` what is so at that moment"
    )
    assert problem('x, t = unknown("x"), unknown("t")\nsays(always=[x >= 5], by=(t, 1))') == (
        "with `by` or `first`, say in `once` what is so at that moment"
    )
    assumed = MEETS.replace("[meets], by=answers(meets, [])", "[meets], assuming=[meets.parts[0]]")
    assert problem(assumed) == "an assumption has no `by` and no `first`, so far"


def test_numbers_the_same_for_all_take_no_first_moment_of_a_number_alone_in_a_way() -> None:
    program = """
x, c = unknown("x"), unknown("c")
meets = ending("it meets", says(once=[x - 5 == 0, c <= 0], first=c >= 0))


@theorem
def never():
    with stated("todo"):
        return same_for_all([c], of=[], show=lambda: goes([(x, 1)], [x == -1], [meets]))
"""
    assert problem(program) == (
        "'c >= 0' says which moment is the first, and names a number and nothing that moves, so "
        "the moment may never come: say it in a `given` around `same_for_all`, where it is claimed "
        "and shown"
    )


# --- A way with `by` or `first`, and what `goes` assumes (integration review 2, B2) -------------

FIRST_AFTER_ASSUMED = """
x, y = unknown("x"), unknown("y")
moving = [(x, 1), (y, 1)]
gets_on = says(once=[x >= 5], always=[y >= 0])
early = ending("it is above zero at first", says(once=[y >= 0], first=x - 1 >= 0))


@theorem
def it():
    return goes(
        moving, [x == 0, y == -3], [early], assuming=[gets_on], by=answers(early, [gets_on])
    )
"""

BY_AFTER_ASSUMED = """
x, t = unknown("x"), unknown("t")
moving = [(x, 1), (t, 1)]
far = says(once=[x >= 5, 1 - t >= 0])
soon = ending("it gets far soon", says(once=[x >= 5], by=(t, 1)))


@theorem
def it():
    return goes(
        moving,
        [x == 0, t == 0],
        [soon],
        assuming=[far],
        throughout=[x <= 3],
        by=answers(soon, [far]),
    )
"""


@pytest.mark.parametrize(
    ("program", "way"),
    [(FIRST_AFTER_ASSUMED, "it is above zero at first"), (BY_AFTER_ASSUMED, "it gets far soon")],
)
def test_a_way_with_a_moment_waits_for_nothing_that_is_assumed(
    program: str, way: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    """x = t and y = t - 3. The assumption that x gets to 5 and y >= 0 from then on is true of this
    motion, but the first moment of x - 1 >= 0 is t = 1, where y = -2. And an assumed moment comes
    only unless the motion ends first, with no deadline: cut at x = 3, x never gets to 5, though
    the motion is still going on at t = 1. Both files are those the prover wrote before."""
    assert problem(program) == (
        f"for the answer '{way}', with `by` or `first`, no link waits for what is assumed, so far: "
        "an assumed moment comes only unless the motion ends first, by no deadline, and the first "
        "moment of something may come before it"
    )
    from totum.motions import goes

    monkeypatch.setattr(goes, "_ask_no_wait_for_assumed", lambda *_: None)
    data = written(program)
    monkeypatch.undo()
    assert certificates.check(data).problems == [
        "it: with `by` or `first`, no link waits for what is assumed, so far"
    ]


def test_a_way_with_a_first_moment_takes_an_assumption_that_is_so_at_every_moment() -> None:
    """An assumed part with only `always` is so at every moment, so at the first one too."""
    program = """
x, y = unknown("x"), unknown("y")
moving = [(x, 1), (y, 1)]
above = says(always=[y >= -5])
early = ending("it is above minus five at first", says(once=[y >= -5], first=x - 1 >= 0))


@theorem
def it():
    return goes(moving, [x == 0, y == -3], [early], assuming=[above], by=answers(early, [above]))
"""
    assert said(written(program))["it"][-1] == (
        "if at some moment, at the start or later, x - 1 >= 0, then at the first such moment: "
        "y + 5 >= 0"
    )
