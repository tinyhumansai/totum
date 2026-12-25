"""Moments one after another: the first moment after another, and later moments in turn (ADR 130).

Each example is proved, and checked again by the second checker, with the words that it prints.
Each break that the design lists is a refusal here, by the prover and by the second checker, which
is given a file that was written and then changed.
"""

import copy
import dataclasses
import json
import re
import shutil
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest
from test_bounded_work import checked_alone
from test_goes import SLIDE, SPLIT
from test_methods_that_follow import LATE

from totum import certificates
from totum.certificates.formulas import _CLEARING_A_ROOT
from totum.certificates.rules_joined import _common_starting_claims
from totum.certificates.rules_methods import _ending_key
from totum.certificates.shapes import _Keys
from totum.certificates.statements import Ending, Moment, Says, Statement
from totum.certificates.work import _TOO_MUCH
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# The examples are proved once, in one process, for all the tests that change them.
pytestmark = pytest.mark.xdist_group("moments_one_after_another")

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
    """The first problem of a copy of the file, in which the statement of a theorem was changed."""
    data = copy.deepcopy(data)
    change(data["statements"][number_of(data, name)], data)
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def markers(statement: Data) -> list[Data]:
    """The markers that end the stretches of the moments of a joined."""
    return [one for one in statement["links"] if "moment" in one]


# A swing from the bottom: back at the bottom twice, going the other way and then the first way.
SWING = """
x, v, w = unknown("x"), unknown("v"), unknown("w", above=0)
swings = [(x, v), (v, -x)]


@theorem
def it_keeps_its_energy():
    return lasts(swings, always=[], never_falls=[x**2 + v**2 - w**2 >= 0, w**2 - x**2 - v**2 >= 0])


@theorem
def it_swings_back():
    return joined(
        [[it_keeps_its_energy], [], []],
        swings,
        once=[v + w == 0],
        start=[x == 0, v == w],
        first=-x >= 0,
        after=True,
        then=[moment(once=[v - w == 0], first=x >= 0, after=True)],
        always=[x**2 + v**2 - w**2 == 0],
    )
"""

# Once warm, it stays warm: x' = 1 - x from below 1/2.
WARM = """
x, x0 = unknown("x"), unknown("x0")
warms = [(x, 1 - x)]


@theorem
def it_stays_warm():
    return lasts(warms, always=[1 - x > 0], never_falls=[2 * x - 1 >= 0])


@theorem
def once_warm_it_stays_warm():
    with given(1 - 2 * x0 > 0):
        return joined(
            [[], [it_stays_warm]],
            warms,
            once=[2 * x - 1 == 0],
            start=[x == x0],
            first=2 * x - 1 >= 0,
            always=[4 * x - 1 > 0],
        )
"""

# A ball thrown up from the floor lands as fast as it left.
FLOOR = """
y, v, u = unknown("y"), unknown("v"), unknown("u", above=0)
falls = [(y, v), (v, -1)]


@theorem
def it_keeps_its_energy():
    return lasts(falls, always=[], never_falls=[v**2 + 2 * y - u**2 >= 0, u**2 - v**2 - 2 * y >= 0])


@theorem
def it_lands_as_fast_as_it_left():
    return joined(
        [it_keeps_its_energy],
        falls,
        once=[v + u == 0],
        start=[y == 0, v == u],
        first=-y >= 0,
        after=True,
    )
"""

# The one link holds up to the first moment: it takes for true at every moment only x <= 0.
HELD = """
x, t = unknown("x"), unknown("t")
rates = [(x, 1), (t, 1)]


@theorem
def it_is_not_above_zero():
    return lasts(rates, always=[], never_falls=[t >= 0], throughout=[x <= 0], so=[x <= 0])


@theorem
def it_does_not_fall():
    return lasts(rates, always=[], never_falls=[x >= 0])


@theorem
def it_comes_to_zero_and_stays_up():
    return joined(
        [[it_is_not_above_zero], [it_does_not_fall]],
        rates,
        once=[x == 0, t >= 0],
        start=[x == -1, t == 0],
        first=x >= 0,
        always=[x >= 0],
    )


@theorem
def it_does_not_fall_from_the_start():
    return joined([it_does_not_fall], rates, always=[x >= 0], start=[x == 0])
"""

# A moment that a link waits for, and then the first moment of something from it.
CLOCK = """
x, t = unknown("x"), unknown("t")
rates = [(x, 1), (t, 1)]


@theorem
def they_keep_apart():
    return lasts(rates, always=[], never_falls=[x - t + 2 >= 0, t - x - 2 >= 0])


@theorem
def it_rings():
    return hits(t - 1, rates, rising_by=1)


@theorem
def it_is_late():
    return lasts(rates, always=[], never_falls=[t - 2 >= 0])


@theorem
def it_rings_then_comes_to_zero():
    return joined(
        [[they_keep_apart, it_rings], [], [it_is_late]],
        rates,
        once=[t - 1 == 0],
        start=[x == -2, t == 0],
        then=[moment(once=[x == 0, t - 2 == 0], first=x >= 0)],
        always=[t - 2 >= 0],
    )
"""

# The swing as a way of `goes`, and as an answer of a method that is stated.
BACK = (
    SWING
    + """
back = ending(
    "it swings back",
    says(
        once=[v + w == 0],
        first=-x >= 0,
        after=True,
        then=[moment(once=[v - w == 0], first=x >= 0, after=True)],
        always=[x**2 + v**2 - w**2 == 0],
    ),
)


@theorem
def it_goes_back():
    return goes(swings, [x == 0, v == w], [back], by=answers(back, [[it_keeps_its_energy], [], []]))


@theorem
def a_method_to_find():
    with stated("a method that tells it"):
        return tells(swings, [x == 0, v == w], [back])
"""
)

SWING_LINES = [
    "if there is a first moment after the start at which -x >= 0, then at it: v + w == 0",
    "then, if there is a first moment after that one at which x >= 0, then at it: v - w == 0",
]


@pytest.fixture(scope="module")
def swing() -> Data:
    return written(SWING)


@pytest.fixture(scope="module")
def warm() -> Data:
    return written(WARM)


@pytest.fixture(scope="module")
def held() -> Data:
    return written(HELD)


@pytest.fixture(scope="module")
def clock() -> Data:
    return written(CLOCK)


@pytest.fixture(scope="module")
def back() -> Data:
    return written(BACK)


# --- What is shown, and its words. ---


def test_a_swing_is_back_at_the_bottom_twice(swing: Data) -> None:
    """Each moment is the first after the one before: the start is on the level of both."""
    assert said(swing)["it_swings_back"] == [
        "x changes at the rate v",
        "v changes at the rate -x",
        "w never changes",
        "given: w > 0",
        "at first: x == 0 and v - w == 0",
        *(f"so, {line}" if n == 0 else line for n, line in enumerate(SWING_LINES)),
        "so, from that moment on: x**2 + v**2 - w**2 == 0",
    ]


def test_once_warm_it_stays_warm(warm: Data) -> None:
    """`always` after a first moment is so from it on, shown by a link that begins there."""
    assert said(warm)["once_warm_it_stays_warm"][-2:] == [
        "so, if at some moment, at the start or later, 2 * x - 1 >= 0, then at the first such "
        "moment: 2 * x - 1 == 0",
        "so, from that moment on: 4 * x - 1 > 0",
    ]


def test_a_ball_thrown_up_from_the_floor_lands_as_fast_as_it_left() -> None:
    """At the start it is on the floor: the landing is the first moment after it, at which -y has
    come up to 0 from below, so its change -v is not below zero there."""
    assert said(written(FLOOR))["it_lands_as_fast_as_it_left"][-1] == (
        "so, if there is a first moment after the start at which -y >= 0, then at it: v + u == 0"
    )
    [_, landing] = ran(FLOOR).theorems
    assert landing.evidence.assumed[-1] == "the motion goes on until: '- y >= 0'"


def test_what_holds_up_to_a_first_moment_is_so_at_it(held: Data) -> None:
    assert said(held)["it_comes_to_zero_and_stays_up"][-2:] == [
        "so, if at some moment, at the start or later, x >= 0, then at the first such moment: "
        "x == 0 and t >= 0",
        "so, from that moment on: x >= 0",
    ]


def test_a_moment_that_a_link_waits_for_and_then_a_first_moment(clock: Data) -> None:
    assert said(clock)["it_rings_then_comes_to_zero"][-3:] == [
        "so, at the start or later, unless the motion ends first: t - 1 == 0",
        "then, if at some moment, at that one or later, x >= 0, then at the first such moment: "
        "x == 0 and t - 2 == 0",
        "so, from that moment on: t - 2 >= 0",
    ]


def test_a_way_and_an_answer_say_moments_one_after_another(back: Data) -> None:
    checked = certificates.check(back)
    assert not checked.problems, checked.problems
    shown = {name: lines for name, [lines] in checked.theorems}
    resting = {name: lines for name, [lines], _ in checked.resting}
    end = [*SWING_LINES, "from that moment on: x**2 + v**2 - w**2 == 0"]
    assert shown["it_goes_back"][-4:] == [
        "the way 'it swings back' says that all of this is so",
        *end,
    ]
    assert resting["a_method_to_find"][-4:] == [
        "the answer 'it swings back' says that all of this is so",
        *end,
    ]


def test_a_later_line_is_said_for_the_same_numbers() -> None:
    program = """
    x, N = unknown("x"), unknown("N")
    climbs = ending(
        "it climbs",
        says(
            once=[x - N == 0],
            first=x - N >= 0,
            then=[moment(once=[x - N - 1 == 0], first=x - N - 1 >= 0)],
            for_each=[N],
        ),
    )

    @theorem
    def it_climbs():
        with stated("it gets past each number, one after another"):
            return goes([(x, 1)], [x == 0], [climbs])
    """
    checked = certificates.check(written(program))
    assert not checked.problems, checked.problems
    [(_, [lines], _)] = checked.resting
    assert lines[-2:] == [
        "for each number N, if at some moment, at the start or later, x - N >= 0, then at the "
        "first such moment: x - N == 0",
        "then, for that N, if at some moment, at that one or later, x - N - 1 >= 0, then at the "
        "first such moment: x - N - 1 == 0",
    ]


# --- The prover asks what each is. ---


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ("first=-x >= 0, after=True", ""),
        ("after=True", "`after` is for the first moment of something: say `first` too"),
        (
            "first=-x == 0, after=True",
            "the first moment after another at which '- x == 0' may come from above zero as well "
            "as from below, so say it with >=, as in first=x >= 0",
        ),
        ("first=-x >= 0, after=1", "`after` is True or False, and not 1"),
    ],
)
def test_the_prover_asks_what_a_first_moment_after_another_is(change: str, message: str) -> None:
    program = SWING.replace("first=-x >= 0,\n        after=True", change)
    if not message:
        assert ran(program).ok
    else:
        assert problem(program) == message


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ("moment(once=[], first=x >= 0, after=True)", "say what is so at the moment, as in"),
        ("x >= 0", "`then` takes later moments, each made with `moment`"),
        ("moment(once=[v - w == 0], by=(x, 1), first=x >= 0)", "say `by` or `first`, and not both"),
    ],
)
def test_the_prover_asks_what_a_later_moment_is(change: str, message: str) -> None:
    program = SWING.replace("moment(once=[v - w == 0], first=x >= 0, after=True)", change)
    assert problem(program).startswith(message)


def test_the_prover_asks_for_one_list_of_theorems_for_each_stretch() -> None:
    program = SWING.replace("[[it_keeps_its_energy], [], []]", "[it_keeps_its_energy]")
    assert problem(program) == (
        "with moments one after another, `theorems` holds 3 lists of theorems: one up to each "
        "moment, and one for what is so from the last one on, as in [[a], [b], []]"
    )


def test_what_holds_from_the_last_moment_on_is_shown_from_links_that_begin_there() -> None:
    """In WARM, the link that keeps it warm is moved before the moment: it begins at the start,
    where x may be below 1/2, so its start cannot be shown."""
    program = WARM.replace("[[], [it_stays_warm]]", "[[it_stays_warm], []]")
    assert "theorem 'it_stays_warm' does not fit here: cannot show '- 1 + 2 x >= 0'" in problem(
        program
    )


def test_the_prover_refuses_a_link_that_waits_up_to_a_first_moment() -> None:
    program = CLOCK.replace("once=[t - 1 == 0],", "once=[t - 1 == 0], first=t - 1 >= 0,")
    assert problem(program).endswith(
        "theorem 'it_rings' waits for a later moment, and with `first` none may: the first moment "
        "is the first from the start of this motion"
    )


def test_the_prover_refuses_a_moment_that_no_theorem_waits_for() -> None:
    program = CLOCK.replace("[[they_keep_apart, it_rings], [], [it_is_late]]", "[[], [], []]")
    assert problem(program) == (
        "moment 1 is by a deadline, or not the first of something, so a theorem of its stretch "
        "waits for it"
    )


def test_the_prover_refuses_a_theorem_that_waits_after_the_last_moment() -> None:
    program = CLOCK.replace("[it_is_late]]", "[it_is_late, it_rings]]")
    assert problem(program) == (
        "theorem 'it_rings' waits for a later moment, and after the last moment none may: what "
        "follows is so from that moment on"
    )


def test_nothing_builds_on_moments_one_after_another() -> None:
    program = HELD.replace(
        "[it_does_not_fall], rates, always", "[it_comes_to_zero_and_stays_up], rates, always"
    )
    assert problem(program).endswith(
        "theorem 'it_comes_to_zero_and_stays_up' says moments one after another, and nothing "
        "builds on that: a later one may not come"
    )


def test_an_answer_from_later_says_no_first_moment_after_another(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """From the method's moment, the first moment after it may not be the first after the start.
    The file is the one that the prover wrote before it asked this."""
    program = (
        LATE.replace("ENDING", "says(once=[x - 2 >= 0], first=-x * w >= 0, after=True)")
        .replace("WHEN", "")
        .replace("SO_FAR", "")
    )
    assert problem(program).startswith(
        "for the answer 'it is late', an answer from later says no first moment of something"
    )
    from totum.motions import method_proofs

    monkeypatch.setattr(method_proofs, "_ask_from_later", lambda *_: None)
    result = ran(program)
    monkeypatch.undo()
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    problems = certificates.check(json.loads(json.dumps(book.data()))).problems
    assert problems == ["it: an answer from later says no first moment of something, so far"]


def _later(ending: str, so_far: str = "") -> str:
    """The method of LATE, with `ending` for its one answer, given from later: a chain of two
    moments that a hit waits for, each from the one before, from the method's moment on."""
    program = (
        LATE.replace("ENDING", ending)
        .replace("WHEN", "")
        .replace("SO_FAR", so_far)
        .replace(
            'x, w, s, a, h, t0 = (unknown(n) for n in ("x", "w", "s", "a", "h", "t0"))',
            'x, w, s, a, h, t0, c = (unknown(n) for n in ("x", "w", "s", "a", "h", "t0", "c"))',
        )
        .replace(
            "@theorem\ndef it():",
            "@theorem\ndef it_passes():\n    return hits(x - c, moving, rising_by=1)\n\n\n"
            "@theorem\ndef they_keep_apart():\n    return lasts(\n        moving, always=[], "
            "never_falls=[w - x + 1 >= 0, x - w - 1 >= 0]\n    )\n\n\n"
            "@theorem\ndef it():",
        )
    )
    stretches = (
        "[[they_keep_apart, it_passes.where([(c, t0)])], [it_passes.where([(c, t0 + 1)])], "
        "[it_stays_late]]"
    )
    return program.replace(
        "answers(late, [it_stays_late], later=True)", f"answers(late, {stretches}, later=True)"
    )


@pytest.mark.parametrize(
    ("always", "so_far", "last"),
    [
        ("", "", []),
        ("always=[x - 2 >= 0]", "", ["from that moment on: x - 2 >= 0"]),
        ("always=[x + 1 >= 0]", "so_far=[x + 1 >= 0], ", ["from that moment on: x + 1 >= 0"]),
    ],
)
def test_an_answer_from_later_takes_moments_that_links_wait_for(
    always: str, so_far: str, last: list[str]
) -> None:
    """From the method's moment, each moment is at that one or later, and so at the start or
    later; `always` is so from the last one on, after the method's moment, and needs no proof
    for the moments before it."""
    ending = f"says(once=[x - 2 >= 0], then=[moment(once=[x - 3 >= 0])], {always})"
    program = _later(ending, so_far)
    if so_far:
        program = program.replace("never_falls=[s >= 0]", "never_falls=[s >= 0, x + 1 >= 0]")
    checked = certificates.check(written(program))
    assert not checked.problems, checked.problems
    [lines] = dict(checked.theorems)["it"]
    assert lines[-2 - len(last) :] == [
        "at the start or later, unless the motion ends first: x - 2 >= 0",
        "then, at a moment, at that one or later, unless the motion ends first: x - 3 >= 0",
        *last,
    ]


# --- The second checker asks the same of a file that was changed. ---


def test_the_second_checker_asks_what_a_moment_after_another_is(swing: Data) -> None:
    def no_first(one: Data, _: Data) -> None:
        del one["moments"][1]["first"]

    def equal(one: Data, _: Data) -> None:
        one["moments"][0]["first"][0] = "=="

    def false(one: Data, _: Data) -> None:
        one["moments"][1]["after"] = False

    def null(one: Data, _: Data) -> None:
        one["moments"][1]["by"] = None

    def empty(one: Data, _: Data) -> None:
        one["moments"] = []

    def many(one: Data, _: Data) -> None:
        one["moments"] = one["moments"] * 9

    def unread(one: Data, _: Data) -> None:
        one["moments"][0]["each"] = []

    def nothing(one: Data, _: Data) -> None:
        one["moments"][0]["goal"] = []

    for change, message in [
        (no_first, "`after` is for the first moment of something"),
        (
            equal,
            "the first moment after another, or one that comes, is of a claim with >=: from above "
            "zero, one with == may first come from either side",
        ),
        (false, "a field of a moment is there only when it is so"),
        (null, "a field of a moment is there only when it is so"),
        (empty, "moments one after another are 1 to 16"),
        (many, "a statement has at most 16 moments one after another, in all its parts"),
        (unread, "a moment has a field that is not read"),
        (nothing, "a moment says what is so at it"),
    ]:
        assert forged(swing, "it_swings_back", change) == f"it_swings_back: {message}"


def test_the_second_checker_writes_each_statement_one_way(warm: Data) -> None:
    """One first moment with nothing after it is what `first` says: it is written so."""

    def alone(one: Data, _: Data) -> None:
        one["always"], one["proofs"] = [], []
        one["links"] = [link for link in one["links"] if "moment" in link]

    assert forged(warm, "once_warm_it_stays_warm", alone) == (
        "once_warm_it_stays_warm: one moment of these kinds is written with `goal`, and `by` or "
        "`first`, and not as moments"
    )

    def beside(one: Data, _: Data) -> None:
        one["first"] = one["moments"][0]["first"]

    assert forged(warm, "once_warm_it_stays_warm", beside) == (
        "once_warm_it_stays_warm: with moments one after another, what is so at each is in its "
        "moment"
    )


def test_the_second_checker_asks_for_the_sign_from_no_link_of_the_stretch(held: Data) -> None:
    """The link that holds up to the moment says -x >= 0. The sign may not take it."""

    def from_the_link(one: Data, _: Data) -> None:
        markers(one)[0]["sign"] = [["given", ">=", poly(("-1", [[atom(one, "x"), 1]])), False]]

    assert forged(held, "it_comes_to_zero_and_stays_up", from_the_link) == (
        "it_comes_to_zero_and_stays_up: a proof assumes what it may not"
    )


def test_the_second_checker_takes_nothing_of_the_start_at_a_first_moment(held: Data) -> None:
    """t == 0 at the start; at the moment t is 1. A claim there may not take the start."""

    def at_the_start(one: Data, _: Data) -> None:
        t = atom(one, "t")
        one["moments"][0]["goal"][1] = ["==", poly(("1", [[t, 1]]))]
        markers(one)[0]["goal"][1] = [["given", "==", poly(("1", [[t, 1]])), True]]

    assert forged(held, "it_comes_to_zero_and_stays_up", at_the_start) == (
        "it_comes_to_zero_and_stays_up: a proof assumes what it may not"
    )


def test_the_second_checker_takes_no_change_at_a_moment_without_after(warm: Data) -> None:
    """Without `after` the moment may be the start, and what came before it is not known."""

    def changing(one: Data, _: Data) -> None:
        x = atom(one, "x")
        markers(one)[0]["goal"][0].append(["given", ">=", poly(("2", []), ("-2", [[x, 1]])), True])

    assert forged(warm, "once_warm_it_stays_warm", changing) == (
        "once_warm_it_stays_warm: a proof assumes what it may not"
    )


def test_the_second_checker_takes_nothing_that_holds_up_to_a_moment_after_it(held: Data) -> None:
    """x <= 0 holds up to the moment, and not after it, as x' = 1. Neither `always` nor a link
    that begins at the moment may take it."""
    claim = ["given", ">=", None, False]

    def always(one: Data, _: Data) -> None:
        less = poly(("-1", [[atom(one, "x"), 1]]))
        one["always"] = [[">=", less]]
        one["proofs"] = [[[*claim[:2], less, False]]]

    def in_a_link(one: Data, _: Data) -> None:
        less = poly(("-1", [[atom(one, "x"), 1]]))
        [after] = [link for link in one["links"][2:] if "moment" not in link]
        after["fits"].append([*claim[:2], less, False])

    for change in (always, in_a_link):
        assert forged(held, "it_comes_to_zero_and_stays_up", change) == (
            "it_comes_to_zero_and_stays_up: a proof assumes what it may not"
        )


def test_the_second_checker_asks_that_a_held_link_takes_only_that_for_true(held: Data) -> None:
    def other(one: Data, _: Data) -> None:
        one["moments"][0]["first"][1] = poly(("1", [[atom(one, "x"), 1]]), ("1", []))

    assert forged(held, "it_comes_to_zero_and_stays_up", other) == (
        "it_comes_to_zero_and_stays_up: a link that holds up to the first moment takes for true at "
        "every moment only that the formula is not above zero"
    )


def test_the_second_checker_refuses_a_link_that_waits_up_to_a_first_moment(clock: Data) -> None:
    def first(one: Data, _: Data) -> None:
        t = atom(one, "t")
        one["moments"][0]["first"] = [">=", poly(("1", [[t, 1]]), ("-1", []))]

    assert forged(clock, "it_rings_then_comes_to_zero", first) == (
        "it_rings_then_comes_to_zero: with `first`, no link waits: the moment is the first one"
    )


def test_the_second_checker_asks_for_a_link_that_waits_for_each_later_moment(clock: Data) -> None:
    def none_waits(one: Data, _: Data) -> None:
        del one["links"][1]

    def waits_after(one: Data, _: Data) -> None:
        one["links"].append(copy.deepcopy(one["links"][1]))

    assert forged(clock, "it_rings_then_comes_to_zero", none_waits) == (
        "it_rings_then_comes_to_zero: a moment that is not the first of something is one that a "
        "link waits for"
    )
    assert forged(clock, "it_rings_then_comes_to_zero", waits_after) == (
        "it_rings_then_comes_to_zero: after the last moment, no link waits: what follows is so "
        "from that moment on"
    )


def test_the_second_checker_asks_for_each_marker_once_in_order(clock: Data) -> None:
    def swapped(one: Data, _: Data) -> None:
        first, second = (n for n, link in enumerate(one["links"]) if "moment" in link)
        one["links"][first]["moment"], one["links"][second]["moment"] = 1, 0

    def missing(one: Data, _: Data) -> None:
        last = next(n for n, link in enumerate(one["links"]) if link.get("moment") == 1)
        one["links"], one["always"], one["proofs"] = one["links"][:last], [], []

    def twice(one: Data, _: Data) -> None:
        one["links"].append(copy.deepcopy(markers(one)[1]))

    def unread(one: Data, _: Data) -> None:
        markers(one)[0]["sign"] = []

    for change, message in [
        (swapped, "each moment is marked once, in order"),
        (missing, "each moment is marked once, in order"),
        (twice, "each moment is marked once, in order"),
        (unread, "a moment has a proof that is not read"),
    ]:
        assert forged(clock, "it_rings_then_comes_to_zero", change) == (
            f"it_rings_then_comes_to_zero: {message}"
        )


def test_the_second_checker_builds_on_no_moments_one_after_another(held: Data) -> None:
    def elsewhere(one: Data, data: Data) -> None:
        one["links"][0]["statement"] = number_of(data, "it_comes_to_zero_and_stays_up")

    assert forged(held, "it_does_not_fall_from_the_start", elsewhere) == (
        "it_does_not_fall_from_the_start: nothing builds on moments one after another: a later "
        "one may not come"
    )


TWO_WAYS = (
    SWING
    + """
again = [moment(once=[v - w == 0], first=x >= 0, after=True)] * LATER
kept = [x**2 + v**2 - w**2 == 0]
back = ending(
    "it swings back", says(once=[v + w == 0], first=-x >= 0, after=True, then=again, always=kept)
)
more = ending(
    "it swings back again",
    says(once=[v + w == 0], first=-x >= 0, after=True, then=again, always=kept),
)


@theorem
def it_goes_back():
    stretches = [[it_keeps_its_energy]] + [[]] * (LATER + 1)
    return goes(swings, [x == 0, v == w], [back, more], by=answers(back, stretches))
"""
)


def test_the_prover_counts_the_moments_of_all_parts() -> None:
    """Two ways of 8 moments each are taken, and two of 9 are refused, in the checker's words."""
    assert said(written(TWO_WAYS.replace("LATER", "7")))["it_goes_back"]
    assert problem(TWO_WAYS.replace("LATER", "8")) == (
        "a statement has at most 16 moments one after another, in all its parts"
    )


def test_the_second_checker_counts_the_moments_of_all_parts(back: Data) -> None:
    def ways(one: Data, _: Data) -> None:
        [way] = one["ways"]
        for n in range(8):
            more = copy.deepcopy(way)
            more["name"] = f"it swings back {n}"
            one["ways"].append(more)

    assert forged(back, "it_goes_back", ways) == (
        "it_goes_back: a statement has at most 16 moments one after another, in all its parts"
    )


def test_the_second_checker_reads_moments_of_an_ending_as_written(back: Data) -> None:
    def beside(one: Data, _: Data) -> None:
        [way] = one["ways"]
        [part] = way["says"]
        part["goal"] = part["moments"][0]["goal"]

    def assumed(one: Data, _: Data) -> None:
        [way] = one["ways"]
        one["assuming"] = [{"some": [], "says": copy.deepcopy(way["says"])}]

    assert forged(back, "it_goes_back", beside) == (
        "it_goes_back: with moments one after another, what is so at each is in its moment"
    )
    assert forged(back, "it_goes_back", assumed) == (
        "it_goes_back: an assumption has no moments one after another, so far"
    )


def test_a_method_shares_nothing_from_the_start_that_is_so_after_its_moments() -> None:
    """`always` of a part with moments is so from the last of them on: a link that builds on a
    method takes only what every ending says from the start on."""
    claim: certificates.Claim = (">=", {((0, 2),): Fraction(1)})
    level: certificates.Claim = (">=", {((0, 1),): Fraction(1)})
    later = Says(set(), [], [claim], moments=[Moment([claim], level)])
    plain = Says(set(), [], [claim])
    atoms = [certificates.Atom("unknown", "x")]
    for part, shared in ((later, []), (plain, [claim])):
        endings = [Ending("e", set(), [part])]
        method = Statement("tells", atoms, [], [], [], [], [], {}, {0}, endings=endings)
        assert _common_starting_claims(method) == shared


def test_a_key_holds_every_field_of_each_moment(back: Data) -> None:
    """Two parts have one key only if each moment of them is the same: `after` too."""
    statement = certificates.statement_reader._read_statement(
        back["statements"][number_of(back, "it_goes_back")]
    )
    keys = _Keys(statement.atoms)
    [way] = statement.endings
    [part] = way.says
    other = copy.deepcopy(part)
    other.moments[1].after = False
    keyed = [_ending_key(keys, Ending(way.name, way.some, [one])) for one in (part, other)]
    assert keyed[0] != keyed[1]
    says = keyed[0][2]
    assert isinstance(says, tuple) and isinstance(says[0], tuple)
    tags = [entry[0] for entry in says[0] if isinstance(entry, tuple)]
    # Six entries, in this order whatever the part holds; the last is `so` with `when`.
    assert tags == ["each", "goal", "always", "moment", "sure", "so"]


def test_each_field_of_a_part_and_of_a_moment_is_keyed() -> None:
    """A field added to `Says` or to `Moment` later has to be given a place in `_ending_key`, as
    a side of a split or a method that goes by another would otherwise match a part that says
    something else. Each moment field is keyed under its own name; today's `by` and `first` under
    "today", apart from moments one after another."""
    assert {one.name for one in dataclasses.fields(Says)} == {
        "each",
        "goal",
        "always",
        "by",
        "first",
        "moments",
        "so",
        "when",
        "sure",
    }
    x: certificates.Polynomial = {((0, 1),): Fraction(1)}
    claim: certificates.Claim = (">=", x)
    keys = _Keys([certificates.Atom("unknown", "x")])

    def key(part: Says) -> Any:
        found: Any = _ending_key(keys, Ending("e", set(), [part]))
        [entries] = found[2]
        # Last is `so` with `when`, of three items (ADR 131): each entry is read by its tag.
        assert [entry[0] for entry in entries] == ["each", "goal", "always", "moment", "sure", "so"]
        return {entry[0]: entry[1] for entry in entries}["moment"]

    chain = key(
        Says(set(), [], [claim], moments=[Moment([claim], claim, True, None, True, [claim])])
    )
    assert chain[0] == "moments"
    [fields] = chain[1]
    assert {tag for tag, _ in fields} == {one.name for one in dataclasses.fields(Moment)}
    assert key(Says(set(), [claim], [], first=claim))[0] == "today"
    assert key(Says(set(), [claim], [], by=(x, x)))[0] == "today"
    assert key(Says(set(), [], [claim])) is None


def test_a_key_tells_a_moment_that_comes_from_one_that_may_not(back: Data) -> None:
    statement = certificates.statement_reader._read_statement(
        back["statements"][number_of(back, "it_goes_back")]
    )
    keys = _Keys(statement.atoms)
    [way] = statement.endings
    [part] = way.says
    other = copy.deepcopy(part)
    other.moments[0].comes = True
    keyed = [_ending_key(keys, Ending(way.name, way.some, [one])) for one in (part, other)]
    assert keyed[0] != keyed[1]


def test_a_key_holds_what_is_so_up_to_a_moment(back: Data) -> None:
    statement = certificates.statement_reader._read_statement(
        back["statements"][number_of(back, "it_goes_back")]
    )
    keys = _Keys(statement.atoms)
    [way] = statement.endings
    [part] = way.says
    other = copy.deepcopy(part)
    other.moments[0].up_to = list(other.moments[0].goal)
    keyed = [_ending_key(keys, Ending(way.name, way.some, [one])) for one in (part, other)]
    assert keyed[0] != keyed[1]


# --- Hostile files, each checked by the checker's folder alone, in a process of its own. ------


@pytest.fixture(scope="module")
def alone(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The checker's folder, copied where nothing else of Totum is."""
    folder = tmp_path_factory.mktemp("checker")
    shutil.copytree(
        Path(certificates.__file__).parent,
        folder / "certificates",
        ignore=shutil.ignore_patterns("__pycache__"),
    )
    return folder


def _with_a_root(statement: Data, count: int) -> tuple[int, int, list[Any]]:
    """Fixed unknowns q0 ... and uu added, and r, the root of p, the sum of `count` squares of the
    q. Gives r, uu and p, as the file writes them."""
    first = len(statement["atoms"])
    statement["atoms"] += [{"name": f"q{n}"} for n in range(count)] + [{"name": "uu"}]
    p = [["1", [[first + n, 2]]] for n in range(count)]
    statement["atoms"].append({"root": p})
    statement["fixed"] = sorted({*statement["fixed"], *range(first, first + count + 1)})
    return first + count + 1, first + count, p


def _bare(data: Data, name: str) -> Data:
    """The statement of a theorem with no link but its markers: its proofs are reached first."""
    one = data["statements"][number_of(data, name)]
    one["links"] = [link for link in one["links"] if "moment" in link]
    return data


def test_a_claim_at_a_moment_that_clears_a_root_is_refused_within_its_allowance(
    alone: Path,
) -> None:
    """Given r^18 p u >= 0, with r the root of p, a sum of 12 squares, the claim at the landing is
    r^20 u >= 0: comparing the two clears the root by its square (ADR 129). Measured: 1.1 s and
    91-96 MB on a laptop, and 2.1 s on a CI runner, so it has 8 s and 200 MB, as other files of
    about a second have."""
    data = _bare(written(FLOOR), "it_lands_as_fast_as_it_left")
    one = data["statements"][number_of(data, "it_lands_as_fast_as_it_left")]
    r, u, p = _with_a_root(one, 12)
    fact = [[term[0], sorted([*term[1], [r, 18], [u, 1]])] for term in p]
    one["given"].append([">=", fact])
    one["construction"].append(["given", len(one["given"]) - 1, [["normalized", fact]]])
    one["witness"] = [[n, "1"] for n in range(r - 13, r)]
    one["moments"][0]["goal"] = [[">=", [["1", [[u, 1], [r, 20]]]]]]
    markers(one)[0]["goal"] = [[["given", ">=", fact, True]]]
    problems, _, _ = checked_alone(alone, data, seconds=8, megabytes=200)
    assert problems == [f"it_lands_as_fast_as_it_left: {_CLEARING_A_ROOT}; {_TOO_MUCH}"]


def test_a_first_moment_after_another_of_a_high_power_of_a_root_is_refused(alone: Path) -> None:
    """The landing's formula with r^160 u in it, r the root of 21 squares: its change is worked out,
    and the value proof, which shows the square of -y alone, is compared with the square of all of
    it. Measured: 0.4 s and 61 MB."""
    data = _bare(written(FLOOR), "it_lands_as_fast_as_it_left")
    one = data["statements"][number_of(data, "it_lands_as_fast_as_it_left")]
    r, u, _ = _with_a_root(one, 21)
    one["moments"][0]["first"][1].append(["1", [[u, 1], [r, 160]]])
    problems, _, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert problems == [f"it_lands_as_fast_as_it_left: {_CLEARING_A_ROOT}; {_TOO_MUCH}"]


def test_two_thousand_links_that_hold_up_to_a_first_moment_are_checked_in_turn(
    alone: Path,
) -> None:
    """What each holds is kept apart, and looked for as each proof takes it: 788 KB, taken in
    0.5 s and 46 MB."""
    data = written(HELD)
    one = data["statements"][number_of(data, "it_comes_to_zero_and_stays_up")]
    one["links"] = [copy.deepcopy(one["links"][0]) for _ in range(2000)] + one["links"][1:]
    problems, theorems, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert (problems, theorems) == ([], 4)


def test_sixteen_moments_of_sixty_four_claims_are_keyed_on_each_side_of_a_split(
    alone: Path,
) -> None:
    """Three `goes` of a slide, two the sides of a split of the third, each with one more way of 16
    moments, each the first after the one before at which a formula of 101 terms is not below
    zero, with 64 claims at it: each way of a side is keyed, and looked for among the ways of the
    third, and each is printed. 188 KB, taken in 0.1 s and 36 MB."""
    data = written(SLIDE + f"\n@theorem\ndef it():\n    return {SPLIT}\n")
    for one in data["statements"]:
        if one["rule"] != "goes":
            continue
        x, first = atom(one, "x"), len(one["atoms"])
        one["atoms"] += [{"name": f"y{n}"} for n in range(100)]
        one["fixed"] = sorted({*one["fixed"], *range(first, first + 100)})
        level = [["1", [[x, 1]]], *(["1", [[first + n, 1]]] for n in range(100))]
        goal = [[">=", [["1", [[x, 1]]], [str(k + 1), []]]] for k in range(64)]
        moment = {"goal": goal, "first": [">=", level], "after": True}
        part = {"each": [], "goal": [], "always": [], "moments": [moment] * 16}
        one["ways"].append({"name": "it goes far", "some": [], "says": [part]})
    problems, theorems, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert (problems, theorems) == ([], 6)


def test_seventeen_moments_are_refused_as_they_are_read(alone: Path, swing: Data) -> None:
    data = copy.deepcopy(swing)
    one = data["statements"][number_of(data, "it_swings_back")]
    one["moments"] = [one["moments"][0]] * 17
    problems, _, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert problems == [
        "it_swings_back: a statement has at most 16 moments one after another, in all its parts"
    ]


def test_nothing_goes_round_on_moments_one_after_another(held: Data) -> None:
    """A later moment may never come, so nothing says that the motion gets back there."""
    round_ = "comes_back(it_comes_to_zero_and_stays_up, rates, clock=t)"
    program = HELD + f"\n\n@theorem\ndef round():\n    return {round_}\n"
    assert problem(program).endswith(
        "theorem 'it_comes_to_zero_and_stays_up' says moments one after another, and nothing "
        "builds on that: a later one may not come"
    )
    from totum.certificates.rounds import _check_comes_back

    chain = certificates.statement_reader._read_statement(
        held["statements"][number_of(held, "it_comes_to_zero_and_stays_up")]
    )
    back = Statement("comes_back", chain.atoms, [], [], [], [], [], dict(chain.rates), set())
    with pytest.raises(certificates.Refused, match="nothing builds on moments one after another"):
        _check_comes_back(back, {"back": 0}, [chain])


def test_the_second_checker_refuses_a_first_moment_after_another_of_what_may_jump() -> None:
    """An open integral of a name that moves may jump, so it has no first moment."""
    from test_moments import JUMPS

    data = written(JUMPS.replace("first=x >= M**2 + 1)", "first=x >= M**2 + 1, after=True)"))

    def moves(one: Data, _: Data) -> None:
        a = atom(one, "a")
        one["fixed"].remove(a)
        one["rates"].append([a, poly(("1", []))])

    assert forged(data, "it_meets_the_integral", moves) == (
        "it_meets_the_integral: an open integral depends on a name that changes in this motion"
    )


def test_the_page_on_joining_shows_what_the_checker_prints() -> None:
    """The program of the page's section is proved, and the page shows the last lines of each."""
    page = Path(__file__).parent.parent / "docs/specs/every-case/joining.md"
    text = page.read_text(encoding="utf-8")
    [section] = re.findall(r"^## Moments one after another.*?(?=^## )", text, re.M | re.S)
    [program] = re.findall(r"^```python totum\n(.*?)^```", section, re.M | re.S)
    [shown] = re.findall(r"^```text\n(.*?)^```", section, re.M | re.S)
    lines = said(written(program))
    assert shown.splitlines() == [*lines["it_swings_back"][-3:], *lines["it_lands"][-2:]]


def test_a_statement_of_many_moments_is_refused_before_they_are_read(
    alone: Path, back: Data
) -> None:
    """40 ways of 16 moments each, at formulas of 51 terms, 640 moments: they are counted as
    written, before any is read. 0.6 MB, refused in 0.04 s, and 47 MB with a cold cache of the
    checker's code, 41 MB with a warm one, most of it to read the file."""
    data = copy.deepcopy(back)
    one = data["statements"][number_of(data, "it_goes_back")]
    x, first = atom(one, "x"), len(one["atoms"])
    one["atoms"] += [{"name": f"y{n}"} for n in range(50)]
    one["fixed"] = sorted({*one["fixed"], *range(first, first + 50)})
    level = [["1", [[x, 1]]], *(["1", [[first + n, 1]]] for n in range(50))]
    goal = [[">=", [["1", [[x, 1]]], [str(k + 1), []]]] for k in range(4)]
    moment = {"goal": goal, "first": [">=", level], "after": True}
    part = {"each": [], "goal": [], "always": [], "moments": [moment] * 16}
    one["ways"] += [{"name": f"it goes far {n}", "some": [], "says": [part]} for n in range(40)]
    problems, _, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert problems == [
        "it_goes_back: a statement has at most 16 moments one after another, in all its parts"
    ]


# A ball let go from h at rest: the first moment after the start at which it is at the floor comes.
FALL = """
y, v = unknown("y"), unknown("v")
h, s = unknown("h", above=0), unknown("s", above=0)
falls = [(y, v), (v, -1)]


@theorem
def it_keeps_its_energy():
    kept = [v**2 + 2 * y - 2 * h >= 0, 2 * h - v**2 - 2 * y >= 0]
    return lasts(falls, always=[], never_falls=kept)


@theorem
def it_gets_past_its_landing_speed():
    return hits(-v - s - 1, falls, rising_by=1)


@theorem
def it_lands():
    with given(s**2 == 2 * h):
        return joined(
            [it_keeps_its_energy],
            falls,
            once=[v + s == 0],
            start=[y == h, v == 0],
            first=-y >= 0,
            after=True,
            comes=it_gets_past_its_landing_speed,
            example=[y == 2, v == 0, h == 2, s == 2],
        )
"""


def test_leaving_the_level_by_a_fact_that_clears_a_root_is_refused_within_its_allowance(
    alone: Path,
) -> None:
    """With `after` and `comes`, y > 0 at the start, that the formula is left at once, is shown by
    a last fact y + (r^20 - p r^18) u > 0, with r the root of p, a sum of 12 squares: comparing
    the two clears the root by its square (ADR 129). The `comes` proof and the fact are taken from
    `throughout`, so that `leaves` is reached. The statement is 4.2 KB, and its allowance is what
    the comparison spends: measured 2.7 s and 173 MB, as the same comparison costs in any rule."""
    data = written(FALL)
    one = data["statements"][number_of(data, "it_lands")]
    names = {n: theorem["name"] for theorem in data["theorems"] for n in theorem["shows"]}
    one["links"] = [
        link
        for link in one["links"]
        if "moment" in link or names.get(link["statement"]) == "it_gets_past_its_landing_speed"
    ]
    r, u, p = _with_a_root(one, 12)
    y = atom(one, "y")
    below = [["-1", [[y, 1]]]]
    fact = [["1", [[y, 1]]], ["1", [[u, 1], [r, 20]]]]
    fact += [["-1", sorted([*term[1], [r, 18], [u, 1]])] for term in p]
    for claim in (below, fact):
        one["throughout"].append([">", claim])
        one["construction"].append(
            ["throughout", len(one["throughout"]) - 1, [["normalized", claim]]]
        )
    [marker] = markers(one)
    marker["comes"] = [["given", ">", below, True]]
    marker["leaves"] = [[["given", ">", fact, True]]]
    problems, _, _ = checked_alone(alone, data, seconds=8, megabytes=300)
    assert problems == [f"it_lands: {_CLEARING_A_ROOT}; {_TOO_MUCH}"]
