"""A motion that lasts for a time (`lasts_for`), and a method that follows it (`moves_on`)."""

import copy
import json
from textwrap import dedent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates.stretches import _NO_VALUE as NO_VALUE
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# --- A motion that lasts for a time. ---

DECAY = """
from fractions import Fraction

x, s, a, h, t0, n, p = (unknown(name) for name in ("x", "s", "a", "h", "t0", "n", "p"))
decay = [(x, -x)]
timed = [*decay, (s, 1)]
stays_up = ending("it stays above zero", says(always=[x > 0]))
H = Fraction(1, 10)


@theorem
def it_stays_up_for_a_while():
    with given(h > 0):
        return lasts(timed, always=[x > 0], never_falls=[s >= 0], throughout=[s <= h])


@theorem
def it_gets_through_a_while():
    with given(h > 0, a > 0):
        return lasts_for(
            h,
            timed,
            clock=s,
            box=[(x, 0, a)],
            always=[x > 0],
            never_falls=[a - x >= 0],
            at_end=[x > 0, x <= a],
        )


@theorem
def it_stays_up():
    return lasts(decay, always=[x > 0])
"""

FOLLOWS = """
@theorem
def it():
    with given(a > 0):
        return tells(
            decay,
            start=[x == a],
            endings=[stays_up],
            begins=[(t0, 0)],
            keeps=[t0 >= 0],
            counts_down=2 * H - t0,
            by=H,
            place=[x > 0, x <= a],
            so_far=[x > 0],
            tau=t0,
            method=asks(
                t0 >= H,
                answers(stays_up, [it_stays_up], later=True),
                moves_on(
                    [(t0, t0 + H)],
                    by=H,
                    because=[
                        it_stays_up_for_a_while.where([(h, H)]),
                        it_gets_through_a_while.where([(h, H)]),
                    ],
                ),
            ),
        )
"""

# The same, with a number in the place that a step that does not move on changes.
GOES_ON = """
@theorem
def it():
    with given(a > 0):
        return tells(
            decay,
            start=[x == a],
            endings=[stays_up],
            begins=[(t0, 0), (n, 2), (p, a)],
            keeps=[t0 >= 0, t0 <= 2 * H, n >= 0, p - a >= 0],
            counts_down=n + 2 - 10 * t0,
            by=1,
            place=[x > 0, x <= p],
            so_far=[x > 0],
            tau=t0,
            method=asks(
                t0 >= H,
                answers(stays_up, [it_stays_up], later=True),
                asks(
                    n >= 1,
                    goes_on([(n, n - 1), (p, p + n)]),
                    moves_on(
                        [(t0, t0 + H)],
                        by=H,
                        because=[
                            it_stays_up_for_a_while.where([(h, H)]),
                            it_gets_through_a_while.where([(h, H), (a, p)]),
                        ],
                    ),
                ),
            ),
        )
"""


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "follow.totum.py")


def problem(program: str) -> str:
    found = ran(program).problems
    assert found, "it was accepted"
    return found[0].message


def written(result: Result) -> dict[str, Any]:
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert certificates.check(data).problems == []
    return data


def said(data: dict[str, Any], name: str) -> list[str]:
    [lines] = dict(certificates.check(data).theorems)[name]
    return lines


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


def statement(data: dict[str, Any], rule: str) -> dict[str, Any]:
    """The last statement of a rule in a file."""
    found: list[dict[str, Any]] = [one for one in data["statements"] if one["rule"] == rule]
    return found[-1]


def atom(told: dict[str, Any], name: str) -> int:
    [found] = [n for n, one in enumerate(told["atoms"]) if one.get("name") == name]
    return found


def plain(number: int) -> list[Any]:
    return [["1", [[number, 1]]]]


@pytest.fixture(scope="module")
def follows() -> dict[str, Any]:
    return written(ran(DECAY + FOLLOWS))


@pytest.fixture(scope="module")
def goes_on() -> dict[str, Any]:
    return written(ran(DECAY + GOES_ON))


def method_of(data: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """A copy of the file, with the statement that tells, and its method."""
    data = copy.deepcopy(data)
    told = statement(data, "tells")
    return data, told, told["method"]


def step_of(method: dict[str, Any]) -> dict[str, Any]:
    """The step that moves on, in a method that asks first whether it is time to answer."""
    node: dict[str, Any] = method["tree"]["no"]
    while "move_on" not in node:
        node = node["no"]
    return node


def test_lasts_for_says_how_long_the_motion_goes_on(follows: dict[str, Any]) -> None:
    assert said(follows, "it_gets_through_a_while") == [
        "x changes at the rate -x",
        "s changes at the rate 1",
        "a, h never change",
        "given: h > 0 and a > 0",
        "at first: s == 0 and x > 0 and -x + a >= 0",
        "so, the motion goes on at least until s is h, and at that moment: x > 0 and -x + a >= 0",
    ]


@pytest.mark.parametrize(
    ("claim", "message"),
    [
        (
            "lasts_for(h, [(x, -x), (s, 2)], clock=s, box=[(x, 0, a)], always=[x > 0],"
            " at_end=[x > 0])",
            "s is the clock, so give it the rate 1 in `rates`",
        ),
        (
            "lasts_for(h, [(x, -x * s), (s, 1)], clock=s, box=[(x, 0, a)], always=[x > 0],"
            " at_end=[x > 0])",
            "s is the clock, so it is in no other rate",
        ),
        (
            "lasts_for(h, timed, clock=s, box=[], always=[x > 0], at_end=[x > 0])",
            "`box` takes each unknown that moves once, and not the clock",
        ),
        (
            "lasts_for(h, timed, clock=s, box=[(x, 0, x)], always=[x > 0], at_end=[x > 0])",
            "the ends of the box for x are sums of products of what never changes",
        ),
        (
            "lasts_for(x, timed, clock=s, box=[(x, 0, a)], always=[x > 0], at_end=[x > 0])",
            "`until` is how long the clock runs: a sum of products of what never changes",
        ),
        (
            "lasts_for(h, [(x, 1 / x), (s, 1)], clock=s, box=[(x, 0, a)], always=[x > 0],"
            " never_falls=[a - x >= 0], at_end=[x > 0])",
            "cannot show that '- x + a >= 0' does not fall",
        ),
    ],
)
def test_lasts_for_refuses_what_it_cannot_show(claim: str, message: str) -> None:
    program = f"{DECAY}\n@theorem\ndef it():\n    with given(h > 0, a > 0, x > 0):\n"
    assert problem(program + f"        return {claim}\n").startswith(message)


def test_lasts_for_refuses_a_box_that_touches_where_a_rate_has_no_value() -> None:
    claim = (
        "lasts_for(h, [(x, -1 / x), (s, 1)], clock=s, box=[(x, 0, a)], always=[x > 0],"
        " never_falls=[a - x >= 0], using=[x != 0], at_end=[x > 0])"
    )
    program = f"{DECAY}\n@theorem\ndef it():\n    with given(h > 0, a > 0, x > 0):\n"
    assert problem(program + f"        return {claim}\n") == (
        "for the rate '(- 1) / (x)', a rate may have no value where the motion may be: in the box, "
        "where each claim of what lasts that is a polynomial is not below 0, so keep it away from "
        "where it has none, by the box or by a floor in never_falls"
    )


def test_lasts_for_refuses_a_root_of_what_may_be_zero_in_the_box() -> None:
    """At x = 0 the root of x has a value, and no rate: two motions start there."""
    claim = (
        "lasts_for(h, [(x, 0 * x), (y, sqrt(x)), (s, 1)], clock=s, box=[(x, 0, 1), (y, 0, 1 + h)],"
        " always=[], never_falls=[x >= 0, 1 - x >= 0, y >= 0, 1 + s - y >= 0], at_end=[y >= 0])"
    )
    program = (
        f"{DECAY}\ny = unknown('y')\n@theorem\ndef it():\n"
        f"    with given(h > 0, x >= 0):\n        return {claim}\n"
    )
    assert problem(program).startswith("cannot show 'x > 0' here, and a rate has to change")


def lasting(data: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    data = copy.deepcopy(data)
    return data, statement(data, "lasts_for")


def test_the_second_checker_refuses_a_claim_at_every_moment(follows: dict[str, Any]) -> None:
    data, told = lasting(follows)
    x = atom(told, "x")
    told["throughout"] = [[">=", plain(x)]]
    told["construction"].append(["throughout", 0, [["normalized", plain(x)]]])
    assert why(data) == "what lasts for a time takes nothing for true at every moment"


def test_the_second_checker_refuses_a_box_that_is_not_closed(follows: dict[str, Any]) -> None:
    data, told = lasting(follows)
    told["box"] = []
    assert why(data) == "a box bounds each unknown that moves, but the clock"
    data, told = lasting(follows)
    told["box"][0][2] = plain(atom(told, "x"))
    assert why(data) == "the ends of a box are made of fixed unknowns"
    data, told = lasting(follows)
    told["box"] *= 2
    assert why(data) == "a box bounds an unknown twice"


def test_the_second_checker_refuses_another_clock(follows: dict[str, Any]) -> None:
    data, told = lasting(follows)
    s = atom(told, "s")
    told["rates"] = [[n, [["2", []]] if n == s else rate] for n, rate in told["rates"]]
    assert why(data) == "a clock has the rate 1"
    data, told = lasting(follows)
    told["clock"] = atom(told, "x")
    assert why(data) == "a clock has the rate 1"
    data, told = lasting(follows)
    told["start"] = told["start"][1:]
    told["construction"] = [
        [field, index - (field == "start"), ops]
        for field, index, ops in told["construction"]
        if (field, index) != ("start", 0)
    ]
    assert why(data) == "the clock is 0 at the start"


def test_the_second_checker_refuses_a_time_that_is_not_shown_above_zero(
    follows: dict[str, Any],
) -> None:
    data, told = lasting(follows)
    told["long"] = []
    assert why(data) == "a proof has no steps"


def test_the_second_checker_refuses_smoothness_from_the_motion(follows: dict[str, Any]) -> None:
    data, told = lasting(follows)
    told["smooth"] = [["moving"]]
    assert why(data) == "nothing moves here"


def test_the_second_checker_refuses_a_rate_without_a_value_in_the_box() -> None:
    program = DECAY + dedent("""
        @theorem
        def it():
            with given(h > 0, x > 0):
                return lasts_for(
                    h, [(x, 1 / x), (s, 1)], clock=s, box=[(x, 1, 1 + 2 * h)],
                    always=[x > 1 / 2], never_falls=[x >= 1, 1 + 2 * s - x >= 0],
                    using=[x != 0], at_end=[x >= 1],
                )
        """)
    data, told = lasting(written(ran(program)))
    assert any(step[0] == "exists" for step in told["smooth"])
    told["smooth"] = []
    assert why(data) == NO_VALUE


def test_a_join_does_not_build_on_what_lasts_for_a_time() -> None:
    program = DECAY + dedent("""
        @theorem
        def it():
            with given(a > 0):
                return joined([it_gets_through_a_while.where([(h, 1)])], timed,
                              once=[x > 0], start=[s == 0, x > 0, x <= a])
        """)
    assert (
        "theorem 'it_gets_through_a_while' says how long a motion lasts, which only a method's step"
        in problem(program)
    )


# --- A method that follows the motion. ---


def test_a_method_follows_the_motion_and_answers_from_where_it_is(follows: dict[str, Any]) -> None:
    lines = said(follows, "it")
    assert lines[-2:] == [
        "the answer 'it stays above zero' says that all of this is so",
        "from the start on: x > 0",
    ]
    _, _, method = method_of(follows)
    assert "move_on" in method["tree"]["no"] and method["tree"]["yes"]["later"] is True


def test_the_words_do_not_say_that_the_method_follows(follows: dict[str, Any]) -> None:
    """A method that answers at once says the same: the method is not in the words."""
    at_once = dedent("""
        @theorem
        def it():
            with given(a > 0):
                return tells(decay, start=[x == a], endings=[stays_up],
                             method=answers(stays_up, [it_stays_up]))
        """)
    assert said(written(ran(DECAY + at_once)), "it") == said(follows, "it")


def test_a_step_that_does_not_move_on_carries_the_place(goes_on: dict[str, Any]) -> None:
    data, told, method = method_of(goes_on)
    step = method["tree"]["no"]["yes"]
    assert "go_on" in step and len(step["place"]) == 2 and len(step["so_far"]) == 1
    p, n = atom(told, "p"), atom(told, "n")
    # It moves the place by n. Without a proof that the old place gives the new one, it is refused.
    step["go_on"] = [[n, step["go_on"][0][1]], [p, [["1", [[p, 1]]], ["-1", [[n, 1]]]]]]
    assert why(data) == "a step is another one"
    data, _, method = method_of(goes_on)
    del method["tree"]["no"]["yes"]["place"]
    assert why(data) == "each claim of the place needs a proof"
    data, _, method = method_of(goes_on)
    method["tree"]["no"]["yes"]["so_far"] = []
    assert why(data) == "each claim so far needs a proof"


def test_only_a_step_that_moves_on_changes_the_time(goes_on: dict[str, Any]) -> None:
    data, told, method = method_of(goes_on)
    step = method["tree"]["no"]["yes"]
    t0 = atom(told, "t0")
    step["go_on"].append([t0, plain(t0)])
    assert why(data) == "only a step that moves on changes the time of the method"


def test_the_prover_refuses_a_step_that_does_not_move_on_and_changes_the_time() -> None:
    program = DECAY + GOES_ON.replace("goes_on([(n, n - 1), (p, p + n)])", "goes_on([(t0, H)])")
    assert problem(program) == "t0 is the time of the method, so only `moves_on` changes it"


def test_the_second_checker_refuses_a_step_that_does_not_move_the_time(
    follows: dict[str, Any],
) -> None:
    data, told, method = method_of(follows)
    t0 = atom(told, "t0")
    step_of(method)["move_on"] = [[t0, [["1", [[t0, 1]]], ["1/5", []]]]]
    assert why(data) == "a step that moves on makes the time of the method that much later"


def test_the_second_checker_asks_for_each_proof_of_where_it_is(follows: dict[str, Any]) -> None:
    data, _, method = method_of(follows)
    method["placed"] = []
    assert why(data) == "each claim of where the method is needs a proof"
    data, _, method = method_of(follows)
    step_of(method)["place"] = []
    assert why(data) == "each claim of the place needs a proof"
    data, _, method = method_of(follows)
    step_of(method)["so_far"] = []
    assert why(data) == "each claim so far needs a proof"
    data, _, method = method_of(follows)
    step_of(method)["so_far"][0] = step_of(method)["so_far"][0][:1]
    assert why(data) == "a claim so far needs two proofs"


def test_the_second_checker_refuses_a_time_that_does_not_begin_at_zero(
    follows: dict[str, Any],
) -> None:
    data, told, method = method_of(follows)
    method["starts"][0][1] = [["1", []]]
    assert why(data) == "the time of a method is 0 at first"
    data, told, method = method_of(follows)
    method["tau"] = atom(told, "a")
    assert why(data) == "the time of a method is a number it keeps"


def test_the_second_checker_refuses_a_place_of_what_the_method_has_not(
    follows: dict[str, Any],
) -> None:
    data, told, method = method_of(follows)
    method["place"][0][1] = plain(atom(told, "s"))
    assert why(data) == "where a method is, is made of what it has"


def test_the_second_checker_refuses_to_stay_by_what_is_not_a_lasts(
    follows: dict[str, Any],
) -> None:
    data, _, method = method_of(follows)
    step = step_of(method)
    step["stays"]["statement"] = step["arrives"]["statement"]
    assert why(data) == "a step that moves on stays by a lasts"
    data, _, method = method_of(follows)
    step = step_of(method)
    step["arrives"]["statement"] = step["stays"]["statement"]
    assert why(data) == "it arrives by lasts_for"


def test_the_second_checker_refuses_a_step_clock_that_is_a_number_of_the_method(
    follows: dict[str, Any],
) -> None:
    data, told, method = method_of(follows)
    step_of(method)["clock"] = atom(told, "t0")
    assert why(data) == "the clock of a step is an unknown of nothing else"


def test_the_second_checker_refuses_a_step_for_another_time(follows: dict[str, Any]) -> None:
    data, _, method = method_of(follows)
    step_of(method)["by"] = [["1/5", []]]
    assert why(data) == "a step that moves on makes the time of the method that much later"


def test_the_second_checker_refuses_an_answer_from_what_is_not_so_far(
    follows: dict[str, Any],
) -> None:
    data, told, method = method_of(follows)
    a, x = atom(told, "a"), atom(told, "x")
    [proof] = method["tree"]["yes"]["says"]
    proof["before"][0].append(["given", ">=", [["1", [[a, 1]]], ["-1", [[x, 1]]]], True])
    assert why(data) == "a proof assumes what it may not"
    data, _, method = method_of(follows)
    [proof] = method["tree"]["yes"]["says"]
    proof["before"] = []
    assert why(data) == "each claim needs a proof for before then"


def test_the_second_checker_refuses_a_stays_with_more_taken_for_true() -> None:
    more = """
    @theorem
    def it_stays_up_if_it_is_kept_low():
        with given(h > 0):
            return lasts(timed, always=[x > 0], never_falls=[s >= 0], throughout=[s <= h, x <= 9])
    """
    data, _, method = method_of(written(ran(DECAY + dedent(more) + FOLLOWS)))
    step = step_of(method)
    there = data["statements"][step["stays"]["statement"]]
    other = next(
        n
        for n, one in enumerate(data["statements"])
        if one["rule"] == "lasts" and len(one.get("throughout", [])) == 2
    )
    assert [one.get("name") for one in data["statements"][other]["atoms"]] == [
        one.get("name") for one in there["atoms"]
    ]
    step["stays"]["statement"] = other
    assert why(data) == (
        "what a step stays by takes for true only that its clock is at most the time"
    )


def test_the_second_checker_refuses_a_step_about_another_motion() -> None:
    more = """
    @theorem
    def it_stays_up_faster():
        with given(h > 0):
            return lasts([(x, -2 * x), (s, 1)], always=[x > 0], never_falls=[s >= 0],
                         throughout=[s <= h])
    """
    data, _, method = method_of(written(ran(DECAY + dedent(more) + FOLLOWS)))
    step = step_of(method)
    there = data["statements"][step["stays"]["statement"]]
    other = next(
        n
        for n, one in enumerate(data["statements"])
        if one["rule"] == "lasts" and one is not there and one.get("throughout")
    )
    step["stays"]["statement"] = other
    assert why(data) == "it is about another motion"


@pytest.mark.parametrize(
    ("before", "after", "message"),
    [
        ("tau=t0,", "", "a method that moves on says which of its numbers is its time, in `tau`"),
        (
            "[(t0, t0 + H)],\n",
            "[(t0, t0 + 2 * H)],\n",
            "a step that moves on by '1/10' makes t0 t0",
        ),
        (
            "it_gets_through_a_while.where([(h, H)])",
            "it_gets_through_a_while.where([(h, 2 * H)])",
            "theorem 'it_gets_through_a_while' lasts for another time than 1/10",
        ),
        (
            "it_stays_up_for_a_while.where([(h, H)])",
            "it_stays_up",
            "theorem 'it_stays_up' has to be about the same motion as here, with one clock",
        ),
    ],
)
def test_the_prover_refuses_a_step_that_does_not_fit(before: str, after: str, message: str) -> None:
    program = DECAY + FOLLOWS.replace(before, after, 1)
    assert problem(program).startswith(message)


# --- The main example: a damped spring with a cubic force, kicked hard. ---

SPRING = """
from fractions import Fraction

x, v, s = unknown("x"), unknown("v"), unknown("s")
c, h, a, u = unknown("c"), unknown("h"), unknown("a"), unknown("u")
a1, a2, b1, b2, t0 = (unknown(name) for name in ("a1", "a2", "b1", "b2", "t0"))
X, V, F = unknown("X"), unknown("V"), unknown("F")
spring = [(x, v), (v, -(x**3) - c * v)]
timed = [*spring, (s, 1)]
swings = ending("it swings past 1", says(once=[x > 1]))
stays_in = ending("it stays within 101 over 100", says(always=[x**4 < (101 / 100) ** 4]))


@theorem
def one_step():
    \"\"\"From a box of states, for the time h, by bounds on the force on a bigger box.\"\"\"
    with given(
        c > 0, h > 0, F > 0, X > 0, V > 0, F - X**3 - c * V >= 0,
        X - a2 - (b2 + F * h) * h > 0, X + a1 > 0, V - b2 - F * h > 0,
        V + b1 - F * h > 0, b1 - F * h >= 0, b2 + F * h >= 0,
        example=[c == 1, h == 1 / 20, X == 3, V == 8, F == 35, a1 == 0, a2 == 0, b1 == 4, b2 == 4],
    ):
        return lasts_for(
            h,
            timed,
            clock=s,
            box=[(x, -X, X), (v, -V, V)],
            always=[X - x > 0, X + x > 0, V - v > 0, V + v > 0],
            never_falls=[
                s >= 0,
                v - b1 + F * s >= 0,
                b2 + F * s - v >= 0,
                x - a1 - (b1 - F * h) * s >= 0,
                a2 + (b2 + F * h) * s - x >= 0,
            ],
            at_end=[
                x >= a1 + (b1 - F * h) * h,
                x <= a2 + (b2 + F * h) * h,
                v >= b1 - F * h,
                v <= b2 + F * h,
            ],
            example=[x == 0, v == 4, s == 0, c == 1, h == 1 / 20, X == 3, V == 8, F == 35,
                     a1 == 0, a2 == 0, b1 == 4, b2 == 4],
        )


@theorem
def the_clock_runs():
    with given(h > 0):
        return lasts(timed, always=[], never_falls=[s >= 0], throughout=[s <= h])


H, HX, HV, HF = Fraction(1, 100), Fraction(13, 10), 13, Fraction(5, 2)
D = Fraction(1, 10)  # How much a1 grows at least with each step.
R = HF * H / D  # How much b1 falls for each unit that a1 grows.
G = (2 * R + 2 * HF * H) * H / D  # How much the box grows for each unit that a1 grows.


@theorem
def a_kick_swings_past_one():
    \"\"\"A damped cubic spring kicked hard swings past 1: the method follows it in steps.\"\"\"
    with given(c > 0, c <= Fraction(1, 100), a >= 0, a <= Fraction(1, 10), u >= 12,
               u <= Fraction(121, 10)):
        return tells(
            spring,
            start=[x == a, v == u],
            endings=[swings, stays_in],
            begins=[(a1, a), (a2, a), (b1, u), (b2, u), (t0, 0)],
            keeps=[
                a1 - a >= 0,
                b2 - b1 >= 0,
                u - b1 >= 0,
                b1 - u + R * (a1 - a) >= 0,
                2 * R * (a1 - a) - (b2 - b1) >= 0,
                G * (a1 - a) - (a2 - a1) >= 0,
            ],
            counts_down=2 - a1,
            by=D,
            place=[x >= a1, x <= a2, v >= b1, v <= b2],
            tau=t0,
            method=asks(
                a1 > 1,
                answers(swings, [], later=True),
                moves_on(
                    [
                        (a1, a1 + (b1 - HF * H) * H),
                        (a2, a2 + (b2 + HF * H) * H),
                        (b1, b1 - HF * H),
                        (b2, b2 + HF * H),
                        (t0, t0 + H),
                    ],
                    by=H,
                    because=[
                        the_clock_runs.where([(h, H)]),
                        one_step.where([(h, H), (X, HX), (V, HV), (F, HF)]),
                    ],
                ),
            ),
        )
"""


@pytest.fixture(scope="module")
def spring() -> dict[str, Any]:
    return written(ran(SPRING))


def test_a_method_follows_a_damped_spring_past_one(spring: dict[str, Any]) -> None:
    assert said(spring, "a_kick_swings_past_one") == [
        "x changes at the rate v",
        "v changes at the rate -x**3 - v * c",
        "c, a, u are exact numbers, fractions such as 3/7, and never change",
        "given: c > 0 and -c + 1/100 >= 0 and a >= 0 and -a + 1/10 >= 0 and u - 12 >= 0 and"
        " -u + 121/10 >= 0",
        "at first: x - a == 0 and v - u == 0",
        "there is one method of exact steps, the same for every such start, that always stops and"
        " gives one of these answers, which is then true of each motion from that start",
        "the answer 'it swings past 1' says that all of this is so",
        "at the start or later, unless the motion ends first: x - 1 > 0",
        "the answer 'it stays within 101 over 100' says that all of this is so",
        "from the start on: -x**4 + 104060401/100000000 > 0",
    ]
    _, _, method = method_of(spring)
    assert method["tree"]["yes"]["later"] is True and "move_on" in method["tree"]["no"]


def test_the_second_checker_refuses_a_spring_answered_from_the_start(
    spring: dict[str, Any],
) -> None:
    """Past 1 is where the motion is by then, and not where it begins."""
    data, _, method = method_of(spring)
    del method["tree"]["yes"]["later"]
    assert why(data) == "a proof assumes what it may not"


def test_the_second_checker_refuses_a_spring_step_that_skips_ahead(spring: dict[str, Any]) -> None:
    """The place after the step is where `arrives` says the motion is then, and nowhere else."""
    data, told, method = method_of(spring)
    step = method["tree"]["no"]
    a1 = atom(told, "a1")
    [entry] = [one for one in step["move_on"] if one[0] == a1]
    entry[1] = [["1", [[a1, 1]]], ["1/50", []]]
    assert why(data) == "a step is another one"


def test_the_second_checker_refuses_a_new_place_from_the_old_one(spring: dict[str, Any]) -> None:
    """The new place is about a later moment, so the old place says nothing of it."""
    data, told, method = method_of(spring)
    x, a1 = atom(told, "x"), atom(told, "a1")
    old = [["1", [[x, 1]]], ["-1", [[a1, 1]]]]
    method["tree"]["no"]["place"][0]["steps"].append(["given", ">=", old, True])
    assert why(data) == "a proof assumes what it may not"


# --- Forged certificates from an independent review: each was accepted before it was fixed. ---

STEPPED_UP = """from fractions import Fraction
y, s, h, b, t0 = (unknown(name) for name in ("y", "s", "h", "b", "t0"))
motion = [(y, 1)]
timed = [*motion, (s, 1)]
up = ending("it stays up", says(always=[y >= 0]))
HALF = Fraction(1, 2)


@theorem
def stays_a_while():
    with given(h > 0):
        return lasts(
            timed, always=[h - s + 1 > 0], never_falls=[s >= 0, y >= 0], throughout=[s <= h]
        )


@theorem
def gets_through():
    with given(h > 0):
        return lasts_for(
            h,
            timed,
            clock=s,
            box=[(y, b - 1, b + h + 1)],
            always=[h - s + 1 > 0],
            never_falls=[s >= 0, y - b - s >= 0, b + s - y >= 0],
            at_end=[y - b - h >= 0, b + h - y >= 0],
        )


@theorem
def stays_past():
    return lasts(motion, always=[y - HALF > 0])


@theorem
def it():
    return tells(
        motion,
        start=[y == 0],
        endings=[up],
        begins=[(t0, 0)],
        keeps=[t0 >= 0],
        counts_down=1 - t0,
        by=1,
        place=[y - t0 >= 0, t0 - y >= 0, (y - HALF) ** 2 > 0],
        so_far=[y >= 0],
        tau=t0,
        method=asks(
            t0 >= 1,
            answers(up, [stays_past], later=True),
            moves_on(
                [(t0, t0 + 1)],
                by=1,
                because=[
                    stays_a_while.where([(h, 1)]),
                    gets_through.where([(h, 1), (b, t0)]),
                ],
            ),
        ),
    )
"""


def test_the_second_checker_refuses_a_root_that_is_another_formula_here(
    follows: dict[str, Any],
) -> None:
    """A root there stands for the same root here, so that no sign is chosen for it.

    Here sqrt(h^2) is put in as 1/10, with a fact that `fits` may show.
    """
    d = copy.deepcopy(follows)
    st = d["statements"]
    L = st[1]  # atoms x, s, a, h
    L["atoms"].append({"root": [["1", [[3, 2]]]]})  # atom 4: sqrt(h^2)
    L["goal"].append([">=", [["1", [[4, 1]]]]])
    L["proofs"].append(
        [
            ["sum", ">=", [["1", [[3, 2]]]], [["1", [], [[["1", [[3, 1]]]]]]]],
            ["exists", 4, 0],
        ]
    )
    L["construction"].append(["goal", 2, [["normalized", [["1", [[4, 1]]]]]]])
    arr = st[3]["method"]["tree"]["no"]["arrives"]
    arr["fits"].append(["sum", ">", [["1/10", []]], [["1/10", [], []]]])
    arr["into"].append([[["1/10", []]], len(arr["fits"]) - 1])
    assert why(d) == "a root or one over something there is the same one here"


def test_the_second_checker_reads_each_entry_of_a_step_along_this_motion() -> None:
    """A `stays` with y' = (y - 1/2) / (y - 1/2) could end its motion at 1/2.

    The entry put in for its one over (y - 1/2) has no value along this motion, which `fits` reads.
    """
    d = copy.deepcopy(written(ran(STEPPED_UP)))
    st = d["statements"]
    HALF = [["-1/2", []], ["1", [[0, 1]]]]
    S = st[0]
    S["atoms"].append({"inverse": HALF})
    S["rates"][0] = [0, [["1", [[0, 1], [3, 1]]], ["-1/2", [[3, 1]]]]]
    S["proofs"][1].insert(0, ["moving"])
    T = st[3]
    T["atoms"].append({"inverse": HALF})
    mv = T["method"]["tree"]["no"]
    mv["stays"]["into"].append([["1", [[3, 1]]]])

    def widen(node: object) -> None:
        if isinstance(node, dict):
            if isinstance(node.get("into"), list) and len(node["into"]) == 3:
                node["into"].append(None)
            for v in node.values():
                widen(v)
        elif isinstance(node, list):
            for v in node:
                widen(v)

    widen(T["method"])
    assert why(d) == "it uses what may have no value"


def test_the_second_checker_refuses_a_clock_rate_that_is_1_only_where_it_has_a_value() -> None:
    """s' = (y - 1/2) / (y - 1/2) in `stays` ends its motion at y = 1/2, and then it says so."""
    d = copy.deepcopy(written(ran(STEPPED_UP)))
    st = d["statements"]
    Q = [["1/4", []], ["-1", [[0, 1]]], ["1", [[0, 2]]]]  # (y - 1/2)^2
    HALF = [["-1/2", []], ["1", [[0, 1]]]]  # y - 1/2
    S = st[0]  # stays: y' = 1, s' = 1; atoms y, s, h
    S["atoms"].append({"inverse": HALF})  # atom 3: i = 1 / (y - 1/2)
    assert S["rates"][1][0] == 1
    S["rates"][1] = [1, [["1", [[0, 1], [3, 1]]], ["-1/2", [[3, 1]]]]]  # s' = (y - 1/2) i
    S["proofs"][0].insert(0, ["moving"])  # s >= 0 does not fall: its rate has a value by moving
    S["always"].append([">", Q])
    S["proofs"].append(
        [
            ["moving"],
            ["sum", ">", [["1", []]], [["1", [], []]]],
            ["nonzero", HALF, [["1", [[3, 1]]]], 0],
            ["square", 1],
        ]
    )
    S["construction"].append(["always", 3, [["normalized", Q]]])
    T = st[3]
    m = T["method"]
    mv = m["tree"]["no"]
    mv["stays"]["into"].append(None)  # nothing is said of i here: fits never looks at it
    m["so_far"].append([">", Q])
    m["placed"].append(copy.deepcopy(m["placed"][2]))
    trivial = {"into": [[["1", [[0, 1]]]], None, None], "steps": [["given", ">", Q, False]]}
    mv["so_far"].append([copy.deepcopy(trivial), copy.deepcopy(trivial)])
    T["endings"][0]["says"][0]["always"] = [[">", Q]]
    T["endings"][0]["name"] = "it never is at one half"
    part = m["tree"]["yes"]["says"][0]
    part["proofs"] = [[["given", ">", HALF, False], ["sum", ">", Q, [["1", [0, 0], []]]]]]
    part["before"] = [[["given", ">", Q, False]]]
    assert why(d) == "a clock has the rate 1"


def test_the_second_checker_refuses_a_step_with_one_more_unknown_that_moves() -> None:
    """z' = 1 / (y - 1/2), with nothing put in for z: its motion ends at y = 1/2."""
    d = copy.deepcopy(written(ran(STEPPED_UP)))
    st = d["statements"]
    Q = [["1/4", []], ["-1", [[0, 1]]], ["1", [[0, 2]]]]  # (y - 1/2)^2
    HALF = [["-1/2", []], ["1", [[0, 1]]]]  # y - 1/2
    S = st[0]
    S["atoms"].append({"inverse": HALF})  # atom 3: i = 1 / (y - 1/2)
    S["atoms"].append({"name": "z"})  # atom 4: z, which moves there only
    S["rates"].append([4, [["1", [[3, 1]]]]])  # z' = i
    S["always"].append([">", Q])
    S["proofs"].append(
        [
            ["moving"],
            ["sum", ">", [["1", []]], [["1", [], []]]],
            ["nonzero", HALF, [["1", [[3, 1]]]], 0],
            ["square", 1],
        ]
    )
    S["construction"].append(["always", 3, [["normalized", Q]]])
    T = st[3]
    m = T["method"]
    mv = m["tree"]["no"]
    mv["stays"]["into"] += [None, None]
    m["so_far"].append([">", Q])
    m["placed"].append(copy.deepcopy(m["placed"][2]))
    trivial = {"into": [[["1", [[0, 1]]]], None, None], "steps": [["given", ">", Q, False]]}
    mv["so_far"].append([copy.deepcopy(trivial), copy.deepcopy(trivial)])
    T["endings"][0]["says"][0]["always"] = [[">", Q]]
    T["endings"][0]["name"] = "it never is at one half"
    part = m["tree"]["yes"]["says"][0]
    part["proofs"] = [[["given", ">", HALF, False], ["sum", ">", Q, [["1", [0, 0], []]]]]]
    part["before"] = [[["given", ">", Q, False]]]
    assert why(d) == "each unknown that moves there is one here, or the clock"


X = [[0, 1]]
F = [["-1", []], ["-1", [[0, 2]]]]  # -1 - x^2
SQUARE_ROOT = [["1", [[4, 1]]]]  # r


def anything(kind: str, goal: list[Any]) -> list[Any]:
    """From moving: r^2 == -1 - x^2 >= 0, then -1 - x^2 + x^2 + 1 == 0 with a part above zero."""
    return [
        ["moving"],
        ["sum", ">=", F, [["1", [], [SQUARE_ROOT]]]],
        ["absurd", kind, goal, [["1", [0], []], ["1", [], [[["1", X]]]], ["1", [], []]]],
    ]


def nowhere(follows: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    """A `lasts_for` whose rates have a value nowhere, and whose box 1 <= x <= 0 is empty."""
    d = copy.deepcopy(written(ran(DECAY + FOLLOWS)))
    L = d["statements"][1]  # it_gets_through_a_while: atoms x, s, a, h
    L["atoms"].append({"root": F})  # atom 4: r = sqrt(-1 - x^2)
    # x' = -x + r^2 + 1 + x^2: -x wherever it has a value, and it has none.
    L["rates"][0] = [0, [["-1", X], ["1", [[4, 2]]], ["1", []], ["1", [[0, 2]]]]]
    L["box"] = [[0, [["1", []]], []]]  # 1 <= x <= 0
    xpos = [["1", X]]
    L["invariant"] = [
        anything(
            ">=", [["1", X], ["-1", []], ["-1", [[0, 2]]], ["-1", [[4, 2]]]]
        ),  # change of a - x
        anything(">", xpos),
        anything(">=", [["1", X], ["-1", []]]),  # x - 1 >= 0
        anything(">=", [["-1", X]]),  # -x >= 0
    ]
    L["smooth"] = [
        ["given", ">=", [["1", X], ["-1", []]], False],
        ["given", ">=", [["-1", X]], False],
        ["absurd", ">", F, [["1", [0], []], ["1", [1], []], ["1", [], []]]],
        ["exists", 4, 2],
    ]
    L["goal"] = [[">=", [["-1", []]]]]
    L["proofs"] = [anything(">=", [["-1", []]])]
    L["construction"] = [c for c in L["construction"] if c[0] != "goal"]
    L["construction"].append(["goal", 0, [["normalized", [["-1", []]]]]])
    d["statements"].pop()  # The tells, which cites the honest one.
    d["theorems"] = [one for one in d["theorems"] if one["name"] != "it"]
    return d, L


def test_the_second_checker_asks_that_the_start_is_in_the_box(follows: dict[str, Any]) -> None:
    """Else `moving` shows the faces for rates that have a value nowhere, and no motion begins."""
    d, told = nowhere(follows)
    assert why(d) == "a proof shows something else"
    d, told = nowhere(follows)
    told["inside"] = [anything(">=", face) for face in ([["1", X], ["-1", []]], [["-1", X]])]
    assert why(d) == "nothing moves here"
    d, told = nowhere(follows)
    told["inside"] = []
    assert why(d) == "each face of the box needs a proof"


PUSHED = """from fractions import Fraction


x, s, a, h, t0, p, k = (unknown(n) for n in ("x", "s", "a", "h", "t0", "p", "k"))
H = Fraction(1, 10)
stays_on = ending("it stays past its start", says(always=[x >= a]))


@theorem
def it_stays_on_for_a_while():
    with given(h > 0, a > 0, x > 0):
        return lasts(
            [(x, 1 / x), (s, 1)],
            always=[x > 0],
            never_falls=[s >= 0, x - a >= 0],
            using=[x != 0],
            throughout=[s <= h],
        )


@theorem
def it_gets_through_a_while():
    with given(h > 0, a > 0, k * a >= 1, p >= a, x > 0):
        return lasts_for(
            h, [(x, 1 / x), (s, 1)], clock=s, box=[(x, a, p + h * k)],
            always=[x > 0], never_falls=[x - a >= 0, p + s * k - x >= 0], using=[x != 0],
            at_end=[x >= a, x <= p + h * k],
            example=[x == 1, s == 0, a == 1, p == 1, k == 1, h == 1],
        )


@theorem
def it_stays_on():
    with given(a > 0, x > 0):
        return lasts([(x, 1 / x)], always=[x > 0], never_falls=[x - a >= 0], using=[x != 0])


@theorem
def one_look_tells():
    with given(a > 0, k * a >= 1, x > 0):
        return tells(
            [(x, 1 / x)],
            start=[x == a],
            endings=[stays_on],
            begins=[(t0, 0), (p, a)],
            keeps=[t0 >= 0, p >= a],
            counts_down=2 * H - t0,
            by=H,
            place=[x >= a, x <= p],
            so_far=[x >= a],
            tau=t0,
            method=asks(
                t0 >= H,
                answers(stays_on, [it_stays_on], later=True),
                moves_on(
                    [(t0, t0 + H), (p, p + H * k)],
                    by=H,
                    because=[
                        it_stays_on_for_a_while.where([(h, H)]),
                        it_gets_through_a_while.where([(h, H)]),
                    ],
                ),
            ),
        )
"""


def test_a_method_follows_a_motion_whose_rate_divides() -> None:
    """x' = 1 / x: the step theorems speak of the same one over x as the method's motion."""
    data = written(ran(PUSHED))
    assert said(data, "one_look_tells")[-1] == "from the start on: x - a >= 0"
    _, _, method = method_of(data)
    link = method["tree"]["no"]["stays"]
    there = data["statements"][link["statement"]]
    inverse = [n for n, one in enumerate(there["atoms"]) if "inverse" in one]
    assert inverse and all(link["into"][n] is not None for n in inverse)


def _clock_in_a_rate(told: dict[str, Any]) -> None:
    x, s = atom(told, "x"), atom(told, "s")
    told["rates"] = [
        [n, [["-1", [[x, 1], [s, 1]]]] if n == x else rate] for n, rate in told["rates"]
    ]


def _start_kind(told: dict[str, Any]) -> None:
    told["start"][1][0] = "=="


def _no_lasting(told: dict[str, Any]) -> None:
    told["start"] = told["start"][:1]
    told["construction"] = [one for one in told["construction"] if one[0] != "start" or one[1] == 0]


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (_clock_in_a_rate, "a clock is in no other rate"),
        (
            lambda told: told.update(until=plain(atom(told, "x"))),
            "how long it lasts is made of fixed unknowns",
        ),
        (_start_kind, "only > and >= can last"),
        (_no_lasting, "say what lasts, beside the clock"),
        (lambda told: told.update(clock=atom(told, "a")), "the clock has a rate"),
        (lambda told: told["box"][0].pop(), "a box gives an unknown and its two ends"),
    ],
)
def test_the_second_checker_refuses_what_lasts_for_a_time_wrongly(
    follows: dict[str, Any], change: Any, message: str
) -> None:
    data, told = lasting(follows)
    change(told)
    assert why(data) == message


def test_the_second_checker_refuses_a_step_that_lasts_for_another_time(
    follows: dict[str, Any],
) -> None:
    data, _, method = method_of(follows)
    there = data["statements"][step_of(method)["arrives"]["statement"]]
    step_of(method)["arrives"]["into"][atom(there, "h")] = [["1/5", []]]
    assert why(data) == "it lasts for another time"


def test_the_second_checker_refuses_a_step_number_made_of_what_moves(
    follows: dict[str, Any],
) -> None:
    data, told, method = method_of(follows)
    there = data["statements"][step_of(method)["stays"]["statement"]]
    step_of(method)["stays"]["into"][atom(there, "h")] = plain(atom(told, "x"))
    assert why(data) == "what does not move there is made of the numbers of the method"


def test_the_second_checker_refuses_an_answer_neither_from_the_start_nor_later(
    follows: dict[str, Any],
) -> None:
    data, _, method = method_of(follows)
    method["tree"]["yes"]["later"] = 1
    assert why(data) == "an answer is neither from the start nor from later"


def test_the_second_checker_asks_for_the_time_of_a_method_that_moves_on(
    follows: dict[str, Any],
) -> None:
    data, _, method = method_of(follows)
    method["tau"] = None
    assert why(data) == "a method that moves on says which of its numbers is its time"


# --- With whole numbers, fields, premises, and `goes` (the integration branch) -------------------


def _move_on(node: Any) -> Any:
    """The first step of a method that moves on."""
    if isinstance(node, dict):
        if "move_on" in node:
            return node
        found = [_move_on(one) for one in node.values()]
    elif isinstance(node, list):
        found = [_move_on(one) for one in node]
    else:
        return None
    return next((one for one in found if one is not None), None)


def _with_a_whole_number_there(value: Any) -> dict[str, Any]:
    """The file of `FOLLOWS`, with a whole number k in the `lasts` that a step stays by, and one m
    in the method, which is no number of the method: m is in nothing that the method says. The
    step puts `value(m)` in for k."""
    data = written(ran(DECAY + FOLLOWS))
    names = {one["name"]: one["shows"][-1] for one in data["theorems"]}
    stays = data["statements"][names["it_stays_up_for_a_while"]]
    told = data["statements"][names["it"]]
    size = len(told["atoms"])

    def pad(node: Any) -> None:
        """Each proof that puts formulas in for the method's own atoms gets an entry for m."""
        if isinstance(node, dict):
            into = node.get("into")
            if isinstance(into, list) and len(into) == size and "statement" not in node:
                into.append(None)
            for one in node.values():
                pad(one)
        elif isinstance(node, list):
            for one in node:
                pad(one)

    pad(told)
    stays["atoms"].append({"whole": "k"})
    told["atoms"].append({"whole": "m"})
    _move_on(told["method"])["stays"]["into"].append(value(size))
    return data


def test_a_whole_number_there_is_made_of_the_numbers_of_the_method() -> None:
    """m may be another whole number at each moment, so the step would use the `lasts` for a k
    that jumps. A whole number of the step theorem is a number that never changes there."""
    data = _with_a_whole_number_there(lambda m: [["1", [[m, 1]]]])
    assert why(data) == "what does not move there is made of the numbers of the method"
    fixed = _with_a_whole_number_there(lambda m: [["3", []]])
    assert certificates.check(fixed).problems == []


def test_lasts_for_takes_no_whole_number_and_no_field() -> None:
    timed = """
x, s, a, h, y = (unknown(name) for name in ("x", "s", "a", "h", "y"))
k = unknown("k", whole=True)
F = field("F", "1", of=[y], order=1)


@theorem
def it_gets_through_a_while():
    with given(h > 0, a > 0, k > 0):
        return lasts_for(
            h,
            [(x, RATE), (s, 1)],
            clock=s,
            box=[(x, 0, a)],
            always=[x > 0],
            never_falls=[a - x >= 0],
            at_end=[x > 0, x <= a],
        )
"""
    assert problem(timed.replace("RATE", "-k * x")) == (
        "the rates of `lasts_for` are made of unknowns, roots, one over, e, logs, and waves only, "
        "and not of k"
    )
    assert problem(timed.replace("RATE", "-x * (1 + F(x)**2)")) == (
        "a field is not taken in a motion under the rule 'lasts_for' yet; only lasts, happens, "
        "hits, eventually, joined, tells, goes take one"
    )


WITH_A_PREMISE = """
y, eps = unknown("y"), unknown("eps")
F = field("F", "1", of=[y], order=1)


@theorem
def it_stays_up_for_a_while_with_a_push():
    with given(h > 0, eps > 0):
        with everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)]):
            return lasts(timed, always=[x > 0], never_falls=[s >= 0], throughout=[s <= h])
"""


def test_a_step_that_moves_on_takes_no_premise_at_every_point() -> None:
    """The premise of the theorem that the step stays by would have to be one here too, as for a
    link of `joined`, and nothing asks that yet."""
    pushed = FOLLOWS.replace(
        "it_stays_up_for_a_while.where", "it_stays_up_for_a_while_with_a_push.where"
    )
    assert problem(DECAY + WITH_A_PREMISE + pushed) == (
        "theorem 'it_stays_up_for_a_while_with_a_push' has a field in its rates, or takes for true "
        "what holds at every point, and a step that moves on takes neither yet"
    )
    data = written(ran(DECAY + WITH_A_PREMISE + FOLLOWS))
    names = {one["name"]: one["shows"][-1] for one in data["theorems"]}
    told = data["statements"][names["it"]]
    _move_on(told["method"])["stays"]["statement"] = names["it_stays_up_for_a_while_with_a_push"]
    assert why(data) == (
        "a step that moves on takes no field in the rates there, and no premise at every point, yet"
    )


SLIDE = """
x, w, a, R = unknown("x"), unknown("w"), unknown("a"), unknown("R")
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])


@theorem
def it_stays_behind():
    with given(w <= 0):
        return lasts(slide, always=[], never_falls=[x <= R])


@theorem
def when_it_stays():
    with given(w <= 0):
        return goes(slide, [x == a], [stays], by=answers(stays, [it_stays_behind], some=[(R, a)]))
"""


def test_a_way_of_goes_is_shown_from_the_start() -> None:
    """Only a method has a place to be shown from."""
    later = SLIDE.replace("some=[(R, a)])", "some=[(R, a)], later=True)")
    assert problem(later) == (
        "a way of `goes` is shown of every motion from the start: `later` is for a method that "
        "follows the motion"
    )
    data = written(ran(SLIDE))
    [entry] = [one for one in data["theorems"] if one["name"] == "when_it_stays"]
    data["statements"][entry["shows"][-1]]["by"]["later"] = True
    assert why(data) == "an answer has a field that is not read"


# --- From later, and the first moment of something (integration review 2, B1) -------------------

LATE = """
x, w, s, a, h, t0 = (unknown(n) for n in ("x", "w", "s", "a", "h", "t0"))
moving = [(x, 1), (w, 1)]
timed = [*moving, (s, 1)]
H = 1
late = ending("it is late", ENDING)


@theorem
def it_moves_for_a_while():
    with given(h > 0):
        return lasts(timed, always=[], never_falls=[s >= 0], throughout=[s <= h]WHEN)


@theorem
def it_gets_there():
    with given(h > 0):
        return lasts_for(
            h,
            timed,
            clock=s,
            box=[(x, a - 1, a - 1 + h), (w, a - 2, a - 2 + h)],
            never_falls=[
                s >= 0,
                x - s - a + 1 >= 0,
                a - 1 + s - x >= 0,
                w - s - a + 2 >= 0,
                a - 2 + s - w >= 0,
            ],
            at_end=[x - a + 1 - h >= 0, a - 1 + h - x >= 0, w - a + 2 - h >= 0, a - 2 + h - w >= 0],
        )


@theorem
def it_stays_late():
    return lasts(moving, always=[], never_falls=[x - 2 >= 0, w - 1 >= 0])


@theorem
def it():
    return tells(
        moving,
        start=[x == -1, w == -2],
        endings=[late],
        begins=[(t0, 0)],
        keeps=[t0 >= 0],
        counts_down=4 - t0,
        by=H,
        place=[x - t0 + 1 >= 0, t0 - 1 - x >= 0, w - t0 + 2 >= 0, t0 - 2 - w >= 0],
        SO_FARtau=t0,
        method=asks(
            t0 >= 3,
            answers(late, [it_stays_late], later=True),
            moves_on(
                [(t0, t0 + H)],
                by=H,
                because=[
                    it_moves_for_a_while.where([(h, H)]),
                    it_gets_there.where([(h, H), (a, t0)]),
                ],
            ),
        ),
    )
"""

FIRST_LATE = (
    LATE.replace("ENDING", "says(once=[x - 2 >= 0], first=-x * w >= 0)")
    .replace("WHEN", "")
    .replace("SO_FAR", "")
)


def test_an_answer_from_later_says_no_first_moment(monkeypatch: pytest.MonkeyPatch) -> None:
    """x = t - 1 and w = t - 2. The first moment of -x w >= 0 is t = 1, where x - 2 = -2, but
    from the method's moment, t = 3, the first one after it has x >= 2. The file is the one that
    the prover wrote before it asked this."""
    assert problem(FIRST_LATE) == (
        "for the answer 'it is late', an answer from later says no first moment of something, so "
        "far: it would be the first after the method's moment, and one may have come before it. "
        "Show it from the start"
    )
    from totum.motions import method_proofs

    monkeypatch.setattr(method_proofs, "_ask_from_later", lambda *_: None)
    data = _the_file(ran(FIRST_LATE))
    monkeypatch.undo()
    assert why(data) == "an answer from later says no first moment of something, so far"


SO_LATE = (
    LATE.replace("ENDING", "says(so=[x - 2 >= 0], when=[w + 2 >= 0])")
    .replace("WHEN", "")
    .replace("SO_FAR", "")
)


def test_an_answer_from_later_says_nothing_at_the_moments_of_when_alone(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """x = t - 1 and w = t - 2, so w + 2 >= 0 at every moment, and x - 2 >= 0 fails at the start.
    From the method's moment, t = 3, x >= 2 lasts, but nothing shows it of the moments before.
    The file is the one that the prover wrote before it asked this."""
    assert problem(SO_LATE) == (
        "for the answer 'it is late', an answer from later says nothing at the moments of `when` "
        "alone, so far: it would be shown from the method's moment on, and not of the moments "
        "before. Show it from the start"
    )
    from totum.motions import method_proofs

    monkeypatch.setattr(method_proofs, "_ask_from_later", lambda *_: None)
    data = _the_file(ran(SO_LATE))
    monkeypatch.undo()
    # It says nothing from the start on but at the moments of `when`, so it needs no proof before.
    tree = statement(data, "tells")["method"]["tree"]
    [part] = tree["yes"]["says"]
    part["before"] = []
    assert why(data) == "an answer from later says nothing at the moments of `when` alone, so far"


def _the_file(result: Result) -> dict[str, Any]:
    """The proofs that the prover wrote, which the second checker may refuse."""
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    return data


# --- A step by a `lasts` whose claims hold only `when` (integration review 2, B3) ---------------

AHEAD = (
    LATE.replace('late = ending("it is late", ENDING)', 'late = ending("it stays ahead", ENDING)')
    .replace("ENDING", "says(always=[x * w >= 0])")
    .replace("WHEN", ", so=[x * w >= 0], when=[x * w >= 0]")
    .replace("SO_FAR", "so_far=[x * w >= 0], ")
)


def test_a_step_takes_only_what_its_lasts_says_at_every_moment(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The `lasts` of the step says x w >= 0 only at the moments at which x w >= 0, which says
    nothing. Taken at every moment, it kept `so_far` across each step, and the words said x w >= 0
    from the start on, which is -1/4 at t = 3/2."""
    assert problem(AHEAD) == (
        "cannot show 'x w >= 0' here, and it is so far, while it moves on after the step; it fails "
        "for x = 1/1000, w = -1/5, s = 0, t0 = 0"
    )
    from totum.motions import method_proofs

    monkeypatch.setattr(method_proofs, "_at_every_moment", lambda shown: shown.always)
    data = _the_file(ran(AHEAD))
    monkeypatch.undo()
    assert why(data) == "a proof assumes what it may not"


# --- A start whose value nothing shows (a review of the combined pull request). ---

OX, OA, OT, OINV = 0, 1, 2, 3
START = [["1", [[OX, 1]]], ["-1", [[OINV, 1]]]]  # x - 1/a


def one_over(given: bool, placed: list[Any]) -> dict[str, Any]:
    """A method for x' = x from x = 1 / a, written by hand, as the prover writes no such start."""
    statement = {
        "rule": "tells",
        "atoms": [{"name": "x"}, {"name": "a"}, {"name": "t0"}, {"inverse": [["1", [[OA, 1]]]]}],
        "rates": [[OX, [["1", [[OX, 1]]]]]],
        "fixed": [OA],
        "given": [["!=", [["1", [[OA, 1]]]]]] if given else [],
        "start": [["==", START]],
        "witness": [[OA, "1"]] if given else [],
        "construction": [
            *([["given", 0, [["normalized", [["1", [[OA, 1]]]]]]]] if given else []),
            ["start", 0, [["normalized", START]]],
        ],
        "endings": [
            {
                "name": "it starts at one over a",
                "some": [],
                "says": [{"each": [], "goal": [["==", START]], "always": []}],
            }
        ],
        "method": {
            "starts": [[OT, []]],
            "value": [],
            "keeps": [],
            "first": [],
            "count": None,
            "sure": [],
            "place": [["==", START]],
            "so_far": [],
            "tau": OT,
            "placed": [
                {
                    "into": [[["1", [[OX, 1]]]], [["1", [[OA, 1]]]], None, [["1", [[OINV, 1]]]]],
                    "steps": placed,
                }
            ],
            "tree": {
                "say": 0,
                "some": [],
                "value": [],
                "later": True,
                "says": [
                    {
                        "at_once": True,
                        "links": [],
                        "limits": [],
                        "proofs": [[["given", "==", START, True]]],
                    }
                ],
            },
        },
    }
    return {"format": 2, "statements": [statement], "theorems": [{"name": "it", "shows": [0]}]}


def test_the_second_checker_takes_the_start_for_true_only_once_it_has_a_value() -> None:
    """Else the place, shown of the start, gives 1 / a a value at a = 0, and proofs about the
    method's numbers take the place for true: a method could then divide by zero there."""
    honest = [
        ["given", "!=", [["1", [[OA, 1]]]], True],
        ["exists", OINV, 0],
        ["given", "==", START, False],
    ]
    assert certificates.check(one_over(True, honest)).problems == []
    assert why(one_over(False, [["given", "==", START, True]])) == "a proof assumes what it may not"
    assert why(one_over(True, [["given", "==", START, True]])) == "a proof assumes what it may not"
    assert (
        why(one_over(False, [["given", "==", START, False]])) == "what is given may have no value"
    )


@pytest.mark.parametrize(
    ("field", "value", "message"),
    [
        ("place", {"x": 1}, "`place` is a list of claims"),
        ("so_far", [[">", [], 1]], "a claim of `so_far` is a kind and a formula"),
        ("placed", "none", "`placed` is a list of proofs"),
        ("placed", [7], "a proof is not written as its fields"),
    ],
)
def test_the_second_checker_refuses_where_a_method_is_written_wrongly(
    field: str, value: Any, message: str
) -> None:
    honest = [
        ["given", "!=", [["1", [[OA, 1]]]], True],
        ["exists", OINV, 0],
        ["given", "==", START, False],
    ]
    data = one_over(True, honest)
    data["statements"][0]["method"][field] = value
    assert why(data) == message


# --- The same start in a tangent, and inside same_for_all (the review's two other routes). ---

TX, TA, TT, TINV, TDX = 0, 1, 2, 3, 4
DIRECTION = [["1", [[TINV, 1]]]]  # 1/a
D_START = [["1", [[TDX, 1]]], ["-1", [[TINV, 1]]]]  # dx - 1/a
X_START = [["1", [[TX, 1]]], ["-1", []]]  # x - 1


def along_one_over(given: bool, placed: list[Any]) -> dict[str, Any]:
    """A method for x' = x with a tangent dx in its start along 1 / a, written by hand.

    `_check_tangent` asks that the direction is made of fixed numbers, and not that it has a
    value: where it has none, no motion starts, and a joined says nothing there. A method has to
    stop there too, so its place is shown as for any start (`_where_it_is`).
    """
    statement = {
        "rule": "tells",
        "atoms": [
            {"name": "x"},
            {"name": "a"},
            {"name": "t0"},
            {"inverse": [["1", [[TA, 1]]]]},
            {"name": "dx"},
        ],
        "rates": [[TX, [["1", [[TX, 1]]]]], [TDX, [["1", [[TDX, 1]]]]]],
        "fixed": [TA],
        "tangent": [[TX, TDX, DIRECTION]],
        "given": [["!=", [["1", [[TA, 1]]]]]] if given else [],
        "start": [["==", X_START], ["==", D_START]],
        "witness": [[TA, "1"]] if given else [],
        "endings": [
            {
                "name": "its derivative starts at one over a",
                "some": [],
                "says": [{"each": [], "goal": [["==", D_START]], "always": []}],
            }
        ],
        "method": {
            "starts": [[TT, []]],
            "value": [],
            "keeps": [],
            "first": [],
            "count": None,
            "sure": [],
            "place": [["==", D_START]],
            "so_far": [],
            "tau": TT,
            "placed": [
                {
                    "into": [
                        [["1", [[TX, 1]]]],
                        [["1", [[TA, 1]]]],
                        None,
                        DIRECTION,
                        [["1", [[TDX, 1]]]],
                    ],
                    "steps": placed,
                }
            ],
            "tree": {
                "say": 0,
                "some": [],
                "value": [],
                "later": True,
                "says": [
                    {
                        "at_once": True,
                        "links": [],
                        "limits": [],
                        "proofs": [[["given", "==", D_START, True]]],
                    }
                ],
            },
        },
    }
    return add_normalized_construction(
        {"format": 2, "statements": [statement], "theorems": [{"name": "it", "shows": [0]}]}
    )


def test_a_tangent_start_along_one_over_a_is_taken_only_once_it_has_a_value() -> None:
    honest = [
        ["given", "!=", [["1", [[TA, 1]]]], True],
        ["exists", TINV, 0],
        ["given", "==", D_START, False],
    ]
    assert certificates.check(along_one_over(True, honest)).problems == []
    whole = [["given", "==", D_START, True]]
    assert why(along_one_over(False, whole)) == "a proof assumes what it may not"
    assert why(along_one_over(True, whole)) == "a proof assumes what it may not"
    taken = [["given", "==", D_START, False]]
    assert why(along_one_over(False, taken)) == "what is given may have no value"


SX, SK, ST, SINV, SC = 0, 1, 2, 3, 4
K_START = [["1", [[SX, 1]]], ["-1", [[SINV, 1]]]]  # x - 1/k
C_IS = [["1", [[SC, 1]]], ["-1", [[SK, 1]]], ["-1", []]]  # C - k - 1


def numbers_around(given: bool, placed: list[Any]) -> dict[str, Any]:
    """Numbers the same for all of a method from x = 1 / k, with k in the list, written by hand."""
    inner = {
        "rule": "tells",
        "rates": [[SX, [["1", [[SX, 1]]]]]],
        "fixed": [SK, SC],
        "given": [*([["!=", [["1", [[SK, 1]]]]]] if given else []), ["==", C_IS]],
        "start": [["==", K_START]],
        "witness": [[SK, "1"]],
        "endings": [
            {
                "name": "it starts at one over k",
                "some": [],
                "says": [{"each": [], "goal": [["==", K_START], ["==", C_IS]], "always": []}],
            }
        ],
        "method": {
            "starts": [[ST, []]],
            "value": [],
            "keeps": [],
            "first": [],
            "count": None,
            "sure": [],
            "place": [["==", K_START]],
            "so_far": [],
            "tau": ST,
            "placed": [
                {
                    "into": [
                        [["1", [[SX, 1]]]],
                        [["1", [[SK, 1]]]],
                        None,
                        [["1", [[SINV, 1]]]],
                        [["1", [[SC, 1]]]],
                    ],
                    "steps": placed,
                }
            ],
            "tree": {
                "say": 0,
                "some": [],
                "value": [],
                "later": True,
                "says": [
                    {
                        "at_once": True,
                        "links": [],
                        "limits": [],
                        "proofs": [[["given", "==", K_START, True]], [["given", "==", C_IS, True]]],
                    }
                ],
            },
        },
    }
    add_normalized_construction({"statements": [inner]})
    outer = {
        "rule": "same_for_all",
        "atoms": [
            {"name": "x"},
            {"name": "k"},
            {"name": "t0"},
            {"inverse": [["1", [[SK, 1]]]]},
            {"name": "C"},
        ],
        "chosen": [[SC, [SK]]],
        "choice": [[[["1", [[SK, 1]]], ["1", []]], 1 if given else 0]],
        "defined": [[]],
        "claimed": [],
        "inner": inner,
    }
    return add_normalized_construction(
        {"format": 2, "statements": [outer], "theorems": [{"name": "it", "shows": [0]}]}
    )


def test_a_method_inside_same_for_all_takes_its_start_only_once_it_has_a_value() -> None:
    """The statement inside is checked by its own rule, so `_where_it_is` asks the same there."""
    honest = [
        ["given", "!=", [["1", [[SK, 1]]]], True],
        ["exists", SINV, 0],
        ["given", "==", K_START, False],
    ]
    assert certificates.check(numbers_around(True, honest)).problems == []
    whole = [["given", "==", K_START, True]]
    assert why(numbers_around(False, whole)) == "a proof assumes what it may not"
    assert why(numbers_around(True, whole)) == "a proof assumes what it may not"
