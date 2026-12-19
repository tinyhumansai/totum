"""One motion from an exact start, followed in boxes that the checker works out again."""

import copy
import json
import math
import random
from fractions import Fraction
from textwrap import dedent, indent
from typing import Any

import pytest

from totum import ChemError, certificates, cos, enclosure, sin, unknown
from totum.checker import Result, check
from totum.witness import Book

x, v = unknown("x"), unknown("v")
HEAD = """
from totum import *
x, v, a = unknown("x"), unknown("v"), unknown("a")
SPRING = [(x, v), (v, -x)]
"""
COS_1 = math.cos(1)
SIN_1 = math.sin(1)
SPRING_CLAIMS = (
    'goal=[x > exact("0.5402"), x < exact("0.5404"), v < -exact("0.8414"), v > -exact("0.8416")], '
    "always=[x > 0, x < 2]"
)


def ran(claim: str, more: str = "", *, given: str = "") -> Result:
    body = f"return {claim}\n"
    if given:
        body = f"with given({given}):\n" + indent(body, "    ")
    program = dedent(HEAD) + dedent(more) + "\n@theorem\ndef it():\n" + indent(body, "    ")
    return check(program, "flow.totum.py")


def problem(claim: str, more: str = "") -> str:
    [found] = ran(claim, more).problems
    return found.message


def spring(extra: str = "") -> str:
    return f"encloses(SPRING, start=[x == 1, v == 0], time=1, steps=100, {SPRING_CLAIMS}{extra})"


def written(result: Result) -> dict[str, Any]:
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    return data


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def accepted(data: dict[str, Any]) -> bool:
    return not certificates.check(data).problems


@pytest.fixture(scope="module")
def spring_data() -> dict[str, Any]:
    return written(ran(spring()))


def statement(data: dict[str, Any]) -> dict[str, Any]:
    [one] = data["statements"]
    assert one["rule"] == "encloses"
    return one  # type: ignore[no-any-return]


# --- What is shown is so. ---


def test_a_spring_is_enclosed_to_three_digits() -> None:
    """cos 1 = 0.54030..., and -sin 1 = -0.84147..., which the boxes hold from an exact start."""
    assert ran(spring()).ok


def test_the_certificate_is_read_back_by_the_second_checker(spring_data: dict[str, Any]) -> None:
    checked = certificates.check(spring_data)
    assert not checked.problems
    [(_, [lines])] = checked.theorems
    assert "there is one motion from the start, and it goes on for the time 1" in lines
    assert any(line.startswith("so, at the moment 1:") for line in lines)
    assert any(line.startswith("so, at every moment up to 1:") for line in lines)


def test_a_motion_that_climbs_is_followed_in_many_steps() -> None:
    """x' = x^2 from 1 is 1 / (1 - t): 10 at 0.9. A box that shows it is of many short steps."""
    claim = 'encloses([(x, x**2)], start=[x == 1], time=exact("0.9"), goal=[x > 9, x < 11])'
    result = ran(claim)
    assert result.ok, result.problems
    assert len(statement(written(result))["steps"]) > 20


def test_an_unknown_without_a_rate_begins_at_a_number_and_stays() -> None:
    """x' = a x from 1 with a = -1 falls to 0.3678... after one unit."""
    claim = (
        "encloses([(x, a * x)], start=[x == 1, a == -1], time=1, steps=16, "
        'goal=[x > exact("0.36"), x < exact("0.38")], always=[a >= -1, a <= -1, x > 0])'
    )
    result = ran(claim)
    assert result.ok, result.problems
    assert "a never changes" in certificates.check(written(result)).theorems[0][1][0]


def test_a_bounded_fixed_parameter_is_checked_at_its_exact_start() -> None:
    """A fixed margin may have a bound, provided its exact starting value meets it."""
    result = ran(
        "encloses([(x, 0)], start=[x == 1, margin == exact('1/2')], time=1, goal=[x > margin])",
        'margin = unknown("margin", above=0)',
    )
    assert result.ok, result.problems
    data = written(result)
    assert accepted(data)

    forged = copy.deepcopy(data)
    one = statement(forged)
    margin = next(i for i, atom in enumerate(one["atoms"]) if atom.get("name") == "margin")
    start = next(
        entry for entry in one["start"] if any(powers == [[margin, 1]] for _, powers in entry[1])
    )
    start[1] = [["1", [[margin, 1]]]]
    assert "fixed start is not above its bound" in why(forged)


def test_a_claim_may_be_about_a_formula() -> None:
    """The energy x^2 + v^2 of the spring is 1, and the boxes show it between 0.2 and 2."""
    claim = (
        "encloses(SPRING, start=[x == 1, v == 0], time=1, steps=16, "
        "always=[x**2 + v**2 > exact('0.2'), x**2 + v**2 < 2])"
    )
    assert ran(claim).ok


def test_enclosure_gives_claims_that_hold_the_motion() -> None:
    found = enclosure([(x, v), (v, -x)], start=[x == 1, v == 0], time=1, of=[x, v], steps=100)
    # Each pair is `of - low >= 0` and `high - of >= 0`.
    lows = [-claim.of.top[()] for claim in found[0::2]]
    highs = [claim.of.top[()] for claim in found[1::2]]
    assert float(lows[0]) < COS_1 < float(highs[0])
    assert float(lows[1]) < -SIN_1 < float(highs[1])
    assert float(highs[0] - lows[0]) < 1e-3


def test_what_enclosure_gives_is_shown_by_encloses() -> None:
    found = enclosure([(x, v), (v, -x)], start=[x == 1, v == 0], time=1, of=[x], steps=100)
    low, high = -found[0].of.top[()], found[1].of.top[()]
    # The same boxes show what they were found to say, which `exact` reads back.
    claim = (
        "encloses(SPRING, start=[x == 1, v == 0], time=1, steps=100, "
        f"goal=[x > exact('{low}'), x < exact('{high}')])"
    )
    assert ran(claim).ok


# --- What is refused. ---


def test_a_true_claim_that_is_finer_than_the_boxes_is_refused() -> None:
    claim = (
        "encloses(SPRING, start=[x == 1, v == 0], time=1, steps=100, "
        'goal=[x > exact("0.54030"), x < exact("0.54031")])'
    )
    assert "not closely enough" in problem(claim)


def test_a_false_claim_is_refused() -> None:
    assert "not closely enough" in problem(spring().replace("0.5404", "0.54"))
    assert "not closely enough" in problem(spring().replace("x > 0, x < 2", "x > 1, x < 2"))


def test_a_claim_that_is_false_only_between_the_ends_is_refused() -> None:
    """The place is 0.5403 at the end, but x < 0.9 is false in the middle, where x is 1."""
    assert "not closely enough" in problem(
        spring().replace("x > 0, x < 2", "x > 0, x < exact('0.9')")
    )


def test_a_motion_that_leaves_for_ever_in_the_time_is_refused() -> None:
    """x' = x^2 from 1 is 1 / (1 - t), which is no number at 1."""
    claim = "encloses([(x, x**2)], start=[x == 1], time=2, goal=[x > 5])"
    assert "no step could be followed" in problem(claim)
    claim = "encloses([(x, x**2)], start=[x == 1], time=1, goal=[x > 5])"
    assert "no step could be followed" in problem(claim)


def test_the_start_has_to_be_an_exact_number_for_each_unknown() -> None:
    assert "say where v starts" in problem("encloses(SPRING, start=[x == 1], time=1)")
    assert "begins at two numbers" in problem(
        "encloses(SPRING, start=[x == 1, x == 1, v == 0], time=1)"
    )
    assert "as in x == 1" in problem("encloses(SPRING, start=[x >= 1, x <= 2, v == 0], time=1)")
    assert "as in x == 1" in problem("encloses(SPRING, start=[x == a, v == 0], time=1)")
    assert "say where a starts" in problem("encloses([(x, a * x)], start=[x == 1], time=1)")


def test_a_root_in_a_rate_is_refused() -> None:
    assert "polynomial" in problem("encloses([(x, sqrt(1 + x**2))], start=[x == 1], time=1)")


def test_a_goal_takes_only_bounds() -> None:
    assert "takes claims with" in problem(spring().replace("x > 0, x < 2", "x == 1"))
    assert "takes claims with" in problem(spring().replace("x > 0, x < 2", "x != 1"))


def test_the_time_has_to_be_above_zero() -> None:
    assert "exact time above zero" in problem("encloses(SPRING, start=[x == 1, v == 0], time=0)")
    assert "whole number" in problem("encloses(SPRING, start=[x == 1, v == 0], time=1, steps=0)")


def test_encloses_a_motion_with_exponential_rates() -> None:
    # x' = exp(x), x(0) = 0 has x(t) = -log(1 - t).
    claim = (
        "encloses([(x, exp(x))], start=[x == 0], time=exact('1/2'), steps=16, "
        "goal=[x > exact('0.69'), x < exact('0.70')], always=[x > -exact('0.01')])"
    )
    data = written(ran(claim))
    assert accepted(data)
    first = statement(data)["steps"][0]["end"]
    first[0][1] = first[0][0]
    assert "an end is too narrow" in why(data)


@pytest.mark.parametrize(
    ("rate", "start", "low", "high"),
    [
        ("log(x)", "2", "2.3", "2.5"),
        ("1 / x", "1", "1.4", "1.42"),
        ("1 / x", "-1", "-1.42", "-1.4"),
    ],
)
def test_encloses_a_motion_with_a_logarithm_or_division(
    rate: str, start: str, low: str, high: str
) -> None:
    claim = (
        f"encloses([(x, {rate})], start=[x == {start}], time=exact('1/2'), steps=16, "
        f"goal=[x > exact('{low}'), x < exact('{high}')])"
    )
    sign = "<" if start == "-1" else ">"
    data = written(ran(claim, given=f"x {sign} 0"))
    assert accepted(data)
    statement(data)["steps"][0]["box"][0] = ["-3", "3"]
    reason = (
        "a log argument may be zero or negative"
        if rate.startswith("log")
        else "a denominator may be zero"
    )
    assert reason in why(data)


@pytest.mark.parametrize("rate", ["exp(v / v)", "1 / (1 / v)"])
def test_encloses_checks_division_hidden_by_simplification(rate: str) -> None:
    call = f"encloses([(x, {rate}), (v, -1)], start=[x == 0, v == 1], time={{}})"
    data = written(ran(call.format("exact('1/2')"), given="v > 0"))
    assert accepted(data)
    result = ran(call.format("2"), given="v > 0")
    assert [found.message for found in result.problems] == [
        "no step could be followed: a denominator may be zero. Ask for a shorter time"
    ]


def test_a_fixed_divisor_that_cancels_needs_an_exact_start() -> None:
    claim = "encloses([(x, exp(v / v))], start=[x == 0], time=1)"
    [found] = ran(claim, given="v > 0").problems
    assert "say where v starts" in found.message
    with_start = claim.replace("x == 0", "x == 0, v == 1")
    assert accepted(written(ran(with_start, given="v > 0")))


@pytest.mark.parametrize(
    ("claim", "reason"),
    [
        (
            "encloses([(x, -1)], start=[x == x / x], time=2)",
            "`start` says where each unknown begins",
        ),
        (
            "encloses([(x, -1)], start=[x == 1], time=2, goal=[x / x > 0])",
            "`goal` takes polynomials",
        ),
        (
            "encloses([(x, -1)], start=[x == 1], time=2, always=[x / x > 0])",
            "`always` takes polynomials",
        ),
        (
            "enclosure([(x, -1)], start=[x == 1], time=2, of=[x / x])",
            "`of` takes polynomials",
        ),
    ],
)
def test_only_rates_allow_division_that_cancels_in_an_enclosure(claim: str, reason: str) -> None:
    [found] = ran(claim, given="x > 0").problems
    assert reason in found.message


def test_enclosure_suggests_bounds_for_exponential_rates() -> None:
    more = """
    R = [(x, exp(a)), (a, 1)]
    START = [x == 0, a == 0]
    TIME = exact("1/2")
    """
    claim = "encloses(R, START, TIME, goal=enclosure(R, START, TIME, of=[x]))"
    assert accepted(written(ran(claim, more)))


def test_an_enclosure_supplies_its_goal_to_a_later_joined_link() -> None:
    more = """
    R = [(x, 1)]
    @theorem
    def boxed():
        return encloses(
            R, start=[x == 1], time=1, steps=16, goal=[x > exact("1.9")], always=[x < exact("2.1")]
        )
    @theorem
    def reaches_three():
        return happens(x >= 3, R, counts_down=3 - x, by=1)
    @theorem
    def after_the_box():
        return joined([reaches_three], R, once=[x >= 3], start=[x > exact("1.9")], example=[x == 2])
    """
    result = ran("joined([boxed, after_the_box], R, once=[x >= 3], start=[x == 1])", more)
    assert result.ok, result.problems
    data = written(result)
    assert accepted(data)


def test_enclosure_always_is_not_assumed_after_its_end() -> None:
    more = """
    R = [(x, 1)]
    @theorem
    def boxed():
        return encloses(R, start=[x == 1], time=1, steps=16, always=[x < exact("2.1")])
    """
    result = ran("joined([boxed], R, always=[x < exact('2.1')], start=[x == 1])", more)
    assert not result.ok
    assert "cannot show" in result.problems[0].message

    endpoint = ran("joined([boxed], R, once=[x < exact('2.1')], start=[x == 1])", more)
    assert endpoint.ok, endpoint.problems
    forged = written(endpoint)
    joined_statement = next(one for one in forged["statements"] if one["rule"] == "joined")
    joined_statement["always"] = [forged["statements"][0]["always"][0]]
    joined_statement["goal"].pop()
    assert why(forged) == "it: a proof assumes what it may not"


def test_an_enclosure_cannot_be_reused_after_a_later_transition() -> None:
    more = """
    R = [(x, 1)]
    @theorem
    def first():
        return happens(x >= 2, R, counts_down=2 - x, by=1)
    @theorem
    def boxed():
        return encloses(R, start=[x == 1], time=1, steps=16, goal=[x > exact("1.9")])
    """
    result = ran("joined([first, boxed], R, once=[x >= 2], start=[x == 1])", more)
    assert not result.ok
    assert "before any theorem that waits" in result.problems[0].message


def test_the_checker_drops_initial_facts_at_an_enclosure_endpoint() -> None:
    more = """
    R = [(x, 1)]
    @theorem
    def boxed():
        return encloses(R, start=[x == 1], time=1, goal=[x > exact("1.9")])
    """
    data = written(ran("joined([boxed], R, once=[x > exact('1.9')], start=[x == 1])", more))
    assert accepted(data)
    joined = next(one for one in data["statements"] if one["rule"] == "joined")
    [[kind, polynomial]] = joined["start"]
    joined["goal"] = [[kind, polynomial]]
    joined["proofs"] = [[["given", kind, polynomial, True]]]
    assert "a proof assumes what it may not" in why(data)


# --- The checker is not fooled. ---


def test_a_box_that_is_not_mapped_into_itself_is_refused(spring_data: dict[str, Any]) -> None:
    data = copy.deepcopy(spring_data)
    low = statement(data)["steps"][3]["box"][0][0]
    statement(data)["steps"][3]["box"][0] = [low, low]
    assert why(data) in (
        "it: a path may leave the box in a step",
        "it: a step does not begin in its box",
    )


def test_a_box_that_does_not_hold_the_start_is_refused(spring_data: dict[str, Any]) -> None:
    data = copy.deepcopy(spring_data)
    statement(data)["steps"][0]["box"][0] = ["1/2", "9/10"]
    assert "does not begin in its box" in why(data)


def test_an_end_that_is_too_narrow_is_refused(spring_data: dict[str, Any]) -> None:
    data = copy.deepcopy(spring_data)
    low, high = statement(data)["steps"][5]["end"][1]
    statement(data)["steps"][5]["end"][1] = [low, str(Fraction(high) - Fraction(1, 10**9))]
    assert "an end is too narrow" in why(data)


def test_a_time_that_is_not_the_sum_of_the_steps_is_refused(spring_data: dict[str, Any]) -> None:
    data = copy.deepcopy(spring_data)
    statement(data)["time"] = "2"
    assert "another time" in why(data)
    data = copy.deepcopy(spring_data)
    statement(data)["steps"].pop()
    assert "another time" in why(data)


def test_a_step_that_is_not_shorter_than_the_law_is_refused() -> None:
    """x' = -x from 1 is held by [0, 1] over one unit, but h L = 1, and it is not below 1."""
    atoms = [{"name": "x"}]
    one: dict[str, Any] = {
        "rule": "encloses",
        "atoms": atoms,
        "rates": [[0, [["-1", [[0, 1]]]]]],
        "fixed": [],
        "start": [["==", [["1", [[0, 1]]], ["-1", []]]]],
        "time": "1",
        "steps": [{"time": "1", "box": [["0", "1"]], "end": [["0", "1"]]}],
    }
    data = {"format": 1, "theorems": [{"name": "it", "shows": [0]}], "statements": [one]}
    assert "too long for the law" in why(data)
    # In two halves, h L is a half, and the boxes [1/2, 1] and [0, 1] hold it, to [1/4, 15/32].
    one["steps"] = [
        {"time": "1/2", "box": [["1/2", "1"]], "end": [["9/16", "5/8"]]},
        {"time": "1/2", "box": [["0", "1"]], "end": [["1/4", "15/32"]]},
    ]
    assert accepted(data), why(data)
    one["steps"][1]["end"] = [["1/4", "1/4"]]
    assert "an end is too narrow" in why(data)


def test_a_claim_that_the_boxes_do_not_show_is_refused(spring_data: dict[str, Any]) -> None:
    data = copy.deepcopy(spring_data)
    statement(data)["goal"][0] = [">", [["1", [[0, 1]]], ["-5404/10000", []]]]
    assert "not shown by the boxes" in why(data)
    data = copy.deepcopy(spring_data)
    statement(data)["always"][1] = [">", [["-1", [[0, 1]]], ["1", []]]]
    assert "not shown by the boxes" in why(data)


def test_a_claim_that_is_not_a_bound_is_refused(spring_data: dict[str, Any]) -> None:
    for kind in ("==", "!="):
        data = copy.deepcopy(spring_data)
        statement(data)["always"][0][0] = kind
        assert "is not a bound" in why(data)


def test_a_law_that_is_changed_is_refused(spring_data: dict[str, Any]) -> None:
    """Pushed out instead of pulled in, the same boxes are not a motion that stays in them."""
    data = copy.deepcopy(spring_data)
    statement(data)["rates"][1][1][0][0] = "1"
    assert not accepted(data)


def test_a_start_that_is_changed_is_refused(spring_data: dict[str, Any]) -> None:
    data = copy.deepcopy(spring_data)
    statement(data)["start"][0] = ["==", [["1", [[0, 1]]], ["-2", []]]]
    assert not accepted(data)
    data = copy.deepcopy(spring_data)
    statement(data)["start"].pop()
    assert "has no start" in why(data)
    data = copy.deepcopy(spring_data)
    statement(data)["start"][0] = [">=", statement(data)["start"][0][1]]
    assert "one number for each unknown" in why(data)


def test_numbers_are_exact_or_refused(spring_data: dict[str, Any]) -> None:
    for text in ("0.5", 0.5, "1e3", "1/0", None, "nan"):
        data = copy.deepcopy(spring_data)
        statement(data)["steps"][0]["time"] = text
        assert not accepted(data)
        data = copy.deepcopy(spring_data)
        statement(data)["steps"][1]["box"][0][0] = text
        assert not accepted(data)
        data = copy.deepcopy(spring_data)
        statement(data)["time"] = text
        assert not accepted(data)


def test_a_step_that_takes_no_time_or_goes_back_is_refused(spring_data: dict[str, Any]) -> None:
    for text in ("0", "-1/16"):
        data = copy.deepcopy(spring_data)
        statement(data)["steps"][0]["time"] = text
        assert not accepted(data)


def test_what_is_not_made_of_plain_unknowns_is_refused() -> None:
    """A root, one over something, or an unknown with a bound has no place in a box."""
    base = {
        "rule": "encloses",
        "rates": [[0, [["1", [[1, 1]]]]]],
        "fixed": [],
        "start": [["==", [["1", [[0, 1]]], ["-1", []]]]],
        "time": "1/100",
        "steps": [{"time": "1/100", "box": [["0", "2"]], "end": [["0", "2"]]}],
    }
    for atoms in ([{"name": "x"}, {"root": [["1", [[0, 1]]]]}], [{"name": "x", "above": "0"}]):
        one = {**base, "atoms": atoms}
        if len(atoms) == 1:
            one["rates"] = [[0, [["1", [[0, 1]]]]]]
        data = {"format": 1, "theorems": [{"name": "it", "shows": [0]}], "statements": [one]}
        assert not accepted(data)


def test_another_rule_has_no_time() -> None:
    data = written(check_numbers())
    statement_ = data["statements"][0]
    statement_["time"] = "1"
    assert "only what is enclosed has a time" in why(data)


def check_numbers() -> Result:
    program = dedent(HEAD) + "\n@theorem\ndef it():\n    return show(x**2 >= 0)\n"
    return check(program, "flow.totum.py")


# --- Numbers say the same. ---


def _polynomial_value(poly: list[Any], at: list[float]) -> float:
    total = 0.0
    for number, powers in poly:
        term = float(Fraction(number))
        for atom, power in powers:
            term *= at[atom] ** power
        total += term
    return total


def _path(one: dict[str, Any], seconds: Fraction) -> list[tuple[float, list[float]]]:
    """The motion in small steps of the fourth order, as floats. A guess, and not a proof."""
    start = {}
    for _, poly in one["start"]:
        number = {tuple(map(tuple, m)): Fraction(c) for c, m in poly}
        [alone] = [m for m in number if m]
        start[alone[0][0]] = -number.get((), Fraction(0)) / number[alone]
    at = [float(start[i]) for i in range(len(one["atoms"]))]
    rates = {atom: poly for atom, poly in one["rates"]}

    def slope(state: list[float]) -> list[float]:
        return [
            _polynomial_value(rates[i], state) if i in rates else 0.0 for i in range(len(state))
        ]

    count = 4000
    h = float(seconds) / count
    found = [(0.0, list(at))]
    for n in range(count):
        k1 = slope(at)
        k2 = slope([a + h / 2 * b for a, b in zip(at, k1, strict=True)])
        k3 = slope([a + h / 2 * b for a, b in zip(at, k2, strict=True)])
        k4 = slope([a + h * b for a, b in zip(at, k3, strict=True)])
        at = [
            a + h / 6 * (b + 2 * c + 2 * d + e)
            for a, b, c, d, e in zip(at, k1, k2, k3, k4, strict=True)
        ]
        found.append(((n + 1) * h, list(at)))
    return found


def _true_of(one: dict[str, Any]) -> bool:
    """Whether the claims of an accepted statement are so, along a numerical path."""
    path = _path(one, Fraction(one["time"]))
    for kind, poly in one["always"]:
        for _, at in path:
            value = _polynomial_value(poly, at)
            if value < -1e-7 or (kind == ">" and value < 1e-12 and value <= 0.0):
                return False
    for kind, poly in one["goal"]:
        value = _polynomial_value(poly, path[-1][1])
        if value < -1e-7 or (kind == ">" and value <= 0.0):
            return False
    return True


def _mutate(data: dict[str, Any], random_: random.Random) -> dict[str, Any]:
    """Change one number in a statement, a little or a lot."""
    found = copy.deepcopy(data)
    one = statement(found)
    place = random_.choice(["box", "end", "time", "claim", "rate", "start", "step"])
    scale = random_.choice([Fraction(1, 1000), Fraction(1, 50), Fraction(1, 5), Fraction(2)])
    sign = random_.choice([-1, 1])

    def moved(text: str) -> str:
        number = Fraction(text)
        return str(number + sign * scale * (abs(number) + Fraction(1, 100)))

    if place in ("box", "end"):
        step = random_.choice(one["steps"])
        pair = random_.choice(step[place])
        pair[random_.randrange(2)] = moved(pair[random_.randrange(2)])
    elif place == "time":
        one["steps"][random_.randrange(len(one["steps"]))]["time"] = moved("1/16")
    elif place == "step":
        one["steps"].pop(random_.randrange(len(one["steps"])))
    elif place == "claim":
        kind = random_.choice(["goal", "always"])
        if one[kind]:
            terms = random_.choice(one[kind])[1]
            term = random_.choice(terms)
            term[0] = moved(term[0])
    elif place == "rate":
        terms = random_.choice(one["rates"])[1]
        term = random_.choice(terms)
        term[0] = moved(term[0])
    else:
        terms = random_.choice(one["start"])[1]
        terms[-1][0] = moved(terms[-1][0])
    return found


@pytest.mark.parametrize("law", ["spring", "van_der_pol"])
def test_nothing_that_is_accepted_after_a_change_is_false(law: str) -> None:
    """Change a number of a certificate in 600 ways. Each change that is taken says what is so."""
    laws = {
        "spring": "SPRING",
        "van_der_pol": "[(x, v), (v, (1 - x**2) * v - x)]",
    }
    claim = (
        f"encloses({laws[law]}, start=[x == 1, v == exact('0.5')], time=exact('0.5'), steps=8, "
        "always=[x > 0, x < 2, v > -1, v < 1], goal=[x > 0, x < 2, v > -1, v < 1])"
    )
    data = written(ran(claim))
    assert _true_of(statement(data))
    random_ = random.Random(2026)
    taken = 0
    for _ in range(600):
        found = _mutate(data, random_)
        if accepted(found):
            taken += 1
            assert _true_of(statement(found)), json.dumps(found)
    assert taken > 0


@pytest.mark.parametrize("wave", [sin, cos])
def test_a_wave_in_a_rate_or_a_claim_is_refused_with_a_reason(wave: Any) -> None:
    """Only plain unknowns are followed, so a sine or cosine is an error, not a raw KeyError."""
    with pytest.raises(ChemError, match="polynomial"):
        enclosure([(x, wave(x))], start=[x == 0], time=1)
    with pytest.raises(ChemError, match="polynomial"):
        enclosure([(x, 1)], start=[x == 0], time=1, of=[wave(x)])


@pytest.mark.parametrize("wave", ["sin", "cos"])
def test_a_wave_in_a_claim_of_encloses_is_refused_with_a_reason(wave: str) -> None:
    claim = f"encloses([(x, 1)], start=[x == 0], time=1, goal=[{wave}(x) > 0])"
    assert "polynomial" in problem(claim)
