"""A root or a log that cancels out of a formula is still part of it, as a division is.

`sqrt(x) - sqrt(x) - 1` is -1 wherever it has a value, and it has none below zero. So a motion with
this rate stops at zero, and a claim about it says nothing of a number below zero. The formula
keeps the roots and logs that it was made of, and each word asks that they have a value.
"""

import json
import re
from textwrap import dedent, indent
from typing import Any

import pytest

from totum import ChemError, certificates, given, sqrt, unknown
from totum.checker import Result, check
from totum.evidence import gather
from totum.prover import _alone, _forgotten, _formula, _replaced, nothing_given
from totum.witness import Book

HEAD = """
x, y, t = unknown("x"), unknown("y"), unknown("t")
"""


def ran(body: str, more: str = "") -> Result:
    program = dedent(HEAD) + dedent(more) + "\n@theorem\ndef it():\n" + indent(dedent(body), "    ")
    return check(program, "cancels.totum.py")


def problem(body: str, more: str = "") -> str:
    result = ran(body, more)
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def proved(body: str, more: str = "") -> None:
    """It passes, and the second checker accepts what it wrote."""
    result = ran(body, more)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems


# --- A motion stops where what cancelled has no value. ---


@pytest.mark.parametrize(
    "rate",
    [
        "sqrt(x) - sqrt(x) - 1",
        "0 * sqrt(x) - 1",
        "sqrt(x) ** 0 - 2",
        "exp(sqrt(x) ** 2) - exp(x) - 1",
        "exp(sqrt(x) - sqrt(x)) - 2",
    ],
)
def test_a_root_that_cancels_from_a_rate_is_still_followed(rate: str) -> None:
    body = f"""
    with given(x >= 0):
        return reaches([(x, {rate})], start=[x == 1], goal=x == -1, within=3)
    """
    assert "lost track of the motions after 1" in problem(body)


@pytest.mark.parametrize("rate", ["log(x) - log(x) - 1", "0 * log(x) - 1"])
def test_reaches_follows_a_cancelled_log_until_its_argument_is_zero(rate: str) -> None:
    body = f"""
    with given(x > 0):
        return reaches([(x, {rate})], start=[x == 1], goal={{goal}}, within=3)
    """
    proved(body.format(goal="x == exact('1/2')"))
    assert "lost track of the motions" in problem(body.format(goal="x == -1"))


@pytest.mark.parametrize("rate", ["log(x) - log(x) - 1", "0 * log(x) - 1"])
def test_encloses_checks_the_domain_of_a_cancelled_log(rate: str) -> None:
    body = f"""
    with given(x > 0):
        return encloses([(x, {rate})], start=[x == 1], time={{time}})
    """
    proved(body.format(time="exact('1/2')"))
    assert "no step could be followed" in problem(body.format(time=2))


@pytest.mark.parametrize("rate", ["0 * sqrt(x) - 1", "sqrt(x) - sqrt(x) - 1"])
def test_a_rate_of_encloses_refuses_a_cancelled_root_with_a_domain(rate: str) -> None:
    body = f"""
    with given(x > 0):
        return encloses([(x, {rate})], start=[x == 1], time=2, goal=[x < 0])
    """
    said = problem(body)
    assert said.startswith("a rate cannot use a root. ")
    assert "which is not in it now, but has a value only where x is" in said


@pytest.mark.parametrize(
    "rate",
    [
        "exp(x) - exp(x) - 1",
        "sqrt(x**2 + 1) - sqrt(x**2 + 1) - 1",
        "0 * exp(y) - 1",
    ],
)
def test_what_has_a_value_in_every_case_may_still_cancel(rate: str) -> None:
    proved(f"return reaches([(x, {rate})], start=[x == 1], goal=x == -1, within=3)")


def test_a_root_that_cancels_where_it_has_a_value_all_the_way_is_followed() -> None:
    proved("""
    with given(x >= 0):
        return reaches([(x, sqrt(x) - sqrt(x) - 1)], start=[x == 5], goal=x == 4, within=3)
    """)


def test_a_cancelled_root_in_a_polynomial_rate_of_encloses_with_a_value_always_is_kept() -> None:
    proved("return encloses([(x, 0 * sqrt(x**2 + 1) - 1)], start=[x == 1], time=2, goal=[x < 0])")


# --- A claim says nothing where what cancelled has no value. ---


@pytest.mark.parametrize(
    ("made", "where"),
    [
        ("sqrt(x) - sqrt(x)", "x >= 0"),
        ("0 * sqrt(x)", "x >= 0"),
        ("sqrt(x) ** 0 - 1", "x >= 0"),
        ("exp(sqrt(x) ** 2) - exp(x)", "x >= 0"),
        ("log(x) - log(x)", "x > 0"),
        ("0 * log(x)", "x > 0"),
    ],
)
def test_a_claim_with_a_part_that_cancelled_is_asked_where_that_part_has_a_value(
    made: str, where: str
) -> None:
    outside = f"""
    with given({where}):
        made = {made}
    return show(made + 1 > 0)
    """
    assert "was made with " in problem(outside)
    proved(f"""
    with given({where}):
        return show({made} + 1 > 0)
    """)


def test_a_claim_about_a_root_that_cancelled_is_not_shown_for_every_number() -> None:
    """Below zero the formula has no value, so 'it is 1' would be said of nothing there."""
    body = """
    with given(x >= 0):
        one = sqrt(x) - sqrt(x) + 1
    return show(one == 1)
    """
    assert "was made with sqrt(x)" in problem(body)


def test_the_least_takes_no_formula_that_was_made_with_a_root() -> None:
    body = """
    with given(x >= 0):
        gone = sqrt(x) - sqrt(x)
        return show(least(gone, 1) <= 1)
    """
    assert problem(body) == (
        "least takes polynomials in unknowns, and 0 was made with sqrt(x), which is not in it "
        "now, but has a value only where x is not below zero"
    )


def test_what_is_put_in_for_an_unknown_keeps_its_parts() -> None:
    more = """
    @theorem
    def plus_one():
        return show(y + 1 > y)
    """
    body = """
    with given(x >= 0):
        gone = sqrt(x) - sqrt(x)
    return show(gone + 1 > gone, using=[plus_one.where([(y, gone)])])
    """
    assert "was made with sqrt(x)" in problem(body, more)


def test_a_cancelled_root_is_made_again_of_what_is_put_in() -> None:
    x, y = unknown("x"), unknown("y")
    code = test_a_cancelled_root_is_made_again_of_what_is_put_in.__code__
    with gather("a test", code), nothing_given():
        with given(y >= 0):
            gone = sqrt(y) - sqrt(y)
        name, formula = _alone(y), _formula(gone + 1)
        assert name is not None
        assert formula is not None
        with given(x >= 5):
            placed = _replaced(formula, {name.number: x - 5})
        assert placed.top == {(): 1}
        assert [one.text for one in _forgotten(placed)] == ["sqrt(- 5 + x)"]
        refused = re.escape("'- 5 + x >= 0' does not hold in every case")
        with given(x >= 4), pytest.raises(ChemError, match=refused):
            _replaced(formula, {name.number: x - 5})


def test_a_rate_of_lasts_with_a_root_that_cancelled_needs_it_to_have_a_value() -> None:
    """As it does for a root that is still there: sqrt(x) is the rate of y below."""
    for rate, told in (
        ("sqrt(x) - sqrt(x) + 1", "'1 >= 0' was made with sqrt(x), which is not in it now"),
        ("sqrt(x) + 1", "takes a root of what could be below it"),
    ):
        body = f"""
        with given(x >= 0):
            r = {rate}
        return lasts([(x, -1), (y, r)], always=[y > 0])
        """
        assert told in problem(body)


@pytest.mark.parametrize(("start", "end"), [("-2", "-1"), ("-2", "2")])
def test_an_antiderivative_may_not_have_been_made_with_a_root_that_cancelled(
    start: str, end: str
) -> None:
    """Its rate has no value where t is below 1 and above -1, so the integral says nothing."""
    body = f"""
    with given(t**2 >= 1):
        F = t + 0 * sqrt(t**2 - 1)
    return show(integral(F, [(t, 1)], by=t, start={start}, end={end}) == {end} - ({start}))
    """
    assert problem(body) == (
        "the antiderivative was made with sqrt(- 1 + t^2), which is not in it now, but has a value "
        "only where - 1 + t^2 is not below zero, so write it without that"
    )


def test_an_antiderivative_with_a_root_that_has_a_value_everywhere_may_cancel() -> None:
    proved("""
    F = t + 0 * sqrt(t**2 + 1)
    return show(integral(F, [(t, 1)], by=t, start=-2, end=2) == 4)
    """)
