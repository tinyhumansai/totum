"""Proof and independent replay of convergence to a specified equilibrium."""

import json
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checker import Result, check
from totum.witness import Book

LOGISTIC = """
    populations = use("populations")
    x = unknown("x")
    lower = unknown("lower", above=0)
    capacity = unknown("capacity", above=0)
    growth = unknown("growth", "s^-1", above=0)
    margin = unknown("margin", above=0)
    rates = [(x, populations.logistic_rate(x, capacity, growth))]

    @theorem
    def approaches_capacity():
        with given(lower < capacity):
            return settles_at(
                x, rates, at=[(x, capacity)], within=margin,
                lyapunov=(capacity - x)**2, box=[(x, lower, capacity)],
                always=[x > 0, x < capacity], never_falls=[x >= lower],
                example=[x == 2, lower == 1, capacity == 3, growth == quantity("1 s^-1")],
            )
"""

LASALLE = """
    x, y = unknown("x"), unknown("y")
    margin = unknown("margin", above=0)

    @theorem
    def moves_to_the_origin():
        return settles_at(
            x, [(x, y - x), (y, -y)], at=[(x, 0), (y, 0)], within=margin,
            lyapunov=x**2 + y**2 / 4, box=[(x, -2, 2), (y, -1, 1)],
            always=[x > -2, x < 2, y > -1, y < 1],
            order=2,
        )
"""


def run(program: str) -> Result:
    return check(dedent(program), "settles.totum.py")


def proof(program: str) -> dict[str, Any]:
    result = run(program)
    assert result.ok, result.problems
    book = Book()
    assert book.add(result.theorems[-1])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    return data


def test_logistic_growth_settles_at_its_carrying_capacity() -> None:
    checked = certificates.check(proof(LOGISTIC))
    assert checked.problems == []
    [(name, [lines])] = checked.theorems
    assert name == "approaches_capacity"
    assert any("margin" in line and "capacity" in line and "x" in line for line in lines)
    assert all("unless the motion ends first" not in line for line in lines)


def test_lasalle_eliminates_a_line_where_the_lyapunov_derivative_is_zero() -> None:
    """The zero line x=y/2 contains points whose velocity takes them out of it."""
    checked = certificates.check(proof(LASALLE))
    assert checked.problems == []
    assert [name for name, _ in checked.theorems] == ["moves_to_the_origin"]


@pytest.mark.parametrize("order", [0, 1])
def test_lasalle_refuses_an_insufficient_derivative_order(order: int) -> None:
    result = run(LASALLE.replace("order=2", f"order={order}"))
    assert len(result.problems) == 1
    assert "cannot show" in result.problems[0].message


def test_replay_refuses_a_claim_with_a_moved_neighborhood() -> None:
    data = proof(LOGISTIC)
    [statement] = [one for one in data["statements"] if one["rule"] == "settles_at"]
    assert statement["goal"]
    statement["goal"][0][1][0][0] = "42"
    assert certificates.check(data).problems


def test_lasalle_refuses_a_box_the_motion_can_leave() -> None:
    result = run(LASALLE.replace("(x, -2, 2)", "(x, -1, 1)"))
    assert len(result.problems) == 1
    assert "follows at every moment" in result.problems[0].message


def test_replay_derives_the_zero_conditions_from_the_selected_order() -> None:
    data = proof(LASALLE)
    [statement] = [one for one in data["statements"] if one["rule"] == "settles_at"]
    statement["order"] = 0
    [problem] = certificates.check(data).problems
    assert "a proof assumes what it may not" in problem


def test_replay_requires_the_margin_to_range_over_all_positive_values() -> None:
    data = proof(LASALLE)
    [statement] = [one for one in data["statements"] if one["rule"] == "settles_at"]
    [margin] = [one for one in statement["atoms"] if one["name"] == "margin"]
    assert margin["above"] == "0"
    margin["above"] = "1"
    assert certificates.check(data).problems


def test_margin_to_zero_for_a_motion() -> None:
    """The positive y stays below a ceiling, so its limit 0 is at most the ceiling."""
    program = LASALLE.replace(
        'margin = unknown("margin", above=0)',
        'margin = unknown("margin", above=0)\n    ceiling = unknown("ceiling")',
    ).replace(
        "y > -1, y < 1],",
        "y > 0, y < 1],\n            never_falls=[y <= ceiling], at_limit=[y <= ceiling],",
    )
    checked = certificates.check(proof(program))
    assert checked.problems == []
    [(_, [lines])] = checked.theorems
    assert any("ceiling >= 0" in line for line in lines)


def test_a_strict_comparison_can_become_equality_at_the_limit() -> None:
    program = LOGISTIC.replace(
        "never_falls=[x >= lower],", "never_falls=[x >= lower], at_limit=[x < capacity],"
    )
    result = run(program)
    assert len(result.problems) == 1
    assert "at_limit" in result.problems[0].message


@pytest.mark.parametrize("uncarried", [False, True])
def test_joined_only_guarantees_arrival_if_the_full_motion_continues(uncarried: bool) -> None:
    rates = "[(x, y - x), (y, -y)" + (", (z, z**2)" if uncarried else "") + "]"
    program = dedent(LASALLE) + dedent(f"""

        wide = unknown("wide", above=0)
        z = unknown("z")

        @theorem
        def gets_within_half_the_requested_margin():
            return joined(
                [moves_to_the_origin.where([(margin, wide / 2)])],
                {rates},
                start=[x > -2, x < 2, y > -1, y < 1{", z == 1" if uncarried else ""}],
                once=[x < wide / 2, x > -wide / 2],
            )
        """)
    checked = certificates.check(proof(program))
    assert checked.problems == []
    [(_, [lines])] = checked.theorems
    assert any("unless the motion ends first" in line for line in lines) is uncarried


def test_the_margin_cannot_have_an_upper_bound() -> None:
    result = run(
        LASALLE.replace('unknown("margin", above=0)', 'unknown("margin", above=0, below=1)')
    )
    assert len(result.problems) == 1
    assert "fresh margin declared with only above=0" in result.problems[0].message


def test_joined_agreement_on_rates_does_not_remove_a_singularity() -> None:
    """The partial rate agrees with -x until x reaches 1, where the motion ends."""
    program = """
        x = unknown("x")
        margin = unknown("margin", above=0)

        @theorem
        def stays_in_the_partial_rates_domain():
            with given(x > 1):
                partial = [(x, (x - x*x) / (x - 1))]
            return lasts(partial, always=[x > 1, x < 2], using=[x != 1])

        @theorem
        def approaches_zero():
            return settles_at(
                x, [(x, -x)], at=[(x, 0)], within=margin, lyapunov=x**2,
                box=[(x, -2, 2)], always=[x > -2, x < 2],
            )

        @theorem
        def waits_for_the_partial_motion():
            with given(x > 1):
                partial = [(x, (x - x*x) / (x - 1))]
            return joined(
                [stays_in_the_partial_rates_domain, approaches_zero.where([(margin, 1 / 2)])],
                partial, start=[x > 1, x < 2], once=[x < 1 / 2],
            )
    """
    checked = certificates.check(proof(program))
    assert checked.problems == []
    [(_, [lines])] = checked.theorems
    assert any("unless the motion ends first" in line for line in lines)
