"""Examples check exact cases of a theorem without standing in for its proof."""

from pathlib import Path

import pytest

from totum import (
    ChemError,
    TheoremError,
    encloses,
    exact,
    given,
    happens,
    reaches,
    settles,
    show,
    stated,
    theorem,
    unknown,
)
from totum.checker import check
from totum.cli import main


def test_an_instance_that_breaks_a_given_is_refused() -> None:
    x = unknown("x")

    with pytest.raises(ChemError, match=r"theorem example .* does not meet"):

        @theorem(example=[x == 0])
        def positive_x() -> bool:
            with given(x > 0):
                return show(x > 0)


def test_an_instance_at_which_the_goal_is_false_reports_a_counterexample() -> None:
    x = unknown("x")

    with pytest.raises(TheoremError, match=r"fails at its example: the example x = 0"):

        @theorem(example=[x == 0])
        def x_is_positive() -> bool:
            with stated("x is positive"):
                return show(x > 0)


def test_an_unproved_theorem_with_a_checked_instance_counts_as_checked() -> None:
    x = unknown("x")

    @theorem(example=[x == 2])
    def x_is_positive() -> bool:
        with stated("x is positive"):
            return show(x > 0)

    assert x_is_positive.evidence.sorry
    assert x_is_positive.instance_checked


def test_an_unproved_theorem_about_unknowns_needs_a_checked_instance() -> None:
    x = unknown("x")

    with pytest.raises(ChemError, match="has no checked instance"):

        @theorem
        def x_is_positive() -> bool:
            with stated("x is positive"):
                return show(x > 0)


def test_a_goal_helper_called_by_an_example_theorem_is_reached() -> None:
    result = check(
        "from totum import *\n"
        "x = unknown('x')\n"
        "def positive_goal():\n"
        "    return x > 0\n"
        "@theorem(example=[x == 2])\n"
        "def x_is_positive():\n"
        "    with stated('x is positive'):\n"
        "        return show(positive_goal())\n"
    )

    assert result.problems == []


def test_an_exact_example_can_reuse_a_verified_motion_tube() -> None:
    x = unknown("x")

    @theorem(example=[x == 1])
    def stays_above_zero() -> bool:
        return encloses([(x, 0)], start=[x == 1], time=1, always=[x >= 0])

    assert stays_above_zero.shown


def test_an_exact_example_can_reuse_a_verified_reaching_path() -> None:
    x = unknown("x")

    @theorem(example=[x == exact("1/2")])
    def reaches_one() -> bool:
        return reaches([(x, 1)], start=[x >= 0, x <= 1], goal=[x >= 1], within=2)

    assert reaches_one.shown


def test_a_reaching_path_example_must_meet_its_starting_box() -> None:
    x = unknown("x")

    with pytest.raises(ChemError, match=r"theorem example .* does not meet"):

        @theorem(example=[x == 2])
        def reaches_one() -> bool:
            return reaches([(x, 1)], start=[x >= 0, x <= 1], goal=[x >= 1], within=2)


def test_a_happens_example_checks_the_goal_after_motion() -> None:
    x = unknown("x")

    @theorem(example=[x == 0], example_time=2)
    def reaches_one() -> bool:
        return happens(x > 1, [(x, 1)], counts_down=1 - x, by=1)

    assert reaches_one.instance_checked


def test_a_motion_example_refuses_two_values_for_one_unknown() -> None:
    x = unknown("x")

    with pytest.raises(ChemError, match="example gives two numbers for x"):

        @theorem(example=[x == 0, x == 1], example_time=2)
        def reaches_one() -> bool:
            return happens(x > 1, [(x, 1)], counts_down=1 - x, by=1)


def test_a_happens_example_must_reach_the_goal_at_the_stated_time() -> None:
    x = unknown("x")

    with pytest.raises(ChemError, match=r"motion example.*not closely enough"):

        @theorem(example=[x == 0], example_time=1)
        def reaches_one() -> bool:
            return happens(x > 1, [(x, 1)], counts_down=1 - x, by=1)


def test_a_motion_example_checks_givens_about_moving_unknowns() -> None:
    x = unknown("x")

    with pytest.raises(ChemError, match=r"theorem example .* does not meet"):

        @theorem(example=[x == 0], example_time=2)
        def reaches_one() -> bool:
            with given(x == 1):
                return happens(x > 1, [(x, 1)], counts_down=1 - x, by=1)


def test_a_settles_example_checks_a_finite_run_without_naming_the_limit() -> None:
    x, limit, margin = unknown("x"), unknown("limit"), unknown("margin", above=0)

    @theorem(example=[x == 1], example_time=exact("1/4"))
    def tends_to_a_limit() -> bool:
        return settles(x, [(x, -x)], at=limit, within=margin, never_below=0, throughout=[x >= 0])

    assert tends_to_a_limit.instance_checked


def test_a_settles_example_checks_throughout_past_the_start() -> None:
    x, limit, margin = unknown("x"), unknown("limit"), unknown("margin", above=0)

    with pytest.raises(ChemError, match=r"motion example.*not closely enough"):

        @theorem(example=[x == 0], example_time=2)
        def tends_to_a_limit() -> bool:
            return settles(x, [(x, 1)], at=limit, within=margin, never_above=1, throughout=[x <= 1])


def test_an_unproved_theorem_with_an_example_checks_a_program(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "example.totum.py"
    program.write_text(
        "from totum import *\n"
        "x = unknown('x')\n"
        "@theorem(example=[x == 2])\n"
        "def x_is_positive():\n"
        "    with stated('x is positive'):\n"
        "        return show(x > 0)\n"
    )

    assert main([str(program)]) == 0
    output = capsys.readouterr().out
    assert "not finished (1 theorems; resting 1 on sorry)" in output
    assert "this program checks no claim" not in output
