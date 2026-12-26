"""Limits in seconds that hold on a slow machine, and still stop what runs away."""

from collections.abc import Callable
from pathlib import Path

import pytest
from checker_alone import check_alone
from reference_time import REFERENCE, timed, within_seconds


def machine(slowness: float, work: float) -> Callable[[], float]:
    """The clock of a machine `slowness` times as slow as the reference, on which what is timed
    takes `work` seconds: it is read around the arithmetic, what is timed, and the arithmetic."""
    now, readings = 0.0, []
    for took in (REFERENCE * slowness, work, REFERENCE * slowness):
        readings += [now, now + took]
        now += took
    return iter(readings).__next__


def test_a_slow_machine_does_not_pass_a_limit_that_the_work_is_within() -> None:
    """A release was stopped twice by a check of 2.7 s with a limit of 8 s, which took 8.0077 s and
    8.0549 s on CI runners three times as slow."""
    with within_seconds(8, machine(3, 8.0549)):
        pass


def test_a_check_that_runs_away_passes_its_limit_on_a_slow_machine_too() -> None:
    with (
        pytest.raises(AssertionError, match=r"3\.00 times as slow; the limit is 8 s"),
        within_seconds(8, machine(3, 24.1)),
    ):
        pass


def test_a_machine_of_the_reference_speed_or_faster_has_the_limit_as_written() -> None:
    for slowness in (0.5, 1):
        with (
            pytest.raises(AssertionError, match=r"the limit is 8 s"),
            within_seconds(8, machine(slowness, 8.0549)),
        ):
            pass
        with within_seconds(8, machine(slowness, 7.9)):
            pass


def test_the_time_is_given_here_and_on_the_reference_machine() -> None:
    with timed(machine(2, 5)) as took:
        pass
    assert (round(took.here, 9), round(took.slowness, 9), round(took.seconds, 9)) == (5, 2, 2.5)


def test_an_error_inside_a_limit_is_not_hidden() -> None:
    with pytest.raises(ZeroDivisionError), within_seconds(8):
        _ = 1 // 0


def test_the_checker_alone_is_held_to_its_time_and_memory(alone: Path) -> None:
    empty = {"format": 2, "theorems": [], "statements": []}
    assert check_alone(alone, empty)["problems"] == []
    with pytest.raises(AssertionError, match=r"the limit is 0 s"):
        check_alone(alone, empty, seconds=0)
    with pytest.raises(AssertionError, match=r"the limit is 1 MB"):
        check_alone(alone, empty, megabytes=1)
