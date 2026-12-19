"""Rational matrix exponentials and linear motions."""

import copy
from fractions import Fraction
from pathlib import Path
from typing import cast

import pytest

from totum import (
    ChemError,
    check_exponential_certificate,
    check_linear_motion_certificate,
    expm,
    linear_motion,
    unknown,
)
from totum.certificates import check_file
from totum.cli import main


def test_nilpotent_matrix_exponential_is_exact() -> None:
    result = expm([[0, 1], [0, 0]], 2)
    assert result.value.rows == ((1, 2), (0, 1))
    assert result.exact
    assert result.error_bound == 0
    assert check_exponential_certificate(result.certificate)


def test_two_compartment_drug_level_is_checked_by_its_rate() -> None:
    motion = linear_motion([[-3, 1], [2, -2]], [1, 0])
    state = motion.at(Fraction(1, 10), degree=4)
    assert state.values == (Fraction(179651, 240000), Fraction(3751, 24000))
    assert state.error_bound == Fraction(4, 28125)
    assert check_linear_motion_certificate(state.certificate)
    forged = copy.deepcopy(state.certificate)
    forged["values"][0] = "0"
    assert not check_linear_motion_certificate(forged)

    symbolic = expm(motion.generator, unknown("t"), rates=[-1, -4])
    assert check_exponential_certificate(symbolic.certificate)


def test_checker_refuses_a_tail_bound_that_is_too_small() -> None:
    result = expm([[-3, 1], [2, -2]], Fraction(1, 10), degree=4)
    forged = copy.deepcopy(result.certificate)
    forged["error_bound"] = "0"
    assert not check_exponential_certificate(forged)


def test_non_nilpotent_taylor_requires_a_small_rational_norm() -> None:
    with pytest.raises(ChemError, match="below one"):
        expm([[2]], 1, degree=2)


def test_exponential_rejects_inexact_matrix_entries() -> None:
    with pytest.raises(ChemError, match="exact rational"):
        expm(cast(list[list[int | Fraction]], [[0.5]]), 1)


def test_two_compartment_state_is_reusable_in_a_symbolic_theorem(tmp_path: Path) -> None:
    program = tmp_path / "drug.totum.py"
    program.write_text(
        """t = unknown("t", role="parameter", description="Elapsed time in model units")
drug = linear_motion([[-3, 1], [2, -2]], [1, 0])
central, peripheral = drug.at(t, rates=[-1, -4])

@theorem
def total_drug():
    show(central == (exp(-t) + 2 * exp(-4 * t)) / 3)
    return show(peripheral == 2 * (exp(-t) - exp(-4 * t)) / 3)
""",
        encoding="utf-8",
    )
    proof = tmp_path / "drug.json"
    assert main(["--no-sorry", "--proofs", str(proof), str(program)]) == 0
    assert not check_file(proof).problems


def test_repeated_eigenvalue_keeps_the_jordan_polynomial() -> None:
    t = unknown("t")
    result = expm([[-2, 1], [0, -2]], t, rates=[-2])
    assert result.exact and result.error_bound == 0
    assert (result.value.rows[0][1] == t * (-2 * t).exponential()).proof()
    assert check_exponential_certificate(result.certificate)

    wrong_start = copy.deepcopy(result.certificate)
    coefficients = wrong_start["terms"][0]["coefficients"]
    for coefficient in coefficients:
        for row in coefficient:
            row[:] = [str(2 * Fraction(entry)) for entry in row]
    assert not check_exponential_certificate(wrong_start)

    wrong_rate = copy.deepcopy(result.certificate)
    wrong_rate["terms"][0]["rate"] = "-3"
    assert not check_exponential_certificate(wrong_rate)


def test_symbolic_exponential_requires_the_full_rational_spectrum() -> None:
    with pytest.raises(ChemError, match="all distinct rational eigenvalues"):
        expm([[-3, 1], [2, -2]], unknown("t"), rates=[-1])


def test_symbolic_nilpotent_exponential_needs_no_rates() -> None:
    t = unknown("t")
    result = expm([[0, 1, 0], [0, 0, 1], [0, 0, 0]], t)
    assert (result.value.rows[0][2] == t**2 / 2).proof()
    assert check_exponential_certificate(result.certificate)


def test_rational_eigenspaces_with_different_jordan_lengths() -> None:
    t = unknown("t")
    result = expm([[-2, 1, 3], [0, -2, 0], [0, 0, 1]], t, rates=[1, -2])
    assert (result.value.rows[0][2] == t.exponential() - (-2 * t).exponential()).proof()
    assert (result.value.rows[0][1] == t * (-2 * t).exponential()).proof()
    assert check_exponential_certificate(result.certificate)
