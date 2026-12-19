"""Exact finite Markov chains."""

import copy
from collections.abc import Iterator
from fractions import Fraction

import pytest

from totum import (
    ChemError,
    check_markov_certificate,
    continuous_markov_chain,
    expectation,
    finite_state_projection_bound,
    finite_state_projection_certificate,
    given,
    markov_chain,
    matrix,
    quantity,
    two_state_relaxation,
    unknown,
)
from totum.evidence import gather
from totum.prover import nothing_given


@pytest.fixture(autouse=True)
def _inside_a_claim(request: pytest.FixtureRequest) -> Iterator[None]:
    """`given` can be used here as it is in a theorem."""
    with gather("a test", request.function.__code__), nothing_given():
        yield


def test_neutral_fixation_probability_is_the_starting_share() -> None:
    size = 6
    rows = [[Fraction(0)] * (size + 1) for _ in range(size + 1)]
    rows[0][0] = rows[size][size] = Fraction(1)
    for state in range(1, size):
        rows[state][state - 1] = rows[state][state + 1] = Fraction(1, 2)
    chain = markov_chain(matrix(*rows))
    assert chain.absorption([size])[2] == Fraction(2, size)
    assert chain.hitting_time([0, size])[2] == Fraction(2 * (size - 2), 1)


def test_gamblers_ruin_absorption_is_checked() -> None:
    chain = markov_chain(
        [
            [1, 0, 0, 0],
            [Fraction(1, 2), 0, Fraction(1, 2), 0],
            [0, Fraction(1, 2), 0, Fraction(1, 2)],
            [0, 0, 0, 1],
        ]
    )
    result = chain.absorption([3])
    assert result.entries == (Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1))
    proof = chain.certificate("absorption", [3], result.entries)
    assert check_markov_certificate(proof)
    forged = copy.deepcopy(proof)
    forged["values"][1] = "1/2"
    assert not check_markov_certificate(forged)


def test_stationary_distribution_is_checked_by_substitution() -> None:
    chain = markov_chain([[Fraction(3, 4), Fraction(1, 4)], [Fraction(1, 2), Fraction(1, 2)]])
    assert chain.stationary([Fraction(2, 3), Fraction(1, 3)]).entries == (
        Fraction(2, 3),
        Fraction(1, 3),
    )
    assert chain.stationary_distribution().entries == (Fraction(2, 3), Fraction(1, 3))
    assert check_markov_certificate(
        chain.certificate("stationary", [], [Fraction(2, 3), Fraction(1, 3)])
    )
    with pytest.raises(ChemError, match="does not stay"):
        chain.stationary([Fraction(1, 2), Fraction(1, 2)])


def test_continuous_chain_uses_exact_rates_for_hitting_time_and_stationarity() -> None:
    chain = continuous_markov_chain([[-2, 2], [3, -3]])
    assert chain.hitting_time([1]).entries == (Fraction(1, 2), Fraction(0))
    assert chain.stationary_distribution().entries == (Fraction(3, 5), Fraction(2, 5))


def test_expectation_accepts_symbolic_values() -> None:
    value = unknown("payoff")
    assert expectation([Fraction(1, 3), Fraction(2, 3)], [value, 0]) == value / 3
    chance = unknown("chance", above=0)
    with given(chance <= 1):
        assert expectation([chance, 1 - chance], [1, 0]) == chance


def test_expectation_requires_proven_symbolic_probability_constraints() -> None:
    first, second = unknown("first"), unknown("second")
    with given(first >= 0, second >= 0, first + second == 1):
        assert expectation([first, second], [1, 0]) == first

    with given(first < 0), pytest.raises(ChemError):
        expectation([first, 1 - first], [1, 0])

    with given(first >= 0, second >= 0), pytest.raises(ChemError):
        expectation([first, second], [1, 0])


def test_finite_state_projection_bound_is_a_flux_bound() -> None:
    assert finite_state_projection_bound(Fraction(1, 10), 2) == Fraction(1, 5)
    assert finite_state_projection_bound(3, 1) == 1


def test_finite_state_projection_certificate_checks_per_state_flux_bounds() -> None:
    certificate = finite_state_projection_certificate([Fraction(1, 10), Fraction(1, 4)], [1, 0], 2)
    assert certificate["bound"] == "1/2"
    assert check_markov_certificate(certificate)
    forged = copy.deepcopy(certificate)
    forged["bound"] = "1/4"
    assert not check_markov_certificate(forged)

    forged = copy.deepcopy(certificate)
    forged["initial"] = ["1/2", "0"]
    assert not check_markov_certificate(forged)

    forged = copy.deepcopy(certificate)
    forged["outward_rates"].append("0")
    assert not check_markov_certificate(forged)


def test_finite_state_projection_bound_takes_the_largest_state_flux() -> None:
    assert finite_state_projection_bound([Fraction(1, 10), Fraction(1, 4)], 2) == Fraction(1, 2)


def test_finite_state_projection_certificate_requires_a_probability_start() -> None:
    with pytest.raises(ChemError, match="nonnegative"):
        finite_state_projection_certificate([-1, 0], [1, 0], 1)
    with pytest.raises(ChemError, match="sums to one"):
        finite_state_projection_certificate([1, 0], [Fraction(1, 2), 0], 1)
    with pytest.raises(ChemError, match="duration is nonnegative"):
        finite_state_projection_certificate([1], [1], -1)


def test_rejects_nonstochastic_rows_and_unreachable_targets() -> None:
    with pytest.raises(ChemError, match="sums to one"):
        markov_chain([[Fraction(1, 2), Fraction(1, 4)], [0, 1]])
    chain = markov_chain([[1, 0], [0, 1]])
    assert chain.absorption([0]).entries == (Fraction(1), Fraction(0))
    with pytest.raises(ChemError, match="path"):
        chain.hitting_time([0])


def test_two_state_relaxation_recovers_stationary_population_and_decay_rate() -> None:
    chain = continuous_markov_chain([[-2, 2], [3, -3]])
    limit, rate = two_state_relaxation(2, 3)
    assert limit == chain.stationary_distribution()[1] == Fraction(2, 5)
    assert rate == 5
    assert two_state_relaxation(0, 3) == (0, 3)
    assert two_state_relaxation(3, 0) == (1, 3)
    with pytest.raises(ChemError, match="positive total"):
        two_state_relaxation(0, 0)
    with pytest.raises(ChemError, match="nonnegative"):
        two_state_relaxation(-1, 3)


def test_two_state_relaxation_preserves_rate_units() -> None:
    limit, rate = two_state_relaxation(quantity("2 s^-1"), quantity("3 s^-1"))
    assert limit == Fraction(2, 5)
    assert rate == quantity("5 s^-1")
    with pytest.raises(ChemError, match="inverse time"):
        two_state_relaxation(quantity("2 m"), quantity("3 m"))
    with pytest.raises(ChemError, match="exact numbers"):
        two_state_relaxation(True, 3)
