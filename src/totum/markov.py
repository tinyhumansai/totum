"""Exact finite Markov chains and expectations over finite distributions.

Transition probabilities and solutions are rational. Every computed absorption or hitting-time
solution is checked by substitution, and its certificate can be checked without importing Totum.
"""

from collections.abc import Iterable, Sequence
from fractions import Fraction
from typing import Any

from totum.certificates import check_markov_certificate as check_markov_certificate
from totum.errors import ChemError
from totum.vectors import Matrix, Vector, matrix, vector

Number = int | Fraction


class MarkovChain:
    """A finite discrete-time Markov chain with exact transition probabilities."""

    __slots__ = ("size", "transition")

    def __init__(self, transition: Matrix) -> None:
        """Make a chain from a square matrix whose rows sum to one."""
        rows = _probability_matrix(transition, "transition matrix")
        if transition.shape[0] != transition.shape[1]:
            raise ChemError("a Markov transition matrix is square")
        if any(sum(row, Fraction()) != 1 for row in rows):
            raise ChemError("each transition row sums to one")
        self.transition = matrix(*rows)
        self.size = len(rows)

    def absorption(self, targets: Iterable[int]) -> Vector:
        """Return the probability of ever reaching any target, from each state.

        Every state must have a positive-probability path to a target. The exact solution is
        substituted back into the first-step equations before it is returned.
        """
        boundary = _targets(targets, self.size)
        transitions = self.transition.rows
        active = _states_reaching(transitions, boundary)
        indices = [state for state in active if state not in boundary]
        coefficients = [
            [Fraction(int(i == j)) - transitions[i][j] for j in indices] for i in indices
        ]
        rhs = [sum((transitions[i][j] for j in boundary), Fraction()) for i in indices]
        values = [Fraction(1) if i in boundary else Fraction(0) for i in range(self.size)]
        for index, value in zip(indices, _solve(coefficients, rhs), strict=True):
            values[index] = value
        cert = _certificate("absorption", transitions, boundary, values)
        if not check_markov_certificate(cert):
            raise ChemError("the exact absorption solution failed its independent check")
        return vector(values)

    def hitting_time(self, targets: Iterable[int]) -> Vector:
        """Return exact expected steps to a target, checking the first-step equations."""
        boundary = _targets(targets, self.size)
        indices = [state for state in range(self.size) if state not in boundary]
        transitions = self.transition.rows
        if not _can_reach_boundary(transitions, boundary):
            raise ChemError("every state has a positive-probability path to a hitting target")
        coefficients = [
            [Fraction(int(i == j)) - transitions[i][j] for j in indices] for i in indices
        ]
        values = [Fraction(0) for _ in range(self.size)]
        for index, value in zip(
            indices, _solve(coefficients, [Fraction(1)] * len(indices)), strict=True
        ):
            values[index] = value
        cert = _certificate("hitting_time", transitions, boundary, values)
        if not check_markov_certificate(cert):
            raise ChemError("the exact hitting-time solution failed its independent check")
        return vector(values)

    def stationary(self, distribution: Sequence[Number]) -> Vector:
        """Check and return a stationary probability row vector by exact substitution."""
        values = _probabilities(distribution, self.size, "stationary distribution")
        if sum(values, Fraction()) != 1:
            raise ChemError("a stationary distribution sums to one")
        result = _row_times(values, self.transition.rows)
        if result != values:
            raise ChemError("the distribution does not stay the same after one transition")
        if not check_markov_certificate(
            _certificate("stationary", self.transition.rows, frozenset(), values)
        ):
            raise ChemError("the stationary distribution failed its independent check")
        return vector(values)

    def stationary_distribution(self) -> Vector:
        """Solve for a unique stationary distribution, then check it by substitution."""
        rows = self.transition.rows
        size = self.size
        equations = [
            [rows[state][coordinate] - Fraction(int(state == coordinate)) for state in range(size)]
            for coordinate in range(size)
        ]
        equations[-1] = [Fraction(1)] * size
        values = _solve(equations, [Fraction(0)] * (size - 1) + [Fraction(1)])
        return self.stationary(values)

    def certificate(
        self, kind: str, targets: Iterable[int], values: Sequence[Number]
    ) -> dict[str, Any]:
        """Write an absorption or hitting-time solution for the independent checker."""
        if kind not in ("absorption", "hitting_time", "stationary"):
            raise ChemError("a Markov certificate is for absorption, hitting time, or stationarity")
        boundary = frozenset() if kind == "stationary" else _targets(targets, self.size)
        exact = _numbers(values, self.size, "solution")
        return _certificate(kind, self.transition.rows, boundary, exact)


def markov_chain(transition: Matrix | Sequence[Sequence[Number]]) -> MarkovChain:
    """Make a finite discrete-time Markov chain from exact transition probabilities."""
    return MarkovChain(transition if isinstance(transition, Matrix) else matrix(*transition))


class ContinuousMarkovChain:
    """A finite continuous-time chain represented by its exact rate matrix."""

    __slots__ = ("rate", "uniformized")

    def __init__(self, generator: Matrix) -> None:
        """Make a chain from a generator with nonnegative rates and zero-sum rows."""
        if generator.shape[0] != generator.shape[1]:
            raise ChemError("a Markov generator is square")
        rows = tuple(
            tuple(_number(value, "transition rate") for value in row) for row in generator.rows
        )
        if any(value < 0 for i, row in enumerate(rows) for j, value in enumerate(row) if i != j):
            raise ChemError("rates between different states are nonnegative")
        if any(sum(row, Fraction()) != 0 for row in rows):
            raise ChemError("each generator row sums to zero")
        rate = max((-rows[i][i] for i in range(len(rows))), default=Fraction(0))
        if rate < 0:
            raise ChemError("a generator's diagonal rates are nonpositive")
        transition = [
            [
                Fraction(int(i == j)) + rows[i][j] / rate if rate else Fraction(int(i == j))
                for j in range(len(rows))
            ]
            for i in range(len(rows))
        ]
        self.uniformized = markov_chain(transition)
        self.rate = rate

    def absorption(self, targets: Iterable[int]) -> Vector:
        """Return the probability of reaching targets, from each state."""
        return self.uniformized.absorption(targets)

    def hitting_time(self, targets: Iterable[int]) -> Vector:
        """Return exact expected time to reach targets, in the generator's time units."""
        steps = self.uniformized.hitting_time(targets)
        if self.rate == 0:
            return steps
        return steps / self.rate

    def stationary(self, distribution: Sequence[Number]) -> Vector:
        """Check a stationary distribution against the generator."""
        values = _probabilities(distribution, self.uniformized.size, "stationary distribution")
        if sum(values, Fraction()) != 1:
            raise ChemError("a stationary distribution sums to one")
        if _row_times(values, self.uniformized.transition.rows) != values:
            raise ChemError("the distribution does not stay the same after one transition")
        return vector(values)

    def stationary_distribution(self) -> Vector:
        """Solve for a unique stationary distribution, then check it by substitution."""
        return self.uniformized.stationary_distribution()


def continuous_markov_chain(
    generator: Matrix | Sequence[Sequence[Number]],
) -> ContinuousMarkovChain:
    """Make a finite continuous-time Markov chain from exact transition rates."""
    return ContinuousMarkovChain(generator if isinstance(generator, Matrix) else matrix(*generator))


def two_state_relaxation(forward: Any, reverse: Any) -> tuple[Any, Any]:
    """Return the equilibrium population of state 1 and the exponential decay rate.

    Forward goes from state 0 to state 1. Both rates must be nonnegative and
    their sum must be positive. Use exact numbers in common time units or
    quantities or formulas with the same rate unit.
    """
    from totum.prover import Unknown, show
    from totum.units import Quantity, quantity

    accepted = (Fraction, Quantity, Unknown)
    if any(type(rate) is not int and not isinstance(rate, accepted) for rate in (forward, reverse)):
        raise ChemError("transition rates are exact numbers or quantities or formulas")
    for rate in (forward, reverse):
        if isinstance(rate, (Quantity, Unknown)) and rate.dimension not in (
            quantity("1").dimension,
            quantity("1 s^-1").dimension,
        ):
            raise ChemError("transition rates are unitless or in inverse time")
    if not show(forward >= 0 * forward) or not show(reverse >= 0 * reverse):
        raise ChemError("transition rates are nonnegative")
    rate = forward + reverse
    if not show(rate > 0 * rate):
        raise ChemError("two-state relaxation needs a positive total transition rate")
    if isinstance(rate, (int, Fraction)):
        return Fraction(forward) / rate, rate
    return forward / rate, rate


def expectation(probabilities: Sequence[Any], values: Sequence[Any]) -> Any:
    """The exact expectation of finitely many values with matching probabilities.

    Values and probabilities may be Totum formulas, so the sum remains symbolic when any input
    depends on unknowns. Symbolic weights are accepted only when their nonnegativity and
    normalization can be shown from exact assumptions.
    """
    if not probabilities or len(probabilities) != len(values):
        raise ChemError("an expectation has matching, nonempty probabilities and values")
    if all(type(p) is int or isinstance(p, Fraction) for p in probabilities):
        weights = _probabilities(probabilities, len(probabilities), "probabilities")
        if sum(weights, Fraction()) != 1:
            raise ChemError("the probabilities of an expectation sum to one")
        return sum((p * value for p, value in zip(weights, values, strict=True)), 0)

    from totum.prover import Unknown, show

    if any(type(p) is not int and not isinstance(p, (Fraction, Unknown)) for p in probabilities):
        raise ChemError("symbolic expectation probabilities are exact Totum formulas")
    for probability in probabilities:
        if not show(probability >= 0):
            raise ChemError("the probabilities of an expectation are nonnegative")
    total_probability = sum(probabilities, 0)
    if not show(total_probability == 1):
        raise ChemError("the probabilities of an expectation sum to one")
    total = probabilities[0] * values[0]
    for probability, value in zip(probabilities[1:], values[1:], strict=True):
        total = total + probability * value
    return total


def finite_state_projection_bound(
    outward_rate: Number | Sequence[Number], duration: Number
) -> Fraction:
    """Bound probability mass that has left a retained set by the outward flux bound times time.

    A scalar is a uniform bound on the total outward rate from every retained state. A sequence
    gives that bound separately for each retained state, and the largest is used. Integrating the
    flux gives this union bound; it is not a bound on the error in each retained state separately.
    """
    if isinstance(outward_rate, Sequence):
        rates = _numbers(outward_rate, len(outward_rate), "outward rate bounds")
        if not rates:
            raise ChemError("outward rate bounds have one entry for each retained state")
        rate = max(rates)
    else:
        rate = _number(outward_rate, "outward rate")
    time = _number(duration, "duration")
    if rate < 0 or time < 0:
        raise ChemError("an outward rate and duration are nonnegative")
    return min(Fraction(1), rate * time)


def finite_state_projection_certificate(
    outward_rates: Sequence[Number], initial: Sequence[Number], duration: Number
) -> dict[str, Any]:
    """Write and replay the finite-state projection flux bound for one initial distribution.

    `outward_rates[i]` is a supplied uniform upper bound on the total rate of jumps from retained
    state `i` to any state outside the retained finite set, throughout the time interval.
    `initial` is a probability distribution supported on that retained set. The returned
    certificate checks the exact bound `min(1, max(outward_rates) * duration)` independently.
    It does not derive or validate the supplied outward-rate bounds against the countable process.
    """
    if not 1 <= len(outward_rates) <= 4096:
        raise ChemError("outward rate bounds have 1 to 4096 entries")
    rates = _numbers(outward_rates, len(outward_rates), "outward rate bounds")
    if any(rate < 0 for rate in rates):
        raise ChemError("outward rate bounds are nonnegative")
    start = _probabilities(initial, len(rates), "initial distribution")
    if sum(start, Fraction()) != 1:
        raise ChemError("the initial distribution on retained states sums to one")
    time = _number(duration, "duration")
    if time < 0:
        raise ChemError("duration is nonnegative")
    bound = finite_state_projection_bound(rates, time)
    certificate = {
        "kind": "finite_state_projection",
        "outward_rates": [str(rate) for rate in rates],
        "initial": [str(value) for value in start],
        "duration": str(time),
        "bound": str(bound),
    }
    if not check_markov_certificate(certificate):
        raise ChemError("the finite-state projection bound failed its independent check")
    return certificate


def _number(value: object, what: str) -> Fraction:
    if isinstance(value, bool) or not (type(value) is int or isinstance(value, Fraction)):
        raise ChemError(f"{what} is an exact rational number")
    return Fraction(value)


def _numbers(values: Sequence[object], length: int, what: str) -> tuple[Fraction, ...]:
    if len(values) != length:
        raise ChemError(f"{what} has {length} entries")
    return tuple(_number(value, what) for value in values)


def _probabilities(values: Sequence[object], length: int, what: str) -> tuple[Fraction, ...]:
    result = _numbers(values, length, what)
    if any(value < 0 for value in result):
        raise ChemError(f"{what} are nonnegative")
    return result


def _probability_matrix(value: Matrix, what: str) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(_probabilities(row, len(row), what) for row in value.rows)


def _targets(values: Iterable[int], size: int) -> frozenset[int]:
    targets = tuple(values)
    if not targets or any(type(value) is not int or not 0 <= value < size for value in targets):
        raise ChemError("targets are distinct state indices in the transition matrix")
    if len(set(targets)) != len(targets):
        raise ChemError("a target state is listed only once")
    return frozenset(targets)


def _can_reach_boundary(rows: Sequence[Sequence[Fraction]], boundary: frozenset[int]) -> bool:
    return len(_states_reaching(rows, boundary)) == len(rows)


def _states_reaching(
    rows: Sequence[Sequence[Fraction]], boundary: frozenset[int]
) -> frozenset[int]:
    reached = set(boundary)
    changed = True
    while changed:
        changed = False
        for state, row in enumerate(rows):
            if state not in reached and any(
                p > 0 and target in reached for target, p in enumerate(row)
            ):
                reached.add(state)
                changed = True
    return frozenset(reached)


def _solve(rows: Sequence[Sequence[Fraction]], rhs: Sequence[Fraction]) -> tuple[Fraction, ...]:
    """Solve a nonsingular rational system by exact Gauss-Jordan elimination."""
    size = len(rhs)
    if not size:
        return ()
    table = [[*row, value] for row, value in zip(rows, rhs, strict=True)]
    if any(len(row) != size + 1 for row in table):
        raise ChemError("a linear system is square")
    for column in range(size):
        pivot = next((row for row in range(column, size) if table[row][column]), None)
        if pivot is None:
            raise ChemError("the finite chain does not have a unique finite solution")
        table[column], table[pivot] = table[pivot], table[column]
        scale = table[column][column]
        table[column] = [value / scale for value in table[column]]
        for row in range(size):
            if row != column:
                scale = table[row][column]
                table[row] = [a - scale * b for a, b in zip(table[row], table[column], strict=True)]
    return tuple(row[-1] for row in table)


def _row_times(row: Sequence[Fraction], rows: Sequence[Sequence[Fraction]]) -> tuple[Fraction, ...]:
    return tuple(
        sum((row[i] * rows[i][j] for i in range(len(row))), Fraction()) for j in range(len(row))
    )


def _certificate(
    kind: str,
    rows: Sequence[Sequence[Fraction]],
    boundary: frozenset[int],
    values: Sequence[Fraction],
) -> dict[str, Any]:
    return {
        "kind": kind,
        "transition": [[str(value) for value in row] for row in rows],
        "targets": sorted(boundary),
        "values": [str(value) for value in values],
    }
