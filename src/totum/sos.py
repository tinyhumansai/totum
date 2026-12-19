"""Optional numerical search for candidates for the exact sum-of-squares proof rule."""

from collections import Counter
from collections.abc import Callable, Sequence
from fractions import Fraction
from importlib import import_module
from itertools import combinations_with_replacement
from math import comb, isfinite
from typing import cast

from totum.errors import ChemError
from totum.polynomials import Monomial, Polynomial, times

_MAX_BASIS = 48
_MAX_DENOMINATOR = 10_000
type _Groups = dict[Monomial, list[tuple[int, int]]]


def find_squares(
    goal: Polynomial, square_has_unit: Callable[[Monomial], bool]
) -> list[tuple[Fraction, Polynomial]] | None:
    """Suggest rational weighted squares of the given unit, for the prover to verify."""
    if not goal:
        return None
    names = sorted({name for monomial in goal for name, _ in monomial})
    degrees = {sum(power for _, power in monomial) for monomial in goal}
    degree = max(degrees)
    if degree % 2:
        return None
    half = degree // 2
    # A homogeneous goal uses only monomials of exactly half its degree. Otherwise take all
    # degrees through half, including constants. The cap precedes enumeration.
    homogeneous = len(degrees) == 1
    count = (
        comb(len(names) + half - 1, half) if homogeneous and half else comb(len(names) + half, half)
    )
    if count > _MAX_BASIS:
        return None
    basis: list[Monomial] = []
    for size in range(half if homogeneous else 0, half + 1):
        for factors in combinations_with_replacement(names, size):
            monomial = tuple(sorted(Counter(factors).items()))
            if square_has_unit(monomial):
                basis.append(monomial)
    groups: _Groups = {}
    for i, left in enumerate(basis):
        for j, right in enumerate(basis[: i + 1]):
            groups.setdefault(times(left, right), []).append((i, j))
    if goal.keys() - groups.keys():
        return None

    scale = max(map(abs, goal.values()))
    target = {monomial: number / scale for monomial, number in goal.items()}
    approximate = _solve_gram(len(basis), groups, target)
    if approximate is None or len(approximate) != len(basis):
        return None
    exact = _project(approximate, groups, target)
    if exact is None:
        return None
    return _weighted_squares(exact, basis, scale)


def _solve_gram(size: int, groups: _Groups, target: Polynomial) -> list[list[float]] | None:
    """Ask CVXPY for a symmetric Gram matrix with as much positive margin as possible."""
    try:
        cvxpy = import_module("cvxpy")
    except ModuleNotFoundError as error:
        if error.name != "cvxpy":
            raise
        raise ChemError('install the optional solver with pip install "totum[sos]"') from error

    gram = cvxpy.Variable((size, size), symmetric=True)
    margin = cvxpy.Variable()
    constraints = [gram - cvxpy.diag(cvxpy.hstack([margin] * size)) >> 0]
    for monomial, entries in groups.items():
        positions = entries + [(j, i) for i, j in entries if i != j]
        rows, columns = zip(*positions, strict=True)
        constraints.append(cvxpy.sum(gram[rows, columns]) == float(target.get(monomial, 0)))
    problem = cvxpy.Problem(cvxpy.Maximize(margin), constraints)
    try:
        problem.solve(solver=cvxpy.CLARABEL)
    except cvxpy.SolverError:
        return None
    if gram.value is None:
        return None
    return cast("list[list[float]]", gram.value.tolist())


def _project(
    approximate: Sequence[Sequence[float]], groups: _Groups, target: Polynomial
) -> list[list[Fraction]] | None:
    """Round, then project each coefficient group onto its exact coefficient constraint."""
    size = len(approximate)
    if any(len(row) != size for row in approximate):
        return None
    if any(not isfinite(entry) for row in approximate for entry in row):
        return None
    gram = [[Fraction(0)] * size for _ in range(size)]
    for monomial, entries in groups.items():
        rounded = [
            Fraction(approximate[i][j]).limit_denominator(_MAX_DENOMINATOR) for i, j in entries
        ]
        multiplicities = [1 if i == j else 2 for i, j in entries]
        subtotal = sum(
            (entry * count for entry, count in zip(rounded, multiplicities, strict=True)),
            Fraction(0),
        )
        correction = (target.get(monomial, 0) - subtotal) / sum(multiplicities)
        for (i, j), entry in zip(entries, rounded, strict=True):
            gram[i][j] = gram[j][i] = entry + correction
    return gram


def _weighted_squares(
    gram: list[list[Fraction]], basis: list[Monomial], scale: Fraction
) -> list[tuple[Fraction, Polynomial]] | None:
    """Complete squares by exact symmetric elimination, including zero pivots."""
    squares: list[tuple[Fraction, Polynomial]] = []
    for i, row in enumerate(gram):
        pivot = row[i]
        if pivot < 0 or (pivot == 0 and any(row[i + 1 :])):
            return None
        if pivot == 0:
            continue
        polynomial = {
            monomial: entry / pivot
            for monomial, entry in zip(basis[i:], row[i:], strict=True)
            if entry
        }
        squares.append((scale * pivot, polynomial))
        for j in range(i + 1, len(basis)):
            for k in range(j, len(basis)):
                gram[j][k] -= row[j] * row[k] / pivot
    return squares
