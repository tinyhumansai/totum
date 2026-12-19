"""Finding the coefficients that balance a reaction."""

from collections.abc import Callable
from fractions import Fraction
from math import gcd, lcm
from typing import Any

from totum.chemistry import Mixture, Reaction
from totum.errors import ChemError


def solve(reaction: Reaction) -> Reaction:
    """Return `reaction` with the smallest whole coefficients that balance it.

    The coefficients it already has are ignored. Raises `ChemError` if no positive
    coefficients work, or if they are not unique up to scale.
    """
    left, right = list(reaction.reactants.amounts), list(reaction.products.amounts)
    species = left + right
    signs = [1] * len(left) + [-1] * len(right)
    elements = dict.fromkeys(element for s in species for element in s.atoms)
    rows = [
        [Fraction(sign * s.atoms.get(e, 0)) for s, sign in zip(species, signs, strict=True)]
        for e in elements
    ]
    # Charge must balance like an element, so it is one more row of the same system.
    rows.append([Fraction(sign * s.charge) for s, sign in zip(species, signs, strict=True)])

    pivots = _reduce(rows)
    free = [column for column in range(len(species)) if column not in pivots]
    if not free:
        raise ChemError("no coefficients balance this reaction")
    if len(free) > 1:
        raise ChemError("the coefficients are not unique: this combines independent reactions")
    # The one free column is set to 1, and each pivot column follows from it.
    solution = [Fraction(1)] * len(species)
    for row, column in enumerate(pivots):
        solution[column] = -rows[row][free[0]]
    if any(value <= 0 for value in solution):
        raise ChemError("no positive coefficients balance this reaction")

    # Clear the denominators first, then divide out the common factor to get the smallest.
    scale = lcm(*(value.denominator for value in solution))
    whole = [int(value * scale) for value in solution]
    coefficients = [value // gcd(*whole) for value in whole]
    result = Reaction(
        Mixture.of(zip(left, coefficients[: len(left)], strict=True)),
        Mixture.of(zip(right, coefficients[len(left) :], strict=True)),
    )
    # The search above is not trusted: the check that `reaction` uses has the last word.
    if result.imbalances:
        raise AssertionError(f"solve produced an unbalanced reaction: {result}")
    return result


def _reduce(
    rows: list[list[Any]],
    *,
    columns: int | None = None,
    nonzero: Callable[[Any], bool] = bool,
) -> list[int]:
    """Reduce in place, choosing pivots only in the leading columns and when known nonzero."""
    if columns is None:
        columns = len(rows[0])
    pivots: list[int] = []
    pending = list(range(columns))
    while pending and len(pivots) < len(rows):
        before = len(pivots)
        skipped = []
        for column in pending:
            top = len(pivots)
            found = next((i for i in range(top, len(rows)) if nonzero(rows[i][column])), None)
            if found is None:
                skipped.append(column)
                continue
            rows[top], rows[found] = rows[found], rows[top]
            lead = rows[top][column]
            rows[top] = [value / lead for value in rows[top]]
            for i, row in enumerate(rows):
                factor = row[column]
                if i != top and (not isinstance(factor, Fraction) or factor):
                    rows[i] = [x - factor * y for x, y in zip(row, rows[top], strict=True)]
            pivots.append(column)
        # A later pivot can expose a nonzero entry in a skipped formula column.
        if nonzero is bool or len(pivots) == before:
            break
        pending = skipped
    return pivots
