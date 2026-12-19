"""Exact Euclidean coordinates and checked planar and spatial lattice rotations."""

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from totum.certificates import (
    check_crystallographic_certificate as check_crystallographic_certificate,
)
from totum.errors import ChemError
from totum.functions import sqrt
from totum.vectors import Matrix, Vector, dot, norm_squared, vector

Number = int | Fraction


@dataclass(frozen=True)
class CrystallographicRotation:
    """A checked integer lattice rotation with its matrix trace and finite order."""

    trace: int
    order: int
    certificate: dict[str, Any]


def point(*coordinates: object) -> Vector:
    """A point in the exact Euclidean plane or three-dimensional space."""
    if len(coordinates) not in (2, 3):
        raise ChemError("a Euclidean point has two or three coordinates")
    return vector(*coordinates)


def distance_squared(first: Vector, second: Vector) -> Any:
    """The exact squared distance between two points of the same dimension."""
    _pair(first, second, "distance")
    return norm_squared(first - second)


def cosine(first: Vector, second: Vector) -> Any:
    """The cosine between two nonzero vectors, as a scalar formula.

    Claims that use the result must show that both squared lengths are positive. The formula is
    therefore exact, and division by zero is refused by the ordinary scalar proof checker.
    """
    _pair(first, second, "cosine")
    return dot(first, second) / sqrt(norm_squared(first) * norm_squared(second))


def crystallographic_restriction(
    transform: Matrix | Sequence[Sequence[int]],
    metric: Matrix | Sequence[Sequence[Number]],
) -> CrystallographicRotation:
    """Check the order of an orientation-preserving integer isometry of a 2D or 3D lattice.

    `metric` is the exact positive-definite Gram matrix of the lattice basis. The checked
    certificate verifies integer entries, determinant one, positive definiteness, and
    `Tᵀ G T = G`. In 3D the fixed axis contributes one to the trace. The trace of the
    rotation in the remaining plane is one of -2, -1, 0, 1, 2, giving orders 2, 3, 4, 6, 1.
    """
    integer_rows = _integer_matrix(transform)
    size = len(integer_rows)
    metric_rows = _rational_matrix(metric, size)
    trace = sum(row[index] for index, row in enumerate(integer_rows))
    order = _order(trace, size)
    certificate: dict[str, Any] = {
        "transform": [list(row) for row in integer_rows],
        "metric": [[str(value) for value in row] for row in metric_rows],
        "trace": trace,
        "order": order,
    }
    if not check_crystallographic_certificate(certificate):
        raise ChemError("the matrix is not a certified orientation-preserving lattice isometry")
    return CrystallographicRotation(trace, order, certificate)


def _pair(first: Vector, second: Vector, what: str) -> None:
    if not isinstance(first, Vector) or not isinstance(second, Vector):
        raise ChemError(f"{what} takes two vectors or points")
    if len(first) != len(second) or len(first) not in (2, 3):
        raise ChemError(f"{what} takes two points of the same dimension, 2 or 3")


def _integer_matrix(value: Matrix | Sequence[Sequence[int]]) -> tuple[tuple[int, ...], ...]:
    rows = value.rows if isinstance(value, Matrix) else value
    if (
        not isinstance(rows, Sequence)
        or len(rows) not in (2, 3)
        or any(not isinstance(row, Sequence) or len(row) != len(rows) for row in rows)
    ):
        raise ChemError("a lattice transform is a 2 by 2 or 3 by 3 matrix")
    if any(type(entry) is not int for row in rows for entry in row):
        raise ChemError("a lattice transform has exact integer entries")
    return tuple(tuple(row) for row in rows)


def _rational_matrix(
    value: Matrix | Sequence[Sequence[Number]],
    size: int,
) -> tuple[tuple[Fraction, ...], ...]:
    rows = value.rows if isinstance(value, Matrix) else value
    if (
        not isinstance(rows, Sequence)
        or len(rows) != size
        or any(not isinstance(row, Sequence) or len(row) != size for row in rows)
    ):
        raise ChemError("a lattice metric is a square matrix of the same size as the transform")
    if any(
        isinstance(entry, bool) or not (type(entry) is int or isinstance(entry, Fraction))
        for row in rows
        for entry in row
    ):
        raise ChemError("a lattice metric has exact rational entries")
    return tuple(tuple(Fraction(entry) for entry in row) for row in rows)


def _order(trace: int, size: int) -> int:
    axis_trace = size - 2
    try:
        return {-2: 2, -1: 3, 0: 4, 1: 6, 2: 1}[trace - axis_trace]
    except KeyError as error:
        raise ChemError(
            f"an integer trace of a {size}D rotation is from {axis_trace - 2} to {axis_trace + 2}"
        ) from error
