"""Exact Euclidean coordinates and lattice rotations."""

from fractions import Fraction
from textwrap import dedent

import pytest

from totum import (
    ChemError,
    check_crystallographic_certificate,
    cosine,
    crystallographic_restriction,
    distance_squared,
    point,
    use,
)
from totum.checker import check
from totum.witness import Book


def test_exact_points_and_squared_distance() -> None:
    origin, place = point(0, 0), point(Fraction(3, 2), 2)
    assert distance_squared(origin, place) == Fraction(25, 4)
    assert distance_squared(point(0, 0, 0), point(1, 2, 2)) == 9


def test_cosine_claims_are_checked_with_nonzero_length_conditions() -> None:
    result = check(
        dedent(
            """
            x, y, z, w = (unknown(name) for name in "xyzw")
            first, second = vector(x, y), vector(z, w)

            @theorem
            def cosine_is_bounded():
                with given(norm_squared(first) > 0):
                    with given(norm_squared(second) > 0):
                        return show(cosine(first, second)**2 <= 1)
            """
        )
    )
    assert result.ok, result.problems
    book = Book()
    assert all(book.add(theorem) for theorem in result.theorems)
    from totum import certificates

    assert not certificates.check(book.data()).problems


def test_crystallographic_restriction() -> None:
    rotation = [[0, -1], [1, 1]]
    hexagonal_metric: list[list[int | Fraction]] = [
        [1, Fraction(1, 2)],
        [Fraction(1, 2), 1],
    ]
    result = crystallographic_restriction(rotation, hexagonal_metric)
    assert (result.trace, result.order) == (1, 6)
    assert check_crystallographic_certificate(result.certificate)
    square = crystallographic_restriction([[0, -1], [1, 0]], [[1, 0], [0, 1]])
    assert (square.trace, square.order) == (0, 4)
    forged = dict(result.certificate)
    forged["order"] = 3
    assert not check_crystallographic_certificate(forged)


_CUBIC_METRIC = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
_HEXAGONAL_PRISM_METRIC = ((2, 1, 0), (1, 2, 0), (0, 0, 2))


@pytest.mark.parametrize(
    ("transform", "metric", "trace", "order"),
    [
        (_CUBIC_METRIC, _CUBIC_METRIC, 3, 1),
        (((0, 1, 0), (1, 0, 0), (0, 0, -1)), _CUBIC_METRIC, -1, 2),
        (((0, 0, 1), (1, 0, 0), (0, 1, 0)), _CUBIC_METRIC, 0, 3),
        (((0, -1, 0), (1, 0, 0), (0, 0, 1)), _CUBIC_METRIC, 1, 4),
        (((0, -1, 0), (1, 1, 0), (0, 0, 1)), _HEXAGONAL_PRISM_METRIC, 2, 6),
    ],
)
def test_crystallographic_restriction_in_space(
    transform: tuple[tuple[int, ...], ...],
    metric: tuple[tuple[int, ...], ...],
    trace: int,
    order: int,
) -> None:
    result = crystallographic_restriction(transform, metric)
    assert (result.trace, result.order) == (trace, order)
    assert check_crystallographic_certificate(result.certificate)
    assert not check_crystallographic_certificate(dict(result.certificate, trace=trace - 1))
    assert not check_crystallographic_certificate(dict(result.certificate, order=5))


@pytest.mark.parametrize(
    ("transform", "metric"),
    [
        (((1, 1, 0), (0, 1, 0), (0, 0, 1)), _CUBIC_METRIC),
        (((1, 0, 0), (0, 1, 0), (0, 0, -1)), _CUBIC_METRIC),
        (_CUBIC_METRIC, ((1, 0, 0), (0, 1, 0), (0, 0, -1))),
    ],
)
def test_crystallographic_restriction_refuses_invalid_spatial_isometries(
    transform: tuple[tuple[int, ...], ...], metric: tuple[tuple[int, ...], ...]
) -> None:
    with pytest.raises(ChemError, match="isometry"):
        crystallographic_restriction(transform, metric)


def test_crystallographic_restriction_rejects_mismatched_matrix_sizes() -> None:
    with pytest.raises(ChemError, match="same size"):
        crystallographic_restriction(_CUBIC_METRIC, ((1, 0), (0, 1)))


def test_crystallographic_restriction_law_checks_planar_and_spatial_rotations() -> None:
    restriction = use("crystals").crystallographic_restriction
    assert restriction(((0, -1), (1, 0)), ((1, 0), (0, 1)), 4) is True
    rotation = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    assert restriction(rotation, _CUBIC_METRIC, 3) is True
    assert restriction(rotation, _CUBIC_METRIC, 5) is False
    with pytest.raises(ChemError, match="positive integer"):
        restriction(rotation, _CUBIC_METRIC, True)
    with pytest.raises(ChemError, match="does not cover this case"):
        restriction(((1, 1, 0), (0, 1, 0), (0, 0, 1)), _CUBIC_METRIC, 1)


def test_crystallographic_restriction_refuses_a_nonisometry() -> None:
    with pytest.raises(ChemError, match="isometry"):
        crystallographic_restriction([[1, 1], [0, 1]], [[1, 0], [0, 1]])


def test_geometry_rejects_mismatched_dimensions_and_zero_cosines() -> None:
    with pytest.raises(ChemError, match="same dimension"):
        distance_squared(point(0, 0), point(0, 0, 0))
    with pytest.raises(ChemError):
        cosine(point(0, 0), point(1, 0))
