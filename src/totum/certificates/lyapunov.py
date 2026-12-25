"""Stability certificates for an equilibrium, and the rule `hopf` for planar Hopf points.

`check_stability_certificate` recomputes the field, its Jacobian, and the Sylvester tests of a
quadratic Lyapunov witness. `check_instability_certificate` checks a positive eigenpair,
`check_routh_hurwitz_certificate` all leading Hurwitz determinants, and the Hopf check the first
Lyapunov coefficient. All with exact fractions. Each that is made here and worked with again has
at most `intervals._MOST_BITS` bits a part (ADR 128). Each operation of a loop on two numbers, of a
matrix, a series of derivatives or a sum, is charged to the current budget before it is made
(ADR 129); the few formulas of the Hopf point are worked out once, on numbers under that cap.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction
from math import comb

from .atoms import Atom
from .box_roots import _read_box_polynomial
from .core import Json, Polynomial, Refused, _ask
from .intervals import _derivative, _exact, _exact_power, _fraction
from .polynomials import _add
from .printing import _formula_in_words
from .rational import (
    _determinant,
    _dot,
    _evaluate_box_polynomial,
    _evaluate_vector_field,
    _multiply_rational_matrices,
    _positive_definite,
    _read_rational_list,
    _read_rational_matrix,
    _symmetric,
    _total,
    _transpose_rational_matrix,
)
from .statements import Statement
from .work import _add_numbers, _divide_numbers, _multiply_numbers, bounded_by_size


@bounded_by_size
def check_stability_certificate(data: object) -> bool:
    """Check an exact equilibrium and a strict quadratic Lyapunov witness."""
    try:
        _check_stability_certificate(data)
    except Refused, TypeError, ValueError, KeyError, ZeroDivisionError:
        return False
    return True


@bounded_by_size
def check_routh_hurwitz_certificate(data: object) -> bool:
    """Check exact Routh-Hurwitz evidence for a rational matrix using only exact arithmetic."""
    try:
        _check_routh_hurwitz_certificate(data)
    except Refused, TypeError, ValueError, KeyError, ZeroDivisionError:
        return False
    return True


@bounded_by_size
def check_instability_certificate(data: object) -> bool:
    """Check an exact positive-eigenpair witness for a polynomial equilibrium."""
    try:
        _check_instability_certificate(data)
    except Refused, TypeError, ValueError, KeyError, IndexError, ZeroDivisionError:
        return False
    return True


def _check_hopf_statement(s: Statement, data: Json, _before: Sequence[Statement]) -> None:
    _ask(
        not any((s.atoms, s.given, s.start, s.throughout, s.goal, s.always, s.rates, s.fixed)),
        "a Hopf claim uses its listed family alone",
    )
    rates, (x, y, parameter), kind, crossing = _check_hopf_certificate(data["hopf"])
    atoms = [Atom("unknown", name) for name in ("x", "y", "mu")]
    s.explicit_words = [
        f"x' = {_formula_in_words(atoms, rates[0])}",
        f"y' = {_formula_in_words(atoms, rates[1])}",
        f"{kind} Hopf bifurcation at (x, y, mu) = ({x}, {y}, {parameter})",
        f"trace crosses zero in the {crossing} direction as mu increases",
    ]


def _check_hopf_certificate(
    data: object,
) -> tuple[list[Polynomial], tuple[Fraction, Fraction, Fraction], str, str]:
    """Check a planar Hopf point using the implicit equilibrium and rational second/third jets."""
    words = {"polynomials", "point", "kind", "crossing"}
    _ask(isinstance(data, dict) and set(data) == words, "a Hopf witness has four fields")
    assert isinstance(data, dict)
    raw = data["polynomials"]
    _ask(isinstance(raw, list) and len(raw) == 2, "a Hopf family has two rates")
    assert isinstance(raw, list)
    rates = [_read_box_polynomial(poly, 3) for poly in raw]
    x, y, mu = _read_rational_list(data["point"], 3, "the Hopf point")
    point = (x, y, mu)
    kind, crossing = data["kind"], data["crossing"]
    _ask(
        type(kind) is str and kind in ("supercritical", "subcritical"),
        "kind is supercritical or subcritical",
    )
    _ask(
        type(crossing) is str and crossing in ("increasing", "decreasing"),
        "crossing is increasing or decreasing",
    )
    assert isinstance(kind, str) and isinstance(crossing, str)
    _ask(not any(_evaluate_vector_field(rates, point)), "the point is not an equilibrium")

    first, second = rates
    fx, fy, fm = [_derivative(first, i) for i in range(3)]
    gx, gy, gm = [_derivative(second, i) for i in range(3)]
    (a, b, p), (c, d, q) = [
        [_evaluate_box_polynomial(poly, point) for poly in row]
        for row in ((fx, fy, fm), (gx, gy, gm))
    ]
    det = _exact(a * d - b * c)
    _ask(det > 0, "the determinant must be positive at a Hopf point")
    _ask(a + d == 0, "the trace must be zero at a Hopf point")

    # The invertible state Jacobian gives a local equilibrium branch. Its derivative is
    # -J^{-1} times the parameter derivative of the field.
    tangent = (_exact((b * q - d * p) / det), _exact((c * p - a * q) / det), Fraction(1))
    slope = _exact(
        _dot(
            (
                weight,
                _evaluate_box_polynomial(_add(_derivative(fx, axis), _derivative(gy, axis)), point),
            )
            for axis, weight in enumerate(tangent)
        )
    )
    _ask(slope != 0, "the trace derivative is zero along the equilibrium branch")
    _ask((slope > 0) == (crossing == "increasing"), "the trace crosses in the wrong direction")
    lyapunov = _hopf_lyapunov_sign_value(first, second, point, a, c, det)
    _ask(lyapunov != 0, "the first Lyapunov coefficient is zero")
    _ask(
        (lyapunov < 0) == (kind == "supercritical"),
        "the first Lyapunov coefficient has the wrong sign",
    )
    return rates, point, kind, crossing


def _hopf_lyapunov_sign_value(
    first: Polynomial,
    second: Polynomial,
    point: tuple[Fraction, Fraction, Fraction],
    a: Fraction,
    c: Fraction,
    det: Fraction,
) -> Fraction:
    """Return a positive multiple of the planar first Lyapunov coefficient."""

    # In the basis (e_x, J e_x), the linear part is U' = -det V, V' = U.
    # c cannot vanish because the trace-zero determinant would then be -a².
    # Each number that is kept is asked as it is made (`_exact`), so that none is made of others
    # more than a few times its size before it is refused.
    def directional(poly: Polynomial, u_order: int, v_order: int) -> Fraction:
        total = Fraction()
        for y_order in range(v_order + 1):
            term = poly
            for _ in range(u_order + v_order - y_order):
                term = _derivative(term, 0)
            for _ in range(y_order):
                term = _derivative(term, 1)
            scale = _multiply_numbers(comb(v_order, y_order), _exact_power(a, v_order - y_order))
            scale = _exact(_multiply_numbers(scale, _exact_power(c, y_order)))
            value = _evaluate_box_polynomial(term, point)
            total = _exact(_add_numbers(total, _multiply_numbers(scale, value)))
        return total

    def f(i: int, j: int) -> Fraction:
        return _exact(directional(first, i, j) - a * g(i, j))

    def g(i: int, j: int) -> Fraction:
        return _exact(directional(second, i, j) / c)

    f20, f11, f02 = f(2, 0), f(1, 1), f(0, 2)
    g20, g11, g02 = g(2, 0), g(1, 1), g(0, 2)
    # Scaling the second basis coordinate by sqrt(det) gives Kuznetsov's rotation form.
    # In the planar formula, multiplying by 8 sqrt(det) then cancels every square root.
    cubic = _exact(f(3, 0) + f(1, 2) / det + g(2, 1) + g(0, 3) / det)
    quadratic = _exact(
        f11 * (f20 + f02 / det) - g11 * (det * g20 + g02) - det * f20 * g20 + f02 * g02 / det
    )
    return _exact(cubic + quadratic / det)


def _check_stability_certificate(data: object) -> None:
    """Recompute the vector field, Jacobian, and Sylvester tests without the stability search."""
    words = {"polynomials", "point", "lyapunov"}
    _ask(isinstance(data, dict) and set(data) == words, "a stability witness has three fields")
    assert isinstance(data, dict)
    raw_polynomials, raw_point, raw_lyapunov = (
        data["polynomials"],
        data["point"],
        data["lyapunov"],
    )
    _ask(isinstance(raw_polynomials, list), "the rates are listed")
    assert isinstance(raw_polynomials, list)
    size = len(raw_polynomials)
    _ask(1 <= size <= 6, "a stability system has 1 to 6 variables")
    polynomials = [_read_box_polynomial(raw, size) for raw in raw_polynomials]
    point = _read_rational_list(raw_point, size, "the equilibrium point")
    lyapunov = _read_rational_matrix(raw_lyapunov, size, "the Lyapunov matrix")
    _ask(
        all(value == 0 for value in _evaluate_vector_field(polynomials, point)),
        "the point is an equilibrium",
    )
    _ask(_symmetric(lyapunov), "the Lyapunov matrix is symmetric")
    _ask(_positive_definite(lyapunov), "the Lyapunov matrix is positive definite")
    jacobian = [
        [_evaluate_box_polynomial(_derivative(poly, column), point) for column in range(size)]
        for poly in polynomials
    ]
    product = _multiply_rational_matrices(lyapunov, jacobian)
    transpose_product = _multiply_rational_matrices(_transpose_rational_matrix(jacobian), lyapunov)
    symmetric = [
        [_exact(_add_numbers(product[i][j], transpose_product[i][j])) for j in range(size)]
        for i in range(size)
    ]
    _ask(_symmetric(symmetric), "the Lyapunov derivative matrix is symmetric")
    negative = [[-value for value in row] for row in symmetric]
    _ask(_positive_definite(negative), "the Lyapunov derivative is negative definite")


def _check_instability_certificate(data: object) -> None:
    """Recompute the equilibrium Jacobian and check its positive rational eigenpair."""
    fields = {"polynomials", "point", "eigenvalue", "eigenvector"}
    _ask(isinstance(data, dict) and set(data) == fields, "an instability witness has four fields")
    assert isinstance(data, dict)
    raw_polynomials = data["polynomials"]
    _ask(isinstance(raw_polynomials, list), "the rates are listed")
    assert isinstance(raw_polynomials, list)
    size = len(raw_polynomials)
    _ask(1 <= size <= 6, "an instability system has 1 to 6 variables")
    polynomials = [_read_box_polynomial(raw, size) for raw in raw_polynomials]
    point = _read_rational_list(data["point"], size, "the equilibrium point")
    eigenvalue = _fraction(data["eigenvalue"], "the eigenvalue is rational")
    eigenvector = _read_rational_list(data["eigenvector"], size, "the eigenvector")
    _ask(eigenvalue > 0, "the eigenvalue is positive")
    _ask(any(eigenvector), "the eigenvector is nonzero")
    _ask(
        all(value == 0 for value in _evaluate_vector_field(polynomials, point)),
        "the point is an equilibrium",
    )
    jacobian = [
        [_evaluate_box_polynomial(_derivative(poly, column), point) for column in range(size)]
        for poly in polynomials
    ]
    image = [
        _dot((jacobian[row][column], eigenvector[column]) for column in range(size))
        for row in range(size)
    ]
    _ask(
        image == [_multiply_numbers(eigenvalue, value) for value in eigenvector],
        "the vector is not an eigenvector for the stated eigenvalue",
    )


def _check_routh_hurwitz_certificate(data: object) -> None:
    """Recompute characteristic coefficients and all leading Hurwitz determinants."""
    fields = {"jacobian", "characteristic", "determinants"}
    _ask(isinstance(data, dict) and set(data) == fields, "Routh-Hurwitz evidence has three fields")
    assert isinstance(data, dict)
    raw_jacobian = data["jacobian"]
    _ask(isinstance(raw_jacobian, list), "the Jacobian is a listed square matrix")
    assert isinstance(raw_jacobian, list)
    size = len(raw_jacobian)
    _ask(1 <= size <= 6, "a Routh-Hurwitz matrix has 1 to 6 rows")
    jacobian = _read_rational_matrix(raw_jacobian, size, "the Jacobian")
    characteristic = _read_rational_list(
        data["characteristic"], size, "characteristic coefficients"
    )
    determinants = _read_rational_list(data["determinants"], size, "Hurwitz determinants")
    found = _characteristic_coefficients(jacobian)
    _ask(characteristic == found, "the characteristic coefficients do not match the Jacobian")
    coefficients = [Fraction(1), *found]
    hurwitz = [
        [
            coefficients[index] if 0 <= index < len(coefficients) else Fraction(0)
            for index in (2 * column - row + 1 for column in range(size))
        ]
        for row in range(size)
    ]
    expected = [
        _determinant([row[:minor] for row in hurwitz[:minor]]) for minor in range(1, size + 1)
    ]
    _ask(determinants == expected, "the Hurwitz determinants do not match the coefficients")
    _ask(all(value > 0 for value in determinants), "a Hurwitz determinant is not positive")


def _characteristic_coefficients(
    matrix: Sequence[Sequence[Fraction]],
) -> list[Fraction]:
    """The exact coefficients after the leading one in det(lambda I - matrix)."""
    size = len(matrix)
    current = [[Fraction(int(row == column)) for column in range(size)] for row in range(size)]
    coefficients: list[Fraction] = []
    for order in range(1, size + 1):
        product = [
            [_exact(value) for value in row] for row in _multiply_rational_matrices(matrix, current)
        ]
        coefficient = _exact(_divide_numbers(-_total(product[i][i] for i in range(size)), order))
        coefficients.append(coefficient)
        for diagonal in range(size):
            product[diagonal][diagonal] = _add_numbers(product[diagonal][diagonal], coefficient)
        current = product
    return coefficients
