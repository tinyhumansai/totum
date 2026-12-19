"""Vectors and matrices are scalar formulas, so each claim about them is a scalar claim."""

import copy
import itertools
import random
from collections.abc import Callable
from fractions import Fraction
from typing import Any

import pytest

from totum import (
    ChemError,
    Matrix,
    Vector,
    certificates,
    char_poly,
    cross,
    det,
    dot,
    inverse,
    left_kernel,
    matrix,
    norm_squared,
    null_space,
    rank,
    sqrt,
    transpose,
    turn,
    unknown,
    vector,
)
from totum.checker import check
from totum.units import Quantity, quantity
from totum.witness import Book

U = [unknown(n) for n in "abc"]
V = [unknown(n) for n in "def"]
W = [unknown(n) for n in "ghi"]
u, v, w = vector(*U), vector(*V), vector(*W)


def certified(body: str) -> dict[str, Any]:
    """The certificate of the one theorem in a program, which the other checker reads on its own."""
    head = "from totum import *\n" + "\n".join(f'{n} = unknown("{n}")' for n in "abcdefghixyz")
    result = check(head + "\n" + body, "vectors.totum.py")
    assert result.ok, result.problems
    book = Book()
    for found in result.theorems:
        assert book.add(found)
    data: dict[str, Any] = book.data()
    assert not certificates.check(data).problems
    return data


# --- The compiled formulas are the textbook ones. These are checked against separate code. ---


def permutation_sign(p: tuple[int, ...]) -> int:
    inversions = sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))
    return -1 if inversions % 2 else 1


def leibniz(rows: list[list[Fraction]]) -> Fraction:
    """The determinant as a sum over permutations, which shares nothing with the cofactor sum."""
    n = len(rows)
    total = Fraction(0)
    for p in itertools.permutations(range(n)):
        term = Fraction(permutation_sign(p))
        for i in range(n):
            term *= rows[i][p[i]]
        total += term
    return total


def numbers(count: int, rng: random.Random) -> list[Fraction]:
    return [Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(count)]


def test_dot_and_cross_agree_with_the_textbook_on_numbers() -> None:
    rng = random.Random(1)
    for _ in range(40):
        a, b = numbers(3, rng), numbers(3, rng)
        assert dot(vector(*a), vector(*b)) == a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
        expected = [
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        ]
        assert list(cross(vector(*a), vector(*b))) == expected


def test_the_cross_product_has_the_right_hand() -> None:
    assert cross(vector(1, 0, 0), vector(0, 1, 0)) == vector(0, 0, 1)
    assert cross(vector(0, 1, 0), vector(0, 0, 1)) == vector(1, 0, 0)
    assert cross(vector(0, 0, 1), vector(1, 0, 0)) == vector(0, 1, 0)


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5, 6])
def test_the_determinant_agrees_with_a_sum_over_permutations(n: int) -> None:
    rng = random.Random(n)
    for _ in range(8 if n < 6 else 2):
        rows = [numbers(n, rng) for _ in range(n)]
        assert det(matrix(*rows)) == leibniz(rows)


def test_a_determinant_of_unknowns_agrees_with_a_sum_over_permutations() -> None:
    """For 3 by 3 this is the whole polynomial, not only a few values."""
    names = [[unknown(f"m{i}{j}") for j in range(3)] for i in range(3)]
    by_permutations = None
    for p in itertools.permutations(range(3)):
        term = permutation_sign(p) * names[0][p[0]] * names[1][p[1]] * names[2][p[2]]
        by_permutations = term if by_permutations is None else by_permutations + term
    assert det(matrix(*names)) == by_permutations


def test_matrix_products_agree_with_the_textbook_on_numbers() -> None:
    rng = random.Random(7)
    for _ in range(20):
        rows = [numbers(3, rng) for _ in range(2)]
        other = [numbers(2, rng) for _ in range(3)]
        x = numbers(3, rng)
        mv = matrix(*rows) @ vector(*x)
        assert list(mv) == [sum(r[k] * x[k] for k in range(3)) for r in rows]
        mm = matrix(*rows) @ matrix(*other)
        assert mm.rows == tuple(
            tuple(sum(r[k] * other[k][j] for k in range(3)) for j in range(2)) for r in rows
        )
        assert transpose(matrix(*rows)).rows == tuple(zip(*rows, strict=True))


def test_inverse_is_checked_by_multiplying_back() -> None:
    """The independently written product verifies the exact inverse row reduction returned."""
    a = matrix([2, 1, 0], [1, 2, 1], [0, 1, 2])
    found = inverse(a)
    identity = matrix([1, 0, 0], [0, 1, 0], [0, 0, 1])
    assert a @ found == identity
    assert found @ a == identity
    program = """\
from totum import *
a = matrix([2, 1, 0], [1, 2, 1], [0, 1, 2])
inverse_a = inverse(a)
x = vector(unknown("x"), unknown("y"), unknown("z"))
@theorem
def inverse_works():
    return show(a @ inverse_a @ x == x)
"""
    result = check(program, "inverse.totum.py")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    assert not certificates.check(book.data()).problems


def test_symbolic_inverse_is_proved_from_a_nonzero_determinant() -> None:
    """The adjugate formula makes every entry identity a scalar certificate claim."""
    program = """\
from totum import *
a, b, c, d = (unknown(n) for n in "abcd")
m = matrix([a, b], [c, d])
@theorem
def inverse_works_when_nonsingular():
    with given(det(m) != 0):
        found = inverse(m)
        product = m @ found
        reverse = found @ m
        for i in range(2):
            for j in range(2):
                show(product.rows[i][j] == int(i == j))
                show(reverse.rows[i][j] == int(i == j))
        return show(reverse.rows[1][1] == 1)
"""
    result = check(program, "symbolic_inverse.totum.py")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    assert not certificates.check(book.data()).problems


def test_symbolic_inverse_requires_a_nonzero_determinant() -> None:
    program = """\
from totum import *
x = unknown("x")
@theorem
def inverse_without_range():
    found = inverse(matrix([x]))
    return show(found[0][0] != 0)
"""
    result = check(program, "symbolic_inverse_without_range.totum.py")
    assert not result.ok
    assert "could be zero" in result.problems[0].message


def test_null_space_and_rank_of_a_stoichiometric_matrix() -> None:
    """A one-dimensional balancing space gives the exact water formation coefficients."""
    stoichiometry = matrix([1, 0, -2], [0, 2, -1])
    basis = null_space(stoichiometry)
    assert rank(stoichiometry) == 2
    assert basis == (vector(2, Fraction(1, 2), 1),)
    assert stoichiometry @ basis[0] == vector(0, 0)
    assert left_kernel(stoichiometry) == ()
    dependent_rows = matrix([1, 2], [2, 4])
    left = left_kernel(dependent_rows)
    assert len(left) == 1
    assert transpose(dependent_rows) @ left[0] == vector(0, 0)


def test_null_space_of_a_symbolic_stoichiometric_matrix() -> None:
    certified(
        """\
m = matrix([a, b, -2], [2 * a, 2 * b, -4], [0, 2, -1])

@theorem
def stoichiometric_balance():
    with given(a != 0):
        assert rank(m) == 2
        right, = null_space(m)
        left, = left_kernel(m)
        assert right[2] == 1
        assert left[1] == 1
        assert m @ right == vector(0, 0, 0)
        assert transpose(m) @ left == vector(0, 0, 0)
        return show(right[0] * a == 2 - b / 2)
"""
    )


def test_symbolic_rank_and_kernel_skip_a_pivot_that_may_vanish() -> None:
    x = unknown("x")
    m = matrix([x, 1])
    assert rank(m) == 1
    assert null_space(m) == (vector(1, -x),)
    assert left_kernel(m) == ()


def test_later_symbolic_pivots_can_expose_previously_skipped_columns() -> None:
    x = unknown("x")
    m = matrix([x, 1], [x + 1, 1])
    assert rank(m) == 2
    assert null_space(m) == ()


@pytest.mark.parametrize(
    ("field", "row", "column", "replacement", "message"),
    [
        ("left_inverse", 0, 0, [], "another matrix product"),
        ("null_vectors", 0, 0, [], "another matrix product"),
        ("null_vectors", 0, 1, [], "identity coordinates"),
        ("matrix", 0, 1, [["3", []]], "another matrix product"),
    ],
)
def test_symbolic_rank_certificate_recomputes_the_products(
    field: str, row: int, column: int, replacement: list[Any], message: str
) -> None:
    data = certified(
        """\
@theorem
def rank_one():
    with given(x != 0):
        return rank(matrix([x, 2])) == 1
"""
    )
    (statement,) = data["statements"]
    statement["matrix_rank"][field][row][column] = replacement
    assert any(message in problem for problem in certificates.check(data).problems)


def test_symbolic_rank_certificate_requires_the_pivot_inverse_to_exist() -> None:
    data = certified(
        """\
@theorem
def rank_one():
    with given(x != 0):
        return rank(matrix([x, 2])) == 1
"""
    )
    (statement,) = data["statements"]
    [(_, [words])] = certificates.check(data).theorems
    assert words == ["given: x != 0", "so, matrix([x, 2]) has rank 1"]
    # The first simplified scalar claim is 0 == 0 even at x = 0.
    statement["proofs"][0] = [["sum", "==", [], []]]
    assert any(
        "operand may have no value" in problem for problem in certificates.check(data).problems
    )


def test_symbolic_rank_can_be_zero_under_a_given() -> None:
    certified(
        """\
@theorem
def zero_map():
    with given(x == 0):
        m = matrix([x, 0])
        assert rank(m) == 0
        assert null_space(m) == (vector(1, 0), vector(0, 1))
        return show(x == 0)
"""
    )


def test_rank_and_null_space_handle_zero_rows_and_full_rank() -> None:
    assert rank(matrix([0, 0, 0], [1, 2, 3])) == 1
    assert null_space(matrix([1, 0], [0, 1])) == ()
    assert null_space(matrix([0, 0])) == (vector(1, 0), vector(0, 1))


def test_rank_and_null_space_obey_rank_nullity_for_rational_matrices() -> None:
    rng = random.Random(2800)
    for rows_count, columns_count in ((1, 4), (2, 3), (3, 2), (4, 4)):
        for _ in range(12):
            m = matrix(
                *(
                    [Fraction(rng.randint(-3, 3)) for _ in range(columns_count)]
                    for _ in range(rows_count)
                )
            )
            basis = null_space(m)
            assert len(basis) + rank(m) == columns_count
            assert all(m @ vector_ == vector(*([0] * rows_count)) for vector_ in basis)


def test_char_poly_has_exact_numeric_and_symbolic_coefficients() -> None:
    assert char_poly(matrix([1, 2], [3, 4])) == (1, -5, -2)
    a, b, c, d = (unknown(n) for n in "abcd")
    assert char_poly(matrix([a, b], [c, d])) == (1, -a - d, a * d - b * c)
    assert certified(
        """\
a, b, c, d = (unknown(n) for n in "abcd")
m = matrix([a, b], [c, d])
one, trace, constant = char_poly(m)
assert one == 1
@theorem
def cayley_hamilton():
    return show(m @ m + trace * m + constant * matrix([1, 0], [0, 1]) == matrix([0, 0], [0, 0]))
"""
    )


def test_symbolic_characteristic_polynomial_matches_the_determinant_identity() -> None:
    assert certified(
        """\
a, b, c, d, x = (unknown(n) for n in "abcdx")
m = matrix([a, b], [c, d])
one, linear, constant = char_poly(m)
shifted = matrix([x - a, -b], [-c, x - d])
@theorem
def determinant_polynomial():
    return show(det(shifted) == one * x**2 + linear * x + constant)
"""
    )


def test_char_poly_matches_determinant_at_exact_inputs() -> None:
    rng = random.Random(280)
    for size in range(1, 5):
        for _ in range(8):
            rows = [numbers(size, rng) for _ in range(size)]
            m = matrix(*rows)
            coefficients = char_poly(m)
            for value in range(-2, 3):
                polynomial = Fraction(0)
                for coefficient in coefficients:
                    polynomial = polynomial * value + coefficient
                shifted = matrix(
                    *(
                        [
                            (Fraction(value) if i == j else Fraction(0)) - rows[i][j]
                            for j in range(size)
                        ]
                        for i in range(size)
                    )
                )
                assert polynomial == det(shifted)


@pytest.mark.parametrize(
    ("operation", "value", "message"),
    [
        (inverse, matrix([1, 2], [2, 4]), "nonsingular"),
        (rank, matrix([unknown("x")]), "cannot certify a fixed rank"),
        (null_space, matrix([unknown("x")]), "cannot certify a fixed rank"),
        (left_kernel, matrix([unknown("x")]), "cannot certify a fixed rank"),
        (rank, matrix([quantity("1 m")]), "exact numbers or formulas"),
        (char_poly, matrix([quantity("1 m")]), "exact numbers or formulas"),
    ],
)
def test_linear_algebra_refuses_unsupported_matrices(
    operation: Callable[[Matrix], object], value: Matrix, message: str
) -> None:
    with pytest.raises(ChemError, match=message):
        operation(value)


# --- What is shown about vectors, in every case. ---


def test_lagrange_orthogonality_and_the_triple_product_hold_for_every_vector() -> None:
    assert norm_squared(cross(u, v)) == norm_squared(u) * norm_squared(v) - dot(u, v) ** 2
    assert dot(u, cross(u, v)) == 0
    assert dot(v, cross(u, v)) == 0
    assert cross(u, v) == -cross(v, u)
    assert dot(u, cross(v, w)) == dot(v, cross(w, u))
    assert dot(u, cross(v, w)) == det(matrix(U, V, W))
    assert cross(u, cross(v, w)) == v * dot(u, w) - w * dot(u, v)
    assert norm_squared(u + v) + norm_squared(u - v) == 2 * (norm_squared(u) + norm_squared(v))


def test_determinants_multiply_and_survive_transposing() -> None:
    p, q = matrix(U, V, W), matrix([1, 2, 3], [4, 5, 6], [7, 8, 10])
    assert det(p @ q) == det(p) * det(q)
    assert det(transpose(p)) == det(p)
    assert det(p * 2) == 8 * det(p)
    a, b, c, d = (unknown(n) for n in "abcd")
    assert det(matrix([a, b], [c, d])) == a * d - b * c


def test_matrix_times_vector_is_linear() -> None:
    m = matrix([U[0], U[1]], [U[2], V[0]])
    s, t = vector(V[1], V[2]), vector(W[0], W[1])
    k = unknown("k")
    assert m @ (s + t * k) == m @ s + (m @ t) * k


def test_cauchy_schwarz_holds_for_every_vector_of_every_small_size() -> None:
    assert dot(u, v) ** 2 <= norm_squared(u) * norm_squared(v)
    assert dot(vector(*U[:2]), vector(*V[:2])) ** 2 <= norm_squared(vector(*U[:2])) * norm_squared(
        vector(*V[:2])
    )
    four = (vector(*U, W[0]), vector(*V, W[1]))
    assert dot(*four) ** 2 <= norm_squared(four[0]) * norm_squared(four[1])


def test_the_triangle_inequality_holds_for_every_vector() -> None:
    assert sqrt(norm_squared(u + v)) <= sqrt(norm_squared(u)) + sqrt(norm_squared(v))
    assert sqrt(norm_squared(u)) <= sqrt(norm_squared(v)) + sqrt(norm_squared(u - v))
    two = (vector(*U[:2]), vector(*V[:2]))
    assert sqrt(norm_squared(two[0] + two[1])) <= sqrt(norm_squared(two[0])) + sqrt(
        norm_squared(two[1])
    )


def test_the_triangle_inequality_holds_for_four_entries() -> None:
    p, q = vector(*U, W[0]), vector(*V, W[1])
    assert sqrt(norm_squared(p + q)) <= sqrt(norm_squared(p)) + sqrt(norm_squared(q))


def test_cauchy_schwarz_is_certified_for_the_other_checker() -> None:
    data = certified(
        """
u, v = vector(a, b, c), vector(d, e, f)

@theorem
def cauchy_schwarz():
    return dot(u, v)**2 <= norm_squared(u) * norm_squared(v)
"""
    )
    bad = copy.deepcopy(data)
    claim = bad["statements"][0]["always"][0]
    claim[1] = [*claim[1], ["-1", []]]  # Now it says one less than the proof adds up to.
    assert certificates.check(bad).problems


def test_the_triangle_inequality_is_certified_for_the_other_checker() -> None:
    certified(
        """
u, v = vector(a, b, c), vector(d, e, f)

@theorem
def triangle():
    return sqrt(norm_squared(u + v)) <= sqrt(norm_squared(u)) + sqrt(norm_squared(v))
"""
    )


def test_a_lagrange_identity_is_certified_for_the_other_checker() -> None:
    certified(
        """
u, v = vector(a, b, c), vector(d, e, f)

@theorem
def lagrange():
    return norm_squared(cross(u, v)) == norm_squared(u) * norm_squared(v) - dot(u, v)**2
"""
    )


# --- What is false is refused. ---


@pytest.mark.parametrize(
    "claim",
    [
        lambda: dot(u, v) ** 2 >= norm_squared(u) * norm_squared(v),  # Cauchy-Schwarz backwards.
        lambda: dot(u, v) ** 2 < norm_squared(u) * norm_squared(v),  # Strict, and equal for u = v.
        lambda: dot(u, v) <= norm_squared(u),  # Fails for u = (1, 0, 0), v = (2, 0, 0).
        lambda: sqrt(norm_squared(u + v)) >= sqrt(norm_squared(u)) + sqrt(norm_squared(v)),
        lambda: sqrt(norm_squared(u + v)) <= sqrt(norm_squared(u)) + sqrt(norm_squared(v)) - 1,
        lambda: norm_squared(u + v) <= norm_squared(u) + norm_squared(v),  # Needs u . v <= 0.
        lambda: cross(u, v) == cross(v, u),  # It changes sign.
        lambda: cross(u, v) == vector(*U),
        lambda: det(matrix(U, V, W)) == det(matrix(V, U, W)),  # Swapping rows changes the sign.
        lambda: det(matrix(U, V, W) + matrix(U, V, W)) == 2 * det(matrix(U, V, W)),
        lambda: dot(u, cross(u, v)) == 1,
        lambda: norm_squared(cross(u, v)) == norm_squared(u) * norm_squared(v),
    ],
)
def test_refuses_what_is_not_true_of_every_vector(claim: Any) -> None:
    """The claim is an error if some case holds and some fails, and false if none holds."""
    try:
        holds = bool(claim())
    except ChemError:
        return
    assert not holds


def test_a_false_claim_has_no_certificate() -> None:
    result = check(
        'from totum import *\nu = vector(*[unknown(n) for n in "abc"])\n'
        'v = vector(*[unknown(n) for n in "def"])\n'
        "@theorem\ndef backwards():\n"
        "    return dot(u, v)**2 >= norm_squared(u) * norm_squared(v)\n",
        "vectors.totum.py",
    )
    assert not result.ok


def test_numbers_that_break_a_vector_claim_are_found() -> None:
    assert vector(1, 2, 3) != vector(1, 2, 4)
    assert cross(vector(1, 0, 0), vector(1, 0, 0)) == vector(0, 0, 0)
    assert dot(vector(1, 2, 3), vector(4, 5, 6)) ** 2 < norm_squared(
        vector(1, 2, 3)
    ) * norm_squared(vector(4, 5, 6))


# --- Shapes, entries and units are never guessed. ---


@pytest.mark.parametrize(
    "action",
    [
        lambda: dot(vector(1, 2), vector(1, 2, 3)),
        lambda: vector(1, 2) + vector(1, 2, 3),
        lambda: vector(1, 2) - vector(1, 2, 3),
        lambda: vector(1, 2) == vector(1, 2, 3),
        lambda: cross(vector(1, 2), vector(3, 4)),
        lambda: cross(vector(1, 2, 3, 4), vector(1, 2, 3, 4)),
        lambda: vector(1, 2) * vector(1, 2),
        lambda: vector(1, 2) / vector(1, 2),
        lambda: vector(1, 2) + 1,
        lambda: vector(1, 2) + Fraction(1),
        lambda: vector(),
        lambda: vector(1.5, 2),
        lambda: vector(True, 2),
        lambda: vector("x", 2),
        lambda: vector(vector(1), 2),
        lambda: matrix([1, 2], [3]),
        lambda: matrix(),
        lambda: matrix([]),
        lambda: det(matrix([1, 2, 3], [4, 5, 6])),
        lambda: det(matrix(*[[1] * 7] * 7)),
        lambda: matrix([1, 2], [3, 4]) @ vector(1, 2, 3),
        lambda: matrix([1, 2], [3, 4]) @ matrix([1, 2, 3]),
        lambda: matrix([1, 2], [3, 4]) @ 2,
        lambda: matrix([1, 2], [3, 4]) * matrix([1, 2], [3, 4]),
        lambda: matrix([1, 2], [3, 4]) + matrix([1, 2]),
        lambda: matrix([1, 2], [3, 4]) == matrix([1, 2]),
        lambda: dot(vector(1, 2), (1, 2)),  # type: ignore[arg-type]
        lambda: det(vector(1, 2)),  # type: ignore[arg-type]
        lambda: transpose(vector(1, 2)),  # type: ignore[arg-type]
    ],
)
def test_refuses_what_does_not_fit(action: Any) -> None:
    with pytest.raises(ChemError):
        action()


def test_hermitian_norm_of_a_complex_vector_is_nonnegative() -> None:
    i = turn(Fraction(1, 4))
    assert i * i == -1
    assert dot(vector(i), vector(i)) == 1
    assert norm_squared(vector(i, 0)) == 1
    assert vector(i) + vector(i) == vector(2 * i)
    with pytest.raises(ChemError):
        matrix([i, 0], [0, 1])


def test_hermitian_dot_conjugates_exact_algebraic_entries() -> None:
    i = turn(Fraction(1, 4))
    u = vector(i, 1)
    assert dot(u, u) == 2
    assert norm_squared(u) == 2
    assert dot(vector(i), vector(1)) == i.conjugate
    assert dot(vector(1), vector(i)) == i
    assert vector(i) + vector(i) == vector(2 * i)
    with pytest.raises(ChemError, match="real vectors"):
        cross(vector(i, 0, 0), vector(0, 1, 0))
    with pytest.raises(ChemError, match="cannot mix"):
        vector(i, unknown("x"))
    with pytest.raises(ChemError, match="cannot mix"):
        dot(vector(i), vector(quantity("1 m")))


def test_a_complex_number_wrapped_in_a_quantity_is_not_a_real_entry() -> None:
    i = turn(Fraction(1, 4))
    with pytest.raises(ChemError):
        Quantity(i)  # type: ignore[arg-type]
    for build in (
        lambda: vector(Quantity(i), 0),  # type: ignore[arg-type]
        lambda: matrix([Quantity(i), 0], [0, Quantity(i)]),  # type: ignore[arg-type]
    ):
        with pytest.raises(ChemError):
            build()
    for body in (
        "u = vector(Quantity(turn(1/4)), 0)\n    return show(norm_squared(u).value < 0)\n",
        "u = matrix([Quantity(turn(1/4)), 0], [0, Quantity(turn(1/4))])\n"
        "    return show(det(u).value == -1)\n",
    ):
        program = "from totum import *\n@theorem\ndef t():\n    " + body
        assert not check(program, "w.totum.py").ok


def test_real_vector_operations_refuse_a_complex_entry_that_slipped_in() -> None:
    i = turn(Fraction(1, 4))
    real = vector(1, 2)
    sneaked = Vector(real.entries)
    object.__setattr__(sneaked, "entries", (i, 0))  # a complex vector built round its constructor
    assert norm_squared(sneaked) == 1
    assert dot(sneaked, real) == i.conjugate
    grid = matrix([1, 0], [0, 1])
    object.__setattr__(grid, "rows", ((i, 0), (0, i)))
    with pytest.raises(ChemError):
        det(grid)
    with pytest.raises(ChemError):
        grid @ real


def test_entries_with_different_units_cannot_be_added_by_a_dot_product() -> None:
    metres, seconds = unknown("l", "m"), unknown("t", "s")
    with pytest.raises(ChemError):
        dot(vector(metres, seconds), vector(metres, seconds))


def test_units_carry_through_a_dot_and_a_cross() -> None:
    r, f = unknown("r", "m"), unknown("f", "N")
    work = dot(vector(r, r, r), vector(f, f, f))
    assert work == 3 * r * f
    torque = cross(vector(r, 0, 0), vector(0, f, 0))
    assert torque == vector(0, 0, r * f)


def test_a_vector_does_not_change_and_cannot_be_a_key() -> None:
    x = vector(1, 2)
    with pytest.raises(AttributeError):
        x.entries = (3, 4)
    with pytest.raises(TypeError):
        hash(x)
    assert isinstance(x, Vector)
    assert isinstance(matrix([1]), Matrix)
    assert len(x) == 2
    assert list(x) == [1, 2]
    assert x[1] == 2
    assert vector([1, 2]) == x
    assert -x == vector(-1, -2)
    assert x * 2 == 2 * x == vector(2, 4)
    assert x / 2 == vector(Fraction(1, 2), 1)
    assert isinstance((x / 2)[0], Fraction)
    assert matrix([1, 2], [3, 4]).shape == (2, 2)
    assert repr(x) == "vector(1, 2)"


# --- A formula, a quantity or a fraction scales a vector and a matrix from either side. ---


def _grid(x: Any, y: Any) -> Matrix:
    return matrix([x, y], [y, x])


def test_a_formula_on_the_left_scales_a_vector_as_on_the_right() -> None:
    k, p, q = unknown("k"), unknown("p"), unknown("q")
    assert k * vector(p, q) == vector(p, q) * k == vector(k * p, k * q)


def test_a_formula_on_the_left_scales_a_matrix_as_on_the_right() -> None:
    k, p, q = unknown("k"), unknown("p"), unknown("q")
    assert k * _grid(p, q) == _grid(p, q) * k == _grid(k * p, k * q)


def test_a_product_a_sum_and_a_negation_scale_a_vector_from_the_left() -> None:
    k, p, q = unknown("k"), unknown("p"), unknown("q")
    for factor in (k * p, k + p, -k, k * k * p):
        assert factor * vector(p, q) == vector(factor * p, factor * q)
        assert factor * _grid(p, q) == _grid(factor * p, factor * q)


def test_a_fraction_and_a_whole_number_scale_from_either_side() -> None:
    u = vector(1, 2)
    assert Fraction(1, 2) * u == u * Fraction(1, 2) == vector(Fraction(1, 2), 1)
    assert 3 * u == u * 3 == vector(3, 6)
    assert Fraction(1, 2) * _grid(2, 4) == _grid(2, 4) * Fraction(1, 2) == _grid(1, 2)


def test_a_quantity_scales_a_vector_and_a_matrix_from_either_side() -> None:
    length = quantity("3 m")
    u = vector(1, 2)
    assert length * u == u * length == vector(length, 2 * length)
    assert length * _grid(1, 2) == _grid(1, 2) * length == _grid(length, 2 * length)


def test_a_formula_with_a_unit_scales_a_vector_from_the_left() -> None:
    t = unknown("t", "s")
    assert t * vector(1, 2) == vector(t, 2 * t)


def test_a_claim_about_a_formula_times_a_vector_is_proved() -> None:
    result = check(
        "from totum import *\n"
        'k, a, b = unknown("k"), unknown("a"), unknown("b")\n'
        "@theorem\n"
        "def scaling_from_the_left():\n"
        "    return show(k * vector(a, b) == vector(a, b) * k)\n",
        "left.totum.py",
    )
    assert not result.problems


@pytest.mark.parametrize(
    ("make", "message"),
    [
        (lambda k, u: u * u, r"a vector is scaled by a number: use dot\(u, v\) or cross\(u, v\)"),
        (lambda k, u: k + u, "cannot add a vector and an unknown: add a vector only with a vector"),
        (lambda k, u: u + k, "cannot add a vector and k: add a vector only with a vector"),
        (lambda k, u: k - u, "cannot subtract a vector and an unknown"),
        (lambda k, u: u - k, "cannot subtract a vector and k"),
        (
            lambda k, u: k / u,
            "cannot divide an unknown by a vector: divide a vector by the unknown",
        ),
        (lambda k, u: 2 / u, "cannot divide 2 by a vector: a vector is divided by a number"),
        (lambda k, u: u * 1.5, r"not the float 1.5: use exact\(\.\.\.\)"),
        (lambda k, u: 1.5 * u, r"not the float 1.5: use exact\(\.\.\.\)"),
    ],
)
def test_a_vector_is_refused_where_it_cannot_be_scaled_with_a_message_to_act_on(
    make: Any, message: str
) -> None:
    k = unknown("k")
    with pytest.raises(ChemError, match=message):
        make(k, vector(unknown("p"), unknown("q")))


@pytest.mark.parametrize(
    ("make", "message"),
    [
        (lambda k, m: k + m, "cannot add a matrix and an unknown: add a matrix only with a matrix"),
        (lambda k, m: m + k, "cannot add a matrix and k: add a matrix only with a matrix"),
        (
            lambda k, m: k / m,
            "cannot divide an unknown by a matrix: divide a matrix by the unknown",
        ),
        (lambda k, m: 2 / m, "cannot divide 2 by a matrix: a matrix is divided by a number"),
        (lambda k, m: m * 1.5, "not the float 1.5"),
        (lambda k, m: m * m, "a matrix is scaled by a number: multiply matrices with @"),
    ],
)
def test_a_matrix_is_refused_where_it_cannot_be_scaled_with_a_message_to_act_on(
    make: Any, message: str
) -> None:
    k = unknown("k")
    with pytest.raises(ChemError, match=message):
        make(k, _grid(unknown("p"), unknown("q")))
