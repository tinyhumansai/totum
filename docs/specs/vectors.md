---
description: How vector and matrix words are written out as scalar formulas, so that a claim about vectors is an ordinary claim.
---

# Vectors and small matrices

A vector is a fixed list of numbers or formulas. A matrix is a fixed grid of them. Every operation on one
is worked out at once, entry by entry, with the scalar arithmetic that the language already has. The
result is an ordinary formula, or a list of them.

Most vector claims are ordinary claims about scalar formulas. For the rank of a formula matrix,
the certificate also records which matrix products establish the rank. See [ADR 42](../adr/0042-vectors-as-scalar-formulas.md).

```python totum
# Two vectors in space, made of six numbers that nobody has chosen.
a, b, c, d, e, f = (unknown(n) for n in "abcdef")
u, v = vector(a, b, c), vector(d, e, f)

# Cauchy and Schwarz, Lagrange's identity, and the triangle inequality.
assert dot(u, v) ** 2 <= norm_squared(u) * norm_squared(v)
assert norm_squared(cross(u, v)) == norm_squared(u) * norm_squared(v) - dot(u, v) ** 2
assert sqrt(norm_squared(u + v)) <= sqrt(norm_squared(u)) + sqrt(norm_squared(v))
```

The first line is Cauchy-Schwarz. The second is Lagrange's identity. The third is the triangle inequality.
All three hold for every `a` to `f`, and each was found by the same search as any other claim.

## The words

| Write | Meaning |
| --- | --- |
| `vector(x, y, z)` or `vector([x, y, z])` | a vector of one or more entries |
| `matrix([a, b], [c, d])` | a matrix, from its rows. The rows must have the same size |
| `u + v`, `u - v`, `-u` | entry by entry. The sizes must match |
| `k * u`, `u * k`, `u / k` | each entry scaled. `k` is a number or formula, never a vector |
| `dot(u, v)` | the sum of the products of the entries; for exact algebraic entries it conjugates the entries of `u` first |
| `cross(u, v)` | the cross product, for size 3 only |
| `norm_squared(u)` | `dot(u, u)`. There is no `norm`: write `sqrt(norm_squared(u))` |
| `m @ v`, `m @ n` | a matrix times a vector, which is a vector, or times a matrix |
| `m + n`, `m - n`, `-m`, `k * m`, `m / k` | entry by entry |
| `transpose(m)` | rows as columns |
| `det(m)` | the determinant of a square matrix, size 1 to 6, by cofactors along the first row |
| `inverse(m)` | the inverse of a nonsingular matrix of exact rational numbers or formulas |
| `rank(m)` | the rank of an exact matrix, as fixed by the current givens |
| `rank_certificate(m)` | a standalone exact rational matrix rank record, with a nonzero minor and an independent kernel basis |
| `null_space(m)` | a tuple of basis vectors for the solutions to `m @ v == 0` |
| `left_kernel(m)` | a tuple of basis vectors `w` for which `transpose(m) @ w == 0` |
| `char_poly(m)` | coefficients of the characteristic polynomial of a square matrix, highest degree first |
| `u == v`, `m == n` | every entry is equal. Each entry's own `==` decides it |
| `u[i]`, `len(u)`, `m.rows`, `m.shape` | reading entries and sizes |

Entries are whole numbers, fractions, quantities, formulas in unknowns, or exact algebraic numbers made
by `turn`. Algebraic entries in vectors support exact addition, subtraction, scaling, and Hermitian
`dot`, which conjugates the left entry in each product. Their dot product stays an `Algebraic`; in
particular, `norm_squared(u)` is a sum of exact probabilities. Vectors that contain algebraic entries
cannot mix them with quantities or formulas. A float is an error, as it is everywhere in the language.
A division of two whole numbers is an exact fraction.

For rational matrices, `inverse`, `rank`, `null_space`, and `left_kernel` use exact row reduction on
whole numbers and fractions. `inverse` raises an error for a singular rational matrix. For formulas,
it uses the cofactor adjugate and divides by the determinant, so it is available only inside a proof
context that gives the determinant as nonzero. The formula path is limited to the determinant's size
bound of 6 by 6. It does not choose pivots or split into cases where a pivot might vanish. The result can
be checked by multiplying it back, entry by entry, with scalar claims that the ordinary certificate
checker verifies. For rational matrices, an identity against an unknown vector is one such claim:

`rank_certificate(m)` uses the exact row reduction to find the rank, one nonzero square minor of that
size, and `columns - rank` null vectors whose selected free coordinates form an identity matrix.
`check_rank_certificate` independently checks the minor, every null vector, and the identity
coordinates. The minor proves rank is at least the recorded value; the independent null vectors
prove it is at most that value. Certificates accept rational matrices up to 32 by 32, checking the
minor with exact elimination independently of `det`'s cofactor size limit.

```python totum
a = matrix([2, 1], [1, 1])
x, y = unknown("x"), unknown("y")
v = vector(x, y)
assert a @ inverse(a) @ v == v
```

For a symbolic matrix, give the range explicitly and show each entry identity:

```python totum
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
```

### Rank and kernels of formula matrices

Use `given` to say which case the returned rank and basis describe.

```python totum
x = unknown("x")
m = matrix([x, 2])


@theorem
def balance_with_a_nonzero_coefficient():
    with given(x != 0):
        assert rank(m) == 1
        (balance_vector,) = null_space(m)
        assert balance_vector[1] == 1
        return m @ balance_vector == vector(0)
```

Each basis vector sets one free coordinate to one and the other free coordinates to zero.
An empty tuple means the only solution is zero. `left_kernel(m)` applies the same method to
`transpose(m)`, so its vectors give linear combinations of the rows that sum to zero.

Row reduction uses rational numbers and dimensionless exact formulas. It divides by a pivot only
when the prover can show that the pivot is nonzero throughout the current givens. It can skip a
column and revisit it after a later pivot. The search can fail even for a fixed-rank matrix if it
cannot establish enough pivots. For example, `rank(matrix([x], [1 - x]))` needs more information to
choose a pivot, although the two entries never vanish together. Give conditions such as `x != 0`
or `x == 0` in separate proof contexts. Calling `rank(matrix([x]))` with no givens also fails,
because its rank is zero at `x == 0` and one elsewhere.

The certificate records the source matrix, pivot column indices, a left inverse of those columns,
and the normalized null vectors. The checker multiplies the left inverse by the pivot columns to
get the identity. This gives the lower bound on rank. It also checks that the matrix kills every
null vector and that their free coordinates form an identity matrix. This gives the upper bound
and proves the vectors span the kernel. See [certificate records](certificates.md).

`char_poly` accepts exact numbers and formulas in unknowns, but not quantities. It returns coefficients
of `x**n + c[1]*x**(n-1) + ... + c[n]`; the indeterminate `x` is implicit. It does not compute
eigenvalues or choose roots. Its formula coefficients can be used in scalar claims, including the
Cayley–Hamilton identity. For a dimensionless 2 by 2 formula matrix, a test also proves and
independently replays the scalar identity `det(x I - m) == char_poly(m)(x)` for an exact unknown `x`.
This uses the ordinary scalar checker, not a new characteristic-polynomial proof rule. The identity
test is limited to 2 by 2 matrices; the existing `det` operation still has its separate 6 by 6 cap.

## What `==` means

`u == v` is `True` if every pair of entries is equal in every case. It stops at the first pair that is not
equal in any case, and says `False`. If a pair is equal in some cases and not in others, it is an error, as
a scalar `==` is. A vector has no `<`: an order on vectors is not one claim, so write the claim on
`norm_squared` or on a `dot`.

## What is refused

These are errors, and never a guess:

- A vector or matrix with no entries, with rows of different sizes, or with an entry that is a float, a
  truth value, a string, or another vector. Matrices and `cross` remain real; exact algebraic complex
  numbers are supported only in vectors. A vector with algebraic entries cannot mix them with a quantity
  or an unknown formula.
- Two vectors of different sizes in `+`, `-`, `==`, or `dot`. Two matrices of other shapes in the same.
- `cross` of any size but 3.
- `det` of a matrix that is not square, or larger than 6 by 6. A cofactor sum has n! terms.
- A vector times a vector with `*`. Say `dot` or `cross`.
- A formula, a number or a quantity added to or subtracted from a vector or matrix, or divided by one.
  Only a vector is divided, by a number: `u / k`, never `k / u`.
- A vector or matrix scaled by a float. Say `exact(...)`.
- A matrix times a vector or matrix of the wrong size, or times anything else with `@`.
- Entries whose units do not add. `dot` of a length with a time is as wrong as `r + t`.

Units go through as they do for scalars: `dot` of lengths and forces is a work, and `cross` gives a torque.

## Vector operations in certificates

For supported symbolic formulas, [`cross`](../../src/totum/vectors.py#L310) records both vectors
and the component of their cross product. [`det`](../../src/totum/vectors.py#L355) records the matrix.
The checker uses the cyclic component formula or the sum over column permutations, respectively,
and checks the result against the scalar formula in the proof. Quantities whose entries use
division or partial functions remain outside these [construction records](certificates.md#arithmetic-construction-records).

What the tests do about this independent library-code obligation:

- `dot`, `cross`, `det`, `@` and `transpose` are compared with separate code on random exact numbers.
  `det` is compared with a sum over permutations, for every size from 1 to 6.
- The 3 by 3 determinant of nine unknowns is shown equal to the sum over permutations, for every value.
- The hand of `cross` is fixed on the three unit vectors.
- Identities that a wrong `cross` or `det` would break are proved: Lagrange's, the triple product, the
  product rule `det(m @ n) == det(m) * det(n)`, and `u x (v x w)`.

## What it does not do

- It does not take a vector of a size that is not known. There is no `n`-vector for a size `n` that is an
  unknown. Each size is a separate, fixed list.
- A symbolic inverse needs a proven nonzero determinant. A formula rank or kernel needs enough
  proven pivots and a provable null basis. Eigenvalues and square roots of squared norms are separate
  calculations.
- It does not take complex matrix entries or a complex `cross`. Exact algebraic complex entries are
  supported only in vectors, where `dot` supplies the conjugate on the left.
- It does not prove a claim about vectors in a different way from claims about numbers. The search stops
  where it stops for numbers: [Limits](every-case-trust.md#limits). A claim that needs a square of a square of
  many entries can be slow.
- Cauchy-Schwarz and the triangle inequality are shown in the tests for sizes 2, 3, and 4. Other sizes
  are not promised. Lagrange's identity is shown for size 3, the only size of `cross`.

## Where it lives

`src/totum/vectors.py`. Vector claims use ordinary scalar certificates, with construction records
where the operations above apply.
Row reduction reuses the exact reduction used to balance reactions. Formula rank and kernel
certificates include matrix operands so the checker can reconstruct the product identities. For points, squared distances, cosines, and an exact lattice
rotation, see [Euclidean geometry](geometry.md); it uses this `Vector` type.
