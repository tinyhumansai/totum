# Exact Euclidean geometry

`point` uses Totum's existing `Vector` with two or three exact coordinates. `distance_squared` and
`cosine` are ordinary scalar formulas, so claims about them use the existing `show` search and
certificate checker.

```python
from fractions import Fraction
from totum import distance_squared, point

assert distance_squared(point(0, 0), point(Fraction(3, 2), 2)) == Fraction(25, 4)
```

This squared distance is exactly `25/4`. The coordinates may also be unknown formulas; a claim about
the resulting squared distance is proved as a scalar claim.

`cosine(a, b)` is `dot(a, b) / sqrt(dot(a, a) * dot(b, b))`. Both vectors must be nonzero wherever a
claim uses the cosine. State `norm_squared(a) > 0` and `norm_squared(b) > 0` with `given` or prove
them with `show`; division by a length that could be zero is refused. The cosine remains a scalar
formula, and its range or other properties are proved with the usual `show` operation.

Points are vectors of size two or three. Distances and cosines require matching sizes. Coordinates
must obey the exact scalar and unit rules of vectors; floats are refused. This adds no second vector
type and no angle approximation.


## Rotations of periodic lattices

Check an order claimed for a rotation given in the basis of a periodic lattice.
Cycling the three coordinates of a cube is a rotation about its body diagonal.

```python totum
crystals = use("crystals")
cycle = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
metric = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
assert crystals.crystallographic_restriction(cycle, metric, 3)
assert not crystals.crystallographic_restriction(cycle, metric, 5)
```

The Gram matrix records the dot products of the lattice basis vectors. The transform must
have integer entries and determinant one and preserve a positive definite rational Gram
matrix of the same dimension. The library law also requires the proposed order to be a
positive integer. Inside this range it tests whether that order is correct.

Call the built-in `crystallographic_restriction(transform, metric)` to obtain the
`CrystallographicRotation` itself. Its `trace` is the sum of the transform's diagonal entries,
and `order` is the smallest positive power that gives the identity. Pass its `certificate`
to `check_crystallographic_certificate` to verify the hypotheses and conclusion independently.

In an orthonormal basis the rotation has planar trace `2 cos θ`. In three dimensions the
fixed axis adds one to the trace. The trace is unchanged by a change of basis, so the
planar contribution is an integer between −2 and 2. The five values −2, −1, 0, 1, 2 give
orders 2, 3, 4, 6, 1 respectively. [International Tables for Crystallography, Vol. A, §8.1.5](https://it.iucr.org/Ab/ch8o1v0001/sec8o1o5/)

A finite-order integer transform also admits a rational Gram matrix even when its physical
Gram matrix is irrational. Sum the Gram matrices of the powers of the transform from the
identity up to the power just before it repeats. The sum is positive definite and preserved
because the transform cycles the terms.

The computation is exact. The check covers orientation-preserving rotations in two or three
dimensions. It refuses reflections, shears, and mismatched or inexact matrices.
