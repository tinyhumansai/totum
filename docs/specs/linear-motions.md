---
description: Exact formulas and certified Taylor bounds for small linear systems.
---

# Matrix exponentials and linear motions

## Use a state in a theorem

Give `linear_motion(A, initial).at(t, rates=[...])` a dimensionless unknown time to get a
vector of exact formulas. List each rational eigenvalue of `A` once. This two-compartment
model has rates `c₁' = -3 c₁ + c₂` and `c₂' = 2 c₁ - 2 c₂`.

```python totum
t = unknown("t", role="parameter", description="Elapsed time in model units")
drug = linear_motion([[-3, 1], [2, -2]], [1, 0])
central, peripheral = drug.at(t, rates=[-1, -4])


@theorem
def total_drug():
    return show(central + peripheral == exp(-t))
```

The two rate equations add up to `(c₁ + c₂)' = -(c₁ + c₂)` and the starting total is 1.
The theorem reads the two state coordinates as ordinary scalar formulas.

With symbolic time, `expm(A, t, rates=[...]).value` gives the corresponding matrix of formulas.
Each eigenvalue contributes an exponential times a matrix polynomial. A Jordan block of
size `m` can contribute powers up to `t**(m-1)`. Omitting `rates` uses the single rate zero,
which covers nilpotent generators. The generator still has one to six rows. The symbolic
form requires a full rational spectrum and has zero approximation error. Matrices with
irrational or complex eigenvalues can use the rational-time Taylor bound below.

The symbolic certificate lists the generator and the rational coefficient matrices of each
polynomial in ascending order. For rate `r`, the checker compares
`(k + 1) C[k+1] + r C[k]` with `A @ C[k]` for every coefficient, using zero above the
degree. This proves `M' = A M`. The sum of constant coefficients must be the identity,
which proves `M(0) = I`. Uniqueness for a linear differential equation then gives
`M(t) = exp(A t)` for all real `t`. The state vector is `M(t) @ initial`.

## Evaluate at a rational time

`expm(A, t)` computes the matrix exponential for a small exact rational matrix. If `A` is
nilpotent, it returns the finite series exactly. For a nonnilpotent matrix, give a Taylor `degree`;
the result includes a rational error bound if `||A||∞ |t| < 1`.

```python
from fractions import Fraction
from totum import linear_motion

drug = linear_motion([[-3, 1], [2, -2]], [1, 0])
state = drug.at(Fraction(1, 10), degree=4)
print(state.values)
```

This prints `(Fraction(179651, 240000), Fraction(3751, 24000))`. The model is the two-compartment
system `c₁' = -3 c₁ + c₂`, `c₂' = 2 c₁ - 2 c₂`, starting from `(1, 0)`. Each `MotionState` carries
an absolute error bound for each coordinate; here it is `4/28125`.

The Taylor value is `I + At + (At)²/2! + ... + (At)^n/n!`. Its certificate is checked
independently by reconstructing the series from the generator. `MotionState.certificate` also
includes the initial vector and resulting state; `check_linear_motion_certificate` checks their
matrix product and propagated error bound. If `z = ||A||∞ |t| < 1`, the
omitted tail has norm at most `z^(n+1) / ((n+1)! (1-z))`. This follows from the induced matrix norm
and the geometric bound `exp(z) <= 1/(1-z)`. `check_exponential_certificate` rechecks the exact
series and the bound. For `linear_motion`, the state error is this matrix bound times the infinity
norm of the initial state.

The generator must be a square rational matrix of size at most six. Taylor degree is from zero to
64. A nonnilpotent matrix needs a supplied degree and the norm condition above. There is no general
eigenvalue or algebraic-eigenvalue solver, and no Taylor error guarantee when `z >= 1`. The state is
an exact rational Taylor value with a bound, not an exact evaluation of the exponential.
