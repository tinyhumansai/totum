---
description: Bounded real functions, their domains, and the derivative and monotonicity claims they support.
---

# Real functions with bounds

Use these functions to compute a quantity with an error bound or to write an exact
formula in unknowns. This proof checks that arctangent rises from 0 to 1.

```python totum
x = unknown("x")


@theorem
def arctangent_rises():
    return show(increases(atan(x), by=x, start=0, end=1, strict=True))
```

All seven functions take dimensionless arguments. Angles are in radians. The
derivatives below are with respect to the argument. The prover applies the chain rule
when the argument is itself a formula.

| Function | Definition and bound for numerical work | Derivative and monotonicity |
| --- | --- | --- |
| `atan(x)` | The integral of `1 / (1 + t**2)` from 0 to `x`. Reciprocal and angle identities reduce numerical work to an alternating series on `[-1/2, 1/2]`. The first omitted term bounds the tail. | `1 / (1 + x**2)`. Strictly increasing on the real line. |
| `erf(x)` | The integral of `exp(-t**2)` from 0 to `x`, times `2 / sqrt(pi)`. On the numerical domain `[-1, 1]`, the first omitted term bounds the alternating tail. | `2 * exp(-x**2) / sqrt(pi)`. Strictly increasing on the real line. |
| `fresnel(x)` | The pair of integrals of cos(πt²/2) and sin(πt²/2) from 0 to x. An integrated Taylor series or integration by parts encloses the pair, including the input error. | Numeric only. |
| `gamma(x)` | The integral of `t**(x - 1) * exp(-t)` for positive `t`. Integers and half-integers use exact factorials and a bounded square root of pi. Other rational inputs use the positive integral series and a bounded tail. | The same integral with an extra factor `log(t)`. Strictly decreasing for `0 < x <= 1` and strictly increasing for `x >= 2`. |
| `tan(x)` | `sin(x) / cos(x)`, using the bounded wave series. The cosine must exclude zero throughout the numerical enclosure or the symbolic interval under proof. | `1 / cos(x)**2`. Strictly increasing on every interval that avoids a pole. |
| `sinh(x)` | `(exp(x) - exp(-x)) / 2`, with bounds propagated from the exponential series. | `cosh(x)`. Strictly increasing on the real line. |
| `cosh(x)` | `(exp(x) + exp(-x)) / 2`, with bounds propagated from the exponential series. | `sinh(x)`. Strictly decreasing up to 0 and strictly increasing from 0. |
| `tanh(x)` | `(exp(x) - exp(-x)) / (exp(x) + exp(-x))`, with bounds propagated through the quotient. | `1 - tanh(x)**2`. Strictly increasing on the real line. |

Gamma is strictly convex on the positive reals. Differentiating its integrand
twice adds a factor `log(t)**2`, which is positive except at `t = 1`.
The equal values `gamma(1) = gamma(2) = 1` give a horizontal secant, so the
derivative is negative at and below 1 and positive at and above 2. Symbolic Gamma
needs a proof that its argument is positive. The numeric evaluator takes exact
positive arguments. For non-integer and non-half-integer arguments it allows up to
60,000 recurrence steps to reduce the argument to `0 < x <= 2`. It splits the
integral at an integer `T` set by the precision. On `[0, T]` the terms from
`exp(T - t)` are positive and their remaining ratios are at most 1/2 when the
sum stops. Beyond `T` the integrand is bounded by `t * exp(-t)`, whose integral
there is `(T + 1) * exp(-T)`. The symbolic error function takes any real argument, while
a numeric input and its error bound must fit within `[-1, 1]`.

At default precision, the bounds for `gamma(1/2)` and `erf(1)` have radii
below `10**-47`. The numeric bounds enclose computed constants. The derivative
and monotonicity claims come from the exact integral or from the exact elementary
operations, with the same domain premises checked during certificate replay.

Gamma replay supports the first derivative. The standalone checker cannot in
general evaluate the new integral atoms in a witness for a `given` clause.
Give conditions on their arguments, as in the example. Interval proofs still
require the supported smooth formula forms, including restrictions on reciprocals
that are hidden inside a function argument.

Definitions follow the NIST Digital Library of Mathematical Functions.
[Arctangent](https://dlmf.nist.gov/4.23.E3), [error function](https://dlmf.nist.gov/7.2.E1),
[Gamma](https://dlmf.nist.gov/5.2.E1).

The Fresnel integrals use the real-axis normalization in [DLMF §7.2(iii)](https://dlmf.nist.gov/7.2.iii).
For large arguments the calculation subtracts a bounded tail from the limiting pair (1/2, 1/2).

## Incomplete Gamma

Use the bounded half-area endpoint to recover half of the complete area:

```python totum
b = gamma_median(3 / 2)
assert agrees(lower_gamma(3 / 2, b), gamma(3 / 2) / 2)
```

`lower_gamma(a, x)` encloses the integral of `t**(a - 1) * exp(-t)` from zero
to `x`. The exact dimensionless shape `a` is above zero and at most 64.
The dimensionless endpoint can carry a bound whose lower end is nonnegative.
The routine integrates the positive series for `exp(x - t)` and bounds the
omitted terms by a geometric series. For very large endpoints it encloses
the integral between its value at a finite cutoff and complete Gamma.

`gamma_median(a)` encloses the unique endpoint where this integral equals
half of `gamma(a)`. It takes exact shapes from 1 to 64 and narrows a bracket
only on certified signs. Before rounding, the width is at most
`a / 2**min(64, precision_bits // 2)`. Both functions are numeric.
