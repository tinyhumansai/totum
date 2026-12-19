---
description: How integral takes a definite integral from an exhibited antiderivative, including e to a power, logs, division, and roots.
---

# Definite integrals

`integral(F, rates, by=x, start=a, end=b)` is the integral of how fast the exhibited `F` changes as
`x` runs from `a` to `b`. It is the fundamental theorem of calculus, part 2:

```text
integral from a to b of F'(x) dx = F(b) - F(a).
```

The integral is over the parameter `x` alone. Usually `F` is a polynomial in `x` and in names that
do not change along the integral. Every other name is held fixed. The value is `F(b) - F(a)`.

The language does not search for an antiderivative. You exhibit one. It checks that `F` changes at the
integrand along `rates`, and gives the integral the value `F(b) - F(a)`.

When adjacent definite integrals use the same antiderivative and rates, their endpoint formulas
also show additivity: the value over `[a, c]` is the value over `[a, b]` plus the value over `[b, c]`.
The checker substitutes each integral's endpoints and cancels the shared middle value in exact
algebra. This also works for waves times exponentials. Each piece must meet the rules for its
formula, ends, and domain.

```python totum
# u^2 / 2 changes at the rate u, so the integral of u from 0 to 3 is 9/2 - 0.
u = unknown("u")
area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
assert area == exact("9/2")
```

The assertion passes. The integrand is `change(u**2 / 2, [(u, 1)])`, which is `u`, and the value is
`3**2 / 2 - 0**2 / 2`.

A name that does not change along the integral may still be in `F` and move in the surrounding
motion. The integral then moves with it:

```python totum
# t does not change along u, so the integral of t from 0 to 1 is t.
u, t = unknown("u"), unknown("t")
area = integral(t * u, [(u, 1)], by=u, start=0, end=1)
assert area == t
```

`t` is fixed along the integral, so the integrand is `t` and the value is `t * 1 - t * 0`, which is
`t`.

A second, narrow path takes waves: polynomials in `t`, `sin(t)`, and `cos(t)`, with fixed ordinary unknown
coefficients. It also takes products with `exp(P)`, where `P` is a polynomial in the parameter and fixed
ordinary names. The antiderivative is supplied explicitly; the checker differentiates it independently. Its
rate map is exactly `t' = 1`, and its ends are only zero, one fixed ordinary angle, or `whole_turn(k)`. For example,
the antiderivative below certifies the integral of `exp(-t) * sin(t)`:

```python totum
t, a = angle("t"), angle("a")
antiderivative = -exp(-t) * (sin(t) + cos(t)) / 2
area = integral(antiderivative, [(t, 1)], by=t, start=0, end=a)


@theorem
def damped_sine_area():
    return show(area == (1 - exp(-a) * (sin(a) + cos(a))) / 2)
```

This follows from the exact derivative of the displayed antiderivative. The same rate and end limits apply. The
parts of this topic are on their own pages:

- [The size of a wave](integrals/waves.md): `abs_wave_integral`, and windows that compare integrals.
- [Integration by parts](integrals/by-parts.md): `by_parts`, with the boundary term worked out exactly.

## e to a power

`F` may have e to a power in it: of a polynomial in the parameter and fixed names, or of another e. Such
a formula has a value and a rate at every number, as a polynomial has. So nothing more is asked:

```python
from totum import *

x, b, k = unknown("x"), unknown("b"), unknown("k")


@theorem
def what_has_decayed_by_a_time():
    return show(integral(-exp(-k * x), [(x, 1)], by=x, start=0, end=b) == 1 - exp(-k * b))
```

The integrand is `k * exp(-k * x)`. No order of 0 and `b` is given, as the value holds either way. With e
to a power the rate map is exactly `x' = 1`, and the ends are polynomials in unknowns, as before. The
checker makes each `exp` again at each end, from an atom that is in the list before the integral, or as 1
for the power 0. In a motion such an integral moves as its value does.

## Change variables

Use `integral_substitution` to build two integrals for the same signed area. In the example, the
old variable is `x` and the new variable is `u`, with `x = u**2`.

```python totum
x, u = unknown("x"), unknown("u")
original, changed = integral_substitution(x**2 / 2, by=x, via=(u, u**2), start=2, end=1)


@theorem
def the_change_of_variable():
    return show(original == changed)
```

The original integrates `x` from 4 to 1. The transformed one integrates `2*u**3` from 2 to 1.
Composing the antiderivative with `u**2` supplies the derivative factor `2*u` by the chain rule.
The checker differentiates both antiderivatives and evaluates both sets of ends. This applies to
polynomial maps and polynomial or exponential antiderivatives. The signed identity holds for
reversed ends and maps that change direction.

## Integrate to positive infinity

Use `end=None` for an upper end at positive infinity.

```python totum
t = unknown("t")


@theorem
def exponential_area():
    return show(integral(-exp(-t), [(t, 1)], by=t, start=0, end=None) == 1)
```

The checker considers the antiderivative one term at a time. Each term that depends on `t` must
have a negative rational net slope in its exponential factors. For example, `exp(-2*t + k)`
has slope -2 for any fixed `k`. The remaining factors may be powers of `t`, fixed coefficients,
or bounded sine and cosine factors. If their polynomial degree is `d`, the exponential series
gives `exp(c*t) >= (c*t)**(d+1)/(d+1)!` for `c > 0` and `t >= 1`. Thus each decaying
term has absolute value at most a fixed constant divided by `t`. The finite integral tends to
the sum of the fixed terms of the antiderivative less its value at the start. The checker
refuses a term with a non-affine parameter-dependent exponent or a nonnegative net slope.

## Reuse an integral in another theorem

Use a theorem about a total integral with `using`. With `where`, a total integral can stand
for an ordinary unknown, and a parameter in the earlier theorem can change the integral's
checked endpoint value. A total integral has its value without assumptions about the interval.
The restrictions on substituting wave angles still apply.

## A log, a division, or a root

A log has no value at zero or below. One over something has none where that is zero. A root has no rate
where it is zero. So with any of these in `F` or in its rate, the fundamental theorem holds only between
ends that stay away from such points. The integral is taken where that is shown:

```python
from totum import *

x, b = unknown("x"), unknown("b")


@theorem
def the_integral_of_one_over_x():
    with given(b >= 1):
        with given(x >= 1, x <= b):
            F = log(x)
        return show(integral(F, [(x, 1)], by=x, start=1, end=b) == log(b))
```

`log(x)` is made where `x` is between the ends, as a log is only made where it has a value. Then:

- **The order of the ends has to be shown** where `integral` is called: `start <= end`, or `end <= start`.
  Here it is `b >= 1`. With the ends turned, the value has the other sign.
- **Every root, log, and division has to have a value at each point between the ends,** and a root that
  changes has to be above zero there. This is shown for any one number `x` between the ends, from the two
  facts that say where `x` is, and from what is given that says nothing of `x`. What is given of `x`
  itself does not count: it is about one number, and not about every point.
- **The parameter has no bound,** for the same reason. `unknown("x", above=0)` cannot be the parameter.
- **The rate map is exactly `x' = 1`,** and the ends are polynomials in other unknowns. If `F` or its rate
  divides, each end is one term, as for [`increases`](intervals.md).
- **A claim about the integral asks for all this again,** from what is given where the claim is made. Made
  where `b >= 1` and used where only `b > 0` is given, the integral is a number of which nothing is known.

The proof is the one that [`increases`](intervals.md) has inside, with nothing to show but that each part
has a value. In the file it is a part of the `integral` step. Until that step the second checker knows
nothing of the atom. It is not rewritten as its value, it has no rate, and a claim about it that is taken
for true gives a value to none of its parts: the integral of `1 / x` from -2 to -1 is a number, and
`log(-1)` is not. See [ADR 60](../adr/0060-integrals-of-e-logs-division-and-roots.md).

Each of these was run, and is refused:

| Claim | Why |
| --- | --- |
| `-1 / x` from -1 to 1 is -2 | it is false: `1 / x**2` has no integral across zero, where `1 / x` has no value |
| `x * log(x) - x` from 0 to 1 is -1 | it is true, but `log(x)` has no value at 0 |
| `2 * sqrt(x)` from 0 to `b` | it is true, but the root has no rate at 0 |
| `log(x)` from `a` to `b`, with only `a > 0` and `b > 0` given | the order of the ends is not known |
| how fast the integral of `1 / x` from 1 to `b` changes as `b` moves | its value is shown for ends that stay |
| the same integral in an example with numbers | it has its value only by a proof |
| `t + 0 * sqrt(t**2 - 1)` from -2 to 2 is 4 | its rate has no value between -1 and 1, where the root that cancelled has none |

## What the checker asks

The atom is a certificate, not an axiom. The checker reads all of these:

- `by` is one unknown, and its rate is exactly 1. The integral is along that parameter.
- On the polynomial path, `F` depends only on `by` and on ordinary names that do not change along
  the integral. A name that changes along the integral may not be in `F`: its path would change
  the value.
- On the wave path, the complete rate map is exactly `by' = 1`. Every wave in `F` and in its
  derivative is a sine or cosine of exactly `by`, not of a scaled, shifted, or nested angle. An
  exponential may be of a polynomial in `by` and fixed ordinary unknowns. Every other atom is a
  fixed ordinary unknown coefficient. A wave of a whole multiple of `by`, up to
  ten, is taken, since `sin(2 * t)` is made as `2 * sin(t) * cos(t)`
  ([ADR 57](../adr/0057-a-wave-of-a-multiple-is-made-of-the-waves-of-the-angle.md)). A share
  such as `sin(t / 2)` is not.
- The only end values in the atom are the parameter's. There is no arbitrary value for another name.
- Polynomial ends do not change along the integral. Wave ends are only zero, one fixed
  ordinary unknown angle, or a direct `whole_turn(k)` for a whole `k`.
- Neither of these two paths takes a nested integral or nested wave, and the wave path takes no root or
  inverse. The wave path is not generic substitution. e to a power, logs, division, and roots have the
  two paths above.
- The rate of the antiderivative along `rates` is the integrand, including the chain rule for the
  sine and cosine pair.
- The value is `F(end) - F(start)`, with fixed names left as they are. Substitution replaces the
  parameter and every wave together: `sin(t)` becomes `sin(end)`, never an independent value and
  never a sine of the old angle.

At zero and whole turns, the checker evaluates endpoint sine and cosine exactly at the angle. At a
symbolic ordinary angle, the required `sin(end)` or `cos(end)` atom must already occur before the
integral atom, with exactly that kind and angle. Otherwise the certificate is rejected. The witness
writes those atoms before the integral. No auxiliary endpoint wave value is written or trusted.

For example, this signed K7 combination has value one whole turn:

```python totum
u, a, b = angle("u"), unknown("a"), unknown("b")
k = integer("k")
turn = whole_turn(k)

# Over whole turns the waves come back to where they started.
area = integral(u + a * sin(u) - b * cos(u), [(u, 1)], by=u, start=0, end=turn)
assert area == turn
```

The checker recomputes all of this from the atom. A changed antiderivative or rate is accepted only
if the derivative identity still holds. A changed parameter end gives another value; it does not
reuse the old one. The tests break each of these, and each is refused: a wrong antiderivative, a wrong rate,
a missing or non-fixed parameter end, an auxiliary end value, a missing or wrong-angle endpoint wave, and a
wrong step.

## What it does not do

- **It does not admit an arbitrary changing name or wave.** Only the listed sine and cosine pair of
  the parameter itself can change in the antiderivative. A fixed wave used as a coefficient is also
  outside this fragment.
- Change of variables takes polynomial maps and finite ends. [Integration by parts](integrals/by-parts.md)
  and [absolute-wave windows](integrals/waves.md#a-window) have their own rules.
- **It does not mix waves with logs, division, or roots.** The signed integral path can mix waves
  with e to a polynomial, but `abs_wave_integral` and `by_parts` do not take that combination.
- Non-wave finite ends are polynomials in unknowns. `end=exp(k)` and
  `end=exact_log(2) / k` are refused.
- Theorem placement of an integral's value requires a total integral. Integrals with domain
  conditions, open integrals, and integrals by parts cannot be placed this way.

## The parts

- [Integration by parts](integrals/by-parts.md): `by_parts`, which splits an integral of a product in two and
  works out the boundary term.
- [The size of a wave](integrals/waves.md): `abs_wave_integral`, for a polynomial times `|sin t|` or `|cos t|`,
  in closed form or as a window.
- [Integrals in a proof file](certificates/integrals.md): what the second checker asks of each of these.

## Where it lives

The atom and the `integral` step are in [the certificate file](certificates/integrals.md).
The original polynomial rule is [ADR 33](../adr/0033-definite-integrals-and-ftc.md). The conservative
wave composition is [ADR 35](../adr/0035-wave-aware-ftc-composition.md). e to a power, logs, division, and
roots are [ADR 60](../adr/0060-integrals-of-e-logs-division-and-roots.md).
[ADR 88](../adr/0088-check-exponential-tails-of-integrals.md) describes the limit and placement checks.
