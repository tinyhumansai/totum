---
description: Show that a formula has exactly one root between two ends, with a sign change and a rise, and what the checker checks.
---

# One root between two ends

A claim about numbers says what is so for every number. `root_between` says that a number exists, and that it
is the only one: a formula `f` of an unknown `u` is zero at one number `r` between two ends.

```python totum
u, r = unknown("u"), unknown("r")


@theorem
def a_rising_cubic_has_one_root():
    """u^3 + u - 2 has one root from 0 to 2, and none other."""
    return root_between(u**3 + u - 2, by=u, start=0, end=2, rising_by=1, at=r)
```

The checker says:

```text
so, there is exactly one number r with: r >= 0 and -r + 2 >= 0 and r + r**3 - 2 == 0
```

## The words

`root_between(f, by=u, start=a, end=b, rising_by=c, at=r)`

- `f` is a formula of `by`, as in [`increases`](intervals.md): a polynomial, or with division, roots, waves, `exp`,
  and `log` where each has a value between the ends. A formula that divides by `u` is written for a `u` that is
  given between the ends, as [there](intervals/waves-roots-quotients.md#division).
- `by` is an unknown without a bound. `a` and `b` are polynomials that are not about `by`, and for a formula that
  divides each is one term. `c` is a number or a formula that is not about `by`.
- `at` is a new unknown without a bound, which stands for the root. Nothing else may say a word of it, and what
  is given may not be about `by`.

## What it shows

From what is given, and `using`:

1. `a <= b`.
2. `f(a) <= 0`, and 3. `f(b) >= 0`.
4. `c > 0`.
5. `f - c u` does not fall from `a` to `b`, by [`increases`](intervals.md). So `f` has a value and a rate at each
   number between, and the rate is at least `c`.

Then, for every number that meets what is given, there is one `r` with `a <= r <= b` and `f(r) == 0`, and no other
number between the ends has `f` at zero. Existence is the intermediate value theorem, as `f` is continuous and goes
from not above zero to not below zero. Uniqueness is the mean value theorem: `f(y) - f(x) >= c (y - x)`, which is
above zero for `x < y`.

A bound that fails is refused with its reason: a formula above zero at the start, below zero at the end, a rise of
zero, or one that is not kept (`rising_by=2` for `u^3 + u - 2`, whose slope is 1 at `u = 0`).

```python totum
u, r = unknown("u"), unknown("r")
a, b = unknown("a", above=0), unknown("b")


@theorem
def one_over_u_crosses_one_root():
    """u - 1/u - 1 has one root between a <= 1 and b >= 2 (it is the golden ratio, 1.618...)."""
    with given(a <= 1, b >= 2, b > a):
        with given(u >= a, u <= b):
            f = u - 1 / u - 1
        return root_between(f, by=u, start=a, end=b, rising_by=1, at=r)
```

## What the checker checks

The rule is `root` in [the certificate file](certificates.md), and `_check_root` is the part of `certificates.py` that
trusts nothing of the prover. It makes the statement again from the formula, the ends, and the rise, and refuses any
other. Each of the five things has a proof of its own, and the fifth has to contain an `increases` step of
`f - c u` between those ends. The tests change the rise, the ends, the goal, the root, and the proofs of a file,
and each is refused. [ADR 80](../adr/0080-one-root-between-two-ends.md) says why.

## What it does not do

- It does not say which number `r` is. It says nothing of a root outside the ends, or of another root of a formula
  that does not rise there.
- `r` is not any number: nothing builds on `f(r) == 0`. No other rule takes a `root` statement.
- What is given has to be met by some numbers, or the claim is about nothing. This is so for every claim about
  numbers, and is not asked here.

The first law that uses it is [`collinear_orbits`](../../src/lib/motion/collinear_orbits.totum.py): three masses
on a line keep their shape for exactly one ratio of the gaps, for any three masses above zero.

## A unique root in a box

A root box proves both existence and uniqueness by strict inclusion. A
[polynomial witness term](language/claims.md#existential-claims-and-refutations) exhibits a particular
value and proves its comparison by substitution. A root box can enclose an irrational root without
expressing that value as a polynomial term.

`root_in` checks whether a square system of rational polynomials has exactly one common root in a
box. It uses the Krawczyk operator: an interval enclosure of the Newton map, preconditioned by a
rational rescaling of the inverse Jacobian at the box center. A strict inclusion of that image
inside the box proves existence and uniqueness. Each image interval has half-width smaller than
the corresponding box half-width. The interval Jacobian therefore bounds the preconditioned
map's derivative norm below one when each coordinate is scaled by its box half-width. The map
has a unique fixed point by the contraction mapping theorem, and the nonsingular preconditioner
makes that fixed point a root of the original system.

```python
from fractions import Fraction
from totum import root_in, unknown

x, y = unknown("x"), unknown("y")
root = root_in([x**3 - 2, y - 1], [x, y], [(1, 2), (0, 2)])
print(root.bounds)
```

The bounds are `((Fraction(1, 1), Fraction(2, 1)), (Fraction(0, 1), Fraction(2, 1)))`. They
enclose the unique common root. The certificate is `root.certificate`; pass it to
`check_krawczyk_certificate` to recheck it using only exact rational arithmetic. The checker reads
the polynomial coefficients, recomputes the interval Jacobian and Krawczyk image, checks the
preconditioner is nonsingular, and requires strict inclusion.

The variables must be distinct, dimensionless plain unknowns. The system must have the same number
of equations as variables, and may have at most six variables. Equations may use only those
variables, with powers no higher than 64. Box ends must be exact integers or fractions with positive width. The Jacobian at the
center must be invertible, and a rational rescaling of its inverse must give a Krawczyk image
strictly inside every interval; the search tries the inverse and eleven successive halvings. If
none gives a strict inclusion, `root_in` raises `ChemError`.

The interval result is a `RootBox`, not a new unknown that can be substituted into later formulas.
This operation establishes a root and uniqueness inside the supplied box; it does not locate roots
outside that box or prove anything about a model beyond the polynomials provided.
