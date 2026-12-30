# A bound on every partial derivative at once

`partials_at_most(f, of=[x1, ..., xn], orders=(a, b), bound=B)` says that each partial derivative of `f` in the
unknowns `of`, of an order from `a` to `b`, has a value and is at most `B` in size. It is one claim, however many
partial derivatives that is: through order 9 in six unknowns it stands for 5,005 claims. `f` may be a list of
formulas, all in one unit: the bound is then on every partial of each. The unknowns of `of` have no unit. With
`a = 0` the formula itself is among them. See [ADR 147](../../adr/0147-a-bound-on-every-partial-at-once.md).

## At every point

`everywhere` takes it for true of fields at every point, with an example that meets each of its partials:

```python
from totum import *

x, v, y = unknown("x"), unknown("v"), unknown("y")
F = field("F", "1", of=[y], order=4)
SMALL = everywhere(
    [partials_at_most(F(y), of=[y], orders=(0, 3), bound=1)], at=[y], example=[(F, 0)]
)


@theorem
def spring():
    with SMALL:
        return lasts([(x, v), (v, -x + F(x))], always=[x**2 + v**2 + 1 > 0])
```

The second checker prints (`python -m totum.certificates proofs.json`, a real run):

```text
spring
  field F of (y) through order 4, defined at every point
  at every point y: F(y) and each of its partial derivatives in y through order 3 has a value, not above 1 and not below -1
  x changes at the rate v
  v changes at the rate -x + F(x)
  at first: x**2 + v**2 + 1 > 0
  so, from then on: x**2 + v**2 + 1 > 0
```

At every point the formulas are polynomials in their unknowns and in fields at polynomials of them. A field needs
its order: a jet of order j bounded through order b needs a field of order j + b at least. The example is checked
against each partial in the range up to its degree, and against `B >= 0` past it.

## In what `show` claims

`show` may claim it of any formula of sums, products, roots, divisions, waves, `atan`, `erf`, fields and numbers
that a motion defines (these through order 1, or through K of a motion of `order=K`, [ADR
149](../../adr/0149-derivatives-of-any-order-of-numbers-a-motion-defines.md)). The second checker reads `exp` and `log` of the unknowns too, but
`partials_at_most` cannot write such a template yet: it refuses one with "e to a power, or a log, cannot be put in
for another name yet" ([ADR 147](../../adr/0147-a-bound-on-every-partial-at-once.md)).

```python
x1, x2 = unknown("x1"), unknown("x2")


@theorem(example=[x1 == 1, x2 == 0])
def near_a_point_mass():
    with stated("the potential of a point mass is bounded with its partials away from it"):
        with given(x1**2 + x2**2 >= 1):
            return show(
                partials_at_most(1 / sqrt(x1**2 + x2**2), of=[x1, x2], orders=(0, 2), bound=6)
            )
```

```text
so: (1 / (sqrt(x1**2 + x2**2))) and each of its partial derivatives in (x1, x2) through order 2 has a value, not above 6 and not below -6
```

An example checks each of its partials there, exactly, up to 10,000 of them.

## How a proof reads it

A written proof uses a bound with the step `["partial", fact, k, alpha]`: from a fact `B - P >= 0` it gives the
two bounds of one partial, worked out by the second checker, of the k-th formula at the multi-index `alpha`. It
shows one with `["all_partials", P, B]`, once both bounds of every partial in the range are facts. The prover
takes neither step in its search yet: a claim that needs one is stated, or proved by a written proof.

## Where it stops

- It is only in a claim of `show`, of `everywhere`, and of what `claimed_everywhere` claims of a chosen field, which is
  shown from the witness by each of its partials ([what is chosen](../choices.md#a-bound-claimed-of-a-chosen-field),
  [ADR 159](../../adr/0159-a-bound-claimed-of-a-chosen-field.md)): not in `given`, a motion's claims, a way of
  `goes`, or an ending of `tells`. Each is refused by name.
- It is an upper bound on the size of each partial alone: no lower or strict bound, and no other norm.
- At every point, no root, division, `exp` or `log` of the points in its formulas.
- A number that a motion defines is bounded through order 1 at most, or K of a motion of order K. Of order 1 only
  one whose definition holds no number of another definition and no field. Of order 2 or more it is a number of the
  motion itself, not of a tangent, and never a derivative of a number; but of a motion of order K that holds a field
  or another's numbers a tangent's number is bounded through K - 1, as its line says ([ADR
  151](../../adr/0151-orders-of-definitions-that-hold-fields-or-others-numbers.md)). The prover writes a stated
  goal through order 1 of a number of a definition that holds a field or another's numbers, as no instance is asked
  of one ([ADR 152](../../adr/0152-examples-that-name-a-fields-value.md)), but under a premise at every point its
  instance is asked all the same. It writes a stated goal of order 2 or more of such a number of any definition, or
  of order 1 or more of a tangent's number, with no example, as no theorem of `meets` can show such a partial at one
  ([ADR 153](../../adr/0153-the-prover-writes-higher-orders-of-defined-numbers.md)); an example of one is refused,
  "... as no theorem of `meets` shows it there". Under a premise at every point it asks an example all the same, which
  has to meet what is given, and it does not work such a goal out there (part 2 of ADR 153). Of
  order 1 of a plain definition's number it checks each partial at the example, by a theorem of `meets`.
- With orders `(0, 0)` it is the formula alone, printed so: "f has a value, not above B and not below -B".
- `use` of a claim about numbers that holds a bound puts each jet of a field that the bound is of in for the same
  jet only, at the arguments put in: the bound speaks of the field itself.
- "Has a value" is asked as it is said: of each atom of the formula as written, before the members make it simpler.
  A bound of `log(x)` in x is not shown where `log(x)` has no value, though its derivative leaves the log out, and
  one of `s * log(t)` is not shown at `(0, -1)`, though the formula there is 0.
- "Has a value" is taken as it is said too. From a bound, `partial` gives a value to nothing: it asks one of the
  formula at the members, and of what else the derivative is written with: one over a root or a log, e to -x**2 for
  erf, a derivative of a number that a motion defines. A jet, and a wave of what has a value, have one by
  themselves. The slope of `sqrt(x**4)` is `2 x`, but it is written `2 x**3 / sqrt(x**4)`, so at 0 a bound of it
  gives nothing of its slope; where `sqrt(x**4) > 0` is shown, `exists` gives one over it a value.
- An atom at the members is found as it is written. `sin(x**2 * (1/x))` is not taken for `sin(x)`, though the two
  are the same wherever `1/x` has a value: write `sin(x)` among the atoms, as a written proof writes each atom.
