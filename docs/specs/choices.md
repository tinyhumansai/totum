---
description: How to say more of what same_for_all chooses: a field that is a polynomial, a bound on its partial derivatives, several claims under one choice, and a number that a motion defines at what is chosen.
---

# What is chosen, said more exactly

`same_for_all` says that there are numbers and fields, each made of its own list alone, with which a claim is so
([the claims page](language/claims.md#numbers-the-same-for-all)). This page shows how to say more of what is chosen:
that a field is a polynomial, that its partial derivatives are bounded, that one choice serves several claims, and that
a motion's number at a chosen field is so.

## A field that is a polynomial

A chosen field prints "a field U ... defined at every point", which admits any smooth function, though the checker
takes only a polynomial witness ([ADR 121](../adr/0121-fields-known-to-exist.md)). Where the claim is about a
polynomial, say so with `polynomial=[U]`:

```python totum
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def an_energy_is_kept_on_the_band():
    with given(k > 0):
        return same_for_all(
            [(U, k * q**2 / 2 + q**4)],
            of=[k],
            polynomial=[U],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y - 4 * y**3 == 0],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts(
                    spring, [], throughout=[1 - x**2 > 0], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
```

With `--proofs`, the second checker prints:

```text
k never changes
given: k > 0
there is a polynomial U of (q) and (k), with fractions for its coefficients, with which at every point y with -y**2 + 1 > 0: -k * y - 4 * y**3 + U(y) [jet q=1] == 0, and all that follows is so
x changes at the rate v
v changes at the rate -x * k - 4 * x**3
E never changes
at every moment: -x**2 + 1 > 0
at first: -(1/2) * v**2 + E - U(x) >= 0
so, from then on: -(1/2) * v**2 + E - U(x) >= 0
```

- With no list it reads "a polynomial U of (q), with fractions for its coefficients"; with a list of two, "of (q)
  and (k, m)". The order of the field is not printed, as a polynomial has every derivative.
- Its witness is a polynomial in its coordinates and its list alone, with exact coefficients. It may be a polynomial
  in a whole number N of the list, but not hold `2 ** -N`, which an unmarked witness may
  ([ADR 123](../adr/0123-whole-numbers-in-premises.md)).
- Inside `stated`: `same_for_all([U], of=[], polynomial=[U], show=...)`. A proof must keep the mark, or it prints
  "a field", which is another text.
- Without the mark nothing changes, but that `polynomial` and `coefficients`, like `claim` and `claims` of several
  claims, are words of the lines now, so a `let` with one of them as its name is refused: rename it. Use the mark
  only where the claim is about a polynomial: a field that only has to exist, as a threshold, may have no
  polynomial for it.

See [ADR 139](../adr/0139-a-chosen-field-said-to-be-a-polynomial.md).

## A bound claimed of a chosen field

`claimed_everywhere` may claim `partials_at_most(...)` of a chosen field ([bounds](language/bounds.md)): here a
spring's energy shape U, with U and its first two slopes at most 1 in size on the band |y| < 1, for 0 < k < 1.

```python totum
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=3)


@theorem
def an_energy_shape_bounded_on_the_band():
    with given(k > 0, 1 - k > 0):
        return same_for_all(
            [(U, k * q**2 / 2)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partials_at_most(U(y), of=[y], orders=(0, 2), bound=1)],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts(
                    [(x, v), (v, -k * x)], [], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
```

With `--proofs`, the second checker prints:

```text
k never changes
given: k > 0 and -k + 1 > 0
there is a field U of (q) through order 3, made of k alone besides (q), defined at every point, with which at every point y with -y**2 + 1 > 0: U(y) and each of its partial derivatives in y through order 2 has a value, not above 1 and not below -1, and all that follows is so
x changes at the rate v
v changes at the rate -x * k
E never changes
at first: -(1/2) * v**2 + E - U(x) >= 0
so, from then on: -(1/2) * v**2 + E - U(x) >= 0
```

- It is shown from the witness: each partial of k q^2/2 in the range, at every point of `where`, from what is given
  of the lists alone. Here that is six goals: 1 - k y^2/2, 1 + k y^2/2, 1 - k y, 1 + k y, 1 - k and 1 + k are not
  below 0. When the orders go past the witness's degree, the partials past it are 0, and the bound itself, B >= 0,
  is one more goal.
- The bound B may be a number of the lists, or a chosen number, whose formula is put in at the top. A chosen number is
  not in the template or in the bound's members. Inside `stated`, B may hold a motion's number at the field's value,
  `bound=drift.end(x)(Z(q), q)**2 + 1`, which the words then say has a value
  ([below](#a-number-that-a-motion-defines-at-what-is-chosen)).
- The template is a polynomial in its slots and in jets of chosen fields at polynomials of them, as at every point.
- The prover shows at most 10,000 goals. A witness with `2 ** -N` is not taken in a claimed bound yet.
- Inside `stated` the bound is said, as all that is claimed there.

See [ADR 159](../adr/0159-a-bound-claimed-of-a-chosen-field.md).

## Several claims under one choice

`show` may give a list of claims, two to 32, and each is then so with the one choice: one bound C for the place of
every motion of a spring, and k C for its speed.

```python totum
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
k = unknown("k", above=0)
C = unknown("C")
spring = [(x, v), (v, -k * x)]


@theorem
def it_keeps_its_energy():
    return lasts(spring, always=[], never_falls=[k * x0**2 + v0**2 - k * x**2 - v**2 >= 0])


@theorem
def one_bound_for_the_place_and_the_speed():
    return same_for_all(
        [(C, 1 + 1 / k)],
        of=[k],
        show=lambda: [
            joined(
                [it_keeps_its_energy],
                spring,
                start=[x == x0, v == v0],
                always=[C * (x0**2 + v0**2) - x**2 >= 0],
            ),
            joined(
                [it_keeps_its_energy],
                spring,
                start=[x == x0, v == v0],
                always=[C * k * (x0**2 + v0**2) - v**2 >= 0],
            ),
        ],
    )
```

With `--proofs`, the second checker prints:

```text
k never changes
given: k > 0
there is a number C, made of k alone, with which each of these 2 claims is so
claim 1 of 2:
x changes at the rate v
v changes at the rate -x * k
x0, v0 never change
at first: x - x0 == 0 and v - v0 == 0
so, from then on: -x**2 + x0**2 * C + v0**2 * C >= 0
claim 2 of 2:
x changes at the rate v
v changes at the rate -x * k
x0, v0 never change
at first: x - x0 == 0 and v - v0 == 0
so, from then on: -v**2 + k * x0**2 * C + k * v0**2 * C >= 0
```

- What is said once, above the claims: the whole numbers, the motions that define numbers, what the lists hold and
  what is given of them, and the line of what is chosen with all that is claimed of it.
- Each claim is checked as one claim of `same_for_all` is, and every claim must give each number the same formula,
  each field the same witness, and the lists the same givens.
- A number or field need be named by one claim only: a claim that does not name it is true whatever it is. This
  holds inside `stated` too, and for what a number is made of.
- `claimed_everywhere(..., show=lambda: [A, B])` puts what it claims in both claims, and prints it once.
- The claims are of one rule, all with `exact` or none. Inside `stated`, the numbers and fields are alone, as for one
  claim.

See [ADR 140](../adr/0140-several-claims-under-one-choice.md).

## A field made of fields of the statement

Inside `stated`, the list of a chosen field may hold fields of the statement, as it holds unknowns: for every small
push D of a spring there is a place Z(q) where the spring meets it, and Z is made of D.

```python totum
k, eps, q, y, a, b = (unknown(n) for n in ("k", "eps", "q", "y", "a", "b"))
D = field("D", "1", of=[y], order=2)
Z = field("Z", "1", of=[q], order=1)
SMALL = everywhere([D(y) ** 2 <= eps**2], at=[y], example=[(D, 0)])


@theorem
def a_square_is_never_below_zero():
    return show(a**2 >= 0)


@theorem
def a_rest_place_for_every_small_push():
    with stated("for every small push D there is a place Z(q) where the spring meets it"):
        with given(k > 0, eps > 0), SMALL:
            return same_for_all(
                [Z],
                of=[(Z, [k, eps, D])],
                show=lambda: claimed_everywhere(
                    [k * Z(q) - D(Z(q)) == 0],
                    at=[q],
                    show=lambda: goes(
                        [(a, 0), (b, 0)],
                        [b > 0],
                        [ending("held", says(always=[Z(a) ** 2 >= 0]))],
                        example=[a == 1, b == 1, k == 1, eps == 1],
                    ),
                ),
            )
```

With `--proofs`, the second checker prints for it:

```text
field D of (y) through order 2, defined at every point
k, eps never change
given: k > 0 and eps > 0
at every point y: eps**2 - D(y)**2 >= 0
there is a field Z of (q) through order 1, made of the field D, k, eps alone besides (q), defined at every point, with which at every point q: k * Z(q) - D(Z(q)) == 0, and all that follows is so
a changes at the rate 0
b changes at the rate 0
at first: b > 0
for each motion from such a start, it goes one of these ways, which is then true of it:
the way 'held' says that all of this is so
from the start on: Z(a)**2 >= 0
```

- D's line, and what D is taken to be, print before the line of what is chosen: so it reads "for every D with ...,
  there is Z made of D". Fields of the list come first in "made of", by name, as "the field D", then the unknowns.
- A premise taken for true that names a field of a list is a premise of the lists. It names nothing but the fields
  and members of the lists and its own points ("... names what no list holds, so far: put it in the list"), and its
  example, made of the field's coordinates and the lists, meets it from what is given of the lists alone, as it
  prints above what is chosen.
- What is claimed of Z may name D, as it may name Z's unknowns, and so may a motion in it that holds D
  ([ADR 156](../adr/0156-numbers-a-motion-defines-in-what-is-claimed.md)); a field in no list of a chosen field that
  it names is refused, as before.
- No given names a field then ("say it in a premise"). Under one choice, each claim takes the same premises of the
  lists, which print once above the claims.
- A number's list holds no field, nor a polynomial's, nor a list a chosen field. A shown `same_for_all` refuses it:
  "a field made of another field is said, not shown, so far".

See [ADR 157](../adr/0157-a-field-chosen-after-fields.md).

## A number that a motion defines, at what is chosen

Inside `stated`, what is claimed of a chosen field may hold a number that a motion defines at the field's value: a
place that a pushed spring comes back to after one unit, at each phase of the push.

```python totum
x, w, c, x1, w1 = (unknown(n) for n in ("x", "w", "c", "x1", "w1"))
drift = follow(
    "drift",
    [(x, -x + sin(w)), (w, 1), (c, 1)],
    of=[x1, w1],
    start=[(x, x1), (w, w1), (c, 0)],
    clock=c,
    at_time=1,
)
q, a, b = unknown("q"), unknown("a"), unknown("b")
Z = field("Z", "1", of=[q], order=2)


@theorem
def a_square_is_never_below_zero():
    return show(a**2 >= 0)


@theorem
def a_cycle_of_the_pushed_spring():
    with stated("there is a place Z(q) that the pushed spring comes back to after one unit"):
        return same_for_all(
            [Z],
            of=[],
            show=lambda: claimed_everywhere(
                [drift.end(x)(Z(q), q) - Z(q) == 0],
                at=[q],
                show=lambda: goes(
                    [(a, 0), (b, 0)],
                    [b > 0],
                    [ending("back", says(always=[drift.end(x)(Z(a), a) - Z(a) == 0]))],
                    example=[a == 1, b == 1],
                ),
            ),
        )
```

With `--proofs`, the second checker prints for it:

```text
motion drift of (x1, w1): x changes at the rate -x + sin(w), w changes at the rate 1, c changes at the rate 1 (its clock); at first: x - x1 == 0 and w - w1 == 0 and c == 0; it ends at the moment c is 1
drift.x, drift.w, drift.c of (x1, w1) are x, w, c at that moment; each has a value only where 1 is above 0, and the motion goes on until that moment
there is a field Z of (q) through order 2, made of (q) alone, defined at every point, with which at every point q: drift.x(Z(q), q) has a value, and -Z(q) + drift.x(Z(q), q) == 0, and all that follows is so
a changes at the rate 0
b changes at the rate 0
at first: b > 0
for each motion from such a start, it goes one of these ways, which is then true of it:
the way 'back' says that all of this is so
from the start on: -Z(a) + drift.x(Z(a), a) == 0
```

- The claim says that the number has a value at each point: a comparison with a number that has no value is not so.
  So a field at which the motion's number has none meets no such claim.
- Its arguments are made of the points, the chosen fields, the numbers of the lists and other such numbers, and it is
  in a polynomial: no root, one over, wave, e to a power or log around it or inside it.
- A chosen field at such a number is taken too: `W(drift.end(x)(p, q), q) - p == 0` at every (p, q).
- It is said, not shown: a shown `same_for_all` refuses it, as no step gives the number a value at a witness. A
  motion that holds a field, `push` with a force D, is not read there, at any depth: "what is claimed of what
  same_for_all chooses reads field D through motion push ...", unless D is in the list of a chosen field that it names
  ([fields made of fields](#a-field-made-of-fields-of-the-statement)). Nor is such a number in `where`, in a premise taken
  for true, or in the template of a bound claimed at every point.
- A first derivative there, `drift.end(x, by=x1)(Z(q), q)`, needs no `along`, as in every stated claim
  ([ADR 155](../adr/0155-derivatives-in-the-start-said.md)).

See [ADR 156](../adr/0156-numbers-a-motion-defines-in-what-is-claimed.md).
