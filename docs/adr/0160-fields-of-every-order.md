# 160. Fields of every order

- **Status:** Accepted (part A1; part A2 is not done yet)
- **Date:** 2026-12-29

## Context

A field is declared with an order r: it has continuous partial derivatives through order r
([ADR 105](0105-fields-of-unknown-shape-and-first-order-parts.md)), at most 32
([ADR 127](0127-caps-as-a-proof-file-is-read.md)). Physics often says "smooth": a push, a potential, a shape with
every derivative. A statement could say C^32 at most, which is weaker than smooth in that one place, so a claim about
every smooth push could not be said as it is meant.

## Decision

`field("F", "1", of=[y], order=None)` is a field of every order. The file writes `"order": null`, and the words say
"through every order":

```python
x, y = unknown("x"), unknown("y")
F = field("F", "1", of=[y], order=None)


@theorem
def decays_under_any_smooth_small_push():
    with everywhere([F(y) ** 2 <= 1], at=[y], example=[(F, 0)]):
        return lasts([(x, -x + F(x))], [4 - x**2 > 0])
```

```text
field F of (y) through every order, defined at every point
at every point y: -F(y)**2 + 1 >= 0
x changes at the rate -x + F(x)
at first: -x**2 + 4 > 0
so, from then on: -x**2 + 4 > 0
```

It is shown and stated, as a field of any order is:

1. **Every rule asks a field's order only as "at least so much."** A field in a rate needs one order more than its
   index there (ADR 112); a definition that holds a field needs |i| + K (ADR 146, 151); a bound of order b needs
   |i| + b (ADR 147); the chain rule needs the next jet (ADR 125, 138, through `formulas._change`). No step reads an
   order, and no loop runs through one: the checker differentiates an example or a witness as often as each jet's
   index says. So a field of every order (C^infinity) meets every ask, and each rule's argument holds with
   r = infinity: a jet of index j of a smooth field is smooth.
2. **The one comparison** is `atoms._at_least(order, needed)`: `order is None or needed <= order`. Both checkers use
   it at every site. The reader's cap on a declared order is `atom_reader._declarable`. A test walks the source of
   both, module-level code too, and finds no other use of a jet's or a field's order: no ordered comparison with
   one in it; no `==` or `!=` with one as a side; none taken as true or false (in `and`, `or`, `not`, `if`,
   `while`, an `if` expression, `assert`), where None and 0 would both be false; none kept under another name; and
   no jet's order in an f-string. It knows an order as `.order` of a jet (read as `jet`, `one.jet`, `mine`,
   `there`) or a prover field's `_order`. Left to review, as no walk finds them by name: an order passed on to a
   function, returned (`fields_chosen._jet_of`, whose caller drops it), or held in a tuple that is compared whole,
   as a declaration is (`placed`, `atom_reader`), or used as a key (`shapes`, `follow_keys`); and a receiver of
   another name. `is None` is the one ask of an order outside the helpers.
3. **The types are the guard.** `Jet.order` and the prover's `Field._order` are `int | None`, and `mypy --strict`
   (as CI runs it) refuses each comparison of them that does not first ask for None: it found 14 sites in the
   source and 2 in the tests. The reader, which reads the order as JSON, was changed by hand. mypy
   does not see f-strings, so the three printers of a field's order (a field of a motion, a chosen field, a field
   that is not chosen under one choice) print through `atoms._through`, and each has a test of its words.
4. **The index stays capped at 32.** A jet of a field of every order is read only with an index of at most 32, asked
   before the index is held to the order: "a jet of a field of every order has an index of at most 32, so far". The
   prover refuses a 33rd derivative in the same words. At index 32 in a rate, the chain rule asks the next jet, which
   no file may write, and refuses as for any missing jet: "a field derivative needs the next jet at the same
   arguments". The cap is on the index, not on the order of a derivative that a statement speaks of: a bound's
   template may hold a jet of index 32 of a field of every order and bound it through order 32, which speaks of
   derivatives of order 64. That is sound: an example or a witness is a polynomial, a step `partial` there would
   need a jet past 32, which no file holds, and the work is held by the bound's orders (at most 32) and its count,
   spent first. Before this record no statement spoke of a derivative past order 32.
5. **Orders are matched word for word.** Two jets of one field with two orders are two declarations, refused as
   before. A cited statement about F of order 3 does not stand for F of every order, nor the reverse ("a field in a
   motion may stand only for the same field"): sound either way, but `Placed` matches declarations exactly, and no
   program needs more. Keys of definitions hold the order, so a definition that holds a smooth F is not one that holds
   F of order 3.
6. **Examples and witnesses** are polynomials (ADR 113, 121), which have every derivative, so a premise or a choice
   with a field of every order is met as before.

The words of a field of any finite order, and the work of every program that declares none of every order, are as
before: each `_at_least` is one comparison that spends nothing. A field whose order is neither a whole number from 0
to 32 nor null is refused as before ("a field needs a nonnegative integer order"); the prover's words now add ", or
None for a field of every order".

The docstring of `_HIGHEST_ORDER` said that the order is a count of derivatives that the checker's loops run through.
It is not, and this record rests on that: it now says that the loops run through the index.

## What was decided against

- **Stated only, for one wave.** Every ask is "at least", so shown is sound, and the guard is the types.
- **"Of every order"** in the words: it would read "field F of (y) of every order". "Through every order" reads as
  "through order r" does.
- **A grep test alone**, as the design first had: mypy finds every comparison, including those a pattern would miss.
- **Taking a statement about F of order r for F of every order** in `Placed`: sound, but not needed, and ADR 112's
  match is word for word.

## What is not done

- **Part A2, a bound of every order n** ("each partial derivative of V(y) in y of order n, for every whole n >= 0, at
  most C n! r^-n": a Cauchy bound, which says that V is analytic). It is not built. Its form puts a chosen radius r in
  the `where` of a claimed premise (`r > 0`, so that `r ** (-n)` has a value). A chosen number in a claimed `where`
  lets the one who chooses make the premise's domain empty, and so its claim true of nothing (review P-1: with
  C = -1, "at every point y with C - y**2 > 0" holds of no y). That is older than this record and holds of every
  claimed premise. [ADR 162](0162-where-of-what-is-claimed-names-nothing-chosen.md) decided it: the `where` of what
  is claimed names no chosen number or field. So A2 needs another form, with r out of `where` (for example a bound
  written as exp(n log(1/r)) with r > 0 given of the choice); it is not designed yet.
- A number that a motion defines of every order (a definition of `order=None`, ADR 149's K).
- A jet whose index is above 32.

## Consequences

- `"order": null` in a jet; `Jet.order: int | None`; `field(..., order=None)`.
- Tests: `tests/test_fields_of_every_order.py`.
