# 159. A bound on partial derivatives claimed of a chosen field

- **Status:** Accepted
- **Date:** 2026-12-29

## Context

[ADR 147](0147-a-bound-on-every-partial-at-once.md) lets `everywhere` take `partials_at_most(...)` for true of
fields, and checks a premise's example against each partial of the example in the range. It left out a bound
"claimed of what `same_for_all` chooses": inside `claimed_everywhere`, both checkers refused it ("a bound on partial
derivatives is not claimed of what same_for_all chooses, so far"). The prover refused it earlier still, in other
words: its walk of the names of a claimed premise did not look inside a bound's template, so it said the claim names
no chosen field, or took the bound for an unknown that is not in the lists.

Physics asks for such a claim when a smooth shape is chosen and its size and slopes must stay small on a band: a
spring's energy, a pendulum's torque, a small push.

## Decision

A claim of `claimed_everywhere` may be `partials_at_most(...)` of formulas of a chosen field, of the class that a
premise takes at every point: a polynomial in its slots and in jets at polynomials of them (ADR 147).

```python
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

The second checker prints, with no new words (the bound's sentence is ADR 147's, inside the "there is" line):

```text
there is a field U of (q) through order 3, made of k alone besides (q), defined at every point, with which at every point y with -y**2 + 1 > 0: U(y) and each of its partial derivatives in y through order 2 has a value, not above 1 and not below -1, and all that follows is so
```

1. **Stated**, the claim is said, as every claimed premise of a stated choice is. Its `everywhere_defined` proof is
   asked as before: a template of class P has a value where its jets do.
2. **Shown**, it is shown from the witness. `fields_chosen._check_claimed_premises` lists the goals that an example
   of a premise has to meet of the bound (`bounded_partials._example_goals`), with the witnesses in the place of the
   examples: for each formula and each multi-index in range up to the witness's degree in the slots,
   `B - D >= 0` and `B + D >= 0`, with D the partial of the witness at the members, and `B >= 0` once more if some
   order in range is past the degree. Then the formulas of the chosen numbers are put in at the top, as for every
   claimed premise (ADR 110). Each goal has its proof in `field_claimed`, as `{"partials": [proof, ...]}`, in that
   order, and each proof takes for true what is given of the lists and the premise's `where`, with the witnesses
   and formulas put in, and nothing else.
3. **Why a false claim cannot pass.** A witness is a polynomial in its coordinates and its list (ADR 121). With it
   put in, each formula of the template is a polynomial E in the slots, whose coefficients are made of the list, so
   its partials past its degree in the slots of `of` are 0. At a point of `where`, "each partial of order a to b is
   at most B in size" is then exactly the listed goals. Each is shown with the point free, for every value of the
   lists that meets what is given of them. So the witness meets the claimed premise, which is all ADR 121 asks of
   one: the statement inside, true of every field that meets its premises, is true of it.
4. **The checks, in the order a file meets them:** the count of the premises of `field_claimed`; the count of the
   claims of each; the shape, "a bound that is claimed of a chosen field needs a proof for each partial derivative
   of its witness in its range"; a witness with a power of a number (5 below); then the goals, whose count is spent
   by the binomial before any is listed (ADR 129), and the count of the proofs, "each partial derivative of the
   witness in the range of a bound that is claimed needs its proof, and B one more past the witness's degree"; then
   each proof ("a proof shows something else", "a proof assumes what it may not").
5. **A witness with `2 ** -N`** (ADR 123) in the template of a claimed bound is refused, in words of its own: "a
   bound claimed of a chosen field whose witness has a power of a number is not shown yet". `_example_goals` would
   refuse it too, in words about the template, which would mislead. No program needs it, and taking it would widen a
   guard that examples share.
6. **The rules of a claimed premise are unchanged.** Its template's jets are of chosen fields, as `_premises_split`
   and `_fields_named` see inside a template; a chosen number is a plain factor, so none is in the members of a bound
   (the members are reached through it); B may hold a chosen number, put in at the top.

The prover does the same, in the same words:

- Its names walk of a claimed premise looks inside a bound's template: each jet there is of a chosen field ("names
  field D, which `same_for_all` does not choose"), its slots are its own, and the bound is no unknown to refuse. A
  chosen number in a bound's members is refused as one inside e to a power is ("... has a number that `same_for_all`
  chooses inside partials(B), so far: write each as a plain factor").
- It asks a bound in any premise at every point for a template of class P, as the second checker asks it when it
  reads the atom, in its words ("a bound on partial derivatives at every point is of a polynomial in its slots and
  in jets of fields at polynomials of its slots, so far"): with a root, a wave or a number that a motion defines in
  the template, it had taken the program and failed to write it ("no proof was found that a part of a formula has a
  value"). So a number that a stated `same_for_all` may claim ([ADR 156](0156-numbers-a-motion-defines-in-what-is-claimed.md))
  is in no template of a claimed bound, also as a first derivative said with no tangents (ADR 155).
- It asks that before what such a template holds, as the checker does: a motion that holds a field, and the orders of
  the motions' numbers and fields in it ("... a bound on its partial derivatives is of order 1 at most"). It works
  those out as the bound is made and keeps the first refusal on the bound, which `show` raises and a premise at
  every point does not reach. A template of polynomials in its slots and jets is still refused as it is made. In a
  statement that is shown, a first derivative with no tangents in a template is refused first, in the words for
  the tangents, as the checker reads the motion before the bound. Kinds that no template takes (a least over a
  window, Gamma) are still refused as the bound is made, before the template's shape.
- It lists the goals by `_met`, in the second checker's order, and shows each from the lists' givens and `where`,
  one search for each goal that differs. A goal it cannot show is refused as any claimed premise is: "cannot show
  '1/2 - k y >= 0' here, and it is claimed at every point of what is chosen, from what is given of k alone".
- It refuses a bound with more than 10,000 goals, counted after the degree cut, before it lists any: "a bound that is
  claimed of a chosen field has 10,912 goals to show of the partial derivatives of its witness, more than 10,000
  here: lower its orders or its witness's degree". The second checker has no such cap: its count is spent first.

Programs that claim no bound of a chosen field are checked as before, with the same words and work: the new branch
runs only for a claim that holds a bound, which both checkers refused until now. The look for a bound in each
claimed claim is a pass over the claim, charged where it finds one (a pass that finds none spends nothing, as before,
and is linear in the claim, which putting the witnesses in charges); the look at the witnesses' atoms for a power is
charged by `_atoms_in`; `_example_goals` spends the count of the goals before it lists one.

## What was decided against

- **Taking a witness's constant powers as constants of the goals.** Sound, but no program needs it, and it would widen
  `_example_goals`'s guard, which examples share. If it is ever taken, it should allow exactly the atoms of the chosen
  witnesses, by atom, and not a kind.
- **A cap in the second checker on the count of goals.** The binomial count is spent before any goal is listed, so
  the budget bounds it.
- **New words**, as a line of its own for a claimed bound: it would need a binding of its own, and ADR 140's "printed
  once" reads claims.
- **Taking the claimed givens of the numbers in the proofs of the goals.** The formulas are put in, so those givens add
  nothing a proof needs; the lists alone are what ADR 121 takes.
- **Expanding the bound in the file**, which is the size the bound is for avoiding.

## What is not done

- A template of class C in a claimed premise (roots, one over, waves, numbers that a motion defines): their partials
  have a value only on an open set, which a claimed premise cannot show from the lists alone.
- A witness with a whole power of a number in a claimed bound (5 above).
- A bound of every order, a strict or lower bound, or a norm other than the largest partial (ADR 147).
- A search beyond `_need`'s for the goals' proofs.
- A chosen number in the `where` of a claimed premise can make it say nothing, as it may empty the band. That is older
  than this record and holds of every claimed premise; it is to be refused by its own change.

## Consequences

- `field_claimed` holds, for a claim that is a bound, `{"partials": [proof, ...]}`, one proof for each goal.
- Tests: `tests/test_bounds_claimed_of_a_chosen_field.py`. ADR 147's test M36 is now two: the file with a list of
  steps for the bound is refused by its shape, and with a proof for each goal by the goal that is false.
