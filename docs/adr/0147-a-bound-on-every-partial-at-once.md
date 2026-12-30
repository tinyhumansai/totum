# 147. A bound on every partial derivative of order a to b at once

- **Status:** Accepted
- **Date:** 2026-12-27

## Context

Claims about smooth motions bound many partial derivatives at once: "the force and its derivatives through
order 3 are at most 1", "the potential and its first two derivatives are at most 6 away from the mass". Before
this record each partial was an atom of its own, a field's jet ([ADR 105](0105-fields-of-unknown-shape-and-first-order-parts.md),
[ADR 112](0112-fields-in-motions.md)), and a bound was one claim for each, or a sum of squares for each order. For
two fields of twelve unknowns through order 3 that is 364 jets an order and a field, and a premise of about 41 KB.
For a function of six unknowns through order 9 it is 5,005 claims.

## Decision

`partials_at_most(f, of=[x1, ..., xn], orders=(a, b), bound=B)` is one claim: each partial derivative of f in the
unknowns `of`, of an order from a to b, has a value, not above B and not below -B. f may be a list of formulas: the bound
is then on every partial of each. `show` may claim it, and `everywhere` may take it for true at every point
([ADR 113](0113-what-holds-at-every-point.md)), with an example that meets each partial in the range.

```python
F = field("F", "1", of=[y], order=4)
SMALL = everywhere(
    [partials_at_most(F(y), of=[y], orders=(0, 3), bound=1)], at=[y], example=[(F, 0)]
)
```

The second checker prints it as the conjunction it is:

```text
field F of (y) through order 4, defined at every point
at every point y: F(y) and each of its partial derivatives in y through order 3 has a value, not above 1 and not below -1
```

With a = b = 0 it is the formula alone: "x**2 has a value, not above 2 and not below -2". With a >= 1: "each
partial derivative of G(y, z) and c * G(y, z) in (y, z) of order 1 to 2 has a value, not above
4 and not below -4". The sentence is made of words that the lines print already, so no name of a program that is
taken today becomes a word of the printed text (`lets._LINE_WORDS`): "at most B in size" would have reserved
`most` and `size`, which goals name.

**In the file it is one atom, P, held in one shape of claim.** P is the largest size of those partials. Its atom
(`"partials"`) holds a template: the formulas with each unknown put in by a fresh slot, the places of the slots it
is in, its orders, and a formula for each slot, its members, which the writer gives as the unknowns themselves.
A claim holds P only as `B - P >= 0`: P once, at the number -1 and the power 1, and B free of it
(`certificates/bounds_shape.py`). So the claim is, at the members, the conjunction over each formula T and each
multi-index alpha over the slots of `of` with a <= |alpha| <= b of |d^alpha T| <= B, and that each has a value.

## How the second checker reads it (`certificates/bounded_partials.py`)

1. **Rules.** A statement of a rule that takes none, `cases`, `there_is`, `refutes`, `whether`, `partials` and
   every rule but `numbers` and the motions of `_FIELDS_IN_MOTION`, holds no P anywhere in its atoms, as a floor
   or a least: so no walk over all the atoms of another rule meets one.
2. **Parts.** P is only in a claim of `show`, or in a claim of a premise at every point, and in no atom: not in
   `given`, `where`, rates, a start, `always`, a way or an event. Each is refused by name.
3. **Slots.** The slots of a template are distinct unknowns of it alone: in no other part of the statement, not a
   point, nothing fixed or moving, no unknown of a definition, with no bound, in no other template and in no
   bound's members. The template's unknowns are its slots.
4. **What a template is made of.** In a claim of `show`: sums, products, roots, one over, waves, e, logs, atan, erf,
   jets and numbers that a motion defines, each smooth where it has a value; each jet at an argument that holds a
   slot of `of` within its field's order by b more (j + b <= r), and such a number only itself, with b <= 1, as a
   definition has order 1 ([ADR 119](0119-numbers-a-motion-defines.md)). At every point: polynomials in the slots
   and in jets at polynomials of them alone (`Bound.total`), with the same orders of jets. So a premise's template
   with the example put in is a polynomial in its slots.
5. **A premise's example.** For each formula, each multi-index in range up to the formula's degree in the slots of
   `of` gives two proofs, that the partial at the members is at most B and at least -B; if a multi-index in range
   is past the degree of some formula, B >= 0 is shown once more. Each count is spent before anything is listed.

**Two steps read and show it.** `["partial", fact, k, alpha]` gives, from a fact `B' - P >= 0` with P among the
atoms with a value, `B' - D >= 0` and `B' + D >= 0`, where D is the partial at alpha of the k-th formula, worked out
by `_change` along the slots ([ADR 94](0094-replay-partial-derivatives-in-equations.md)'s replay) and rebuilt at the
members by looking up each atom that holds a slot (a jet by its field, index and arguments, a defined number by its
key, a wave, e, a log, a root, one over, atan or erf by what it is of). Each is compared as it is written, as
`follows._again` compares, never by `same`: `same` holds only where every atom has a value, so sin(x**2 * (1/x))
was found for sin(x) and gave 1/x a value at 0 (review Y1). An atom found holds no slot. Nothing of D is read from
the file, and no slot may be left in it. `["all_partials", P, B]` gives `B - P >= 0` once both bounds of each partial are facts, B is free
of P, and the members, each partial, and each atom of each formula of the template as written, at any depth, with
each atom that `_change` needed for a partial, each put in at the members alone, have a value. So "has a value" is
asked as it is said: of the formula as written, before the members make it simpler. s * sqrt(t) at (0, -1) is 0,
but sqrt(-1) has no value, and was shown to "have a value" at order 0 until the fifth review (A1); order 0 now asks
what an order above 0 asks through `_change`. The derivative of log(x) leaves the log out, which is still asked. `partial` gives a value to nothing. It asks the same set to have a value already:
each atom of the k-th formula at the members, of D, and of what `_change` wrote on the way to D (one over a root or
a log, e to -x**2 for erf, a derivative of a number that a motion defines), as ADR 94's `partial` asks each root to
be above zero. A proof shows them with `exists`, `exp` and the like; a jet, and a wave of what has a value, follow
by themselves (`Run._waves_follow`). The claim does not say that what `_change` writes has a value: the slope of
sqrt(x**4) is 2 x, a number at 0, but it is written 2 x**3 / sqrt(x**4), and one over the root has no value there.
Given one, `-1 >= 0` followed from a true bound used at 0 (review X1). The count of the partials, worked out by the binomial in whole numbers, is spent first
([ADR 129](0129-bounded-work-for-every-check.md)): orders 0 to 32 in 40 slots, about 10^20, are refused before any
is listed.

**Where other statements read it.** `Placed` puts in for P only the same bound here: a lone atom of a template with
the same key, slots, orders and members, with the formulas put in; like a number that a motion defines, it need not
have a value yet. A template names its fields by name, so in every rule a jet of such a field there stands only for
the same jet here, at the arguments put in, as in a motion: in a rule about numbers a jet may else be put in for any
formula, and a bound shown of F, with F(y) put in as u, would be read of F. The last branch of `Placed` takes only the
kinds that reach it, an unknown, one over something, and a jet in a rule about numbers, and refuses any other. A
premise at a point (`_instance`) finds P again at the points, as it finds a jet. `use` gives P its value, as a number
that a motion defines, and so a bound that one theorem shows is used by another. That is what made X1 reachable, and
it is kept: what `use` gives is P alone, and `partial` takes from it no value at all. Without it, a bound with a root, a log or a wave would be used only in the
proof that shows it. The slots of a template are in no bound's members, so none is left in a partial put in there
(review X2). The key of a template names its slots by their place, and keys its jets and defined numbers as
every key does (`shapes._template_key`).

**Every walk over atoms refuses a kind it does not know** (`atoms._KINDS_READ`): `_parts_reached`, `_made_of`,
`frees`, `_let_exist`, the keys, `_atom_rate` and `_instance` send P to its members, and a kind added later to a
refusal, not to what it is of. P is opaque to `_vanishes`, has no rate, and has a value whatever is true only if
its template is of polynomials in jets.

**Names** (ADR 124) are not of a P atom or of a slot; a claim with P prints as its sentence, with names in B and
the members only.

## Why it cannot let a false claim through

P has a value at a point zeta of the slots where each formula T of its template has one, which is that each atom of T
as written, at any depth, has one with zeta put in for the slots, and where each d^alpha T with |alpha| <= b is a
number there: what its sentence says, and no more. `all_partials` asks each of those atoms at every order. `_change` writes d^alpha T as a formula D, which
is d^alpha T where each atom of D, and of each derivative on the way to it, has a value: each of those is so on an
open set (one over: not 0; a log: above 0; one over a root: what it is of above 0; a defined number: in its open set
D; a field: everywhere), and C^b there: a jet of index j of a field of order r is C^(r - j) (ADR 105), a defined
number C^1 (ADR 119), each other kind C^infinity where it has a value. So there every d^alpha T is continuous, and
one multi-index stands for every order of mixed differentiation (Schwarz).

- **A hypothesis gives one conjunct.** `partial` works D out by the chain rule, and puts the members in by finding
  atoms as they are written, not by making them or by `same`; a premise is used only at points a proof names,
  and finds P again there. An upper bound on P from any fact is an upper bound on each conjunct. It gives a value to
  nothing, and asks one of each atom of T at zeta, of D and of what was written on the way, so D is d^alpha T where
  it is read.
- **A conclusion needs every conjunct.** `all_partials` asks both bounds of each, at each formula and multi-index.
- **An example meets every conjunct.** At every point a template is a polynomial in its slots with the example put
  in, so its partials past its degree are 0, and each other one is shown.
- **It means the same in every statement that reads it,** by the key and `Placed`, and is never taken for a formula:
  with P := 3, a shown `2 - P >= 0` would be `-1 >= 0`.

## What gives a value

Four rounds of review found a false file through `partial` giving a value (X1, Y1, Y2, Z1): to the atoms of a
derivative, to an atom only `same` as the formula's, and to an atom that the members drop, as 1/x in s * (1/t) at
(0, x). So `partial` gives none now. Each place in the W5-J code where an atom gets a value is listed here, with the
sentence that says it has one and the test that holds it; each other place only asks.

| Where | What gets a value | The sentence that says so | Pinned by |
|---|---|---|---|
| `bounded_partials._all_partials` | P alone, once each conjunct is a fact, and the members and each atom of each formula as written, put in at the members, and of each partial have a value | the claim it shows, `B - P >= 0` | `test_all_partials_asks_each_partial_and_each_member_to_have_a_value`, `test_a_bound_of_order_zero_asks_each_atom_of_the_formula_as_written` |
| `steps.Run._use` | P in the claim put in, alone | the claim used, which holds here as its givens do | `test_use_gives_a_bound_its_value` |
| `steps.Run._waves_follow`, `formulas._parts_for_a_value`, the prover's `_Writer.make_exist` | P of polynomials in jets (`total`), where its jets have one; and, as before W5-J, a jet where its arguments have one and a wave where its angle has one | "at every point ...: F(y) ... has a value": a polynomial in jets of fields defined at every point, within their orders (ADR 105) | `test_a_premise_bound_is_used_at_a_point_then_by_partial_in_a_proof_of_lasts`, `test_partial_adds_nothing_to_what_has_a_value` |
| `steps.Run._let_exist_with_parts` | the atoms of P's members, when P is given a value with its parts | P at its members has a value only where they have one, as a jet at its arguments | `test_a_bound_given_a_value_gives_its_members_one` |
| `steps.Run._given`, taken whole, mid-proof | P and its members, from a `given` of `B - P >= 0` | what the step takes for true; a statement never gives such a claim (`_NOT_HERE`), so `_allow` refuses the proof at its end, or `partial` refuses first where it asks an atom with no value | `test_a_bound_given_in_the_middle_of_a_proof_is_refused_at_its_end` (the review's n8), `test_a_bound_given_in_the_middle_of_a_proof_gives_partial_no_value` (w5) |
| `steps.Run._import` | P, carried from the run around `increases` or an integral (`outer_exist`) | the fact outside, which held P with a value | not tested with a bound: argued from the code, as for any atom before W5-J |

`partial` gives nothing: `test_partial_adds_nothing_to_what_has_a_value` and
`test_a_stated_bound_gives_no_value_through_partial`; the eight files of the review's Z1 class are refused where
they show the bound (`test_bounded_partials_forged.py`). Asked, not given: `Placed._ask_same_bound` (the members), `points._instance` (a
premise at a point), `_example_goals` (an example, which gives nothing), `fields_chosen` (a refusal). The prover's
template (`prover/core/bounds.py`) differentiates formally, and the second checker checks all that it writes.

## What was decided against

- **A new kind of claim**, which every reader of claims would have had to learn. An atom held in one shape reuses
  the readers of formulas, and is refused, by kind, wherever it is not taken.
- **An atom over the statement's own unknowns, with no template**: `use` at x := 3 would then read the partials
  of a constant.
- **Checking smoothness by `_change` levels**, as ADR 125's step 8: it would ask every jet through order b to be an
  atom of the file. The orders are asked of each atom instead.
- **Any formula in a premise's template**: with e of a slot, |e^y| <= 0 at every y would be met by an example of
  0 for a field, with one proof of 0 >= 0. Premises take what they take today.
- **Expanding P on read**: the cost that the claim is for avoiding.
- **A value given by `partial`** to the formula at the members, as P having one says. Each of four ways to find
  those atoms gave more than the claim says, and no program needs it: a proof gives them with `exists`, or they
  follow with the members, as for every premise's template.

## What is not done

- P in a way of `goes`, an ending of `tells`, `given`, or claimed of what `same_for_all` chooses (since done, by
  [ADR 159](0159-a-bound-claimed-of-a-chosen-field.md)); a strict or a lower bound; norms other than the largest
  partial; "every order".
- The prover takes the steps `partial` and `all_partials` in no search: a written proof checks, and a stated goal
  is open. A premise with P is not used at points by the search either. The prover writes no template with e or a
  log of a slot, and a bound at an example is checked by its partials only up to 10,000 of them.
- A number that a motion defines in a template has order 1 (b <= 1): higher orders wait for its derivatives of
  higher order. Its definition holds no number of another (ADR 145) and no field (ADR 146): both checkers refuse
  such a template, "so far", as nothing argues yet for the partials of such a number as a bound reads them.

## Consequences

- Atoms of the kind `partials` (`atoms.Bound`); the steps `partial` and `all_partials`; an entry of
  `examples_shown` for such a premise claim is `{"partials": [proof, ...]}`.
- The word `partials_at_most` (`prover/core/bounds.py`), its page `docs/specs/language/bounds.md`.
- Every program without the word reads, checks and prints as before. The word adds no word that a name may not
  be: in a refusal P prints as "(partial derivatives at (...))", of words that the lines print already.
