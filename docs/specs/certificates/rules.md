---
description: The rules that say what each proof in the file must show, and the words that have no rule of their own.
---

# The rules of a proof file

This page is part of [the proof file](../certificates.md). Read it to see what a checker has to ask of each kind of
theorem. Each theorem names a `rule`, which says what has to be shown.
The checker works out the rates of change itself.

## Derivations of laws

The checker substitutes the stated argument polynomials into each earlier law's range
and proposition. It checks each resulting range condition from the derived law's own
range alone. It checks the derived proposition from that range and the instantiated
premise propositions. It checks the exact goals of the proofs and rejects assumptions
outside these lists.

This establishes implications between the recorded formulas. The premises about nature
come from the sources listed in their declarations. Other statement rules do not acquire
facts merely because a law entry declares them.

## Given facts

Something given as `!=` is used through its `square`. Something given as `==`, say `e == 0`, may be multiplied by
any monomial `m`, of either sign. That is written as a `sum` with two parts, `e (m + 1)^2 / 4` and
`(-e) (m - 1)^2 / 4`, which add up to `e m`. So neither needs a step of its own.

## The rules

| Rule | What is shown |
| --- | --- |
| LP certificate | a feasible primal and a dual bound with equal objective, or a normalized Farkas ray; exact arithmetic is replayed by `check_linear_program_certificate` |
| `there_is` | one exact point that meets every given and the claim, evaluated directly |
| `there_is_by` | polynomial terms for the bound unknowns, with proofs of the substituted givens, declared bounds, and claim |
| `refutes` | one exact point that meets every given and makes its numerical claim false |
| `numbers` | each claim, from what is given |
| `finite_states` | reachability, invariance, or the attractors of an explicit Boolean graph. The checker walks its edges and verifies its strongly connected components. See [finite state graphs](../finite-states.md). |
| `linear_program` | the maximum in a rational linear program or proof that it has no feasible point. The checker verifies the primal and dual inequalities and their common value, or a Farkas ray. See [linear programs](../linear-programs.md). |
| Markov certificate | an exact absorption probability or expected hitting time for a finite transition matrix, checked by first-step equations; or a finite-state projection escape bound from supplied outward-rate premises, checked by exact arithmetic. See [finite Markov chains](../markov.md). |
| Krawczyk certificate | existence and uniqueness of a polynomial system's root in a rational box, checked by recomputing the interval image. See [a unique root in a box](../roots.md). |
| Stability certificate | local asymptotic stability at an exact equilibrium, checked from the Jacobian and a positive definite Lyapunov matrix. See [local stability](../stability.md). |
| Routh–Hurwitz evidence | negative real parts of all eigenvalues of a stated rational matrix, checked by deriving its characteristic coefficients and checking each leading Hurwitz determinant. See [local stability](../stability.md). |
| Instability certificate | instability of a polynomial equilibrium with a positive rational eigenvalue, checked by recomputing the Jacobian and testing the exact eigenvector equation. See [local stability](../stability.md). |
| Polynomial partial derivative certificate | an exact derivative along one named axis, checked by differentiating the supplied rational polynomial term by term. See [partial derivative records](../certificates.md). |
| Exponential certificate | a nilpotent matrix exponential or a rational Taylor sum with an independently checked norm bound. See [matrix exponentials](../linear-motions.md). |
| Crystallographic certificate | an integer isometry of determinant one preserving a positive definite rational Gram matrix in 2D or 3D, with its matrix trace and finite rotation order. See [exact Euclidean geometry](../geometry.md). |
| `cases` | one claim twice: once with `on` given too, and once with its other side. `on` is a comparison whose formula has a value where the rest is given |
| `lasts` | that each claim with `>=` does not fall, and that each with `>` is not lost when it is only just true, and [has a value](#a-value-at-every-moment) from those before it. Each claim of `always` after those of `start` follows from them at each moment. For each of its `events`, that each claim of `start` is true of what the event makes of a state in which they are, with its `when` |
| `happens` | that the rate is above zero, that the count has a value and is not below zero until the goal is met, and that it falls at least at that rate until then. Each has a proof of its own, which shows that its own formula has a value |
| `hits` | that the rise is above zero, that the level rises at least so fast while it is below zero, and that it has a value without that. The checker makes `start` and `goal` itself from the level, the rise, and the clock |
| `returns` | that the rate is a polynomial in the countdown with fixed coefficients and integrates to zero over the cycle. The checker re-derives `start` and `goal` from the countdown, its length, and the equality to be shown. See [returning after a cycle](../returns.md) |
| `settles` | that the formula is never beyond its `bound`, and that it never turns back, with `falls` for which way it goes. The `margin` has to be above 0, and it and the limit may be in nothing that is assumed |
| `settles_at` | replay the `lasts` proofs that supply a closed box and every comparison in `at_limit`. Check the equilibrium and Lyapunov minimum, differentiate the Lyapunov polynomial along the field, and check that the common zero set of the selected derivatives isolates the equilibrium. Derive the two margin inequalities and evaluate the closed comparisons at the limit. |
| [`each_n`](../each-n.md) | each claim of `always` from `given`, `each`, and `large`, with no unknown of `varies` in `given` or `always`. Each claim of `large` is `grows * a + b >= 0`, with `a` and `b` of unknowns outside `varies`, and `a > 0` among `given`, or a constant above 0 |
| `repeats` | each claim for what the unknowns start at, and for what one step makes of them |
| `joined` | that each theorem speaks of this motion, and that what it needs is true at that moment |
| `reaches` | that no motion from the box can leave a tube, step by step, and that the goal is true at the end. Replay checks the starting Taylor models of exp and log, reciprocal residuals, and log domains |
| `comes_back` | that a statement before it, about the same motion, says that each unknown but a clock is at a later moment what it was at the start. It reads no proof. See [going round](../rounds.md) |
| `tells` | that a method divides by nothing that may be zero, keeps what it has to, and counts down where it goes on, each without a motion, and that what each answer says is true of the motion, as for `joined`. See [a method](#a-method) |
| `encloses` | that from an exact start there is one motion, for the `time`, that is in each step's box, and that `goal` is true at the end and `always` throughout. Replay bounds exp, log, and reciprocal atoms over each step box. See [boxes](../flows.md) |

Each rule reads `rule`, `atoms`, `given`, `always`, `start`, `throughout`, and `goal`, and the fields of its own:
`_FIELDS` in `certificates.py` lists them. A field that its rule does not read is refused, as are those of a link,
an event, or a step. Each statement says something: a claim in `always` or `goal`, or, for `encloses`, that the
motion goes on for its time, or, for `tells`, an ending.

The checker works out the other side of `on` itself: of `>` it is `<=`, of `>=` it is `<`, and `==` and `!=` are
each the other's. A number is on one side or the other, so the two are every case. The file does not say which
paths a theorem took at an `if`. It has what each path showed, with the sides of the path given.

Why each rule is enough:

- the general rules, in [proofs for every case](../every-case.md),
- `cases`, in [taking cases](../cases.md),
- `reaches`, in [following motions](../orbits.md),
- `encloses`, in [boxes](../flows.md),
- `comes_back`, in [going round](../rounds.md),
- `tells`, in [one method for every start](../methods.md#why-it-is-so).

`reaches` has tubes in place of steps. `many`, `most`, and `bits` say how many places and errors there are, which
powers are kept, and that all numbers are whole multiples of 1 / 2^`bits`. Each of its `steps` has its `time`, a
tube for each atom, how much each may `grow`, and how the errors are `turned` from the step before. A tube is a list
of terms and a width. A term has a power of time, then one for each place and error. `when` is the time in the last
step at which an equality comes true.

A motion may also have `gaps`, with three lists. `each` has sums of unknowns, such as x - y, numbered after all atoms.
`rates` has how fast each atom changes, and `of` what each root is of or each one over something is over, both written
with those gaps. The tube of a gap is worked out from the tubes of its unknowns. Putting every gap back has to give
the formulas that the checker works out itself, so `gaps` says nothing new. It makes bounds narrower where two
unknowns are close. Without `gaps`, the formulas are taken as they are.

## In proportion to itself

In `lasts`, the proof of a claim `p > 0` may be `{"lasts": [">", p], "share": g, "rest": steps, "value": steps}`
instead of a list of steps. Then:

- `rest` has to show that the change of `p`, less `g p`, is not below zero, from what is true while every claim of
  `start` is.
- `value` has to give each atom of `g` a value, from what is true where they are only just true. That is the rule of
  [what never runs out](../every-case/never-runs-out.md). Without `value`, `x' = -1` would pass with the share
  `-1 / x`, and `x` reaches 0.
- Each unknown in `g` has a rate or is in `fixed`, as one that may be any number at each moment could grow without
  bound. For the same reason, no integral in `g` whose value is not known may move.
- `p` itself needs `values`, as any claim with `>` does. Without it, `sqrt(x) / sqrt(x) > 0` would pass for
  `x' = -1` with the share 0, as its change is 0 while it has a value.
- The proofs of claims with `>` come in the order in which they were shown. Each may take those before it for true
  at that moment, but not those after it, so that no two lean on each other.

## A value at every moment

`lasts` argues from the first moment at which a claim fails. Just after it, each claim with `>` has to have a
value, and change without a jump, or being true at that moment says nothing of the next. `1 + sqrt(-x^2) > 0` is
true where x is 0, and has no value at any other x.

So a `lasts` statement may have `values`: a proof for each claim of `start` with `>`, in the order of `start`.
Each proof may take for true, with its value, what is given, `throughout`, and the claims with `>` before it. Not
the claim itself, nor one after it, nor one with `>=`, as that may be true at that moment only. It has to give each
atom of the claim a value. A claim whose atoms have a value whatever is true, such as a polynomial in unknowns,
needs no steps, and a file without `values` has none for any claim. So a file of such claims is written as before.
One with a root, one over something, or a log in a claim with `>` and no `values` is refused with
`` `values` does not show that a claim with > has a value at every moment ``.

Then the first claim has a value at every moment. Each kind of atom is continuous where it has a value, so the
claim, which is above zero at the first moment at which one fails, is still above zero for a while after it. So
the next one has a value there, and so on. No claim gives a value to itself or to one before it.

An integral whose value is not known may jump as what it is made of moves. So, in a claim with `>` and in the share
of one that lasts in proportion to itself, an open integral, an integral by parts, a window, or an integral with a
log, a root, or one over something is refused if the motion moves what it is made of. That is what the checker asks
of its rate in a claim with `>=`. See [ADR 66](../../adr/0066-what-lasts-keeps-its-value.md).

## Limits

`limits` has a pair for each unknown that stands for where something settles: the atom, and the formula that
settles there. Only `settles` and `joined` may have it. In `joined`, each has to come from a statement before it,
for the same formula. Such an unknown has no bound, and is not in the rates. Until the link that shows that it is
there, no proof may use what is taken for true of it.

So `w is where v settles`, as the checker prints it, is part of what is said: the theorem is not about any other
`w`. If a theorem shows several things, each is printed by itself, and `w` in one may be another number than `w` in
the next. The prover refuses such a theorem.

## One induction that rests on another

A `kept` step names, for each atom of the earlier statement, the unknown here that it is. The checker asks that each
unknown that changes there changes here, from the same start by the same step, and that what is fixed there is fixed
here. Then it works out the claim at the start, now, or next by itself.

`given` are the facts that show what the earlier one was given, and `each`, at a step, what it takes at every step.
All of those have to come before the first `kept` fact of the proof, so that none rests on what is kept. Only an
earlier statement whose steps and claims are polynomials in unknowns can be kept. See
[one induction that rests on others](../every-case/steps.md#one-induction-that-rests-on-others).

## A motion that goes round

A `comes_back` statement has `back`: the number of a statement before it, which says that something is so at a
later moment. No other rule may have that field. It has no proofs. The checker finds each of its unknowns by name
in that statement, and asks that the two have the same rates, that this one takes for true all that the other does,
and that its `goal` has nothing that the other does not show. The rest it asks of the statement itself: a clock, a
start that is one place, and a goal that is that place again. [Going round](../rounds.md) says why that is enough.

## A method

A `tells` statement has `endings`, and a `method`. `fixed` are the exact numbers of the start. Each ending has its `name`, the
unknowns in `some`, and what it `says`: a list of parts with `each`, `goal`, and `always`. The words are made of these. The
checker reads them also without a `method`, so a question can be put in words before it is answered.

The `method` is in no words. `starts` has what each number that it keeps in mind is at first, `value` that this has a value,
`keeps` the claims that it keeps, and `first` that they are so at first. `count` is what counts down and by how much, and
`sure` that the latter is above zero. `tree` is one of these:

| Field | What the rest of it has |
| --- | --- |
| `ask` | a claim, with `value` that it has one, and what follows in `yes` and `no` |
| `go_on` | what each number becomes, with `value`, a proof of each claim in `keeps` after that, that the `count` is not below zero, and that it `falls` |
| `statement` | the number of a `tells` statement before it, whose method goes on from there, with what stands for its atoms in `into`, and facts for what it was `given` and for its `bounds`, from `steps` |
| `say` | the number of an ending, with the number chosen for each in `some`, and for each part in `says` the `links`, `proofs`, and `limits` of a `joined` statement, which the checker writes itself |

Each in `some` is a list of three: the unknown, the formula for it, and the one less the other as the proofs have it. The
checker asks that the last two fit.

## No closed orbit

`no_closed_orbit` has a rule of its own, as Green's theorem is not a step of `lasts`. The statement has the rates
of two unknowns with no bound, a `weight`, claims for the region in `throughout`, and one claim in `always`. The
checker asks:

- each claim of `throughout` is `>` or `>=`, and linear in the two places, with only unknowns besides, so that the
  region is convex;
- nothing in `given` is about the two places;
- the weight and the rates have only atoms of an unknown, a root, one over something, `e` to a power, a log, or a
  wave, which are smooth where they have a value;
- the divergence is worked out by the checker from the weight and the rates, as the slope of `B p` in `x` plus the
  slope of `B q` in `y`, and the claim is that or its opposite, above 0;
- the one proof shows that claim from `given` and `throughout`, with every atom of the weight, the rates, and the
  divergence having a value.

It is printed as `so, no path closes in the region, as their divergence, or minus it, is: ... > 0`.

## Words with no rule of their own

- `geometric_sum`, `counted_geometric_sum`, and `power_series_tail` write a `repeats`, with the steps and the claims named, and the checker
  takes it as that. [How they are built](../series.md).
- `gronwall` writes a `lasts` with the rates `E' = K E` and `W' = c E`, so the checker works out their changes, and
  prints them: `E changes at the rate E * K`. [How it is built](../growth.md).
- `lift_angle` writes a `lasts` in which the angle changes at `(x z' - z x') / (x^2 + z^2)`. Its `never_falls`
  has both sides of `cos(a - theta) - 1` and `sin(a - theta)` as formulas of the point and the waves of the angle.
  The checker works out their change itself, as 0, and asks for the circle and the square of the root. See
  [the angle of a point](../angle-lift.md).
