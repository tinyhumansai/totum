---
description: The rules that say what each proof in the file must show, and the words that have no rule of their own.
---

# The rules of a proof file

This page is part of [the proof file](../certificates.md). Read it to see what a checker has to ask of each kind of
theorem. Each theorem names a `rule`, which says what has to be shown.
The checker works out the rates of change itself.

## Derivations of laws

The checker substitutes each premise law's argument formulas into its range and
proposition. It replays each analytic atom's placement, checking its arguments
recursively. For a complex Gamma integral it also checks the contour side and Abel flag.
A law with analytic atoms supplies domain proofs for its range comparisons and for its
proposition on that range.

A theorem premise names a theorem and a particular statement in its checked proof.
The reader rejects open theorems and replays the statement's application with the
same rule used to apply a theorem in another theorem. The derived law's own range
must show the theorem's hypotheses and each premise law's range. The final proposition
follows from that range and the instantiated premise propositions. The checker refuses
assumptions outside these lists.

The reader prints the derived comparison, the premises it replayed, and the analytic
atoms with their arguments. The premises about nature come from the sources listed in
core and empirical declarations.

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
| `whether` | a question: whether one claim holds in every case that meets what is given. It names the earlier statement of its side, with the same atoms, given and claim: for yes a `numbers` or `cases` statement whose bounds the question prints, for no a `there_is` of the other side of the claim, which the checker forms, or a `refutes` of the claim. The side is printed in a last line, `answer: ...`. A question about a motion holds what it asks in `asked`, an open `goes`: yes is a `goes` that says all of it, and no is an exact point, a `goes` from it whose one way the checker forms as the other side, and a `lasts_for` that says how long the motion goes on ([ADR 132](../../adr/0132-questions-about-how-a-motion-goes.md)) |
| `numbers` | each claim, from what is given |
| `partials` | each claim as for `numbers`, with the derivative sources, axes, domains, evaluation at zero, and residual operations independently checked |
| `gene_reaction` | the checker redoes translation and evaluates the Boolean alternatives. The code, public coding sequences, and cited protein-to-reaction assignments are premises, and the words print each of them in full. Names, the organism, the reaction, and citations are quoted, and text that is not printable is refused. |
| `finite_states` | reachability, invariance, or the attractors of an explicit Boolean graph. The checker walks its edges and verifies its strongly connected components. See [finite state graphs](../finite-states.md). |
| `linear_program` | the maximum in a rational linear program or proof that it has no feasible point. The checker verifies the primal and dual inequalities and their common value, or a Farkas ray. The number of variables is the width of each row, and a ray with no row is refused. See [linear programs](../linear-programs.md). |
| `finite_spectrum` | the least root of the characteristic polynomial of an exact Hermitian matrix is its ground energy, or the ground density of spinless fermions on a partly filled open chain fixes the site potential up to a constant. The checker evaluates the determinant at distinct points, or checks that the fillings are complete and linked by hops. |
| `network_production` | a conservation obstruction, a weak flux witness, a steady-state production ceiling, a linear flux maximum, or proof that the declared steady-state constraints are infeasible. The checker derives the reason from the model and witness, and counts the rows of the program against the bounds before it rebuilds any. See [production at steady state](../networks.md#production-at-steady-state). |
| Markov certificate | an exact absorption probability or expected hitting time for a finite transition matrix, checked by first-step equations; or a finite-state projection escape bound from supplied outward-rate premises, checked by exact arithmetic. See [finite Markov chains](../markov.md). |
| `root` | a scalar sign change and a positive lower bound on the rate between the ends, checked as in [one root between two ends](../roots.md) |
| Krawczyk certificate | existence and uniqueness of a polynomial system's root in a rational box, checked by recomputing the interval image. For a checked system, `box_bound` gives a strict coordinate bound and `box_equation` gives an equation at its ordered coordinates. See [a unique root in a box](../roots.md). |
| Stability certificate | local asymptotic stability at an exact equilibrium, checked from the Jacobian and a positive definite Lyapunov matrix. See [local stability](../stability.md). |
| Routh–Hurwitz evidence | negative real parts of all eigenvalues of a stated rational matrix, checked by deriving its characteristic coefficients and checking each leading Hurwitz determinant. See [local stability](../stability.md). |
| Instability certificate | instability of a polynomial equilibrium with a positive rational eigenvalue, checked by recomputing the Jacobian and testing the exact eigenvector equation. See [local stability](../stability.md). |
| Polynomial partial derivative certificate | an exact derivative along one named axis, checked by differentiating the supplied rational polynomial term by term. See [partial derivative records](../certificates.md). |
| Exponential certificate | a nilpotent matrix exponential or a rational Taylor sum with an independently checked norm bound. See [matrix exponentials](../linear-motions.md). |
| Crystallographic certificate | an integer isometry of determinant one preserving a positive definite rational Gram matrix in 2D or 3D, with its matrix trace and finite rotation order. See [exact Euclidean geometry](../geometry.md). |
| `cases` | one claim twice: once with `on` given too, and once with its other side. `on` is a comparison whose formula has a value where the rest is given |
| `lasts` | that each claim with `>=` does not fall, and that each with `>` is not lost when it is only just true, and [has a value](#a-value-at-every-moment) from those before it. Each claim of `always` after those of `start` follows from them at each moment. For each of its `events`, that each claim of `start` is true of what the event makes of a state in which they are, with its `when`. With `when`, what follows is shown at the moments at which that is true. An event with `first`, its level g, has to happen, and is the only one: `value` shows that g and its change have a value from `given` and `throughout`, `when` is g == 0 and change(g) >= 0, `leaves` shows that g is below zero just after it, and each proof about a flight may take g <= 0 ([ADR 117](../../adr/0117-clocks-that-restart-at-events.md)). An event with `choose` has its proofs in one entry of `cases` for each case, each with the case's guard and the other side of each guard before it ([ADR 142](../../adr/0142-events-that-choose.md)) |
| `happens` | that the rate is above zero, that the count has a value and is not below zero until the goal is met, and that it falls at least at that rate until then. Each has a proof of its own, which shows that its own formula has a value |
| `hits` | that the rise is above zero, that the level rises at least so fast while it is below zero, and that it has a value without that. The checker makes `start` and `goal` itself from the level, the rise, and the clock |
| `returns` | that the rate is a polynomial in the countdown with fixed coefficients and integrates to zero over the cycle. The checker re-derives `start` and `goal` from the countdown, its length, and the equality to be shown. See [returning after a cycle](../returns.md) |
| `settles` | that the formula is never beyond its `bound`, and that it never turns back, with `falls` for which way it goes. The `margin` has to be above 0, and it and the limit may be in nothing that is assumed |
| `settles_at` | replay the `lasts` proofs that supply a closed box and every comparison in `at_limit`. Check the equilibrium and Lyapunov minimum, differentiate the Lyapunov polynomial along the field, and check that the common zero set of the selected derivatives isolates the equilibrium. Derive the two margin inequalities and evaluate the closed comparisons at the limit. |
| [`each_n`](../each-n.md) | each claim of `always` from `given`, `each`, and `large`, with no unknown of `varies` in `given` or `always`. Each claim of `large` is `grows * a + b >= 0`, with `a` and `b` of unknowns outside `varies`, and `a > 0` among `given`, or a constant above 0 |
| `repeats` | each claim for what the unknowns start at, and for what one step makes of them |
| `joined` | that each theorem speaks of this motion, and that what it needs is true at that moment. With `by`, that each that waits does so by a deadline not after this one, and with `first`, the sign at the start and that no link waits. See [a moment by a deadline, and the first one](#a-moment-by-a-deadline-and-the-first-one). With `moments`, each moment in its stretch of links, and `always` from the last one on: see [moments one after another](#moments-one-after-another) |
| `reaches` | that no motion from the box can leave a tube, step by step, and that the goal is true at the end. Replay checks the starting Taylor models of exp and log, reciprocal residuals, and log domains |
| `periodic_orbit` | a positive-time transverse return with a checked Krawczyk inclusion on a planar section |
| `hopf` | zero trace, positive determinant, nonzero trace derivative along the equilibrium branch, and the first Lyapunov coefficient sign at an exact planar equilibrium |
| `handover` | that two statements before it, of `reaches` and then of `reaches` or `handover`, are both sure of their goals and have no `throughout`; that their claims are those of this one when put into its atoms, which are plain unknowns of one name and one bound in both; and that each claim of the second's `start` and `given` follows from one fact at the hand-over (a claim of the first's `goal`, or of its `given` or `start` about what does not move in it) as a positive multiple and a number more, or is a `given` about unknowns the first never mentions, and then is in this one's `given`. It reads no proof. See [rates that change](../orbits.md#rates-that-change) |
| `comes_back` | that a statement before it, about the same motion, says that each unknown but a clock is at a later moment what it was at the start. It reads no proof. See [going round](../rounds.md) |
| `lasts_for` | that the time `until` is above zero, that each face of the closed `box` follows from `given` and `start` without the motion (`inside`), the `lasts` in `invariant` (and `values`) with `until - clock >= 0` at every moment, which keeps the state in the box, that `smooth` gives each atom of the rates a value from the box, and from each claim of what lasts that is a polynomial in unknowns, read with `>=`, without the motion, with each root or log of what is above zero, and each claim of `goal` when the clock is `until`. The clock has the rate the number 1, starts at 0, and is in no other rate. See [a method that follows the motion](../methods.md#a-method-that-follows-the-motion). With an event, the `lasts` has it, and one unknown with the rate 0 that each case makes one more counts the events, so the box bounds them ([ADR 144](../../adr/0144-questions-with-events.md)) |
| `tells` | that a method divides by nothing that may be zero, keeps what it has to, and counts down where it goes on, each without a motion, and that what each answer says is true of the motion, as for `joined`. See [a method](#a-method) |
| `goes` | for one way, what `tells` asks at an answer, with no method; or, for a split, that its two sides are earlier statements of `goes` about the same motion, of which the checker makes the side itself. See [how a motion goes](#how-a-motion-goes). With an event that has to happen, a way's joined takes a `lasts` with that event at its start, a link that carries nothing the event steps, and assumed parts that name nothing it steps ([ADR 143](../../adr/0143-one-event-in-goes.md)) |
| `encloses` | that from an exact start there is one motion, for the `time`, that is in each step's box, and that `goal` is true at the end and `always` throughout. Replay bounds exp, log, and reciprocal atoms over each step box. See [boxes](../flows.md) |
| `emerges` | that the series and the boxes of what is left, put into the rates, map each box into itself and shrink distances, so there is one motion that is regular at the clock 0 in them, and that `goal` is true at `until`. See [singular points](../singular.md) |
| [`same_for_all`](#numbers-the-same-for-all) | the statement in `inner` by its own rule, with the formula of each number among what it is given; that each formula is made of its list alone and has a value, and that what is claimed of the numbers holds with the formulas put in, each from what is given of the lists alone; and that what is given holds at the witness, with each number worked out there; for a field, that its witness is a polynomial in its coordinates and list, that the premise of `inner` that says it is the witness, and that what is claimed of it holds with the witness put in |

Each rule reads `rule`, `atoms`, `given`, `always`, `start`, `throughout`, and `goal`, and the fields of its own:
`_FIELDS` in `certificates/statement_reader.py` lists them. A field that its rule does not read is refused, as are those of a link,
an event, or a step. Each statement says something: a claim in `always` or `goal`, or, for `encloses`, that the
motion goes on for its time, or, for `tells`, an ending, or, for `same_for_all`, what the statement inside says.

The checker works out the other side of `on` itself: of `>` it is `<=`, of `>=` it is `<`, and `==` and `!=` are
each the other's. A number is on one side or the other, so the two are every case. The file does not say which
paths a theorem took at an `if`. It has what each path showed, with the sides of the path given.

A rule that works its bounds out exactly, with fractions, refuses a number of more than 131,072 bits in its top or
its bottom, with "an exact bound would need more than 131,072 bits": a witness and a point witness, `encloses`,
`emerges`, a Krawczyk image, `hopf` and the stability certificates, and the products of the tubes of `reaches`
and `periodic_orbit`. A power is asked by its size before it is made, so it is refused before any of it is.
Nothing that the library proves comes near: its largest such number has 3,564 bits. See
[ADR 128](../../adr/0128-a-cap-on-the-exact-numbers-of-a-check.md).

Every rule spends the work that it does from one budget for its statement: 5,000,000 units and 10,000 for each
byte that the statement writes ([ADR 129](../../adr/0129-bounded-work-for-every-check.md)). The arithmetic of
polynomials charges it, so a rule needs no budget of its own, and a refusal for work is a refusal whatever rule
was checking, never a step left out. A rule with a count of its own, as the derivatives in the start, says its own
words first when the statement's budget runs out inside it.

Why each rule is enough:

- the general rules, in [proofs for every case](../every-case.md),
- `cases`, in [taking cases](../cases.md),
- `reaches`, in [following motions](../orbits.md),
- `encloses`, in [boxes](../flows.md),
- `emerges`, in [singular points](../singular.md),
- `periodic_orbit` and `comes_back`, in [going round](../rounds.md),
- `tells`, in [one method for every start](../methods.md#why-it-is-so).
- `goes`, in [what a motion does for the rest of its life](../goes.md#why-it-is-so).
- `same_for_all`, in [ADR 110](../../adr/0110-numbers-the-same-for-all.md#why-it-cannot-let-a-false-claim-be-checked).

`reaches` has tubes in place of steps. `many`, `most`, and `bits` say how many places and errors there are, which
powers are kept, and that all numbers are whole multiples of 1 / 2^`bits`. Each of its `steps` has its `time`, a
tube for each atom, how much each may `grow`, and how the errors are `turned` from the step before. A tube is a list
of terms and a width. A term has a power of time, then one for each place and error. `when` is the time in the last
step at which an equality comes true. No whole number of a product of tubes, or of its width, may have more than
131,072 bits.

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

## Exponential and logarithmic comparisons

The `numbers` rule has steps for the strict exponential tangent bound, the second-order
lower bound for nonnegative powers, and the midpoint convexity inequality. The checker
matches the argument premise or the midpoint identity. A log of a positive rational also
supports lower and upper endpoints checked against its series. See [exp and log of an
unknown](../exp-log.md) and [the log of a number](../exp-log/exact-log.md).

## Integral functions

The checker derives the rates of arctangent and the unnormalized error function
from their integrands. For Gamma it records the first derivative as a second
integral atom, checks the positive argument, and uses strict convexity to check
the derivative sign on the sides of its horizontal secant. See
[real functions with bounds](../language/functions.md).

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

## A moment by a deadline, and the first one

A `joined` statement may have `by`, a clock and a deadline, as `[clock, deadline]`. The clock is one unknown whose
rate is exactly 1, and the deadline has no unknown that moves. The last claim of `goal` is `deadline - clock >= 0`.
At least one link waits, and each link that waits is a `hits` with `clocked` or a `joined` with `by`. Put in, its
clock is the clock here, the same atom, and its deadline has no unknown that moves here. The link has `deadline`: a
proof, from what is given alone, that the deadline here less that one is not below zero. `_check_hits` keeps the
clock and the deadline of a hit, for that. The checker prints:

```text
so, if the motion is still going on at the moment t is T, then at a moment, at the start or later: ...
```

A `joined` statement may instead have `first`, as `[kind, g]` with `kind` `>=` or `==`. It has no `always`, it is not
`at_once`, and no link waits. A link with `first: true` is a `lasts`, or a `joined` that waits for nothing, whose one
claim of `throughout`, put in, is exactly `-g >= 0`. Its list of `throughout` proofs is empty: it holds up to the first
moment, as `g <= 0` does. Each proof of `goal` may take for true what is given, `throughout`, what the links say
from the start on, and `g == 0`, and not `start`. Two more proofs come at the end of `proofs`: that `-g >= 0`, from
what is given, `throughout`, and `start` alone, and that `g * g >= 0`, from what is given and `throughout` alone, as
for `hits`. No integral in `g` whose value is not known may move. A statement with `first` is never a link, nor what
`comes_back` builds on. The checker prints:

```text
so, if at some moment, at the start or later, g >= 0, then at the first such moment: ...
```

[ADR 109](../../adr/0109-moments-by-a-deadline-and-the-first-one.md) says why that is enough.

## Moments one after another

A `joined` may have `moments` in place of a `goal`, `by` and `first` of its own, as [the
file](format.md#moments-one-after-another) writes them ([ADR 130](../../adr/0130-moments-one-after-another.md)). When it
is read, each moment by a deadline is asked what `by` is asked above: its clock is one unknown of rate 1, its deadline
has no unknown that moves, and the last claim of its `goal` is that the clock is not past it. Each first moment is
`[kind, g]` with `>=` or `==`, and no integral in g whose value is not known may move. Besides, `after`, `comes` and
`up_to` are only for a first moment; `after` and `comes` take `>=` alone; and with `after` no field is in g, as in the
level of an event ([ADR 117](../../adr/0117-clocks-that-restart-at-events.md)). Nothing builds on such a statement, as a
later moment may not come: no link is one. It has no limit and is not `at_once`, and no link of it waits for what is
assumed.

Its links are gone through in order, in stretches, each up to the marker of its moment. Each link of a stretch begins at
the moment reached: the start, or the moment of the marker before it. Each moment is marked once, in order.

- **A first moment of g.** No link of the stretch waits but the one marked `comes`. A link with `first: true` is one
  whose one claim of `throughout`, put in, is exactly `-g >= 0`, as above; what it says from its start on is so up to
  the moment and at it, and of no later moment. The marker shows `sign`, that `-g >= 0` at the moment reached, from what
  is so at every moment and what was known there, and from no link of the stretch (not with `after`); `value`, that
  `g * g >= 0` from what is given and `throughout` alone, with each atom of g, and with `after` of its change, valued;
  `comes`, that `g > 0` (with `after`) or `g >= 0` (without), from the goal of the link marked `comes`, what is so at
  every moment and what holds from the moment reached on; `leaves`, with `after` and `comes`, that at the moment reached
  `-g > 0`, or `-g >= 0` and minus its change `> 0`, from what was known there; each claim of `up_to`, from what is so
  at every moment, `-g >= 0`, what holds from the moment reached on and what the links that hold up to the moment say;
  and each claim of `goal` from the same, with `g == 0` (and with `after` its change `>= 0`) and `up_to` in place of
  `-g >= 0`, and not from what was so at the moment reached alone. Each unknown of g, and of its change, has a rate or
  is fixed.
- **A moment that a link waits for, or one by a deadline,** as a `joined` with a goal, or with `by`: a link of the
  stretch waits, and each claim of `goal` is shown at the moment that the last of them reaches.
- **After the last marker** no link waits, and `proofs` shows each claim of `always` from what is so at every moment and
  what holds from the last moment on.

The checker prints a line for each moment, the first after "so, " and each later one after "then, ". The ball of
[joining motions](../every-case/joining.md#moments-one-after-another) that lands prints, last:

```text
so, the first moment, at the start or later, at which -b >= 0 comes, unless the motion ends first, and at it: b == 0
then, the first moment after that one at which -y >= 0 comes, unless the motion ends first; at every moment from that one up to it: y >= 0, and at it: b + s == 0
```

## Derivatives in the start

A `joined` statement may have `tangent`: a list of `[x, vx, d]`, an unknown that moves, a new unknown, and the
direction, a polynomial of fixed unknowns that are not limits. The checker asks that no rate of the other unknowns
leans on a vx, that every unknown in those rates moves or is fixed, that every rate is smooth (no floor, least,
integral or field), and that an unknown with no pair does not lean on one with a pair. It works out the change of x's rate
when each tracked y changes at vy, as for any rate, and asks that the rate of vx less it vanishes. It differentiates
each of the other rates along each unknown that moves in them, and asks that every atom that needs is in those rates
or has a value whatever is true, and that every atom of the tangent rates is too. So the motion of x and vx goes on
exactly as long as that of x. And `start` has `vx - d == 0`. The words then say, after the start, that vx is
how x at the same time after the start changes as the start moves along the direction. See
[ADR 116](../../adr/0116-derivatives-in-the-start.md).

## Numbers that a motion defines

A `numbers` statement may have `follows`, a list of definitions: `name`, `unknowns`, `of` (the arguments),
`rates` and `start` (one each, in the order of the unknowns), `clock`, `until`, and `timed` and `tangents` where
they are used. An atom `{"follow": [definition, unknown, arguments, by]}` is one of its numbers at the arguments,
or with `by` its derivative in that argument. Before any proof, the checker asks that each definition has a plain
name of its own, distinct unknowns and arguments of no other definition with no bound, one clock (the rate 1, the
start 0, in no other rate), rates and `until` made of its unknowns and arguments, of smooth kinds, whose
derivatives along each of them need only what is in the rates, a start made of the arguments, and tangents that
are the variational equations, and that no unknown of it is in another part of the statement, nor a number in
`given`.

Three steps give facts. `["ends", d, at, first, names, given, goes, names, given, start, below]` cites a `joined` with
`first=g >= 0` and a `lasts_for`, each about the motion as written (the same rates, start and g, unknown by unknown),
with the given of each shown at `at`, the start of the `lasts_for` and `g < 0` at the definition's start; `first` has
the rate of g above zero among its claims. It gives the numbers at `at` a value, and the facts that the clock there is
above 0 and at most the time of the `lasts_for`, and each claim of `first` with the numbers put in. `["at_end", d, at,
first, names, given]` gives the claims of another such `joined`. `["jet", atom]` gives the derivative: `J (G . f) + G .
w + dg/da == 0` for the clock, `J - w_x - f_x J_s == 0` for another unknown. In `use`, such an atom stands only for one
of a definition with the same key. See [ADR 119](../../adr/0119-numbers-a-motion-defines.md). `lasts`, `happens`,
`hits`, `eventually` and `joined` may have `follows` too, with such a number by its value in their rates, and the steps
in their proofs at a moment ([ADR 120](../../adr/0120-numbers-a-motion-defines-in-rates.md)); so may `goes`, at
arguments that are polynomials in plain unknowns, moving or fixed ([ADR
137](../../adr/0137-numbers-a-motion-defines-in-the-rates-of-goes.md)). It may also be in what a motion says, part by
part, and in `goes`, `tells`, and the statement inside `same_for_all`, which reads `follows` there. `_change`
differentiates it by the chain rule with the atoms of `[jet ...]` at the same arguments. A start or a time with roots,
one over something or logs gives `ends` a twelfth part, `values`: one fact for each such atom of what is written, at
`at` ([ADR 126](../../adr/0126-numbers-a-motion-defines-in-claims.md)).

A definition with `timed` may have `extremes`, `[[name, "least" or "greatest", f], ...]`, and an atom
`{"follow": [definition, null, arguments, null, k]}` is the k-th at the arguments: only in the claims of `numbers`.
`["over", d, k, at, cited, names, given, start, which, window, values, rates]` cites a `lasts` about the motion as
written, with nothing or exactly `-until >= 0` in `throughout`, and gives it a value, `sigma (m - c) >= 0` and
`sigma (f(start) - m) >= 0`; `["inside", d, k, at, cited, names, given, start, which, late]` cites a `lasts_for` with no event and
gives `sigma (c - m) >= 0` ([ADR 148](../../adr/0148-the-least-or-greatest-over-a-window.md)).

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
start that is one place, and a goal that is that place again.

For an existential return, `periodic_orbit` adds a `section` of four entries to a reachability
proof. They are the atom index of the section coordinate, the rational level, and the two rational
endpoints of the interval along the section. Replay recomputes the return derivative and Krawczyk
image from the tubes. A `comes_back` statement can reference this return in `back` with the same
rates and no clock or extra premises. [Going round](../rounds.md) says why that is enough.

A `hopf` statement stores two rational polynomials with axes for the two states followed by the
parameter, a rational `point` in the same order, a `kind`, and a `crossing`. The checker derives
both signs from the polynomials. See [Hopf bifurcations](../hopf.md).

## A finite spectrum

A `finite_spectrum` statement has one record in `finite_spectrum` and no atoms, givens, or rates. Its `kind`
is `rayleigh_ritz` or `density_chain`.

A `rayleigh_ritz` record has the `real` and `imaginary` parts of a Hamiltonian as rational strings, and the
coefficients of its monic characteristic `polynomial`, highest power first. The `imaginary` part is empty for a
real matrix. A Hamiltonian has at most 32 rows, which the length of the polynomial says before the matrices are
read ([ADR 127](../../adr/0127-caps-as-a-proof-file-is-read.md)). The checker asks that the real part is symmetric and the imaginary part skew-symmetric. It then
compares the determinant of `x - H` with the polynomial at as many distinct whole numbers as the matrix has rows.
For a complex matrix it works on the doubled real matrix, whose determinant is the square of the polynomial.

A `density_chain` record has the `hopping` strengths of an open chain, the number of `particles`, every
occupation of the sites in `fillings`, and for each a `parents` entry: the bond across which a particle hops
left into an empty site, or `-1` for the packed filling. The checker asks that every hopping is positive,
that the particle number is a whole number above 0 and below the number of sites, that the fillings are exactly
all those with that many particles, that the parents lead each filling to the packed one, and that the hops
span every bond. The words say the Hamiltonian: minus the hopping on each hop, a fixed real diagonal
interaction, and a site potential. The proof of the density claim is in the program
[`density_and_potential`](../../../src/lib/quantum/density_and_potential.totum.py).

## A method

A `tells` statement has `endings`, and a `method`. `fixed` are the exact numbers of the start. Each ending has its `name`, the
unknowns in `some`, and what it `says`: a list of parts with `each`, `goal`, and `always`, and perhaps `moments`, or `by` as
`[clock, deadline]` or `first` as `[kind, g]`, as a `joined` has them. With `by`, the last claim of `goal` is that the
clock is not past the deadline. A part may also have `so` and `when`, two lists of claims, together and neither empty,
and never with `first`. The words are made of these. The checker reads them also without a `method`, so a
question can be put in words before it is answered. The `joined` that shows a part has its `by` or `first`, and its
`so` and `when`: its `proofs` end with one for each claim of `so`, which may take for true what is given, what holds at
every moment, what the links say from the moment reached on, and the claims of `when`, and nothing that is so only at
the start or at that moment. An answer with `later` has no part with `so`
([ADR 131](../../adr/0131-claims-at-the-moments-at-which-something-is-so.md)).

The `method` is in no words. `starts` has what each number that it keeps in mind is at first, `value` that this has a value,
`keeps` the claims that it keeps, and `first` that they are so at first. `count` is what counts down and by how much, and
`sure` that the latter is above zero. `tree` is one of these:

| Field | What the rest of it has |
| --- | --- |
| `ask` | a claim, with `value` that it has one, and what follows in `yes` and `no` |
| `go_on` | what each number becomes, with `value`, a proof of each claim in `keeps` after that, that the `count` is not below zero, and that it `falls` |
| `statement` | the number of a `tells` statement before it, whose method goes on from there, with what stands for its atoms in `into`, and facts for what it was `given` and for its `bounds`, from `steps` |
| `say` | the number of an ending, with the number chosen for each in `some`, and for each part in `says` the `links`, `proofs`, and `limits` of a `joined` statement, which the checker writes itself |
| `move_on` | as `go_on`, and the time `by`, the `clock` of the step (an unknown of nothing else), `stays` and `arrives`, a `lasts` and a `lasts_for` for that time, each with its `statement`, `into`, facts for its `given`, `bounds`, and `start` from `steps` (which lean on nothing of the motion), and `fits`, which reads each entry along this motion; each unknown that moves there is one here or the clock, whose rate is the number 1; a root or one over something there is the same one here; then a proof of each claim of the new `place` and two of each claim `so_far`, before the step and during it |

Each in `some` is a list of three: the unknown, the formula for it, and the one less the other as the proofs have it. The
checker asks that the last two fit.

A method that follows the motion also has `place`, `so_far`, `tau`, and `placed`, a proof of each claim of the first two
of the start, which takes the claims of `start` for true only once what is in them has a value from `given`. Then each `go_on` has proofs of the `place` and `so_far` with its new numbers. An answer with `later` is
shown from the place, and each part of it without a goal has `before`: a proof from `so_far` of each claim.

## How a motion goes

A `goes` statement has `ways`, endings as `tells` has them, and `assuming`, each with `some` and `says` and no name.
A part of `assuming` with a `goal` may have `"sure": true`: the motion gets to that moment. A way may not, and no step
of a proof reads it. The field is absent when it is false: written false, or as anything but true, it is refused.
`exact` says that it speaks only of fractions for what is `fixed`. `by` is one of these:

| Field | What the rest of it has |
| --- | --- |
| `way` | as `say` of a method, with `some` made of what is fixed and of the `some` numbers of the assumptions. Its joined may have links `{"assumed": [i, j], "each": [...], "value": [...]}`, which take part `j` of assumption `i` for true, with a formula of what never changes for each of its `each`, and steps that give each a value. No other joined has them |
| `either_fixed` | a claim of the fixed numbers, `value` that it has one, and the numbers of two `goes` statements before it in `sides`, given the claim and its other side, each with the same assumptions as this one |
| `either` | a claim, its `form` (`always`, `bounded`, or `for_good`), the `number`, `clock`, and `after` of the form or null, `value` that the claim has a value at every moment (empty for one of plain unknowns), and two `sides`, each of which assumes all of this one's assumptions and the one that the checker makes |

A `goes` may have a field and `everywhere` ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)). The
`some` and `each` numbers of its ways and assumptions are no points of a premise, and a premise names none. Each
premise of a side is one of this one's, word for word; the `number` and `after` of `either` are no points; and the
claim of `either_fixed` has no jet.

A `goes` may have `before`, in the form of `assuming`, never empty: what each motion was before its start, of the
motion with each rate times minus one ([ADR 141](../../adr/0141-motions-with-a-past.md), [goes](../goes.md#a-motion-with-a-past)).
No link takes it; a side and a side yes have the same `before`, compared apart from `assuming`.

A part of an assumption with `goal` may wait only while the joined has waited for nothing: after that it gives only
its `always`, and what was so at the moment reached is forgotten. A forged file that puts such a part after a link that
waits, to show `t >= 5` and `t <= 1` at one moment, is refused ([test](../../../tests/test_goes.py)).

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

## Numbers the same for all

A statement of `same_for_all` says that there are numbers, each made of the unknowns of its own list alone, with
which the statement in `inner` is so. `inner` is a statement of `numbers`, `cases`, `lasts`, `happens`, `hits`,
`eventually`, `settles`, `joined`, `tells`, or `goes`, with the atoms of the one around it and no `atoms` of its own.
`chosen` has each number, in order, with its list. The statement around it has no claim of its own.

Its proof has `choice`, the formula of each number with the place of its given in `inner`, `defined`, a proof that
each formula has a value, and `claimed`, a proof of each bound of a number and then of each claimed given. A given
of `inner` that names no number, and nothing but what the lists hold, is given of the lists. One that names
numbers, and nothing outside their lists, is claimed. Any other is taken for true with the rest. The checker asks:

1. that each number, and what each list holds, is a plain unknown that is fixed in the motion, if there is one, and
   is not a limit, nor a name that runs inside an integral, nor an axis of a field; that a list holds no number; and
   that what `inner` says names each number beside its formula;
2. that a formula is made of what its list holds by sums, products, and divisions, every atom of it all the way
   down, and that its given, less the number less the formula, vanishes;
3. that each formula, and each atom of its given, has a value, by a proof that takes for true only what is given of
   the lists, with their bounds, so that the given says the formula and nothing more;
4. that each bound of a number, and each claimed given, holds with the formulas put in, by a proof of the same kind;
   each number is a plain factor of a claimed given;
5. that `inner` holds by its own rule, and that what it takes for true at every moment, at first, or at an event,
   if it names a number, names something that moves;
6. that the witness of `inner` gives no number a value, and that, with each number its formula there, it meets every
   given.

It may say that there are fields too, in `chosen_fields`, each made of its coordinates and its own list alone
([ADR 121](../../adr/0121-fields-known-to-exist.md)). The checker then asks that the witness of each, in
`field_choice`, is a polynomial in its coordinates and its list, with whole powers of exact numbers above zero made
of whole numbers of the list ([ADR 123](../../adr/0123-whole-numbers-in-premises.md)); that the premise at its place in `inner` has no
`where`, is at fresh points, one for each coordinate, and says that the field there less the witness there is 0; that
the example of the field is the witness; that each premise that names a chosen field or number names nothing else
but its points and their lists, has each chosen number as a plain factor, has a value from its `where` and what is
given of the lists, and nothing else, and is shown in `field_claimed` from the same, with the witnesses and
formulas put in, in its `where` too (a bound by each partial of the witness in its range, ADR 159); that the premises of `inner` are met by their examples, as for any statement with
`everywhere`; and that what `inner` takes for true of the motion, if it names a chosen field, names what moves.

With numbers alone, `inner` may have `everywhere` too ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)),
and the statement around has none. No premise of `inner` names a chosen number, and the checker asks that its
premises are met by their examples and have a value where they hold, by proofs that, with or without a field, take
what `inner` is given but the formulas.

An open one has no `choice`, `defined`, or `claimed`, and the statement inside is open too: the checks that are not
about a proof are made. Its list of a field may hold fields of the statement
([ADR 157](../../adr/0157-a-field-chosen-after-fields.md)): a premise taken for true that names one names nothing but
the fields and members of the lists and its points, and its example and value are shown from what is given of the
lists alone; no given names a field; under one choice each claim takes the same such premises. No rule reads a statement of `same_for_all`: each that reads another names the rules that it
reads, and none names this one. See [ADR 110](../../adr/0110-numbers-the-same-for-all.md).

## Words with no rule of their own

- `geometric_sum`, `counted_geometric_sum`, and `power_series_tail` write a `repeats`, with the steps and the claims named, and the checker
  takes it as that. [How they are built](../series.md).
- `gronwall` writes a `lasts` with the rates `E' = K E` and `W' = c E`, so the checker works out their changes, and
  prints them: `E changes at the rate E * K`. [How it is built](../growth.md).
- `lift_angle` writes a `lasts` in which the angle changes at `(x z' - z x') / (x^2 + z^2)`. Its `never_falls`
  has both sides of `cos(a - theta) - 1` and `sin(a - theta)` as formulas of the point and the waves of the angle.
  The checker works out their change itself, as 0, and asks for the circle and the square of the root. See
  [the angle of a point](../angle-lift.md).
