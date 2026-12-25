---
description: Where proofs for every case stop, of motions, matrices, methods, moments one after another and questions about how a motion goes.
---

# Limits of proofs for every case

This page is part of [the limits of the language](limits.md), which [the language reference](../language.md) holds.
Each limit links to the page that explains it, and each is a refusal with a message, not a quiet guess.

The [rank and kernels of a formula matrix](../vectors.md#rank-and-kernels-of-formula-matrices) need
enough pivots that are provably nonzero and a kernel basis valid throughout the current givens.

[Symbolic matrix exponentials](../linear-motions.md#use-a-state-in-a-theorem) use a dimensionless
time formula and require the full rational spectrum of a rational matrix of size one to six.
A nilpotent matrix uses rate zero by default.

[`two_state_relaxation`](../markov.md#two-state-relaxation) needs nonnegative rates whose sum is
provably positive. Rates share a unit and are unitless or in inverse time.

[`follow`](../every-case/numbers-a-motion-defines.md) defines numbers for claims of `show`, the rates of `lasts`,
`happens`, `hits`, `eventually` and `joined`, the parts of what a motion says that
[ADR 126](../../adr/0126-numbers-a-motion-defines-in-claims.md) lists for each rule, what a way of `goes` and an
ending of `tells` say, and the statement inside `same_for_all`, so far: not in what is given, not as a derivative
in a rate, not in the direction of a derivative in the start, not where something holds at every point, and not
in `first`, `by`, an event, `when`, `either_fixed` or the formula of a number. `lasts`, `joined` and `answers`
take `ends` in their `using`. Its start and its `at_time` are made of the arguments and pi, with roots, one over,
waves and logs of them, built with `where=` where they have a value; its rates and `until` are smooth, and only
first derivatives in an argument are given. `ends` takes a `lasts_for` as what shows that the motion goes on, and
not `reaches` or a `joined` with `by`. A motion that starts on its level (`leaving`) is not taken.

[`tangent`](../every-case/joining.md#derivatives-in-the-start) gives derivatives in the start up to
order 12, along directions and in numbers that never change and are moved wherever they are, at a
time held fixed: not the derivative at a return or a hit whose moment moves with the start. Its rates
are made of sums, products, roots, one over, waves, e, logs, atan, erf, Gamma of what never changes
and whole numbers; Gamma of what moves is refused, as the checker knows no derivative of Gamma'. No field is taken in
its rates yet. An unknown that the start does not move may not lean on one that it does, nor on a
moved number, nor be inside a root, a log, atan or Gamma. What the derivative divides by has to be
in the motion's own rates: write `(1 + x**2) / sqrt(1 + x**2)` for `sqrt(1 + x**2)`. A direction
holds no moved number, nothing taken for true ties a moved number to anything else, and a number
of `same_for_all` is not moved and is not made of one. Only
`joined`, `tells` and `goes` say what the derivatives are. The second checker works out at most
500,000 products of terms for them: order 2 of 12 unknowns with three roots passes, and order 3
does not, nor does a mixed second derivative of such a flow
([ADR 125](../../adr/0125-higher-derivatives-in-the-start.md)).

These limits are about what the prover can show for numbers that nobody has chosen. The prover also refuses a
claim that it cannot show, with a case if it finds one.

- `increases`, `mean_value`, and `taylor_bound` are for polynomials, waves, roots, quotients, `exp`, and `log`,
  where the proof shows that each denominator, each root, and each log has a value between the ends. They give an
  inequality and no point `c`, and no strict form. A root is refused at a point where it is zero. `show` does not
  look for the formula whose rate gives a claim: you write it. See [intervals](../intervals.md).
  A wave at an end of more than 1,000 times an angle is refused: [ADR 129](../../adr/0129-bounded-work-for-every-check.md#the-formulas).
- [Box roots](../roots.md#use-the-root-in-a-later-theorem) require a fixed system of rational
  polynomials in one to six variables and a strict Krawczyk inclusion. Their coordinates are
  fixed in a proof. Point witnesses require rational values and cannot sample these coordinates.
- A power of an unknown that is not a whole number or a half is `exp` of a `log`, so its base has to be shown above
  zero, and `(-1) ** n` is refused for a whole `n`. Six of its laws need a hint. See
  [a power that is not a whole number](../exp-log/powers.md).
- `show(..., rates=..., using=[...])` checks a comparison at the last moment in a chain.
  Each theorem contributes only the claims [valid at that moment](../every-case/joining.md#what-each-proof-contributes).
  For a claim from that moment onward, use `joined` with `always`.
- `joined(..., by=(t, T))` waits only for a `hits` with a clock and a deadline, or a `joined` with `by`, with the
  clock `t` itself and a deadline shown from what is given to be at most `T`. `happens`, `settles`, `reaches`, and
  `encloses` say no time, so they are refused, and so is `by` with nothing that waits. `joined(..., first=g >= 0)`
  takes `>=` or `==`, and not `>`. `g` is at most 0 at the start, from what is given, `throughout`, and `start`
  alone, and has a value at every moment. No theorem waits, a theorem about numbers is not used at the first moment,
  and nothing builds on such a theorem. `always` is so from that moment on, shown by the theorems of a stretch that
  begins there ([moments one after another](../every-case/joining.md#moments-one-after-another)). Both are in the
  endings of `tells` and the ways of `goes`, in `says`, and in no assumption. See [by a deadline, and the first moment](../every-case/joining.md#by-a-deadline-and-the-first-moment-of-something).
- `handed_over(first, second)` takes two theorems that used `reaches`, or a first that used `emerges` (the box that it
  shows is the start of the second), with the same number of them, put together
  in order. It has no rates of its own, so `joined` cannot use it, and it can only be the second of another
  `handed_over`. Each claim that the second starts from, and each it is `given`, has to follow from *one* claim of the
  first's goal, or of what the first is given or starts at about what does not move in it: a positive multiple of it,
  and a number more. Nothing is combined, so a start of `r >= 1` is not shown by `r >= 1/2` and `r <= 4`. A claim that
  the second is given about unknowns that the first never mentions stays assumed. It does not say that the hand-over
  is at the first moment at which the first goal is met, as `reaches` does not say that. Two unknowns that are named
  alike but are not the same unknown are not put together. See [rates that change](../orbits.md#rates-that-change).
- `show(..., sos=...)` checks a supplied sum of positive rational multiples of polynomial squares. The claim has
  to be polynomial and `>= 0`; squares must use plain unknowns and have the same unit when squared. Their exact
  sum must equal the claim. With `totum[sos]`, `sos=True` searches for squares under the same rules. It considers
  at most 48 monomials before filtering by units. See [finding a sum of squares](../every-case.md#finding-a-sum-of-squares).
- A claim that chose by what is given in it, or by the side of an `if`, must change nothing outside itself. It
  is looked at through names, lists, dicts, sets, objects, classes, functions, iterators, and generators, but not
  into objects of Totum, objects written in C, or an error that the program catches. A cache of `functools`
  forgets instead. See [ADR 69](../../adr/0069-choices-stay-in-their-claim.md).
- `partial(f, x)` needs a single real unknown for its axis and a smooth formula. Denominators
  must be nonzero, and square root and logarithm arguments must be positive. In a pointwise comparison, add, subtract, multiply, or take nonnegative whole powers of derivatives. You
  can divide by a formula free of derivatives. There are no validated
  PDE enclosures or initial and boundary value proofs. See [partial derivatives](../language.md#partial-derivatives).
- `field` needs distinct unbounded real unknowns as coordinates and a nonnegative integer
  derivative order. Its name cannot be a word that a proof prints for a function, such as `sin`,
  `partial`, or `pi`. Call it with one exact formula for each coordinate, in that coordinate's unit.
  When an argument changes along an axis, the chain rule needs the next jet entry for that
  argument. A required entry above the declared order is refused even if it would cancel later.
  The rule covers pointwise claims. The proof search can treat applications at symbolically
  different arguments as independent, even if a given relates those arguments. A given about
  a jet at one point gives no identity to differentiate in a neighborhood. In pointwise numeric
  proofs, `given` can compare partial derivatives. Their domains must follow from earlier
  premises. An explicit example assigns exact values to coordinates and individual jet entries,
  with equal values for coincident entries. A comparison involving several jet entries belongs
  in `given`. Name each entry separately in the example, and only entries that some given
  mentions. A `given` about partial derivatives belongs to `show` of a claim about numbers.
  `there_is`, `refutes`, and motion claims refuse it, and branches under one are not joined
  into a `cases` statement.
  [ADR 105](../../adr/0105-fields-of-unknown-shape-and-first-order-parts.md) describes the jet rule
  and evaluation at zero.
- A field is in the rates and claims of `lasts`, `happens`, `hits`, `eventually`, `joined`,
  `tells`, and `goes` only. Every other motion word refuses it, and so does a `repeats` step, and what an event
  makes or when it happens. A field in a rate needs one order more than its derivatives there. A
  `joined` with a field in its rates never says that its goal is sure to come. `kept` and `rising`
  do not differentiate fields. See [ADR 112](../../adr/0112-fields-in-motions.md).
- `everywhere` takes polynomials in unknowns, whole numbers and fields only, with no division, root,
  or other function, and points that the motion claim does not speak of. A claim, and not `where`,
  may also have e to a power and logs of fixed numbers and exact numbers alone, as `p ** (2 * N)`:
  not of a point (`(C * y) ** N`), of a field, or of a root or a division, so far, and not
  `C / N` or `sqrt(eps)` ([ADR 123](../../adr/0123-whole-numbers-in-premises.md)). It needs an example for each field
  in it, and refuses a `given` about a field beside it. A claim about numbers takes none: show it
  outside the block. A stated method may take one, and its example is checked all the same. A
  method that goes by another takes the other's premises word for word. The prover uses a premise only at the arguments of a field application in
  what it proves, and only where `where` is quickly shown there. An equation is differentiated
  only where `where` is `>` or `!=`, and an inequality never. A premise about a derivative holds
  point by point: nothing integrates it, so `|F'| <= L` gives no bound on `F(a) - F(b)`. A field is
  defined at every point. In `goes` a premise names no number of a way or of an assumption, each premise of a
  side of a split is one here, word for word, and the number of a split is no point of one
  ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)). Around `same_for_all` with numbers alone, a
  premise names no chosen number; a bound that a chosen delta puts on a field is said through one more fixed number d,
  with the premise `F(y)^2 <= d` and `delta - d >= 0` given. With a field chosen, a premise that names what is chosen
  is claimed of it ([ADR 121](../../adr/0121-fields-known-to-exist.md)). A
  `tangent` takes a premise about a field that its rates are without. `lasts_for` takes no whole number and no
  field, and a step that moves on takes no premise at every point and no field in its rates. See
  [ADR 113](../../adr/0113-what-holds-at-every-point.md) and
  [ADR 114](../../adr/0114-differentiate-an-identity-on-an-open-set.md).
- `first_order(f, eps)` checks smoothness on the zero slice. Zero must be in the interior of
  the axis's declared range. Give any needed domain facts using inputs independent of `eps`.
  Denominators and root or log arguments are checked even when their terms cancel.
  The source may contain partial derivatives. Build it before any previous first-order step.
  A moving field argument needs the field to declare enough derivatives for the chain rule.
  All field arguments
  must be defined and smooth at zero, including those retained when a term cancels.
  You can use the result in a later `partial`. Factored pairs can be added, subtracted,
  negated and multiplied. The pairs must use the same axis, and each factor must pass
  the same checks at zero even if its contribution to the result vanishes.
  Uniform bounds on the quadratic remainder are deferred. See [first-order parts](../language.md#first-order-parts).
- `pulled_back(metric, to)` evaluates on symbolic events. It requires a source
  metric with one row and column per old coordinate and one distinct real unknown
  per new coordinate. It computes a tensor and leaves chart invertibility to a
  separate proof. To check curvature in the new chart, first show equality with an explicit
  metric and pass that metric to `Curvature`. See [changing metric coordinates](../language.md#changing-metric-coordinates).
- `least` and `greatest` take written-out polynomials in unknowns. There is no set type.
  See [least and greatest](../finite-sets.md) for the limits on changes and substitutions.
- [`goes`](../goes.md#limits) is no link of any rule but another `goes`. A number of one of its ways is a formula, never
  where something settles. An assumed `always` is never refuted by a moment that is sure to come.
- [Indexed sums and products](../series.md#indexed-families-sums-and-products) use one symbolic
  length and polynomial terms. The ranges start at zero and can include the next index. Arbitrary
  intervals, nested folds and symbolic extrema are outside this rule.
- A theorem that speaks of unknowns has to show something about them on some path, or it is refused. An unproved
  theorem also needs `@theorem(example=[x == 2, ...])`; Totum checks the givens and goals at those exact values.
  A theorem that shows only methods (`tells`) or how motions go (`goes`) has no such check, since no exact
  instance follows a method or a whole life through time, so it needs no example.
  This catches a false goal but does not prove it for every value. `encloses` also checks an exact start against
  its verified tube, and `reaches` checks a verified path from its starting box. With `example_time`,
  `happens` checks the endpoint goal and `settles` checks its bound and direction over a finite run.
  These runs use the [enclosure checker](../flows.md), with polynomial bounds and rates that can include division, exponential, and log. The check reads names
  in the theorem and in functions it calls. An unknown reached only through an attribute, as in
  `state.x is not state.y`, is not seen. See [ADR 67](../../adr/0067-a-theorem-has-to-show-what-it-speaks-of.md)
  and [examples for unknowns](../language.md#examples-for-unknowns).
- A whole unknown is a fixed number of a motion only by `lasts`, `happens`, `hits`, `settles`, `eventually`,
  `returns`, `joined`, `tells` and `goes`, and never has a rate. A number of a way of `goes` is a plain unknown,
  and its formula may be made of whole numbers that are fixed. A list of `same_for_all` may hold one. The rates of
  a `tangent` take none yet. A floor is in no motion. The prover uses one fact of whole
  numbers by itself, `P - 1 >= 0` from `P > 0`; floors and divisors are written by hand. See
  [ADR 108](../../adr/0108-whole-numbers-in-motions.md).
- A root or a log that cancels is still asked to have a value, as a division that cancels is. See
  [what cancels still counts](../every-case-trust.md#what-cancels-still-counts).
- The rate added up by [`returns`](../returns.md) must be a polynomial in the countdown with
  fixed coefficients. A division by the countdown or dependence on another moving unknown is refused.

## Moments one after another

[Moments one after another](../every-case/joining.md#moments-one-after-another) hold at most 16 moments in all the
parts of a statement ([ADR 130](../../adr/0130-moments-one-after-another.md)).

- They are not in what `goes` assumes, nor in a motion with an event that has to happen, and nothing builds on a chain.
- `first` takes `>=` or `==`, and only `>=` with `after` or `comes`. No field is in the formula of a moment after
  another.
- A moment that comes has no deadline, and `comes` with `after` takes a start that leaves the level at the first
  order; the "if" form covers one that leaves it only at the second.
- `either` splits the motions by a whole life, and not by a claim at a moment. Moments do not move with the start, so
  they have no derivatives in it.

## Claims at the moments of `when`

[`so` with `when`](../methods.md#claims-at-some-moments) in a part of an ending or a way says what is so at the moments
at which all of `when` is ([ADR 131](../../adr/0131-claims-at-the-moments-at-which-something-is-so.md)).

- It is not in an answer from later, in what `goes` assumes, with `first`, or after moments one after another.
- `when` holds no number that a motion defines. `abs` says the same only for a strict `when`.
- No event in `goes` ties the moments of one motion together, as the time since the last or a count of them.

## Questions about how a motion goes

[A question about a motion](../goes.md#questions-about-how-a-motion-goes) is answered yes by a `goes`, or no by a point,
a `goes` from it that goes the other side, and a `lasts_for`
([ADR 132](../../adr/0132-questions-about-how-a-motion-goes.md)).

- A way with a deadline, or with `so` after a moment of `once`, has no other side yet. In a chain, neither has `up_to`,
  a failing place after a moment by a deadline or one that a link waits for, `never` of a moment that comes after
  another, or `never_when` after first moments.
- What holds at every moment is of `>` and `>=` alone. What is asked takes no premise, field or derivative in the
  start, and no number that a motion defines in what is given, at first or at every moment.
- The other side of a chain that fails at what is so from its last moment on has one moment more than the chain, and
  a statement holds at most 16 moments. So a way of 16 moments that fails so has no answer no.
- A first moment of the other side is of a polynomial of unknowns, and with `==` not above zero at the point; a formula
  of `each` takes away no atom of a claim that may have no value.
- Numbers the same for all around what is asked are not done, nor a failing part that depends on the value of a way's
  numbers, nor a horizon from anything but `lasts_for`.
- A question is no fact that another proof may use. The prover's `fails_at` refuses a point that gives a whole unknown
  its value, which the checker takes.

## A moment that is assumed to come

[`sure=True`](../goes.md#a-moment-that-is-assumed-to-come) in what `goes` assumes says that the motion gets to the
moment of `once` ([ADR 133](../../adr/0133-a-moment-that-is-assumed-to-come.md)).

- It is in no way of `goes` and no ending of a method, and takes no `by` or `first`. It needs a `once`.
- It can be stated, but no proof uses the moment yet, so where `sure` changes what is claimed nothing shows it.
- A moment that `throughout` puts out of reach leaves no motion to speak of, and nothing refuses it.
- Only the `once` of a `sure` part is asked of the numbers that `same_for_all` chooses.
- In the answer no of [a question](#questions-about-how-a-motion-goes), a `sure` part with `for_each` takes no
  deadline, as its moment may be later for each value. So that question has an answer no only with a motion that goes
  on for ever.

## Definitions whose rates divide

[A motion that defines numbers](../every-case/numbers-a-motion-defines.md#rates-that-divide) may have rates and an end
that divide by its unknowns, built where they have a value
([ADR 134](../../adr/0134-definitions-whose-rates-divide.md)).

- A `where` that is wrong is not refused: the rate is printed as it is written.
- A root, a log, a wave or e to a power in what is said of the end may not be usable at an argument that divides.
- An `until` that divides by an unknown cannot be used yet; write it multiplied through.
- A rate such as `sqrt(1 + x**2)` is refused unless one over the root is in the rates too, and the faces of a box are
  polynomials in what is fixed.

## Bounds on pi

A proof may use rational bounds below and above [the exact pi](numbers.md#exact-amplitudes), which the checker works
out itself ([ADR 135](../../adr/0135-bounds-on-the-exact-pi.md)).

- A root or a log whose domain rests on the bounds is refused, and so are the sides of `!=`.
- Only a quick search has the bounds, so a claim that needs them in a long search among products is not shown.
- The time and box of `lasts_for` take no pi, and there are no bounds on other constants, such as e.
- A file with the step needs a checker that knows it.
