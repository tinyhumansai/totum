# 149. Derivatives of any order of numbers that a motion defines

- **Status:** Accepted
- **Date:** 2026-12-27

## Context

A motion defines numbers ([ADR 119](0119-numbers-a-motion-defines.md)): `flight.end(s)(u, h)` is how long a ball
thrown at u from h is in the air. Its first derivative in an argument, with the moment at which the motion ends moving
too, is `flight.end(s, by=u1)(u, h)`, and the step `jet` gives it a value from the tangents of `along`. A definition
had order 1: nothing could speak of a second derivative ([ADR 126](0126-numbers-a-motion-defines-in-claims.md),
Decision 2: "a definition has order 1, so far"). Claims about how such a number curves need more: how the range of a
shot bends in its angle, how the period of a swing bends with its energy, a bound on every partial of a number of
order up to K ([ADR 147](0147-a-bound-on-every-partial-at-once.md): b <= 1, "so far"). The design note and its review
(`design-W5-K-derivatives-of-defined-numbers.md`, BUILD WITH FIXES, no blocker) found that the order-1 check of a
definition is already enough for every order: this record says why, and lets such derivatives be said.

## Decision

**The words.** `follow(..., order=K)`, 1 <= K <= 12, and a derivative as a list of arguments, one for each time it is
differentiated:

```python
top = follow(
    "top",
    [(y, v), (v, -1), (s, 1)],
    of=[y1, v1],
    start=[(y, y1), (v, v1), (s, 0)],
    clock=s,
    until=-v >= 0,
    order=3,
)
bend = top.end(y, by=[v1, v1])  # how the height at the top bends with the speed
```

A motion of order 2 or more prints one more clause on the line of its numbers, and one line for each index of a higher
order used, after the lines of its first derivatives:

```text
top.y, top.v, top.s of (y1, v1) are y, v, s at that moment; each has a value only where ...; top.y, top.v, top.s have derivatives in their arguments through order 3 wherever they have a value
[jet v1=2] after a number of top is its derivative of order 2, twice in its argument v1, with the moment at which the motion ends moving too, and it has a value wherever the number does
[jet y1=1, v1=2] after a number of top is its derivative of order 3, once in its argument y1 and twice in its argument v1, ...
```

The clause names the numbers of the motion itself, and not those of its tangents, of which no derivative is spoken of.
An index prints its counts in the order of the arguments, those of 0 left out, as a field's jet does
([ADR 112](0112-fields-in-motions.md)): `[v1, y1, v1]` and `[y1, v1, v1]` are one atom, `top.y(p, w) [jet y1=1, v1=2]`.
A motion of order 1, its lines and its `[jet u1=1]` lines print as before, word for word.

**The file.** A definition may have `"order": K`, a whole number from 2 to 12; 1 is written by leaving it out, so a
motion of order 1 has one form (refused otherwise: "a motion that defines numbers has an order of 2 to 12, or none,
which is 1"). A number's `by` is null for the number itself, an int for a first derivative, as before, or a list of
counts, one for each argument, of 2 or more in all. A list of total 0 or 1, of another length, or with a count below 0
or that is not a whole number is refused; so is one of an order above the motion's ("a derivative of order 4 of a
number of a motion of order 3: declare order=4"). The prover reads `by=[...]` with the checker's own function, in its
words, and refuses `by=[a1]` (write `by=a1`).

**The index in memory** (review F1). `Follow.by` holds the index of every derivative: `None` is the number itself and
nothing else is, an int the first derivative, a tuple of counts a higher one. So every reader that finds the number
itself by `by is None` meets no derivative of any order: `ends` and `at_end` (`_number_at`), the rates
(`_ask_where_they_are`), the chain rule (`_follow_steps`), a definition that holds another's numbers
(`_held_numbers`), a bound's template. A separate field beside `by = None` would have made `ends` give a second
derivative the value of the number itself. `Follow.order` is the definition's order, put in as it is read.

**The key.** A motion of order K != 1 has `("order", K)` in its key just before its last part, the tangents, which the
chain rule reads at the end. Two motions alike but for their order are two, and a key of order 1 is what it was.

**Step 6 of `_check_definitions`: what a motion of order 2 or more is made of.** Each atom of its rates, `until`,
start and time, at any depth, as written, is of `follows._OF_EVERY_ORDER`, the kinds of `_OWN` (`formulas._SMOOTH` is
another set, with gamma, and is not this one). A number of another definition
([ADR 145](0145-definitions-whose-rates-hold-another-definitions-numbers.md)) and a field
([ADR 146](0146-fields-inside-a-definition.md)) are refused by name ("a motion of order 2 or more holds no number of
another motion, so far", "... holds no field, so far"; narrowed by
[ADR 151](0151-orders-of-definitions-that-hold-fields-or-others-numbers.md)), and so is any other kind that is not proven smooth, such as a
least over a window, by its kind's name. A definition holds no derivative of order 2 or more of another's number.

**Nothing is shown of a derivative of order 2 or more** (review F2). It is a meaning, said in what a statement says,
and no step gives it a value:

- the step `jet` asks for a first derivative ("the jet step gives a first derivative: one of a higher order has no
  step, so far"); `ends` gives values to the numbers themselves alone, and the prover writes no fact for a higher one;
- the chain rule gives no rate of any derivative whose arguments move. Of a motion of order 1 its words are those of
  ADR 126; of a higher order "the change of a derivative of a number that a motion defines is a derivative of one
  order more, which no step gives a value yet, so far";
- such a derivative is in no rate ("a derivative of a number that a motion defines is in no rate, so far"), in
  nothing given, nor where ADR 126 keeps any number that a motion defines;
- it asks for no tangents, as no step reads them. A first derivative still needs its own, at every order, so `jet`
  never meets one without them (review F4). Amended by [ADR 155](0155-derivatives-in-the-start-said.md): in an
  open statement a first derivative needs none either; `jet` reads no open statement.

**A bound** (ADR 147). A template may hold a number of a motion of order K itself, with b <= K: "each of its partial
derivatives in w through order 3 has a value" is then a claim of the classical partials. A derivative of a number, of
any order, is in no template of a motion of order 2 or more ("a bound on partial derivatives is of a number that a
motion defines itself, and not of a derivative of it, so far"), and one of order b >= 2 is of a number of the motion
itself, not of a tangent, as the words say of order K alone. Of order 1 the rule and its words are ADR 147's. Around
`same_for_all` the statement around is read before the one inside reads the definitions, so its atoms have no order
yet: it asks nothing of the order of a number in a template, and the one inside asks it all, of the same atoms. The
steps `partial` and `all_partials` take nothing new: a partial of order 2 of such a template would need the change of
a first derivative, which the chain rule refuses. So such a bound is said, and shown by no proof yet.

## Why it cannot let a false claim be checked

**Every motion that passes ADR 119's checks is C^infinity where its numbers have a value.** By step 3 each atom of the
rates and of `until` is of `_OWN`: sums and products, sin and cos, e, atan, erf, one over p, log p, and the root of p.
Each is C^infinity wherever it has a value, but a root at 0. A root whose argument moves needs one over it for its
derivative, and step 3 asks that to be in the rates, so the motion stays where it is not 0; `abs(q)`, the root of q^2,
is kept off 0 the same way; a root of what does not move is a constant. Each atom that a derivative of any order asks
for is one that order 1 asks for: one over a root changes by -(1/r)^3 p'/2, one over p by -(1/p)^2 p', a wave by the
other, e by itself, one over 1 + p^2 by -(1/(1 + p^2))^2 2 p p'. A test walks the rates and `until` of a motion of
each kind, and of abs, a root of a root, a root of an argument alone, a time that is a root, a wave of a wave and atan
of a root, to order 6 along every unknown and argument, and finds no atom that order 1 does not ask for, and none of
another kind. So the rates and g are C^infinity on the open set where they have a value, and a motion that obeys them
stays in it. Step 6 asks the same kinds of the start and the time; ADR 126's `values` shows at the arguments that each
root and log there is of what is above 0, each one over of what is not 0, which are open.

**Then each number is C^infinity on D**, the open set where it has a value. The flow is C^m jointly in time, start and
arguments for C^m rates, for every m (Hartman, *Ordinary Differential Equations*, V, Theorem 4.1 and its corollary).
At A in D, G(t, a) = g(x(t, a), a) is below 0 on [0, t*(A) - e] with a margin, 0 at t*(A), and its rate (G . f) is
above 0 there (ADR 119), so the implicit function theorem of class C^m gives t* C^infinity near A, and each number,
x(t*(a), a), is a composition of C^infinity maps. With `at_time`, t* is the time, C^infinity near A by `values`. So
`N [jet alpha]`, |alpha| <= K, is the classical partial derivative on D, and has a value exactly where N does. A claim
of an open statement about one says what it means, and every statement that rests on it says so
([ADR 74](0074-state-a-piece-so-a-plan-is-checked.md)); `use` of such a claim gives it a value as it gives any number
of a claim one, which is what the claim says.

**Nothing else reads one.** Every reader keyed by `by is None` sees a tuple as no number itself, and every reader keyed
by an int sees it as no first derivative: `_derivative_of` and `_jets` look for an int, `_same_number` and `Placed`
compare the whole index and key, `steps._atom_key` holds both. `_carried` makes no number that a motion defines again.
Each is refused by a test: by a file changed by hand and checked by the second checker alone where a file can
reach it, and else on the atoms in memory. The latter are the chain rule that finds no first derivative in one of
order 2 (`_derivative_of`), a tangent's number of an order-2 motion whose argument moves, the general branch of step 6
(no kind outside `_OWN` reaches it yet), `_jets`, and `steps._atom_key`. The order of a bound around `same_for_all`
is tested both ways: on the atoms, and in files alone, under one choice and under two claims.

**Why a motion that holds a field or another's numbers is refused.** A field of order r is C^r and no more, so a motion
that holds one is only C^(r - |i|) in its derivatives (ADR 146); an inner number is held by its value as C^1 (ADR 145).
Neither is C^infinity, and the order such motions have is
[ADR 151](0151-orders-of-definitions-that-hold-fields-or-others-numbers.md)'s question.

**Work** ([ADR 129](0129-bounded-work-for-every-check.md)). The order is one field, and step 6 one walk of a motion of
order 2 or more, spent per atom; no work depends on K, so `order=12` costs what `order=2` does. A program with no
motion of order 2 or more spends what it did, unit for unit: the 167 programs of the wave-6 compare give the same words
and the same units as before.

## What was decided against

- **The chain rule at order 2 and up** (review F2): no derivative of order 2 has a value, so it would be trusted code
  that no proof can reach. It waits for the step that first gives one a value.
- **A separate index field beside `by = None`**: unsound by default at `_number_at`, the rates and the chain rule.
- **A walk of K levels** in place of the closure argument: it repeats step 3 for `_OWN`, which closes at order 1. A
  test pins the closure, and `_OWN`'s docstring says a new kind must close or be left out of
  `_OF_EVERY_ORDER`.
- **The order out of the key**: sound, but a claim about a motion of order 8 used at order 2 would carry atoms its
  reader never asked for. With it in the key it is refused by name.
- **`by={a1: 2}`** beside the list: two forms for one thing.

## What is not done

- Any fact about a derivative of order 2 or more: an exact route (blocks of order k in a definition, the end moment
  differentiated k times) or a Gronwall rule for jets. A goal that holds one is open, with no route to a proof yet.
- The chain rule for any derivative of a number, at any order; such derivatives in a rate.
- Order 2 or more of a motion that holds a field or another definition's numbers: done later by
  [ADR 151](0151-orders-of-definitions-that-hold-fields-or-others-numbers.md), which narrows step 6. A least over a
  window is still refused.
- Derivatives of the numbers of a tangent unknown, of any order above 0; a derivative of a number in a bound's template.
- The prover writes no stated `show` whose bound of order 2 or more holds a number that a motion defines: it takes a
  bound apart into its partials one order at a time. Such a goal is written as a file by hand, as ADR 147's tests
  write one, or the claim is said in a way of a stated `goes`. Of order 1 it writes one of a definition that holds a
  field or another's numbers, with no instance ([ADR
  151](0151-orders-of-definitions-that-hold-fields-or-others-numbers.md), [ADR
  152](0152-examples-that-name-a-fields-value.md)), but under a premise at every point the instance is asked all the
  same. Of any other such number it checks the partials at the example, where the number has no value. Done later
  by [ADR 153](0153-the-prover-writes-higher-orders-of-defined-numbers.md): the prover writes such a goal, with no
  instance.

## Consequences

- `Definition.order`, `Follow.order`, and `Follow.by` as an int, a tuple or None; the key, the words, and step 6.
- `follow(..., order=K)` and `end(x, by=[...])` in the prover; `docs/specs/every-case/numbers-a-motion-defines.md`.
- `tests/test_jets_of_defined_numbers.py` holds the programs, the closure walk, and every refusal.
