# 115. Methods that follow the motion

- **Status:** Accepted
- **Date:** 2026-12-22

## Context

`tells` ([ADR 73](0073-one-method-for-every-start.md)) shows that one method of exact steps, for every exact start,
stops and gives an ending that is then true. Its method knew only its own numbers. ADR 73 listed what following the
motion would take: that a motion does not end before a given time, from claims that hold it in a bounded place away
from where its rates have no value; a step that moves on to that time and keeps claims about the state; and a number for
the moment at which something comes true. None of them changes a word of the statement.

For most motions with no formula there is no other way to tell how they end: take steps with a bound on the error until
the state shows it, with a margin. This record does the first two. It changes no printed words of `tells`.

## Decision 1: `lasts_for`, a motion that goes on for a time

`lasts_for(h, rates, clock=s, box=[(x, low, high), ...], at_end=[...], always=[...], never_falls=[...])` shows that each
motion from a state that meets its start goes on at least until the clock is `h`, and that `at_end` is so then. The
statement has a clock, with the rate the number 1 and in no other rate, and `start` says first that it is 0. The rest of `start` is
the claims of a `lasts` that the checker builds and checks, with `h - s >= 0` as all that it takes for true at every
moment, and the box faces as what follows from them. The checker asks that:

- `h > 0` is shown from `given`, and `h` is made of fixed unknowns;
- the box is closed and bounded: for each unknown that moves, but the clock, two ends made of fixed unknowns;
- each face of the box follows from `given`, the claims of `start`, and `s == 0`, by a proof in which nothing moves
  (`inside`). So each state that meets `start` is in the box. Inside the `lasts` the faces may lean on `moving`, the
  claim that the rates have a value, which holds of a motion but says nothing of whether one begins: with rates that
  have a value nowhere and the empty box `1 <= x <= 0`, a review forged a certificate that said "the motion goes on"
  for a start from which none begins, before this was asked;
- each atom of the rates is an unknown, pi, a root, one over something, e, a log, or a wave, and has a value from
  `given`, the box, and `0 <= s <= h`, by a proof in which nothing moves (`smooth`). What a root or a log is of is
  shown above zero there; one over something is one over what is shown not to be zero. Since
  [ADR 134](0134-definitions-whose-rates-divide.md), `smooth` may also take each claim of what lasts that is a
  polynomial in unknowns, read as `>=`, so that a box may hold a place where a rate has no value;
- each unknown in the rates that does not move is fixed, so that the rates do not change with time;
- each claim of `at_end` follows from `given`, the claims of the `lasts`, the box, and `s == h`.

**Why that is enough.** Take a state that meets `start`. By `inside` it is in the box, where the rates are smooth, so
a motion from it begins (Picard and Lindelof). Since ADR 134 the set is the box cut by those polynomials, which is
closed and bounded too, and the state is in it, as they are claims of `start`. Take a motion from such a state, and say
that it ends at a time T at which the clock is at most h. The clock is the time since the start. Up to T it is below h,
so the `lasts` holds, and the state is in that set. On that closed and bounded set each atom of the rates has a value,
and is smooth there, so the rates are continuously differentiable on an open set around it (each argument of a root,
a log, or one over something is continuous, and above zero or not zero on the compact set, so near it too). A motion
of such rates that ends at a finite time leaves every compact subset of that open set: the continuation theorem. So it
does not end before the clock is past h, and at the moment the clock is h the claims of the `lasts` hold, and give
`at_end`. This is the argument of `_check_settles_at`, for a stretch of time. So `sure` is set. The words are:

```text
at first: s == 0 and x > 0 and -x + a >= 0
so, the motion goes on at least until s is h, and at that moment: x > 0 and -x + a >= 0
```

`joined` does not build on it. Nothing needs that yet, and `joined` reads `always` as "from the goal on".

## Decision 2: a method may keep a place

Beside its numbers, a method may keep `place`, claims about the state at the method's own moment; `so_far`, claims of the
same kind that held at every moment up to then; and `tau`, a number that it keeps, for the time of that moment, which
begins at 0. They are made of what moves, the exact numbers of the start, and the method's numbers, and not of an
ending's numbers. At first both are shown of the state that `start` names, with the first numbers put in. The claims of `start` are
taken for true there only once what is in them was shown to have a value from `given`: `x == 1 / a` has none at
a = 0, and a place copied from it would give `1 / a` a value in every proof about the method's numbers. (A review of
the combined pull request forged that certificate, and it was accepted before this was asked. The same check
closes the two other ways to such a start: a tangent's start `dx == 1 / a`, and a method inside `same_for_all` that
starts at `x == 1 / k` with k in the list, as the statement inside is checked by its own rule.) A proof about
the method's numbers may take the place for true. Nothing about the motion does: the place is not in what is given to
the `joined` statements that an answer is checked as.

**`moves_on(to, by=h, because=[stays, arrives])`** makes new numbers, as `goes_on` does, with `tau` made `tau + h`. It
cites two statements about every motion from a state in the place, with the method's numbers put in for theirs:

- `stays`: a `lasts` with no event whose one claim at every moment is `h - s >= 0`, made of the same atoms;
- `arrives`: a `lasts_for` for the time `h`.

Each has the rates of the `tells`, with each unknown that moves there one that moves here, all of them, and one
more: a clock, with the rate the number 1 (and not a formula that is 1 only where it has a value), which stands for an unknown of the `tells` statement that is nothing else (`clock`).
An unknown that does not move there is made of the numbers of the method, with a value from them alone. A root or one
over something there is the same root, or one over the same formula, here: so no sign is chosen for it, and it means
the same at every state. Their `given`, bounds, and `start` are shown in one proof (`steps`) that leans on nothing of
the motion, from the method's facts, the place, and the clock at 0. A second proof (`fits`), from the method's facts
and the motion's own rates, shows that their rates, with all of that put in, have a value at each moment of this
motion; as they are this motion's rates where both have a value, the motion obeys them. (An independent review forged
certificates against a first version that did all of this in one proof with the place: a root's sign was chosen by
the clock at 0, and a `stays` with `y' = (y - 1/2) / (y - 1/2)` ended at 1/2. A second review found the same with the
clock's rate `(y - 1/2) / (y - 1/2)`, and with one more unknown that moves there and is put in as nothing. All are
refusal tests now: no unknown that moves there may be left out, and the clock's rate is the number 1.)
Then the new place is shown, with the new numbers, from
the facts and what `arrives` says at its end, with the clock at `h`, and not from the old place, which is about another
moment. Each claim of the new `so_far` is shown twice: from the old `so_far`, for the moments up to `tau`, and from what
`stays` says, for the moments of the step.

**At `goes_on`** the moment is the same, so the new place and the new `so_far` are each shown from the old ones, with the
new numbers. `tau` does not change there.

**An answer from a place** (`answers(..., later=True)`) is checked as the `joined` statements of an answer are, but each
starts from the place. A part of the ending without a goal is shown before the method's moment by a proof from
`so_far` of each of its claims (`before`).

## Why it cannot let a false claim be checked

By induction on the steps, for a start whose numbers meet `given`: whenever the method is at its top, some state meets
the place; and every motion from the start that goes on up to `tau` is in the place at `tau`, and has met `so_far` at
every moment up to `tau`. At first the moment is the start, and both were shown of it.

At `moves_on`: the proofs of the step theorems' `given` and `start`, and the formulas put in for them, lean on nothing
of the motion. So `arrives` holds of the state that meets the place, whether this motion goes on from it or not, and
there is a motion of its rates from it that goes on for `h` (its rates are smooth where its `lasts_for` keeps it),
whose state at the end meets what `arrives` says, put in here; the new place follows from that and from facts about
numbers. So some state meets the new place, and proofs about numbers that take it for true are right. A motion from
the start, from `tau` on, is a motion from a state in the place, as the rates do not change with time. With the clock
taken as the time since `tau` it obeys the rates of `stays` and `arrives` (by `fits`). If it goes on until `tau + h`,
then by `arrives` it is in the new place then; by `stays`, as the clock is at most `h`, what `stays` says holds at
each moment of the stretch, and gives the new `so_far`; before `tau`, the old `so_far` gives it. This motion may end
inside the step where its own rates lose their value and those of the step theorems do not: then nothing is said of it
later, and each ending says what it says "unless the motion ends first".

At `goes_on` the old claims give the new ones at the same moment. At an answer from the place, what the ending says from
a moment at or after `tau` is shown of every motion from the place, so of this one, and what it says from the start on
holds before `tau` by `so_far`. The count falls by a fixed amount at each step and is not below zero, so the method
stops, as before. No proof about numbers leans on the motion, so it stops also for a start from which nothing moves.

## Consequences

- A damped spring with a cubic force, `x' = v`, `v' = -x^3 - c v`, kicked hard enough, swings past 1. A method keeps a
  box for the state, `x >= a1`, `x <= a2`, `v >= b1`, `v <= b2`, follows the motion in steps of a hundredth with one
  `lasts_for` that bounds the force on a bigger box, and answers when `a1 > 1`. Its count is `2 - a1`, which falls by a
  tenth at least. The second checker checks it (`tests/test_methods_that_follow.py`); the prover takes about 30 seconds.
- Every existing statement prints as before. A method without a place is written and read as before.

## What was decided against

- **Running a validated integrator in the checker.** A method has to be right for every exact start, so its steps are
  theorems about every state of a place. An integrator can be the prover's way of finding them.
- **Taking `so_far` from a `joined` with a goal.** Its `always` holds only from its goal on, so it would say nothing of the
  stretch before. `stays` is a `lasts`, and holds from the step's start on.
- **Letting `joined` carry `sure` for `lasts_for`.** `_carried` refuses rates that are not polynomials, and one
  `lasts_for` with the same rates says all that a step needs.

## What is not done

- **A count that leans on a moment** (ADR 73's third item). `happens` carries no time
  ([ADR 41](0041-first-hits.md)), and a count needs a fact about numbers. It could come
  from a `hits` with a deadline, with "not yet" kept in `so_far`; that is left for later.
- **Endings with "up to a time T".** An ending says what is so from the start on, or from a moment on, and cannot say
  "at every moment up to T". The spring example says "it swings past 1" and "it stays within 101/100" without a time.
- **Finding the step theorems.** The prover checks those that are written. A search that writes one from a validated
  step is not there; for many bodies a step theorem is long.
- **`lasts_for` inside `joined`**, and a box whose ends move or are not polynomials of fixed unknowns.
- **A step theorem whose root or division is another formula here** than the one it is of there. The prover writes
  the same atom, so this is only a limit on hand-written certificates.
- **With the features of the integration branch.** `lasts_for` takes no whole number and no field, in the prover and
  the second checker. A whole number of a step's `lasts` is put in as a whole formula of the numbers of the method,
  which do not change during the step (`_step`), and a place names a whole number only if the method has it. A step
  takes no `lasts` with a field in its rates or a premise at every point: its premise would have to be one here, as
  for a link of `joined`, and nothing asks that yet. A way of `goes` has no `later`: only a method has a place.
- An answer from later says no first moment of something (`first`, ADR 109), in the prover and the second checker:
  from the method's moment, the first one after it is shown, and one may have come before.
- A step stays by what its `lasts` says at every moment: with `when` (ADR 117), not what it says only at those
  moments, in the prover and the second checker, as `joined` does. A reduction takes its invariants so too.
