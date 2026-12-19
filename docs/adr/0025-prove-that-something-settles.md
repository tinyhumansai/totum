# 25. Prove that something settles

- **Status:** Accepted
- **Date:** 2026-12-11

## Context

[ADR 18](0018-prove-every-case-in-python.md) said "no limits", and [ADR 20](0020-prove-that-something-happens.md)
only reaches a value after a known time. Much motion does neither. A puck on ice slows down and never turns
round, so its speed comes nearer and nearer to some number. Nobody knows that number or when the speed is near
it, as both depend on the ice. In the research on three bodies, the energy of a body that flies off does the same.
That step was a `sorry` with "completeness of the real numbers" as its reason. The prover had no way to say "there
is a number", as it only knows numbers that it is given.

## Decision

- `settles(formula, rates, at=w, within=e, never_below=floor)` shows that a formula never rises and is never
  below a floor that is fixed. Both are shown at every moment, as in `lasts` and `happens`.
- It concludes: there is one number `w` such that, for each margin `e`, the formula is from `w` to `w + e` from
  some moment on, and `w` is at least the floor. With `never_above` it is the other way round.
- **Why that is enough.** The values that the formula takes have a floor, so they have a greatest one, as the real
  numbers have no gaps. That is `w`. As `e` is above zero, `w + e` is no floor, so the formula is below it at some
  moment. It never rises, so it stays below. This is the theorem of monotone convergence (W. Rudin,
  "Principles of Mathematical Analysis", 3rd edition, 1976, theorem 3.14), for a motion and not for a row of numbers.
- `w` is the greatest floor, and not "the limit as time goes to infinity". So a motion that ends needs no special
  case, and the claim does not ask that the motion goes on. For one that goes on for ever, the two are the same.
- **`w` is not any number.** Everywhere else an unknown stands for every number, and here it stands for one. If
  that were forgotten, a theorem about `w` would be false for all others. So what was shown keeps a list,
  `limits`, of what settles at each such unknown, and `joined` has rules for it:
  - Only another unknown without a bound can be put in for it. Two things that settle need two names.
  - It may not be in the rates, as a motion that depends on `w` need not settle at `w`.
  - What is assumed of `w` counts only after it was shown that there is a `w`. Otherwise `v >= w` at every moment
    could be the floor that makes `v` settle at `w`, and `v = -t` would have a limit.
  - Then some state has to fit what was assumed of `w` and what was shown. From `w < 0`, with a floor of 0,
    anything would follow.
- One theorem cannot give one name to two limits, also not by `a() and b()`. Each half is true, but together they
  read as if both settled at the same number. For any other unknown, that reading is right. A review found this, and
  the case above.
- **The order of "for each" and "there is".** The motion comes first, then `w`, then `e`, and then the moment. So
  `e` may not be in the formula, the floor, the rates, or what is assumed, and the moment is never given back.
- The claims about `w` keep equality where they have to. `v = 1 / (1 + t)` is always above 0 and settles at 0. So
  from `v > 0` follows `w >= 0` and never `w > 0`, and `v >= w` and never `v == w`.

## Consequences

- `a_falling_number_with_a_floor_has_an_infimum` of the research on three bodies is shown by one call. In a copy of
  that program its `sorry` is gone, and the limit speed that rests on it is one joined theorem.
- A limit can be used. If the speed of a puck settles at a `w` above zero, `happens` takes `w` as its fixed rate, and
  the puck passes every mark: [`sliding_puck.totum.py`](../../examples/sliding_puck.totum.py).
- One more rule has to be trusted, with its part in `certificates.py`. It was tried against random motions whose
  limits are known exactly, and against versions broken on purpose.
  [The spec](../specs/every-case-trust.md#what-you-have-to-trust) has the numbers.
- A theorem of `joined` that uses another of `joined` lists the goal of `settles` as one that the motion has to go on
  for. That is more than it needs.

## What it does not do, and what that would take

[ADR 88](0088-certify-convergence-to-a-named-equilibrium.md) adds `settles_at` for named
limits of polynomial motions, including those that can approach from either direction.

- **Say which number `w` is.** If `w <= room + e` for each margin, then `w <= room`. That step, from each margin to
  none, is not here. It is false for a motion that ends: a cup that is taken away after a minute is within 5 K of
  the room and never within 1 K. `happens` says "or the motion ends first" for each margin by itself, so the
  step needs a way to say that a motion goes on for ever, which every other rule would have to keep.
- **Settle without one direction.** A swing that dies down settles, and goes up and down. That needs a bound on how far
  it can still go, such as a speed of at most `K / t^2`. The places of three bodies, divided by the time, are of
  this kind. One could split such a formula into two that each go one way.
- **Uniform limits of paths,** as for a proof that a motion exists by Picard's guesses. It takes five things that the
  language has no words for: a path as a value, with "for every time" inside a claim; a row of paths, so that
  `repeats` could be about functions and not only numbers; the integral of a path; one margin for all times at
  once; and then a limit path that is shown to obey its rates. `settles` at each time alone would give a number for
  each time, with nothing to say that these numbers make a path without a jump. A rule that took all of it in one step
  would be the theorem under another name, so there is none.

## What we decided against

- **A word `limit(formula)` that gives a number.** It would have a value before anything was shown to settle, and every
  formula with it in it would rest on that.
- **To give back the moment as a number.** It depends on the margin, and a name for it could be used as if it did not.
- **To find the direction and the floor by itself.** A wrong guess would only be refused, so this can be added later.
- **To let assumptions about `w` into `settles` itself.** They can be made in `joined`, after there is a `w`.
- **Rows of numbers,** as for `repeats`. The same rule holds for them, and nothing has needed it yet.
