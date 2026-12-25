# 135. Bounds on the exact pi in a proof

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

`pi_angle` is the exact angle pi ([ADR 34](0034-exact-waves-at-a-symbolic-angle.md)). A proof could say two things of
it: the waves at its multiples, and that it is above zero. It could not say that pi is below 4. So a claim that
compares a whole turn with a number, such as "a length past 7 is past one whole turn", had no proof.

This matters most for the numbers that a motion defines ([ADR 119](0119-numbers-a-motion-defines.md)). A mean over
one period of an oscillator ends at the time 2 pi. Such a number has a value only where the motion goes on for longer
than that, and a time that a `lasts_for` reaches is a polynomial in fixed unknowns: a number such as 7. So the proof
has to show that `7 - 2 * pi_angle > 0`.

## Decision

One proof step, `["pi_between", atom, side]`. With the side `lower` it gives `pi - L > 0`, and with the side `upper`
it gives `U - pi > 0`. The step names no number. The second checker works L and U out itself, once.

**Where the bounds come from.** `intervals._witness_pi` encloses pi by Machin's formula,
pi / 4 = 4 atan(1/5) - atan(1/239), with 24 terms of each series. `_pi_bounds` rounds its two ends away from pi to
multiples of 2^-128, so their numbers have about 40 digits. They are less than 2^-113 apart. All of it is exact
arithmetic with fractions.

**The prover uses them in a second run of the whole claim.** A theorem, or an assert, runs as before, without the
bounds. If it is not shown, and a search met pi, it runs once more, and then every quick search has the bounds: a search
for sums of facts, each times a product of names. A long search, among products of all that is known, does not have
them. So a claim that was shown before never sees them: its file is the same, byte for byte, and so is each formula that
an answer picked in it. If the second run fails too, the refusal of the first one stands, in its words. A claim that
sets a name outside it has no second run, and one that prints in its second run, or changes there what is outside it,
keeps the refusal of its first (`prover/second_run.py`). What its first run changed is not seen: see below.

**A search among many products gets short numbers.** The exact bounds have numbers of 40 digits, which made one
failing search 18 times slower. So a claim about pi alone gets the exact bounds, and another gets 333/106 and 355/113,
each shown from the exact one. A claim that needs a closer bound names it in `using`. A long search that found nothing
in the first run is not made again in the second. The second run makes the same unknowns as the first, also those that
the claim makes itself, so such a search is the same.

No statement and no printed word changes: a proof step is never printed.

## Why it is sound

- **Machin's formula.** (5 + i)^4 (239 - i) = 114244 (1 + i), and 114244 is a positive number. So
  4 atan(1/5) - atan(1/239) and pi / 4 are both an angle of 1 + i. Both lie between -pi and pi, so they are equal.
- **The series.** For 0 < x < 1 the terms of atan(x) = x - x^3 / 3 + x^5 / 5 - ... fall strictly and change sign. So
  the arctangent is strictly between a partial sum and the next one. `_atan_bounds` reads which of the two is the
  lower end from the sign of the first term left out, so it is right for any number of terms, even or odd.
- **The rounding** is by floor and ceiling of exact fractions, so it only moves the ends away from pi.
- **The step** asks for the atom of the kind pi, the one that the waves read, and for one of two words. A file can
  name no bound, so it can name no wrong one.
- **What rests on it is new.** Before, the enclosure was used only to check that an example meets what is given. Now a
  wrong end would prove anything. So the code asks that the lower end is below the upper one and that the rounding
  went outward, and the tests hold both ends against written digits of pi and against the mean of Gauss and
  Legendre, which uses no arctangent.

## Work

The two bounds are worked out once in a process, in about 0.2 ms. A step then checks one atom and adds one fact of
two terms. What later steps do with the fact is spent from the budget of the statement
([ADR 129](0129-bounded-work-for-every-check.md)), as for any fact.

| File, written by hand | Size | Now |
| --- | --- | --- |
| 20,000 steps `pi_between` in one proof | 500 KB | taken, 0.08 s, 45 MB |
| a sum with a product of 2,000 bounds | 8 KB | refused by the budget's words, 0.15 s, 34 MB |

**The prover.** A claim that is not shown, and met pi, runs twice. Its second run makes each quick search again, with
the bounds, but no long search that found nothing in the first, and those take most of the time. The sine-chord claim
that `tests/test_intervals.py` refuses took 128 s of CPU in its first run and 0.7 s in its second. With new unknowns,
its long searches would not be the first run's, and it would take as long again. A claim that gets further in its second
run, as one whose first `show` holds only by the bounds, makes there the searches that the first run never reached.

## Decided against

- **A step that names its bound**, as `log_enclosure` does. The checker would have to ask it against its own bound
  anyway, and nothing is lost at a width of 2^-113.
- **The exact ends, not rounded.** Their numbers have 167 digits, in every product that a proof makes of them.
- **Offering the bounds in the first run.** Old proof files would change for nothing.
- **A second search for each claim, in one run.** A rule asks whether a claim can be shown to choose how to go on,
  such as which statement of a theorem fits at pi. An answer that changes changes what is said, or stops a proof that
  was found.

## What is not done

- **A root or a log whose domain rests on the bounds**, such as `sqrt(4 - pi_angle)`, is refused, as before. Outside a
  claim there is no second run, and inside one the prover does not carry its domain to the claim.
- **A long search with the bounds.** Only a quick search has them, so a claim that needs both a bound and products of
  what is known, which only a long search finds, is not shown. No such claim is known: two that look as if they need
  products of the bounds, `(pi_angle - 3)**3 > 0` and `(pi_angle - 3) * (4 - pi_angle) * (x + 1) > 0` with `x >= 0`,
  are shown by the quick search.
- **Sides of `!=`.** `show(pi_angle != 3, using=[pi_angle - 3 > 0])` needs its side by name.
- **A time or a box of `lasts_for` with pi in it.** Both are polynomials in fixed unknowns, and pi is not one. Take a
  time of 7 and show that `7 - 2 * pi_angle > 0`.
- **What the first run changed outside the claim.** What the claim can reach is first seen as its second run begins,
  as the paths of a claim are seen only from their first split ([ADR 69](0069-choices-stay-in-their-claim.md)). So
  a change that the first run made before it failed is not seen, is made again, and the second run begins where the
  first left things. With `seen = []`, `assert bool(seen) or (seen.append(1) or (show(4 - pi_angle > 0) and False))`
  is false, with the bounds or without, and is taken. Each statement that it shows is still checked, so nothing false
  is shown: what is wrong is the truth of the assert, and a change made twice. Seeing all that a claim can reach
  before its first run closes this, but each claim pays for it, though no claim of the library or the examples has a
  second run yet: checked without caches, `src/lib/motion` and `src/lib/foundations` take 8% more CPU (450 looks, about
  33 ms each), and a small program, such as the pair of qubits of `docs/learn.md`, two to four times as much.
- **Bounds on other constants**, such as e. The log of a rational has `log_enclosure`.
- **A file with this step needs a checker that knows it.** An older checker refuses it as an unknown step.
