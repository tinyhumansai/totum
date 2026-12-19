# 43. Enclose a motion in boxes, from an exact start

- **Status:** Accepted
- **Date:** 2026-12-14

[ADR 88](0088-check-elementary-rates-in-motions.md) extends the rates to division, exponential, and log.

## Context

Totum could not say, for a differential equation `x' = f(x)`, that a solution exists on an interval of times,
that it is the only one, and where it is. `reaches` ([ADR 24](0024-follow-motions-with-bounds.md)) follows every motion
from a box to a goal at one moment. It says nothing of the times between, and a return map, a twist map, or a section
of a flow needs a solution on a stretch of time.

The research on three bodies cites this gap in many files. A sound version, with Taylor models of the flow and
arbitrary order, is more than one pass. This ADR takes the smallest part that the checker can verify with exact
rational numbers.

## Decision

- **A rule `encloses`, in `certificates.py`.** The statement has the rates (polynomials in plain unknowns), one
  `==` for each unknown in `start`, a `time`, and claims in `goal` (at the end) and `always` (at every moment).
  The file has steps: a time, a box, and an end, each with an interval for every unknown that moves.
- **The checker works it out again.** For each step it computes an interval `F` for each rate over the box, and asks:
  the start is in the box, the start plus time times `F` is in the box (Picard maps the box into itself), and `h L`
  is below 1, where `L` is the largest sum of slope bounds (Banach). The end given has to hold what Taylor of the
  second order and the first order each give. Then the claims are shown by intervals.
- **Existence, uniqueness, and the box.** A solution exists on each step by Banach. A polynomial is smooth, so no other
  solution begins at the same place, and the steps join. The sum of the times is the `time` of the statement.
- **No claim beyond the boxes.** `goal` and `always` are shown from intervals over the boxes, and nothing else. A
  claim of `==` or `!=` is refused. A unit, a bound on an unknown, a root, one over something, an integral, a `given`,
  or a `throughout` in the statement is refused.
- **The search is not trusted.** `flows.py` guesses the step times and the boxes, with one rule of its own: it takes
  `h L` at most one eighth, which the checker does not ask for. `encloses` is true only if the checker accepts the
  result, which it asks each time.
- **`joined` does not take it.** `_MOTIONS` has no `encloses`. The statement is about one start and a stretch of time,
  and `joined` makes steps that are about every motion that meets what is given. A link would be a new rule.
- **No change to what was.** No step, no rule, and no bound of an earlier rule is changed, and no test is changed.

## Consequences

- A spring from `x = 1, v = 0` is held at `x` in (0.5402, 0.5404) and `v` in (-0.8416, -0.8414) after one unit
  of time, in 100 steps. Its true values are 0.54030 and -0.84147. With 1000 steps, six digits.
- `x' = x^2` from 1 is held to 9.67..10.6 at 0.9, where the exact value is 10, and refused up to time 1, where the
  solution goes off to infinity.
- The accuracy is of the second order for a step, so a long motion with many digits needs many steps. A rule with
  Taylor models of a higher order in `h` would do it with fewer, and it would need a longer proof in the checker.
- Tests change a written certificate in 600 ways, for two laws, and follow what the checker takes with a numerical
  path: none was false. That is a guess about the checker, not part of it.
- **What it would take to go further.** (1) A rule that lets `joined`, `lasts`, or `reaches` use an `encloses`
  statement, as a start of another motion, so that a section map can be built from its pieces. (2) A box of starts, with
  a derivative of the flow, for a twist map. (3) Higher order, with the remainder bounded in the checker.
  (4) Time as an unknown whose value is held by the boxes, so that a return time is shown. None of these is in
  this change.

## Soundness

Say a certificate is accepted. For each step, `B` is a box in which every path from a place of `S` that stays in it
has the integral of the rates in `B`, so the Picard map takes the paths in `B` from `y` to paths in `B`. A rate is a
polynomial, so on a box it has the Lipschitz constant `L` of the checker (the mean value theorem, in the largest
distance of a place). With `h L < 1` the map is a contraction on the complete space of paths in `B`, and has one
fixed path, which solves `x' = f(x)` from `y`. A polynomial is locally Lipschitz everywhere, so there is no other
solution, in or out of `B`, and the maximal solution is that path on `[0, h]`. The end of the step is in the intersection
of `B` with what each of the first and second order Taylor forms give. The intervals hold them by monotone interval
arithmetic with exact fractions, and the given `E` holds the intersection. So the true place is in `E`, which is
the start of the next step: the solution on the next step, from each place in `E`, includes the true one. So the
one solution from the exact start is in the boxes for the whole time, and each claim is true of it, as an interval
holds the range of a polynomial over a box.

What is trusted is `_check_encloses`, `_end_of_step`, `_interval_of`, and `_derivative` of `certificates.py`, and that
the formulas written down are those of the program (`witness.py`).
