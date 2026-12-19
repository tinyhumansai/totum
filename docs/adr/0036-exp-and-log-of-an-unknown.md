# 36. Take e to a power and the log of an unknown

- **Status:** Accepted. [ADR 72](0072-put-e-and-log-in-for-other-formulas.md) changes what it says about
  putting an `exp` or `log` in for another value: `use`, `where`, and `joined` take it now.
- **Date:** 2026-12-14

This record describes the original implementation. The [current exp and log reference](../specs/exp-log.md) also covers the strict
tangent, second-order, and midpoint exponential bounds.

## Context

The three-body work in Leaf B needs exponentially small bounds such as `exp(-a / p^3)`, escape rates, and
the log time of McGehee-type coordinates. 56 leaf files cite this. The language had `exp` and `log` of a
number, with a guaranteed bound on the error, and none of an unknown. The only exponential in a proof was
inside `gronwall`, which makes `E` with the rate `K E` by hand.

Two things can go wrong. A log of something that may be zero or below is not a number, and a rule that lets a
proof use `log(x)` without showing `x > 0` proves false claims. And any law of e that the checker takes from
the prover makes the second checker a copy of the first.

## Decision

`exp(x)` and `log(x)` take an unknown. `exp(x)` is e to the power `x`, for any `x` with no unit. `log(x)` is
made only where `x > 0` is shown, from what is given at that point. `log(x)` with `x >= 0`, `x != 0`, or
nothing given is an error, and the message says to give `x > 0`.

The certificate has two new atoms, nine new steps, and one old step, `exists`, that now takes a log. Both
atoms hold a polynomial `P` of earlier atoms:

- `{"exp": P}` is e to the power `P`.
- `{"log": P}` is the natural log of `P`. It has a value only where `P > 0`.

| Step | What it adds |
| --- | --- |
| `exp`, atom | that e to a power has a value, as its power has, and is above zero |
| `exists`, atom, fact (for a `log`) | that a log has a value, as the fact shows that what is under it is above zero. It does not take `>=`, `!=`, or `==` |
| `exp_zero`, atom | `e^P = 1`, if `P` is the formula 0 |
| `exp_add`, c, a, b | `e^(P_c) = e^(P_a) e^(P_b)`, if `P_c` is `P_a + P_b` |
| `exp_log`, e, l | `e^(log P) = P`, if the power of `e` is the atom `l`, a log that has a value |
| `log_exp`, l, e | `log(e^P) = P`, if what `l` is the log of is the atom `e`. It is above zero by `exp` |
| `exp_mono`, high, low, fact | `e^A - e^B` is above (or not below) zero, if the fact is `A - B` above (not below) zero |
| `log_mono`, high, low, fact | `log A - log B`, the same, and both logs have a value |
| `exp_bound`, atom | `e^P - 1 - P >= 0` |
| `log_bound`, atom | `P - 1 - log P >= 0`. The log has a value, so `P > 0` |

For rates, the checker's `_change` gets two rules: `(e^P)' = e^P P'`, and `(log P)' = P' / P`, where one over
`P` has to be an atom of the statement, and so has to have a value. A log that moves in a motion needs
that atom, as a root needs its one-over, and the checker refuses a statement that has none.

The prover and the witness make all of these. `exp(x)` and `log(x)` are names that carry the formula that they
are of, written with one over each divisor. The prover knows the signs, the two bounds, and the laws above
for the names that are in a claim or in what is given. The witness writes the step for each.

`exp(0)` is 1 and `log(1)` is 0, as formulas, before the checker sees them. That is the same as `x - x`
being 0, which [the certificate spec](../specs/certificates.md#limits) says is not seen. Since
[ADR 59](0059-a-name-for-e-to-the-power-zero.md) a proof may also have e to the power 0 as an atom, with the step `exp_zero`.

## Why it is sound

Each fact is a true statement about the exponential and the natural log, with the side condition that
the checker asks for:

- `e^x > 0`, `e^(a+b) = e^a e^b`, `e^0 = 1`, `log(e^x) = x`, and `e^x >= 1 + x` hold for every real number.
- `log(x)` and everything about it is for `x > 0`. A log atom has a value only through `exists` with a fact `>`
  that is about the same formula, through a theorem that takes it for true with a value (as a root is), or
  through the rates of a motion (as every atom in a rate is). There is no step that gives a log its
  value from `>=`.
- `e^(log x) = x`, `log x - (x - 1) <= 0`, and `log` strictly climbing need the log to have a value. Each step
  asks that the atom is in `exist`, as a log is only there by one of the three ways above.
- `exp` and `log` strictly climb. The two monotone steps take the difference as a fact that the checker
  has already, of `>` or `>=`, and about the same formula as the difference of the two powers. A `!=` or `==`
  fact is refused. The result has the same kind as the fact, so `>=` does not give `>`.
- The change rule is the chain rule. A motion is differentiable, and `e^x` and `log x` for `x > 0` are.
  `needed` has the log and its one-over, so each has a value at every moment that the claim is used.

The checker does not look inside an `exp` or `log` atom when it asks whether two formulas are the same.
Each is a name, like an unknown. So a "yes" is only for formulas that are the same with those names, and a
"no" may be wrong, as before. `exp(x + y)` and `exp(x) * exp(y)` are not seen to be the same by that. They are
the same by `exp_add`, and by nothing else.

Where something is not covered, the checker refuses and does not guess:

- [ADR 95](0095-check-elementary-rates-in-motions.md) adds bounds for these atoms in `reaches`
  and `encloses`.
- `use` with an `exp` or `log` atom in the other statement is refused, as such an atom is not put in for another
  value yet. The prover refuses to put one in for another name, and in `repeats` and `each_n`. In the checker,
  `kept`, `each_n`, and the unknowns of a motion read only unknowns, so they refuse an atom of these kinds.
- `_vanishes` refuses an atom of a kind that it does not know, so a later kind cannot be treated as a root.

The tests for this are in `tests/test_exp_log.py`, which has certificates written by hand, and in
`tests/test_exp_log_prover.py`, which has the prover, its refusals, and proofs that were changed.
They include a log of `x - 1` for which only `x > 0` is shown, a log with `x >= 0` given, a log with no value,
`e^x >= 1 + 2x`, `e^x > 1 + x`, `e^(x+y) = e^x + e^y`, and monotone steps from `>=` for a claim of `>`.

## Consequences

- Statements with exponentially small bounds, such as `exp(-a / p**3) > 0` and `exp(-1 / p) >= 1 - 1 / p`, can
  be proved and checked a second time.
- The log time of a motion works: `change(log(p), [(p, 1)]) * p == 1` where `p > 0`.
- `gronwall` is unchanged. Its two unknowns stand for `exp(K t)` and its integral, and they still do.
- A theorem about an `exp` cannot be used by another theorem, or put in an event or `repeats`, yet.
- `exp(log x)` is only found where `log x` is in the claim. The search does not make the log.

## What we decided against

- **A log that takes `x >= 0`, with the value taken as 0 or `-infinity` at 0.** It is another function. A claim
  about it would not be about the natural log.
- **Taking a law as given, as an axiom of the theorem.** A `given` that says `exp(x) > 0` would be
  accepted. The laws are steps, and the checker asks what each needs.
- **Putting `exp(a) * exp(b)` as `exp(a + b)` in the formula.** The prover would then write a different
  formula than the program has, and the join would not be seen. The law is a fact that the checker shows.
- **Series for e or a log by bounds in the checker.** It would make the checker large, and the facts here are
  the ones that the proofs need.
- **Strict `e^x > 1 + x` for `x != 0`.** It is true, and not in the first set. `e^x >= 1 + x` with `>=` is.
- **A tube for `exp` and `log`.** `reaches` follows motions in boxes of exact fractions. A tube for these
  would need a bound on the error of a series in the checker.
  [ADR 95](0095-check-elementary-rates-in-motions.md) later did this: the checker bounds exp and log
  of a tube by a Taylor series with its own tail.

## Left for later

- Putting an `exp` or `log` atom in for another name, and using it in another theorem. Both would carry
  its declaration through `use`, as the integral does.
- Laws that the search does not make names for: `exp(x + y)` from `exp(x)` and `exp(y)` where it is not in the claim.
  [ADR 59](0059-a-name-for-e-to-the-power-zero.md) makes the first of these names, e to the power 0, so that
  `exp(x) * exp(-x) == 1` is found. [ADR 55](0055-names-that-the-laws-of-e-and-log-need.md) makes the rest:
  e to a sum, e to a log, and e to each side of a claim about logs.
- `e^x > 1 + x` for `x != 0`, and the bounds `e^x <= 1 / (1 - x)` for `x < 1`.
  [ADR 58](0058-one-step-for-every-function-with-a-rate.md) lets the mean value step take e and logs, which
  shows the second, and every other bound that follows from a rate. The strict one is still open.
- A word for the log of a number: [ADR 56](0056-a-word-for-the-exact-log-of-a-number.md) adds `exact_log`.
- A power that is not a whole number: [ADR 61](0061-a-power-that-is-not-a-whole-number.md) makes `p ** y` the
  formula `exp(y * log(p))`, with no new atom and no new step.
- The three-body leaf files can use these, with `given(p > 0)` for each log.
