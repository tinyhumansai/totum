---
description: How the checker reads definite integrals in a proof file, including logs, roots, the size of a wave, and parts.
---

# Integrals in a proof file

This page is part of [the proof file](../certificates.md). Read it if you check proofs that use an integral.
The words that make integrals are in
[definite integrals](../integrals.md) and [ADR 60](../../adr/0060-integrals-of-e-logs-division-and-roots.md).

## A definite integral

An integral atom is not an axiom. Its declaration carries the exhibited antiderivative, the parameter, and the rate
of every name that changes. The integral is over the parameter alone, and the parameter's ends are the only ends in
the atom. The checker asks that the parameter changes at the rate 1, and that the rate of the antiderivative along
the rates is the integrand `of`. It computes the antiderivative at the end, less at the start, and the `integral`
step puts that value in for the atom.

There are two conservative fragments:

- The original one has polynomials in the parameter and ordinary names that do not change along it. It also takes
  e to a power of these, with exactly the rate map `t' = 1`. e to a polynomial has a value and a rate at every
  number, so nothing else is asked. Each `exp` is made again at each end, from an atom that is in the list before
  the integral, or as 1 for the power 0.
- The wave-aware one has exactly the rate map `t' = 1` and polynomials in `t`, `sin(t)`, `cos(t)`, and fixed
  ordinary unknown coefficients. It also allows `exp(P)` for a polynomial `P` in the parameter and fixed
  ordinary names. Its ends are only zero, one fixed ordinary unknown angle, or a direct `whole_turn(k)`. Roots,
  inverses, nested integrals and waves, other angles, and other rates are refused there.

Endpoint substitution replaces the parameter, every wave, and each exponential together. At zero and at whole turns
the checker uses the exact angle-level sine and cosine values. At a symbolic ordinary angle, each endpoint wave or
exponential it needs must already be an atom before the integral, with exactly the required kind and argument. No
integral value or endpoint value is written in the file for the checker to trust, so a changed end gives a newly
computed value, not the old one.

For adjacent intervals with the same parameter, rates, and antiderivative, a claim that the whole
integral equals the two pieces is checked by expanding all three atoms to their endpoint values.
The shared middle value cancels in exact algebra. Each integral first passes the antiderivative and endpoint checks. Change of variables uses the
same checks on the original and composed antiderivatives. Their checked derivatives give the two
integrands, and once the ends are substituted their values agree by exact algebra.

The value is a formula in the state. It moves with any name in that formula that moves in the surrounding motion,
including by the wave chain rule. For theorem placement, the checker substitutes into a total
integral's recomputed value and compares it with the proposed replacement. An ordinary unknown may
also be replaced by a formula containing a total integral.

A declaration with `"at_to": null` has its upper end at positive infinity. The checker requires
the entire exponential fragment, with or without waves. It splits the antiderivative into fixed
terms and terms whose parameter-dependent exponential factors have a negative rational net
slope. The exponential series and the unit bound on sine and cosine bound each of the latter
terms in absolute value by a constant over the parameter for parameter values at least 1.
The limit is the sum of the fixed terms. The certificate gives no limit or tail bound to trust.

## An integral with a log, a root, or one over something

These have no value at some numbers, and a root has no rate where it is zero. So such an atom is read, but nothing
is known of it until its step.

When it is read, the checker asks that:

- its atoms are unknowns, e to a power, logs, roots, and one over these,
- only the parameter changes, at the rate 1, and has no bound,
- the ends are polynomials in other unknowns,
- the antiderivative changes at the integrand.

It works out the value with each atom made again at each end, as `increases` does. The atom is then opaque. It is
not rewritten as its value, it may not be in a motion that moves anything it is made of, and a claim about it that
is taken for true gives a value to none of its parts.

The step `integral`, atom, fact, steps gives the atom its value. The fact says that the end is not below the start,
or that the start is not below the end. The steps are a proof for any one number of the parameter between the two,
set up as the proof inside `increases` is: two facts to begin with, `import` only of what says nothing of the
parameter, and no `given`. They have to give a value to every atom of the antiderivative, of the integrand, and of
the rate that the checker works out, with one over each root that changes and one over what each log is of. Then all
of it is differentiable and continuous on the closed interval, and the fundamental theorem gives the value.

## The size of a wave

An integral atom with `"wave": "sin"` or `"cos"`, and a `"factor"`, is the integral of `factor * |wave|`. The
checker reads `of` as `factor` times the sine or cosine of the parameter, and checks that the antiderivative changes
at `of`.

- With both ends a half number of pi, it sums over the stretches between the quarters. The sign is read off the
  exact wave values at their ends, which have one zero and one unit.
- Otherwise it needs the antiderivative to be zero where the wave is. Then the value is `|wave| R` at the ends, for
  the root atom of the genuine wave at each symbolic end. A constant that makes `|wave| R` jump is refused.
- With `"opaque": true` there is no antiderivative and no value. Only `window` gives a fact about such an atom.
  Its `integral` step, its change in a motion, and its putting in for another atom are all refused.
- `window` checks that the two integrals have the same wave, parameter, integrand, and a factor of nonnegative
  numbers times even powers of waves. It also checks that each of the three facts is the difference of the ends it
  names, at least zero.

## Integration by parts

An `integral` atom may have `"against": n`, the index of an `open_integral` that comes before it. Then the checker
asks that:

- both are over the same parameter, rates, and ends,
- the rate of the antiderivative along the rates is the sum of the two integrands,
- every rate of a changing unknown is one other unknown that is not in the antiderivative and is nobody else's rate.

The ends of each changing unknown are names that do not change, and the ends of the parameter follow the wave rules
above. The value is the antiderivative at the end, less at the start, less the open integral, with every wave
rebuilt at the ends. Such an atom is opaque to the checker's own arithmetic, and is not rewritten as its value.

Its value rests on the ends of what changes along it, so the checker prints them, for the open integral and for
the one that closes it: `integral(e dt from 0 to 1, as e goes from 0 to z at the rate edot)`. Two that differ only
there would print the same without them. `e` and `edot` there stand for a number at each point of the integral,
so they are not said to never change.

The `integral` step adds that value as a fact. When an unknown changes, the step names a fact that is `>` or `!=`,
of the end less the start of the parameter, or of its negative. See [definite integrals](../integrals.md).

## In a motion

An open integral, an integral by parts, a window, and an integral with a log, a root, or one over something have
no value that the checker knows as a formula of the state. So nothing says that they change without a jump. Where a
rule needs that, such an atom is refused if the motion moves anything that it is made of:

- in a formula whose rate the checker works out, as in a claim of `lasts` with `>=`, in `happens`, `hits`, and
  `settles`,
- in a claim of `lasts` with `>`, which has to stay above zero for a while after a moment at which it is,
- in the share of a claim that lasts in proportion to itself, which is added up over time.

This holds also where it is under a root, one over something, or another atom. For `z' = 1` and `p' = A p`, with
`A` the open integral of `t e'` from 0 to 1 for a path `e` from 0 to `z`, each moment has a path that makes
`p = (1 - t)^2`. Then `p > 0` would last with the share `A`, and `p` reaches 0. See
[ADR 66](../../adr/0066-what-lasts-keeps-its-value.md).
