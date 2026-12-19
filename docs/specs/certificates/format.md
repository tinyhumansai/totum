---
description: What a proof file holds, from the atoms that make formulas to the steps of a proof and whole numbers.
---

# The formulas and steps of a proof file

This page is part of [the proof file](../certificates.md). Read it if you write a program that checks a proof file,
or if you want to know what one holds. It lists the atoms that make formulas, the steps of a proof, and how whole
numbers are treated. [Integrals](integrals.md), [functions, increases, and boxes](functions.md), and
[the rules](rules.md) have pages of their own.

## Formulas

Each statement has a table of atoms. An atom is one of these, and is made of earlier ones only:

| Atom | What it is |
| --- | --- |
| `{"name": "x"}`, `{"name": "w", "above": "0"}` | an unknown number, perhaps above a bound |
| `{"whole": "n"}` | an unknown that is a whole number, with no bound |
| `{"floor": P}` | the floor of the polynomial P: the greatest whole number not above it |
| `{"root": P}` | the square root of the polynomial P |
| `{"inverse": P}` | one over P |
| `{"exp": P}`, `{"log": P}` | e to the power P, and the natural log of P, which has a value only where P is above 0 |
| `{"least": [P, ...]}` | the least of one or more polynomials in unknowns: one of them, and not above any |
| `{"integral": {"of": P, "by": n, "antiderivative": P, "rates": [...], "at_from": [...], "at_to": [...]}}` | a definite integral, with its integrand, parameter, antiderivative, rates, and the parameter's values at the ends |
| `{"open_integral": {"of": P, "by": n, "rates": [...], "at_from": [...], "at_to": [...]}}` | an integral left open: a number with no value worked out, over a motion of the parameter and unknowns that change at one other unknown each, with the value of each at the ends |
| `{"pi": []}` | the exact angle pi |
| `{"whole_turn": P}` | the exact angle `2 pi` times a whole number P, which has only whole atoms and whole numbers |
| `{"sin": P}`, `{"cos": P}` | the exact sine or cosine of the angle P, made of earlier atoms |

The atoms of what the statement says come first, and then those that only its proofs need. The checker prints the
terms of a formula in the order of the atoms, so this keeps
[one text for one statement](../certificates.md#one-statement-one-text). It does not ask for that order: a file with
another is checked as well, and prints its terms in its own.

A polynomial is a list of terms, each a fraction with powers of atoms: `[["-1/2", [[0, 2], [1, 1]]]]` is
`-(1/2) x^2 y`. A claim is `[">", P]`, which says that P is above zero. The others are `>=`, `==`, and `!=`.

Each checked statement with `given` claims carries a `witness`, a list of pairs
`[atom, "fraction"]`. It gives each unknown in those claims one exact value that meets its
declared bound and whole-number constraint. The checker evaluates the claims with rational
arithmetic. It computes reciprocals and encloses square roots with outward-rounded rational bounds
when the result is irrational. It accepts a comparison when it holds throughout the resulting interval.
An equality requires a single value of zero.

An event has a separate `witness` for its guard together with the motion's givens, invariants,
and assumptions throughout the flight. An initial bound on a moving state does not constrain
that state's value at the event.

Statements may include polynomial `construction` records of the form
`[field, index, operations]`. The field is `given`, `always`, `start`, `throughout`, or `goal`.
For `each_n`, it can also be `each` or `large`. Each operation yields a polynomial.
`["number", "3/4"]` yields a constant and `["atom", n]` an unknown. `["+", i, j]`,
`["*", i, j]`, `["neg", i]`, and `["^", i, k]` use the results of earlier operations, and
`k` is a nonnegative whole power. `["inv", i]` asks for a nonzero rational constant;
`["inv", i, atom]` names one over a single unknown declared strictly above a nonnegative bound
in a claim about numbers. The checker verifies the argument and records the bound as a premise.
`["sqrt", i]` remains a rational square root for older proof files. `["sqrt", i, atom]` is a
rational square root when `atom` is `null`; otherwise `atom` names a root
whose recorded argument equals the result of operation `i`. `["log", i, atom]` similarly names a
logarithm atom whose argument matches operation `i`; with `atom` `null`, it is `log(1) = 0`. The
proof still has to show that each root or logarithm atom has a value wherever it is used.
`["cross", axis, left, right]` gives one component of the
cross product. Each operand is a list of three earlier results, and the axis is numbered from 0.
`["det", rows]` gives the determinant, with one to six square rows of earlier results.
The last result must equal the polynomial of the named claim. The operation list describes
arithmetic inside the file and carries no source code or fingerprint of its program.

## The waves

A sine and a cosine of the same angle are the two waves of that angle. Their squares add to one, and at a whole
turn they are 0 and 1. A wave of a whole or half multiple of pi is known too: 0 and 1, or 0 and -1, or 1 and 0, or
-1 and 0. No other share of pi has a value here, and nothing says that every point of the circle is a wave of some
angle.

- A sine squared is one less the cosine squared, which both the prover and the checker write. A sine left alone
  has power zero or one. The checker settles a formula with the circle and the known values before it decides
  whether it is zero.
- The checker reads the rate of a wave by the chain rule: the sine changes at the cosine times the rate of its
  angle, and the cosine at minus the sine times that rate. A whole turn and pi do not change.
- The addition law is not a step. The prover expands `sin(a + b)` into waves of `a` and `b` when it makes the
  formula, so the checker only sees the result. A wave of the opposite angle or of a whole multiple is made the same
  way: `sin(2 u)` is in the file as `2 sin(u) cos(u)`, and its bound `sin(2 u) <= 1` as two squares that add up by
  the circle of `u`.
- The one place where the checker makes a wave itself is the end of an interval. There it has these laws, as the
  step `increases` says in [functions, increases, and boxes](functions.md)
  ([ADR 57](../../adr/0057-a-wave-of-a-multiple-is-made-of-the-waves-of-the-angle.md)).
- A theorem with one of these atoms may be placed only with that same atom, and not with another formula of the
  same kind. An angle whose wave the theorem uses may not be replaced either, as the wave would then stand for one
  that was not shown. Nor may anything that the angle is made of, all the way down, whatever the kind of atom: an
  unknown under a root, below a line, in a member of a `least`, or anywhere in an integral.

## Steps

A proof is a list of steps. Each adds one fact, apart from `moving`, and can use the facts before it by number.
Motion statements keep the same JSON shape: their `steps` are still a list. When the file checker reads one, it
spools those step objects as it parses the file, then checks them in order, so the full path need not stay in memory.
The Python `read()` function and `check(data)` still return and check ordinary in-memory JSON values.

| Step | What it adds |
| --- | --- |
| `given`, kind, P, whole | something taken for true. The rule has to allow it. `whole` says that it also gives P a value |
| `moving` | that the rates have a value, as the motion goes on |
| `above`, atom | that an unknown is above its bound |
| `exists`, atom, fact | that a root, one over something, or a log has a value, as the fact is about what it is made of. A root takes `>`, `>=`, or `==`, one over `>` or `!=`, and a log only `>` |
| `sum`, kind, P, parts | P, as the sum of the parts. A part is a number times facts times squares |
| `absurd`, kind, P, parts | P, as the parts add up to `0 > 0` if it is false. The fact -1 is that it is false |
| `equal`, P, fact, fact | that P is zero, as neither P nor -P is below it |
| `nonzero`, P, Q, fact | that P is not zero, as P times Q is not |
| `factors`, P, facts | that P is not zero, as it is a product of what is not |
| `square`, fact | that the square of what is not zero is above it |
| `use`, statement, claim, formulas, facts, bounds | what an earlier statement says, with formulas in for its atoms |
| `kept`, statement, claim, at, names, given, each | in a proof of `repeats`, what an earlier `repeats` keeps, `at` the start, `now` before the step, or `next` after it |
| `integral`, atom | that the integral is its antiderivative at the end, less at the start |
| `integral`, atom, fact | for an integral by parts with a changing unknown: the same, with a fact that the ends differ |
| `integral`, atom, fact, steps | for an integral with a log, a root, or one over something: the same, with a fact that the ends are in order, and a proof that all of it has a value at any point between them |
| `window`, inner, outer, orders | that an integral of a factor not below zero times the size of a wave, over the inner ends, is at most that over the outer ends, from three facts that the ends are in order |
| `exp`, atom | that e to a power has a value, as the power has, and is above 0 |
| `exp_zero`, atom | that e to the power 0 is 1 |
| `exp_add`, atom, atom, atom | that e to a sum is the product of the e's of its parts |
| `exp_log`, atom, atom | that e to the power of a log is what the log is of |
| `log_exp`, atom, atom | that the log of e to a power is that power |
| `exp_mono`, atom, atom, fact | that e to a power is above (or not below) another, as the fact says that the power is |
| `log_mono`, atom, atom, fact | the same of two logs, which both have a value |
| `exp_bound`, atom | that e to a power is not below 1 more than the power |
| `log_bound`, atom | that a log is not above what it is the log of, less 1 |
| `least`, atom, which | with `which` below the number of members, that the member is not below the least. With `which` equal to it, that the product of each member less the least is 0, so that the least is one of them |
| `lower`, kind, P, atom, facts | P, which is the least and a rest without it. A fact for each member says that it plus the rest is `>` or `>=` 0, and then so is P |
| `increases`, atom, start, end, P, fact, steps | that the formula P at `end`, less at `start`, is not below zero. P is a polynomial in unknowns, the exact pi, waves, roots, one over a polynomial of these, e to a power, and logs. `steps` show that its change by the unknown `atom` is not below zero for any value between the ends, and that each root, each one over something, each e to a power, and each log in P, and in its change, has a value there. `fact` is that `start` is not above `end` |
| `import`, fact | only inside `steps` of `increases`: a fact of the proof around it that says nothing of the unknown that runs |
| `floor`, atom, `below` or `above` | that `P - f >= 0`, or that `f + 1 - P > 0`, for the floor `f` of P, where P has a value |
| `whole`, P, fact | that `P - 1 >= 0`, from the fact that `P > 0`, where P is a whole number |
| `multiple`, a, b, k, fact, fact | that `b - a >= 0`, from `a > 0` and `b > 0`, where `b` is `a * k` and all three are whole numbers |

## Point witnesses

`there_is` and `refutes` statements carry a `witness` list of `[atom, value]` pairs. Each value is an exact rational
string. The checker requires one value for every atom in the givens and claim, then evaluates the polynomials at
those values. `there_is` requires the claim to hold; `refutes` requires it to fail. Both check the declared
bounds and whole-number domains. A refutation names the earlier statement in `of`.

## Witness terms

A `there_is_by` statement carries `terms`, a nonempty list of `[atom, polynomial]` pairs. Targets are distinct
unknowns in `given` or `always`. Term polynomials refer only to unbound ordinary or whole unknowns. A term
for a bound whole unknown is a whole constant. The original comparisons in `given` and the single
comparison in `always` are polynomials in ordinary or whole unknowns.

The `witness` field gives a point meeting the original givens, as for numerical statements. The `proofs`
field contains one proof per obligation. In order, these are the substituted givens that mention a target,
then each target's declared bounds in term order (strict lower, strict upper, closed lower, closed upper
where present), then the substituted claim. Proofs may assume only the givens that mention no target,
along with declared domains. The checker rebuilds the obligations from the original polynomials and terms.

## Whole numbers

A formula is a whole number if each number in it is whole and each atom in it is a `whole` unknown or a `floor`.
Sums and products of whole numbers are whole, so that is all the checker asks.

- The one thing a whole number has that a number does not is that none lies above 0 and below 1. That is the step
  `whole`, and nothing else uses it.
- A real unknown is never taken for a whole number: `x > 0` gives `x >= 1` only for a `whole` unknown, and for
  `x` a refusal.
- `multiple` carries the witness `k` of `a | b` in the file. The checker asks that `a * k` and `b` are the same
  formula, that the three are whole, and that `a` and `b` are above 0. Then `k` is above 0, as `a * k` is, so it is
  not below 1, and `b - a = a (k - 1)` is not below 0.
- A statement that has a `whole` or a `floor` is of the rule `numbers` or `cases` only.
- A statement may be used for other formulas in its whole unknowns only if they are whole numbers. A `floor`
  cannot be put in for another value yet.

## Law declarations

The optional top-level `laws` array is ordered so each dependency precedes the laws
that use it. Each entry has a `name`, `file`, `standing` and `source`. The standing is
`core`, `empirical` or `derived`. Core and empirical entries cite a source and have
empty `uses`, `ranges` and `proof` fields. The derived entry records its dependencies
in place of a separate source.

Each entry has its own table of `atoms`, all unbounded unknowns. Its `parameters`
list every atom once in argument order. The `range` lists comparisons and `claim`
is the comparison the law states. Each item in `uses` is a pair containing an earlier
law index and one polynomial per parameter of that earlier law. The `ranges`
contain one list of proof steps for each instantiated dependency condition, in order.
The `proof` contains the steps for the declared conclusion. Both kinds of proof
use the current law's atom table.

With proof context, `arguments` is the length of the public prefix of `parameters`
and `caller_ranges` is the length of the public prefix of `range`. The checker
requires the declared proposition and public range to use only the public arguments.
The remaining range comparisons must use only context variables. They still enter
the implication. A bounded agreement call tests observed values against the declared
equality. Its results are concrete checks and do not enter the derivation certificate.

A classified concrete law with no symbolic declaration has `claim: null` and no
atoms, range formulas, dependencies, or proofs. This records its provenance.
A dependency reference must point to an earlier law with a symbolic proposition.
