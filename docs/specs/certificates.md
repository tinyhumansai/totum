---
description: Write each proof down step by step, and check it with a small program that shares no code with the prover.
---

# Proofs that another program can check

Totum finds [proofs for every case](every-case.md). It can also write them down, with every step, so that
something that does not trust it can check them.

```sh
totum --proofs proofs.json src/lib examples    # write plain JSON proofs
totum --proofs proofs.json.gz src/lib examples # write gzip-compressed JSON proofs
python -m totum.certificates proofs.json.gz    # check the proofs, without the prover
```

The first does what `totum` always does. Then it writes each theorem about every case to the file, reads the file
back, and checks it. The `.json` form is streamed plain JSON, as before. Use `.gz` to write gzip-compressed JSON;
this keeps long motion proofs small while leaving the JSON proof format inside unchanged. It exits with 1 if a proof
cannot be written down, or is refused. The checker reads both forms and reports unreadable files
alongside proofs that fail replay. It spools the steps of long motion certificates and replays them
one at a time. Other certificate data remains in memory.

The second reads only the file. To run no other part of Totum, copy `certificates.py` out of it and run
`python certificates.py proofs.json`, which needs nothing but Python. It prints what each theorem says, made from
the formulas that it checked:

The same file has `check_markov_certificate(data)`, a separate entry point for exact finite Markov-chain
solutions and finite-state projection bounds. It checks the stochastic matrix, target reachability,
first-step equations, and stationary distributions without importing the chain solver. For a
projection certificate, it checks the supplied per-state outward-rate bounds, initial distribution,
duration, and exact flux-bound formula; it does not establish that those rates bound a countable
process. See [finite Markov chains](markov.md) for the certificate fields and limits.

`check_partial_derivative_certificate(data)` checks a standalone formal derivative of a rational
polynomial. Its record has `kind: "polynomial_partial_derivative"`, ordered distinct `variables`,
an integer `axis`, and `source` and `derivative` polynomials. Each polynomial is a list of
`[coefficient, [[variable_index, power], ...]]` terms; an empty power list is a constant. The
checker recomputes the derivative of `source` with respect to `variables[axis]` and compares exact
rational coefficients. These are formal dimensionless variables. The record is not part of
theorem proofs and does not establish units, domain assumptions, or a PDE residual.

`rank_certificate(matrix)` writes a rational matrix, its proposed rank, row and column indices of a
square minor, and `columns - rank` null vectors. `check_rank_certificate(data)` checks that the
minor is nonzero, each vector is in the null space, and the listed free coordinates of the vectors
form an identity matrix. The minor gives the lower bound on rank; rank-nullity and the independent
kernel vectors give the upper bound. The certificate supports matrices up to 32 by 32 and rank at
most 32, checking its minor by exact elimination. It accepts only exact rational entries.

A theorem that uses `rank`, `null_space`, or `left_kernel` on a formula matrix writes a
`matrix_rank` record in its scalar proof. It lists the source matrix, the pivot columns, their left
inverse, and the null vectors. Entries are exact polynomials in the statement's atoms, including
reciprocals. The first proof establishes that every operand has a value under the givens.
The checker reconstructs the products for the left-inverse and null-vector identities and
matches each to a checked scalar equality. It also checks the identity on the free coordinates
of the null vectors. The number of pivot columns is the rank, and the null vectors form a basis.

For example, this record says `d(2 x^2 + 3 t x)/dx = 4 x + 3 t`:

```json
{
  "kind": "polynomial_partial_derivative",
  "variables": ["t", "x"],
  "axis": 1,
  "source": [["2", [[1, 2]]], ["3", [[0, 1], [1, 1]]]],
  "derivative": [["4", [[1, 1]]], ["3", [[0, 1]]]]
}
```

`check_exponential_certificate(data)` checks `M' = A M` and `M(0) = I` for a symbolic matrix exponential.
At rational time it checks the Taylor value and its rational norm remainder, including zero error for an
exact value. `check_linear_motion_certificate(data)` verifies the pointwise matrix-vector product and
propagated state error at rational time. See [matrix exponentials](linear-motions.md).

```text
proofs.json: ok (4 theorems)

a_steady_climb_gets_to_any_height
  R changes at the rate v
  v changes at the rate -G * M * (1 / (R))**2
  G, M, w, L never change
  given: G > 0 and M > 0 and w > 0
  at every moment: v - w > 0
  so, at the start or later, unless the motion ends first: R - L >= 0
```

Read those lines. The checker shows that what they say follows. Whether that is what you meant is up to you.

The words say no more than was checked:

- "unless the motion ends first" is there for `happens`, `hits`, `settles`, and a `joined` that waits for one of
  them. They do not show that the motion goes on until then, so a motion that ends before, as `x' = x^2` from 1
  does at `t = 1`, meets them. `reaches` does show it, for the unknowns that it follows. So does a `joined` that
  waits only for `reaches`, or for a `joined` that is sure itself, if it has nothing in `throughout` and the whole
  motion goes on as long. Then the words leave the condition out. A claim at every moment may stop being true
  before the goal, and the motion ends there: `throughout=[h >= 0]` on a fall to `h == -5` keeps the condition.
  "At the start or later" may be the start itself.
- A `joined` may have more unknowns than the `reaches` that it waits for. Take a clock that `reaches` shows to get
  to 5, joined into `y' = 1` and `w' = w^2` from `y = 0` and `w = 1`, with `once=[y == 5]`. Then `w = 1 / (1 -
  y)` has no value at `y = 1`, the motion ends there, and `y` never gets to 5. The words keep the condition. They
  leave it out only if, for each goal that it waits for, each unknown that moves is one of two kinds. It is
  followed by that goal's theorem, put in for an unknown with a rate there as that unknown alone, not as a formula
  such as `2 * y`. Or its rate is a polynomial of unknowns that are of those kinds or never change, with nothing
  of itself in it, so that it is added up from them: `z' = y`, or a second clock. A root, a division, an `exp`,
  or an unknown that may be any number at each moment leaves it out of both. The rule says "no" to `w' = w`,
  which does go on for ever: a "no" only keeps a condition that is true. With two goals in a row, each has to
  cover all the unknowns by itself. This changes the words only: no proof is refused for it.
- A name is said to never change only where it stands for one number. The parameter of an integral does not, nor
  what changes along an integral by parts.
- An integral by parts prints how each unknown goes along it: `integral(e dt from 0 to 1, as e goes from 0 to z at
  the rate edot)`. Its value rests on those ends.

## One statement, one text

Two proofs of the same statement print the same text, so a text can be compared with another, letter by letter. A
judge that has the text of a problem can tell whether an answer shows that and nothing else. The text depends on:

- what the theorem says, with its claims in the order in which the program gives them;
- the order in which the program makes its unknowns. Where a motion is followed, its rates
  come first. Then an unknown is sorted by the first claim that has it, and those that come in with one claim by
  which was made first.

It does not depend on which facts a proof uses, on the order in which it comes to them, or on how an earlier theorem
wrote the same root or division. Each bound is there too, whether or not the proof used it: an unknown made with
`above=0` adds `x > 0` to `given`, if it is in what is said and does not move. So this prints
`given: a > 0 and c > 0`, though a square needs neither:

```python
a, c = unknown("a", above=0), unknown("c", above=0)


@theorem
def a_square_is_not_below_zero():
    return show((a - c) ** 2 >= 0)
```

Two statements that mean the same can still print two texts. `a > c` and `a - c > 0` print alike, and `a > c` and
`2 * a > 2 * c` do not. Nor do `x > 0, y > 0` and `y > 0, x > 0`. An unknown that only a proof has is named where
that proof needs its bound. The decision is [ADR 71](../adr/0071-one-statement-prints-one-text.md).

## Why there are two

The prover has to be clever, as it searches. The checker does not search. It is one file,
`src/totum/certificates.py`, it uses nothing else of Totum, and it can be read in one sitting. A mistake in the
prover gives a file that is refused, unless the checker has a mistake that fits it.

This has paid off. A review found that `joined` forgot a bound: for `p` above 0, with `p` only in what is given, a
theorem could be used for `p = -2`. So it was "shown" that a thing which falls stays up. The prover had passed
11,721 random joins by then. The checker refused that one, without having been written for it.

## What is in the file

`format` is 1. `theorems` lists each theorem, with its `name`, the `file` that it is in, and the numbers of the
`statements` that it shows. A statement builds only on those before it. The parts have pages of their own:

- [The formulas and steps](certificates/format.md): the atoms that make formulas, the waves, the steps of a proof,
  and whole numbers.
- [Integrals](certificates/integrals.md): definite integrals, change of variables, exponential tails, absolute waves, and by parts.
- [Functions, increases, and boxes](certificates/functions.md): e and log, the least of some numbers, the step
  `increases`, and `encloses`.
- [The rules](certificates/rules.md): what each kind of theorem has to show, and the words that have no rule of
  their own.

## Adversarial coverage

The [forgery tests](../../tests/test_certificates_forged.py) first replay an accepted certificate. They
then change a statement or a proof step and check why the checker refuses it. The tests compare their
cases with the checker's lists of statement rules and primitive steps.

| Statement rule | Forged-certificate test | Exact simulation |
| --- | --- | --- |
| `numbers` | Remove its proof | — |
| `cases` | Change the split to leave out equality | — |
| `each_n` | Remove the claim for large n or change either polynomial construction | — |
| `eventually` | Replace its distance and rate with zero | — |
| `lasts` | Reverse the rate | Constant rate |
| `happens` | Replace its count and rate with zero | — |
| `returns` | Change the rate or equality proof, or [give a fixed coefficient a rate](../../tests/test_returns.py#L119) | Affine rate, and quadratic rate for the moving-coefficient counterexample |
| `hits` | Reverse the rate | Constant rate |
| `settles` | Reverse the rate | Reciprocal of an affine path |
| `repeats` | Change the update from adding one to subtracting one | — |
| `joined` | Remove its links | — |
| `reaches` | Reverse the rate | Constant and affine rates |
| `encloses` | Reverse the rate | Constant and affine rates |
| `comes_back` | Refer to a missing return statement | — |
| `tells` | Remove the possible endings | — |
| `root` | Change the lower bound | — |
| `no_closed_orbit` | Replace the weight with zero | — |
| `finite_states` | Claim an unreachable state is reachable | — |
| `linear_program` | Change a coordinate of the proposed optimum to violate the constraints | — |
| `there_is` | Move the witness onto the excluded boundary | — |
| `refutes` | Move the witness outside the givens | — |

The motion tests sample rational coefficients and initial states with fixed seeds. They solve the
constant-rate paths directly and integrate affine rates exactly by the midpoint rule. The tube tests
include a clock coupled to a second coordinate with a quadratic trajectory. The moving-coefficient
counterexample has a quadratic rate and drifts by `2/3` over the cycle, computed exactly by Simpson's
rule. These are sampled checks of the certified claims for systems with exact trajectories.

| Primitive step | Forged-certificate test |
| --- | --- |
| `given` | Strengthen a nonnegative given to a strictly positive one |
| `moving` | Remove the step that gives the rate's reciprocal a value |
| `above` | Cite an unknown with no lower bound |
| `below` | Cite an unknown with no upper bound |
| `between_bound` | Cite the opposite end of the range |
| `exists` | Use the radicand as the root atom |
| `sum` | Flip the sign of the polynomial the parts must sum to |
| `absurd` | Replace the contradiction with a positive constant |
| `equal` | Double the formula that the two inequalities constrain |
| `nonzero` | Change the multiplier |
| `factors` | Drop the facts about the factors |
| `square` | Use a nonnegativity fact where a nonzero fact is required |
| `integral` | Use the running unknown as the integral atom |
| `least` | Choose the other member |
| `lower` | Use an unknown as the least atom |
| `use` | Use a substitution that changes the exponent |
| `kept` | Use the fact after an update where the proof needs it before the update |
| `window` | Use the order of a different pair of ends |
| `import` | Import the interval's length in place of the coefficient bound |
| `increases` | Change the upper end and keep the old order proof |
| `exp` | Use the exponent as the exponential atom |
| `exp_zero` | Select an exponential with a nonzero power |
| `exp_add` | Repeat one of the two factors |
| `exp_log` | Use the log's argument as the log atom |
| `log_exp` | Use the power as the exponential atom |
| `exp_mono` | Repeat one exponential but keep the original comparison of powers |
| `log_mono` | Repeat one logarithm but keep the original comparison of arguments |
| `exp_bound` | Use the exponent as the exponential atom |
| `log_bound` | Use the log's argument as the log atom |
| `floor` | Swap which side of the floor is proved |
| `whole` | Replace a whole number with half of it |
| `multiple` | Change the quotient while keeping the divisor and multiple |

The prover writes the starting certificates except for `floor`, `whole`, and `multiple`. The tests
handwrite and replay the valid starting records for those three checker steps.

## Open statements

A statement may be open: it has `"open"`, the words of what is still to be shown, and no proof. `stated` writes
them. Only one about numbers (no `proofs`) or a method (no `method`) can be open. The checker reads what it says,
as for any other, and makes each check of its rule that is not about a proof: a claim about numbers is not about a
motion, and the words of a method mean something. A proof may take an unknown to be above its bound, so an open
statement takes every bound of its unknowns: whoever builds on it has to show each.

A proof builds on an earlier statement only by reading it. So the checker notes, for each statement, every one
that its proof read, and what those rest on. A statement rests on itself if it is open. A theorem that shows a
statement which rests on anything open is not among `theorems`: it is in `resting`, with the words of each open
statement that it rests on. What it says holds if each of those does. A program that reads `theorems` alone can
never take an open statement for one that was shown. `rests` has one flag for each theorem of the file, in its
order, so that a program can tell which entry is in which list.

```text
proofs.json: ok (2 theorems, 2 resting on what is open)
```

## Using another prover

Nothing in the file is special to Totum or to Python, so a program in another language can check it. The step
that does nearly all the work is `sum`, and it only asks whether two polynomials are the same. For that, each
`inverse` is cleared by multiplying, and the square of each `root` is what is under it.

We have written no such program. Until someone does, what is checked twice is checked by two programs of the same
authors.

## How we tried to fool it

- Every claim that our tests of the prover show was written down and accepted, 227 in all, and so were the 372
  theorems of the research on three bodies. Those took 0.6 seconds to check, and finding them takes minutes.
- We changed 480,000 of these files at random, in one or two places. It took 102,771 of them. That can be right, as
  a theorem with one more or one less thing given may still follow. So we looked for a case in which such a
  theorem is false, with random numbers, motions in small steps, and repeated steps. There was none. This does not try
  out `happens`.
- For `happens`, we changed another 1,000,000 files, from six theorems. It took 16,451, of which 9,193 said something
  else than before. We tried 8,853 of those in 97,374 states where the goal is not met, with exact numbers, and in
  each the count had a value and fell fast enough. The same test found false statements at once when we took a part
  out of the checker.
- A program with `1 / x` as what counts down showed that the checker asked too much: the proof about the fixed rate
  had to show that the count has a value, too. It never does, so each such theorem was refused. Now only the proof
  about the count has to.
- For `reaches`, we changed another 196,000. It took 60,885, of which 6,077 said something else than before. We
  followed motions from each of those boxes in small steps, and all came to the goal. The same test found false
  statements among those that were refused.
- Facts that are products of given facts ([ADR 32](../adr/0032-multiply-the-given-facts.md)) are written as a step
  `sum` with one part. We broke 356 such steps in the proofs of eight claims, in six ways, and all were refused.
- This caught an earlier version, which took `repeats` from a start that has no value, such as the root of a
  number below zero.
- A review found what these changes did not. A goal that `joined` took over from another theorem was not asked to
  have a value, so one with the root of -1 in it was accepted. Now each goal needs a proof of its own.
- A review found that `lasts` took a claim with `>` to have a value just after the first moment at which one
  fails. Two claims could give each other a value, and `1 / x > 0` lasted for `x' = -1`. An open integral that
  moves could jump. Each claim with `>` now needs [`values`](certificates/rules.md#a-value-at-every-moment).
- For `hits`, the tests change the statement, the clock, the fixed names, and the proofs of a file, and each is
  refused. Motions were also followed in small steps, 300 of them, as a guess and not a proof: each hit zero by its
  deadline.
- For `root`, the tests change the rise, the ends, the goal, the root, and the proofs of a file, and each is
  refused: [roots](roots.md).
- For `settles`, we changed 1,948,047 files with limits in them. It took 36,250. We tried 30,323 of those against
  motions whose limits are known, in 528,108 runs, and none was false.

## What it refuses to print

What the file says is printed, so the checker reads all of it first. It refuses:

- a theorem whose name is not one name, as Python writes the name of a function. Letters of any alphabet are
  taken, but no space, line break, or mark that is not seen, such as one that turns text right to left. So a name
  cannot print lines that look like a result. A letter of another alphabet that looks like a Latin one is taken,
  so two theorems may look as if they had one name.
- a field that is not read, in the file, a theorem, a statement, an atom, or the parts of a statement: a reader
  would take it to have been checked. Each rule reads its own fields, listed in `_FIELDS` in `certificates.py`.
- a statement that says nothing: each needs a claim, but `encloses`, which says that the motion goes on.
- an unknown named `pi` in a file that has the angle `pi`, as the two print the same.

## Arithmetic construction records

A statement may include a `construction` record for a `given`, `always`, `start`, `throughout`, or
`goal` claim. An `each_n` statement can also record its `each` and `large` claims. The writer records the
arithmetic shape retained on `Unknown` formulas in
[`prover.py`](../../src/totum/prover.py#L408) and writes it in
[`witness.py`](../../src/totum/witness.py#L408). The independent checker rebuilds the recorded polynomial
using exact numbers, unknown atoms, addition, multiplication, negation, nonnegative whole powers,
reciprocals of nonzero constants and of single unknowns declared above a nonnegative bound, and
rational square roots of exact constants, symbolic root and logarithm arguments,
exponential arguments, cross product components, and determinants of up to six rows. It compares the result with the polynomial
printed for that claim. A changed polynomial with its original record is refused.

The record checks a symbolic root or logarithm atom against the argument recorded for that atom. This
does not show that the atom has a value: the proof still has to establish its domain wherever the atom
is used. In a claim about numbers, a reciprocal can be recorded for one unknown declared strictly
above a nonnegative bound. The checker verifies the bound and the inverse atom's argument before
using the reciprocal identity, including when the formula's numerator and denominator cancel.
The bound is also a premise when another proof uses that claim. A positive
fact supplied only as a theorem premise does not qualify. Compound divisors, unknowns with lower
bounds below zero, and other variable divisors have no construction record. The record also covers
division by nonzero constants and square roots of rational squares. Motion and iteration records
are also omitted if simplifying a
formula removed an unknown that the certificate otherwise never names. The field is optional: removing a
record also removes this comparison.
The trace checks consistency between two parts of a certificate; it does not prove that the Python source
program made the claim or authenticate the code that performed an operation. The writer and the Python
constructors remain trusted for that provenance. The trace for `cross` or `det` is checked directly from its
recorded operands; see
[`vectors`](vectors.md#vector-operations-in-certificates).

The relevant construction and translation sites are:

- [`Unknown.__init__`](../../src/totum/prover.py#L365) applies `_reduce_waves` to a polynomial containing
  symbolic waves. The checker separately reduces sine and cosine identities in
  [`_settle_waves`](../../src/totum/certificates.py#L1098).
- [`Unknown.__add__`](../../src/totum/prover.py#L408), [`__mul__`](../../src/totum/prover.py#L453), and
  [`__pow__`](../../src/totum/prover.py#L475) build polynomial arithmetic. Supported shapes from these paths
  can be recorded and re-derived by the trace checker.
- [`Unknown.__truediv__`](../../src/totum/prover.py#L563), [`_inverted`](../../src/totum/prover.py#L585),
  [`_root`](../../src/totum/prover.py#L631), [`exponential`](../../src/totum/prover.py#L665), and
  [`logarithm`](../../src/totum/prover.py#L680) construct inverse, root, exponential, or logarithm values.
  The construction trace supports rational square roots and reciprocals for the cases above. For exponential
  arguments it checks retained arguments against the root, logarithm, or exponential atom, including
  `exp(0) = 1` and `log(1) = 0` when those arguments simplify to constants. This argument replay does
  not replace the proof that a root or logarithm has a value. Outside this comparison, `exp` and `log`
  atoms are opaque names in
  [`_vanishes`](../../src/totum/certificates.py#L989).
- [`_Table.formula`](../../src/totum/witness.py#L380) translates a prover formula into certificate
  polynomials and atoms; [`_data`](../../src/totum/witness.py#L102) writes the polynomial terms. These are the
  formulas the checker reads and verifies, whether or not a construction record is present.
- [`cross`](../../src/totum/vectors.py#L310) and [`det`](../../src/totum/vectors.py#L355) retain vector
  operands before the certificate is made. The series and Gronwall translations have separate limits
  described below and in their own pages.

Other translations remain explicit assumptions at the API boundary. The `repeats` certificate for
[`power_series_tail`](series.md#power_series_tailpoint-size-shrink-majorant-coefficient-power1-power_size1)
checks its serialized recurrences and claims, not that its supplied initial values are `x^n`, `C q^n`, and
`s^n` for one whole-number index. The `lasts` certificate made by [`gronwall`](growth.md#why-it-is-sound)
checks the rates of its auxiliary `E` and `W` and the resulting bound; it does not identify `E` with
`e^(K t)`. The independent checker sees the printed formulas and proof steps, not the original Python call.

`file` is not printed, and is only asked to be text. A rule or step of no known kind is printed in quotes, as
Python writes text, so that a line break in it shows as `\n`.

## Limits

- A construction record catches changes to the polynomial it records, but it is optional and only covers the
  arithmetic operations described above. Construction-time algebra outside that trace, and the Python operation
  that creates a claim, remain trusted. The checker does independently reduce sine and cosine identities in the
  formulas it reads; it does not verify the Python source program that chose those formulas.
- What was simplified before is not seen. Totum writes `x - x` as 0 when a formula is made, and `exp(x - x)` as 1,
  and `log` of 1 as 0, and `sin(2 * u)` as `2 * sin(u) * cos(u)`. So a theorem that the rate of an energy is 0 is
  written as `0 == 0`, and all of its work was in the arithmetic. Say it with `lasts` instead, and the checker
  works out the rate itself.
- `there_is` and `refutes` carry a finite exact point, and the checker evaluates every claim there. They accept only
  plain rational and whole-number atoms. A witness formula that works for every value of other unknowns is not yet
  represented in the file.
- Units are not in the file. The prover has checked them.
- It covers comparisons with an unknown in them, `show`, `lasts`, `happens`, `hits`, `settles`, `settles_at`,
  `repeats`, `joined`, and `reaches`, where they are used in a theorem. What a theorem does with them in Python is not in the
  file. Nor are comparisons of numbers, measurements, and claims in an `assert`.
- What Totum asks itself is not in the file as something shown. `sqrt(k)` is only made where `k` is shown not to be
  below zero, and `log(k)` where it is above zero. That is a step, which each claim with that root or log proves
  again, and not what the theorem says. So a theorem reads the same whether its proof takes a root or not.
- For a checked statement with givens, the file supplies an exact rational case and the checker evaluates
  each given in that case. The checker requires a witness field even when the givens contain only
  constants. The checker uses rational bounds for derived values and refuses a given when
  the resulting interval leaves its comparison undecided.
- An event's witness gives a state where its guard, the invariants and the assumptions of the flight hold.
  It gives no guarantee that a motion reaches the event or that a flight can follow it. For a motion
  without events, checking for a start that meets its `throughout` conditions is a prover check.
- A `reaches` statement accepts unknown, root, reciprocal, exponential, and log atoms.
  An `encloses` statement accepts unknown, reciprocal, exponential, and log atoms. Both
  recompute the function bounds from rational data during replay.
- A file says what follows from a law, and not that nature obeys it.
