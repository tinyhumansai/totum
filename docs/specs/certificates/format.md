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
| `{"atan": P}`, `{"erf_integral": P}` | the integrals from 0 to P of `1 / (1 + t**2)` and `exp(-t**2)`; the latter is scaled by `2 / sqrt(pi)` in `erf` |
| `{"gamma": P}`, `{"gamma_prime": P}` | Gamma and its first derivative, defined for P above zero |
| `{"gamma_re": [A, Y]}`, `{"gamma_im": [A, Y]}` | the two Gamma components at `A + i*Y` for `A > 0` |
| `{"gamma_axis_norm": [Y]}` | the squared magnitude of Gamma at `i*Y`, for nonzero `Y` |
| `{"gamma_integral_re": [[A, Y, R, W], side, abel]}`, `{"gamma_integral_im": [[A, Y, R, W], side, abel]}` | two projections of the Euler integral at `s = A + i*Y` and `b = R + i*W`; `side` is 0 for the open half-plane or the sign of `W` on the imaginary axis |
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
A power is a whole number from 1 to 1,000. A number of the file is a whole number or a fraction
written as text, `-?[0-9]+(/[0-9]+)?`; the number of a term, and of a linear program, may also be a
JSON whole number. Nothing else is read: not `"1e3"`, `"0.5"`, nor `"1_000"`. Each part of a number
has at most 4,300 digits. See [the sizes that a file may have](#the-sizes-that-a-file-may-have).

Each checked statement with `given` claims carries a `witness`, a list of pairs
`[atom, "fraction"]`. It gives each unknown in those claims one exact value that meets its
declared bound and whole-number constraint. The checker evaluates the claims with rational
arithmetic. It computes reciprocals and encloses square roots, logs, pi, sines, and cosines
with rational bounds when needed. It accepts a comparison when it holds throughout the resulting interval.
An equality requires a single value of zero. No number that it makes may have more than 131,072 bits in its top
or its bottom, and a power is asked by its size before it is made: `x^100000000 >= 0` at x = 3 is refused at
once, with "an exact bound would need more than 131,072 bits"
([ADR 128](../../adr/0128-a-cap-on-the-exact-numbers-of-a-check.md)). So is every other check that works its
bounds out exactly, as [the rules](rules.md) say.

An event has a separate `witness` for its guard together with the motion's givens, invariants,
and assumptions throughout the flight. An initial bound on a moving state does not constrain
that state's value at the event.

Format 2 requires one polynomial `construction` record for every covered claim, of the form
`[field, index, operations]`. The field is `given`, `always`, `start`, `throughout`, or `goal`.
For `each_n`, it can also be `each` or `large`. Each operation yields a polynomial.
`["number", "3/4"]` yields a constant and `["atom", n]` an unknown, pi, or a whole turn. `["+", i, j]`,
`["*", i, j]`, `["neg", i]`, and `["^", i, k]` use the results of earlier operations, and
`k` is a whole power from 0 to 1,000. `["inv", i]` asks for a nonzero rational constant;
`["inv", i, atom]` names one over a single unknown declared strictly above a nonnegative bound
in a claim about numbers. The checker verifies the argument and records the bound as a premise.
`["sqrt", i, atom]` names a root whose argument equals the result of operation `i`.
`["sqrt", i, null, "3/4"]` gives the rational root 3/4. The checker verifies that it is
nonnegative and its square equals the argument. `["log", i, atom]` similarly names a
logarithm atom whose argument matches operation `i`; with `atom` `null`, it is `log(1) = 0`. The
proof still has to show that each root or logarithm atom has a value wherever it is used.
`["cross", axis, left, right]` gives one component of the
cross product. Each operand is a list of three earlier results, and the axis is numbered from 0.
`["det", rows]` gives the determinant, with one to six square rows of earlier results.
`["exp", i, atom]` names an exponential of result `i`, or gives 1 with a zero argument and
`atom` set to `null`. `["normalized", P]` supplies a polynomial at the boundary of construction
replay. It carries no operations that led to P. A rational formula with a constant numerator
and a symbolic denominator is still a rational formula, even if no construction was recorded.
The last result must equal the polynomial of the named claim. The operation list describes
arithmetic inside the file and carries no source code or fingerprint of its program.

## The sizes that a file may have

A file is held to caps as it is read, so that a small one cannot make the checker work long
([ADR 127](../../adr/0127-caps-as-a-proof-file-is-read.md)). Each is far above what the prover
writes for the library, and each is refused in words of its own:

| What | At most | Largest that the library and the examples write |
| --- | --- | --- |
| digits in each part of a number | 4,300 | 96 |
| a power in a formula, and `k` of `["^", i, k]` | 1,000 | 80, and 9 |
| the order of a field, which each count of a jet is within, or null for every order (ADR 160), and so the index of a jet | 32 | 3 |
| atoms in a chain, each made of the one before | 4,096 | 5 |
| levels of lists and objects in one statement, the statement the first | 200 | 18 |
| characters in a name: of an atom, a field, a motion that defines numbers, a theorem, a law | 1,000 | 88 |
| rows of a Hamiltonian | 32 | 3 |

A file read by `check_file` nests at most 202 levels, as a statement is the third. The number of
variables of a `linear_program` is the width of its rows, and a `network_production` has one row of
its program for each bound that its rule gives, which are counted before any is rebuilt.

Under these caps, each statement may do 5,000,000 units of work, a unit being about 0.1 µs, and
10,000 more for each byte of its compact JSON, with a number that names another statement counted
as 6 bytes, and each law as much for its own bytes
([ADR 129](../../adr/0129-bounded-work-for-every-check.md)). Each product, sum, power and pass is
charged before it is done, with each sum of two large numbers by their size, and no formula may
weigh more than 4,500,000 in terms and their factors while it is made, nor what a proof keeps with
it. A statement past either is refused in words of its own, such as "the statement asks for more
work than its size allows". No honest statement spends more than a nineteenth of what it may.
A gzip file may unpack to at most 1,000 times its size, and 256 MiB, unless the caller gives the whole
file a cap on its work (`most_work`), which then pays for what is read.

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
- `["wave", kind, i, parts]` gives the wave `kind` (`sin` or `cos`) of result `i`. Each part is either
  `[j]` for an earlier result with exact sine and cosine, or `[n, sine, cosine]` for a signed
  nonzero whole number of copies of the common angle of the two named atoms. The checker allows
  at most ten copies across the nonexact parts. It checks that the parts sum to the argument,
  using `whole_turn(k) = 2 pi k`, and derives the wave using the addition and opposite-angle
  formulas. It also builds waves at interval ends during the
  [`increases` step](functions.md).
- A theorem with one of these atoms may be placed only with that same atom, and not with another formula of the
  same kind. An angle whose wave the theorem uses may not be replaced either, as the wave would then stand for one
  that was not shown. Nor may anything that the angle is made of, all the way down, whatever the kind of atom: an
  unknown under a root, below a line, in a member of a `least`, or anywhere in an integral.

## Words that name every premise

Someone who holds only the file trusts a theorem through its words. Most rules print the formulas that they
checked. Six rules write words of their own from data that the file gives: `finite_spectrum`, `finite_states`,
`gene_reaction`, `linear_program`, `hopf`, and `network_production`. The checker lists them as `_EXPLICIT_WORDS`. It refuses a
statement of any other rule that writes its own words, and a statement of one of these that writes none.

The words of such a rule name every premise that it replays: each field that it reads, apart from a witness
that only shows how the claim holds. So two statements in the same words rest on the same data, and one file
cannot hold two claims that seem to contradict each other because they are about two networks or two codes.

- `finite_spectrum` prints the real and imaginary parts of the Hamiltonian and the polynomial, or the hoppings
  and the number of particles of a chain. Its witness is `parents`.
- `finite_states` prints every state and every transition.
- `linear_program` prints every constraint and the objective. Its witnesses are `primal`, `dual`, and `ray`.
- `hopf` prints both rates and the point.
- `network_production` prints the species and each reaction as its column of the matrix, such as
  `reaction 1: 'A' -> 'B'`. A bounded claim adds the limits of each reaction and each exchange in the medium,
  with an outlet that the checker added for the target. Its witnesses are `witness` and the program's `primal`,
  `dual`, and `ray`. The program's rows are rebuilt from the premises and must match them.
- `gene_reaction` prints the genetic code as 64 letters, one per codon from `TTT` to `GGG` in the order of the
  NCBI tables, with its start codons. It prints each coding sequence and each protein in full, the organism,
  the reaction, and each citation.

A motion's own premises are read with its statement for the same reason. The `events` of `lasts` are read
when the statement is, and not only by the rule that replays their proofs, so the words of a statement read
from a file still say that the motion jumps: `at each event, if ... just before it: C becomes C + step`.
Read without them, those words would say that what lasts does so through a motion with no jump in it, which
is another claim and a weaker one to assume. The rule puts what it checked in the place of what was read,
because an event with `first` is held to a `when` that the checker makes itself.

Free text, such as a gene name, an organism, a citation, a species, or a medium, is printed in quotes as Python
writes a string. Text with a line break, a control character, or a mark that is not seen, such as one that turns
text right to left, is refused. So a gene named `a) or (b` prints as `('a) or (b')`, and cannot pass for a
rule with two genes. A test changes each premise of a valid certificate of each of these rules, one at a time,
and fails if the checker accepts the change with the same words. The decision is
[ADR 104](../../adr/0104-words-name-every-premise.md).

## Steps

A proof is a list of steps. Each adds one fact, apart from `moving`, and can use the facts before it by number.
A step with more or fewer parts after its word than its kind takes is refused, in words such as "a step pi_between
takes 2 parts after its word, not 3".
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
| `exp_strict`, atom, fact | that e to a power is strictly above 1 more than the power. The fact shows that the power, its negative, or its square is above zero |
| `exp_quadratic`, atom, fact | that e to a power is at least 1 plus the power plus half its square. The fact shows that the power is nonnegative |
| `exp_midpoint`, left, right, middle | that the sum of the first two exponentials is at least twice the third. The third power must be the mean of the first two |
| `log_bound`, atom | that a log is not above what it is the log of, less 1 |
| `log_enclosure`, atom, side, endpoint | that a rational log argument gives a log at or above a `lower` endpoint or at or below an `upper` endpoint, checked by its series |
| `pi_positive`, atom | that the exact angle pi is positive |
| `pi_between`, atom, side | that the exact angle pi is above a rational lower end, or below an upper end, which the checker works out from Machin's formula. `side` is `lower` or `upper` |
| `gamma_positive`, atom | that Gamma is positive wherever its positive argument gives it a value |
| `gamma_prime_sign`, atom, fact, increasing | that Gamma’s derivative is positive when `increasing` and the argument is at least 2, or negative when the argument is at most 1 |
| `least`, atom, which | with `which` below the number of members, that the member is not below the least. With `which` equal to it, that the product of each member less the least is 0, so that the least is one of them |
| `lower`, kind, P, atom, facts | P, which is the least and a rest without it. A fact for each member says that it plus the rest is `>` or `>=` 0, and then so is P |
| `increases`, atom, start, end, P, fact, steps | that the formula P at `end`, less at `start`, is not below zero. P is a polynomial in unknowns, the exact pi, waves, roots, one over a polynomial of these, e to a power, and logs. `steps` show that its change by the unknown `atom` is not below zero for any value between the ends, and that each root, each one over something, each e to a power, and each log in P, and in its change, has a value there. `fact` is that `start` is not above `end` |
| `import`, fact | only inside `steps` of `increases`: a fact of the proof around it that says nothing of the unknown that runs |
| `floor`, atom, `below` or `above` | that `P - f >= 0`, or that `f + 1 - P > 0`, for the floor `f` of P, where P has a value |
| `whole`, P, fact | that `P - 1 >= 0`, from the fact that `P > 0`, where P is a whole number |
| `multiple`, a, b, k, fact, fact | that `b - a >= 0`, from `a > 0` and `b > 0`, where `b` is `a * k` and all three are whole numbers |
| `at_point`, premise, claim, formulas, facts | a claim of a premise in `everywhere`, with the formulas in for its points all at once. A fact for each claim of its `where` shows it there, and each atom of the claim then has a value |
| `differentiated`, premise, claim, points, formulas, facts | an equation of a premise, differentiated by each of these points in turn, and then as `at_point`. Each claim of the premise's `where` is `>` or `!=` |

## What holds at every point

A jet may be in the rates and claims of `lasts`, `happens`, `hits`, `eventually`, `joined`, `tells`, and `goes`
([ADR 112](../../adr/0112-fields-in-motions.md), [ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)). Each jet in the rates has one order more than its index, so that
there is one motion from each start. Its change along the motion is the chain rule, with the change of each argument.
Where such a statement is used with formulas put in, a jet stands only for the jet of the same field at the arguments
with the formulas in. So does a jet in a statement about numbers, if a bound there is of its field
([ADR 147](../../adr/0147-a-bound-on-every-partial-at-once.md)) or a definition there holds it
([ADR 146](../../adr/0146-fields-inside-a-definition.md)).

A statement of `lasts`, `happens`, `hits`, `eventually`, `joined`, `tells`, or `goes` may have `everywhere`, and so
may the statement inside `same_for_all`, but not the one around it: a list of
premises `{"at": [atom, ...], "where": [claim, ...], "claims": [claim, ...]}`. Each says that at every point of its
`at`, which are unknowns with no bound and in no other part of the statement, if all of `where` is true, so is all of
`claims`. Each formula is a polynomial in unknowns, whole numbers and jets; a claim may also have `exp` and `log`
atoms made of fixed unknowns, fixed whole numbers and exact numbers alone, with no point or jet under them. The other
unknowns and whole numbers are fixed. With it come `examples`, a list `[name, P]` with a polynomial P for each field
of the statement, in its coordinates and in fixed unknowns and whole numbers, `examples_shown`: for each premise, a
proof of each of its claims with the jets of the examples put in, which may take `given` and `where` for true, and
`everywhere_defined`: for each premise, a proof, with no premise at hand and nothing moving, after which every atom
of its claims has a value, which may take `given` and `where` for true, with the jets as they are. Inside
`same_for_all` both take `given` but the formulas of the numbers. What is given is about no field. See
[ADR 113](../../adr/0113-what-holds-at-every-point.md) and [ADR 123](../../adr/0123-whole-numbers-in-premises.md).

## Point witnesses

`there_is` and `refutes` statements carry a `witness` list of `[atom, value]` pairs. Each value is an exact rational
string. The checker requires one value for every atom in the givens and claim, then evaluates the polynomials at
those values, with each power, product and sum held to 131,072 bits a part, as for a witness. `there_is` requires
the claim to hold; `refutes` requires it to fail. Both check the declared bounds and whole-number domains. A
refutation names the earlier statement in `of`.

## Moments one after another

A `joined`, and a part of an ending of `tells`, of a way of `goes` or of a way that a question asks, may have `moments`:
a list of 1 to 16 moments, in order, each from the one before ([ADR 130](../../adr/0130-moments-one-after-another.md)).
The first is the moment that the program writes with `once`, `first=`, `by=`, `after=`, `comes=` and `up_to=`, and the
rest are those of `then=`. Then its own `goal` is empty and it has no `by` or `first`, and a `joined` is not `at_once`
and has no `limits`. A statement has at most 16 moments in all, in its own list and its parts, counted as they are
written. An assumption has none.

Each moment has `goal`, what is so at it, and at most one of `by`, as `[clock, deadline]`, and `first`, as `[kind, g]`.
One with neither is a moment that a link waits for. A first moment may also have `"after": true`, the first moment after
the one before and not at it; `"comes": true`, it comes unless the motion ends first; and `up_to`, the claims at every
moment from the one before up to it, and at it. Its `goal` may be empty only beside `up_to`. `after` and `comes` take
`>=` alone. `by`, `first`, `after`, `comes` and `up_to` are there only when they say something: `false`, `null` and `[]`
are refused. One moment without `after`, `comes` or `up_to` is written as before, with `goal`, and `by` or `first` if it
has one, and not as `moments`, unless it is a first moment with `always` after it. The ball of [joining
motions](../every-case/joining.md#moments-one-after-another) that lands, with the atoms y, b, u, h and s in that order,
has:

```json
"moments": [
  {"goal": [["==", [["1", [[1, 1]]]]]], "first": [">=", [["-1", [[1, 1]]]]], "comes": true},
  {"goal": [["==", [["1", [[1, 1]]], ["1", [[4, 1]]]]]], "first": [">=", [["-1", [[0, 1]]]]], "after": true,
   "comes": true, "up_to": [[">=", [["1", [[0, 1]]]]]]}
]
```

The links of a `joined` with moments are in stretches. A marker `{"moment": k, ...}` ends the stretch of moment k, in
order, with the proofs of what is so at it: for a first moment `sign` (not with `after`), `value`, `comes` with `comes`,
`leaves` with `after` and `comes` (one proof or two), `up_to` with `up_to` and `goal` (one for each claim); for any
other moment, `goal`. A link with `"first": true` holds up to the first moment of its stretch, and the one link with
`"comes": true` shows that the moment of its stretch comes. The links after the last marker begin at the last moment,
and `proofs` shows `always`. [The rules](rules.md#moments-one-after-another) say what each proof may take for true.

## Questions

A `whether` statement has one claim in `always`, and `answer`: `{"side": "yes" | "no", "statement": n}`, where `n`
is an earlier statement that shows the side. That statement's atoms begin with all of the question's. An open
question (`stated`) has `open` and no `answer`. A question has no `rates`, `fixed`, `start`, `throughout`, or `goal`,
and no atom with a bound below or a range.

A question about a motion ([ADR 132](../../adr/0132-questions-about-how-a-motion-goes.md)) has no claims of its own and
`asked`: a `goes` in the question's atoms, without `atoms`, `let`, `open` or `by`. Its `answer` is `{"side": "yes",
"statement": n}`, a `goes` that says all that is asked, or `{"side": "no", "point": [[atom, value], ...], "clock": c,
"fails": [...], "statement": f, "lasting": h}`: the value of each fixed and moving unknown; the clock, an atom of the
`goes` f from the point; for each way in order `{"part", "form", "claim"}`, with `then`, `each` (`[[atom,
polynomial], ...]`), `deadline` (a polynomial) or `after` (an atom of f) where its form takes them; and h, a
`lasts_for` with f's rates and clock. A part with moments one after another fails at one of them, `moment`, counted
from 0, after each before it has come; without `moment`, what fails is its `always`, from the last moment on, in the
form `moment`. A part without them has no `moment`. A side no of a question whose assumptions say that a moment comes
(`sure`) may have `"sure": [{"assumption": i, "part": j, "deadline": polynomial}, ...]`, at most one for each part, in
any order. The field is absent when it has no entry: empty or null, it is refused.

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

## Numbers the same for all

A `same_for_all` statement has `atoms`, and no claims of its own. `chosen` is a nonempty list of `[number, list]`,
each a plain unknown and the list of the plain unknowns that it is made of, in the order of the numbers. `inner` is
the statement that is so with the numbers, written as any other but without `atoms`: it is read with the atoms of
the one around it, and its `construction` is read with them too. Its `witness` gives no number a value.

A shown one has three more fields. `choice` has a `[formula, index]` for each number, in order: its formula, as a
polynomial, and the place in the `given` of `inner` of the claim that the number is that formula, in any form whose
difference from `number - formula` vanishes. `defined` has one proof for each number that its formula, and each atom
of that given, has a value.
`claimed` has one proof for each claim about the numbers: first the declared bounds of each number, in order, as
for witness terms, then each claimed given of `inner`, in its order. Each is the claim with the formulas put in.
The proofs of `defined` and `claimed` may take for true only the givens of `inner` that are of the lists, and the
bounds of what the lists hold. An open one has `open`, as its `inner` does, and none of the three fields. See
[the rule](rules.md#numbers-the-same-for-all).

It may have `chosen_fields`, a list of `[name, list]`: each a field of `inner`, which is about a motion, with the plain
unknowns and whole numbers that it is made of beside its coordinates ([ADR 121](../../adr/0121-fields-known-to-exist.md)). With one,
`chosen` may be empty and `inner` may have `everywhere`. A shown one then has `field_choice`, a `[witness, index]` for
each field, in order: the witness as a polynomial in the field's coordinates and its list, and the place in the
`everywhere` of `inner` of the premise that says the field is the witness at every point. The example of the field in
`inner` is its witness. `field_claimed` has, for each premise of `inner` that names a chosen field or number, in
order, a proof of each of its claims with the witnesses and formulas put in, which may take for true only what is
given of the lists, their bounds, and the `where` of that premise with the same put in. That `where`, shown or open,
names no chosen number or field ([ADR 162](../../adr/0162-where-of-what-is-claimed-names-nothing-chosen.md)). A
claim that is a bound on partial derivatives has `{"partials": [proof, ...]}`, as an example's in `examples_shown`
([ADR 159](../../adr/0159-a-bound-claimed-of-a-chosen-field.md)): for each formula of the template, in order, and each
partial in the range up to the witness's degree, in order, a proof of `B - D >= 0` and then of `B + D >= 0`, D that
partial of the witness at the members; then one proof of `B >= 0` if the range goes past the degree of some formula.
Orders 0 to 2 of a quadratic witness in one coordinate take six proofs, and orders 0 to 3 seven. An open one has
neither.
A claimed premise has no proofs in `examples_shown`, shown or open; its proof in `everywhere_defined` may take for true
only what is given of the lists, their bounds, and its `where`. A list of `chosen_fields` holds plain unknowns and
whole numbers, and a witness may have `exp` atoms whose power is a sum of terms `M log(b)`, b an exact number above 0
and M with whole coefficients in whole numbers of the list (ADR 123). In an open one a list may also hold names of
fields of the statement, as strings, such as `["Z", [2, 3, "D"]]`: Z is made of the field D too
([ADR 157](../../adr/0157-a-field-chosen-after-fields.md)).

## Whole numbers

A formula is a whole number if each number in it is whole and each atom in it is a `whole` unknown or a `floor`.
Sums and products of whole numbers are whole, so that is all the checker asks.

- The one thing a whole number has that a number does not is that none lies above 0 and below 1. That is the step
  `whole`, and nothing else uses it. The prover writes it from a given `P > 0` in which P is a whole number.
- A real unknown is never taken for a whole number: `x > 0` gives `x >= 1` only for a `whole` unknown, and for
  `x` a refusal.
- `multiple` carries the witness `k` of `a | b` in the file. The checker asks that `a * k` and `b` are the same
  formula, that the three are whole, and that `a` and `b` are above 0. Then `k` is above 0, as `a * k` is, so it is
  not below 1, and `b - a = a (k - 1)` is not below 0.
- A statement that has a `floor` is about numbers only: `numbers`, `cases`, `partials`, `there_is`,
  `there_is_by` or `refutes`. A `whole` unknown may be in those, and may also be a fixed
  number of a motion by `lasts`, `happens`, `hits`, `settles`, `eventually`, `returns`, `joined` or `tells`. Each
  whole number that such a statement speaks of is in its `fixed`, and none has a rate. An event of `lasts` and a step
  of a method leave it where it is, and a method that goes by another holds each whole number of its start to itself
  ([ADR 108](../../adr/0108-whole-numbers-in-motions.md)).
- A statement may be used for other formulas in its whole unknowns only if they are whole numbers. A `floor`
  cannot be put in for another value yet.

## Law declarations

The optional top-level `laws` array is ordered so each dependency precedes the laws
that use it. Each entry has a `name`, `file`, `standing` and `source`. The standing is
`core`, `empirical` or `derived`. Core and empirical entries cite a source and have
empty `uses`, `ranges` and `proof` fields. The derived entry records its dependencies
in place of a separate source.

Each entry has its own table of `atoms` and a `parameters` list of its unbounded
unknowns in argument order. The atom table can also hold the functions used in
the law's formulas. The `range` lists comparisons and `claim` is the comparison
the law states. For analytic laws, `domains` supplies one list of domain proof steps
for each range comparison and then one for the claim. Only the last proof can use
the law's range.

Each law application in `uses` starts with an earlier law index and one formula
per parameter of that law. An analytic application appends an atom placement
and the proof steps that justify it. The reader checks those placements in the
way it checks placed theorem atoms, with the arguments of each function put in.
A theorem application has a `theorem` index into the top-level `theorems` array,
a `claim` in the law's atoms, and a `proof` of the application. Its final `use` step
identifies the statement proved by that theorem and checks its hypotheses here.

The `ranges` contain one list of proof steps for each instantiated law premise
condition, in order. The `proof` contains the steps for the declared conclusion.
These proofs use the current law's atom table.

With proof context, `arguments` is the length of the public prefix of `parameters`
and `caller_ranges` is the length of the public prefix of `range`. The checker
requires the declared proposition and public range to use only the public arguments.
The remaining range comparisons must use only context variables. They still enter
the implication. A bounded agreement call tests observed values against the declared
equality. Its results are concrete checks and do not enter the derivation certificate.

A classified concrete law with no symbolic declaration has `claim: null` and no
atoms, range formulas, dependencies, or proofs. This records its provenance.
A law premise must point to an earlier law with a symbolic proposition.

## Complex Gamma steps

`["complex_gamma_value", atom, reasons]` checks that the atom exists and adds
the zero equality. The reasons are earlier facts, in order. A Gamma component
requires `A > 0`. The axis norm requires `Y**2 > 0`. An Euler integral starts
with `A > 0`, then needs `R > 0` for side 0. For either boundary side it needs
`R == 0` and `side * W > 0`. An ordinary boundary integral also needs
`1 - A > 0`.

`["complex_gamma_equation", atom, index, reasons]` checks the same premises
and adds an equality. For an Euler integral, index 0 gives the component of
`Gamma(s) * exp(-s * Log(b))` using the principal branch. Index 1 on the
real component gives the squared magnitude, using the matching imaginary
component. For the axis norm, index 0 gives `Y**2 * norm == abs(Gamma(1+i*Y))**2`
and index 1 gives `Y * sinh(pi*Y) * norm == pi`. The checker reconstructs
each equality from the declared arguments and elementary function atoms.

A theorem about a complex Gamma atom can be reused with `use`, but only at the same
arguments. Its entry in `into` must be one atom of the same kind, side and mode, whose
arguments are each the declared argument with the formulas put in. So a claim about
`Gamma(1 + i*y)` cannot stand for one about `Gamma(1 + i)`.
