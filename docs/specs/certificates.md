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

The second reads only the file. To run no other part of Totum, copy the folder `src/totum/certificates/` out of it
and run `python -I -S certificates proofs.json` from the folder that holds the copy, which needs nothing but
Python. Every module in the folder imports only the standard library and its siblings, with relative imports.
[Its README](../../src/totum/certificates/README.md) says what is in each module. It prints what each theorem
says, made from the formulas that it checked:

The same package has `check_markov_certificate(data)`, a separate entry point for exact finite Markov-chain
solutions and finite-state projection bounds. It checks the stochastic matrix, target reachability,
first-step equations, and stationary distributions without importing the chain solver. For a
projection certificate, it checks the supplied per-state outward-rate bounds, initial distribution,
duration, and exact flux-bound formula; it does not establish that those rates bound a countable
process. See [finite Markov chains](markov.md) for the certificate fields and limits.

A `network_production` statement records the ordered species, a target or flux formula, and the integer
matrix of ordinary reactions. A conservation witness gives nonnegative weights that annihilate
every column, vanish on the nutrient set, and are positive at the target. A weak flux witness
gives signed reaction flux and nonnegative nutrient input, which together must produce a
nonnegative amount in every row and at least one unit in the target row.

A bounded statement also gives the medium, flux unit, exchange magnitudes, reaction bounds,
and the source of each inequality row. The checker reconstructs both signs of each species
balance, the finite bounds, and the target's signed output vector. It checks the LP rows
against these declarations, then checks a primal and dual witness for a nonpositive maximum
or a Farkas ray that uses a positive lower bound. A species balance row names its species
and sign. A reaction bound row names the zero-based ordinary reaction index and direction.
An exchange bound row names the exchanged species and direction. A `flux_bound` statement
uses the declared exchanges and a list of coordinate and rational coefficient pairs in place
of a target. Replay rebuilds the objective, checks its exact maximum, and writes the conclusion
from the checked data. A blocked flux or fixed ratio has two such statements with opposite formulas.
The words name the species, each reaction as its column of the matrix, and, for a bounded statement, the
limits of each reaction and each exchange, before the conclusion. See
[words that name every premise](certificates/format.md#words-that-name-every-premise).
See [production in a network](networks.md#production-at-steady-state).

A `box_root` atom is written as `{"box_root": [name, system, coordinate]}`. Coordinate zero
includes the full Krawczyk witness. Each later coordinate names the earlier coordinate-zero atom
by index. The checker verifies the witness before reading facts about the coordinates.
`["box_bound", atom, upper]` adds the strict upper bound when `upper` is true and the strict lower
bound otherwise. `["box_equation", atoms, index]` adds the zero equality of equation `index` after
checking that `atoms` lists all coordinates from that system in order.

## Partial derivatives and evaluation at zero

`check_partial_derivative_certificate(data)` checks a standalone formal derivative of a rational
polynomial. Its record has `kind: "polynomial_partial_derivative"`, ordered distinct `variables`,
an integer `axis`, and `source` and `derivative` polynomials. Each polynomial is a list of
`[coefficient, [[variable_index, power], ...]]` terms; an empty power list is a constant. The
checker recomputes the derivative of `source` with respect to `variables[axis]` and compares exact
rational coefficients. These are formal dimensionless variables. The record is not part of
theorem proofs and does not establish units, domain assumptions, or a PDE residual.

When a theorem's premise or conclusion uses `partial` or `first_order`, the proof has rule
`partials`. A conclusion's residual is in `residuals`. A premise's residual is in
`given_residuals`, alongside the proof steps for its domain. Replay allows those steps to
use only earlier givens. It matches each residual to the corresponding comparison and
checks the exact witness for the givens, including agreement of coincident jets.
A residual may equal its premise only up to what the checker treats as zero, such as
`sqrt(p)^2 - p`. So every atom of the premise polynomial must already have a value from the
earlier givens, as every atom of a conclusion must. A premise cannot carry a root or an
inverse that its printed residual does not build.
Residual operations refer to earlier results in the list. Formula entries retain their domain atoms. A `partial` operation gives its source result, the real unknown
selected as the axis, its expanded derivative, and its domain and root proof references.
The checker differentiates the source independently, checks the domain and the expanded result,
and checks that the final residual matches the comparison. The printed theorem retains
the derivatives even when the expanded residual is zero.

A `jet` atom records a field name, ordered coordinate references and dimensions, a field value
dimension, and its maximum derivative order. The atom also gives the ordered application arguments
with their dimensions, the derivative index, and the result dimension. The index has one count per
coordinate. Its all-zero form denotes the field value. The checker validates the index and
dimensions against the declaration. To replay a partial, it differentiates each argument in the
selected axis and builds the sum of those derivatives times the jet entries with the respective
counts raised by one. A fixed slot contributes zero. The reconstructed derivative must match the
expanded derivative in the residual.

The checker reads the dimensions in a jet only as a check on the certificate itself: each
argument has the dimension of its slot, and a derivative has the field's dimension divided by
those of its axes. They are the certificate's own claims, so the checker does not establish units.
The prover does, and refuses a field applied at an argument of another unit. The checker refuses a
field whose name is a word that a formula prints for an operation (`sin`, `partial`, `pi`, ...),
and one that an unknown or a box root also has.

A `first_order` operation records its source and domain atoms. For a source built from
partial derivatives, the `first_order_from` row refers to an earlier operation in the
same residual. Replay uses that operation's checked value and retains its domain.
Other sources are normalized polynomials, with any field derivative linked through
`first_order_from`. The operation also records the axis, exact zero, specialized
result and a local proof that specializes each compound atom. Replay differentiates the source and evaluates the derivative,
rebuilding compound atoms with the axis set to zero. A specialized jet must have the same field
declaration and derivative index, and each ordered argument must equal its zero specialization.
Replay checks the source and derivative
domains on that slice. The checker checks the domain atoms that the witness lists, and
does not find the cancelled terms of the source itself. The prover refuses a formula whose
cancelled terms, such as `eps / eps`, `log(eps)`, or a square root of `eps`, are undefined at
zero, so the witness lists their domain atoms. Only givens independent of the axis can justify
those atoms. The result is checked against the value
used by later residual operations, including further derivatives.

Factored arithmetic rows refer to earlier expansions in the same axis. A `first_order_sum`
adds their values and coefficients. A `first_order_product` reconstructs `(a0*b0, a0*b1 + a1*b0)` from the input pairs.
A `first_order_value` selects the value, which replay rebuilds from the checked zero-slice data.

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
  "At the start or later" may be the start itself. A `joined` with `by` or `first` prints a condition of its own.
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

A statement may have `let`, names that the program gave to formulas, each as `[name, formula]` with factors that are
atoms or earlier names. No rule reads them. The words print `name stands for ...` first, and each name where the
checker finds its formula, which it works out from the checked formula alone. Names hold the atom numbers of the
file. To compare two statements, compare their words without names, `in_words(replace(statement, lets=()))`, which
are the words of today. See [ADR 124](../adr/0124-names-in-the-printed-words.md) for what is refused.

## Why there are two

The prover has to be clever, as it searches. The checker does not search. It is one folder,
`src/totum/certificates/`, it uses nothing else of Totum, and it can be read in a few sittings, one module at a time. A mistake in the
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
- [Forgeries](certificates/forgeries.md): the forged files that the checker is tested with, and what it refused.

## Adversarial coverage

The forgery tests, and how we tried to fool the checker, have [a page of their own](certificates/forgeries.md).

## Open statements

A statement may be open: it has `"open"`, the words of what is still to be shown, and no proof. `stated` writes
them. Only one about numbers (no `proofs`), a method (no `method`), how a motion goes (no `by`), a question (no
`answer`), or numbers the same for all of one (no `choice`) can be open. The checker reads what it says, as for any
other, and makes each check of its rule that is not about a proof: a claim about numbers is not about a motion, and
the words of a method mean something. A proof may take an unknown to be above its bound, so an open statement takes
every bound of its unknowns: whoever builds on it has to show each.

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

## Premises from other theorems

A `use` step for `for_each_n` checks `given`, `each`, and `large` at the chosen values. For `repeats`, it reads the
conclusion checked by the base proof after substituting the initial formulas. Motion `show` writes a `joined`
statement. Replay checks which facts are available from each link, including the enclosure endpoint, the return goal
of `comes_back`, and the claims that every ending of `tells` gives from an exact rational start. No rule reads
[numbers the same for all](certificates/rules.md#numbers-the-same-for-all), shown or open.

## What it refuses to print

What the file says is printed, so the checker reads all of it first. It refuses:

- a theorem whose name is not one name, as Python writes the name of a function. Letters of any alphabet are
  taken, but no space, line break, or mark that is not seen, such as one that turns text right to left. So a name
  cannot print lines that look like a result. A letter of another alphabet that looks like a Latin one is taken,
  so two theorems may look as if they had one name.
- a field that is not read, in the file, a theorem, a statement, an atom, or the parts of a statement: a reader
  would take it to have been checked. Each rule reads its own fields, listed in `_FIELDS` in `certificates/statement_reader.py`.
- a statement that says nothing: each needs a claim, but `encloses`, which says that the motion goes on.
- an unknown named `pi` in a file that has the angle `pi`, as the two print the same.
- a name of more than 1,000 characters, of an atom, a field, a motion, a theorem or a law, as a name is printed
  wherever it is used ([ADR 127](../adr/0127-caps-as-a-proof-file-is-read.md)).
- a name (`let`) that could read as something else, that stands for a number or one unknown, or whose formula
  reaches an unknown that the words bind after its line ([ADR 124](../adr/0124-names-in-the-printed-words.md)).
- a statement whose check or words would ask for more work than its size allows, 5,000,000 units and 10,000 for
  each of its bytes, or hold a formula of more than 4,500,000 terms and factors
  ([ADR 129](../adr/0129-bounded-work-for-every-check.md)). The prover refuses to write such a statement first.

## Arithmetic construction records

Format 2 requires a `construction` record for every `given`, `always`, `start`, `throughout`, and
`goal` claim, and for the `each` and `large` claims of `each_n`. Regenerate format 1 files with
`totum --proofs`. The checker refuses a missing record or a polynomial that differs from the one
the record builds.

The checker replays exact numbers, unknowns, addition, multiplication, negation, nonnegative whole
powers, division by nonzero rational constants, roots, logarithms, exponentials, symbolic sines and
cosines, cross product components, and determinants up to six rows. It can replay a reciprocal in a
claim about numbers when the divisor is a single unknown declared strictly above a nonnegative
bound. The checker verifies that bound and keeps it as a premise for reuse. Proof steps still
check the domain of root and logarithm atoms used in the proof. Construction replay checks
the operands of cancelled roots and logarithms without adding a separate domain proof.

For example, in `show(sin(2 * x) == 2 * sin(x) * cos(x))`, the written difference is zero. The
construction records the angle `2 * x` and a reference to the sine and cosine of `x`. The checker
verifies that the angle is twice `x`, applies the addition law, and checks the difference. It also
checks signs of opposite angles, the exact values at whole and half multiples of pi, and periods
of a whole number of turns.

### Where formulas become certificate data

- [`Unknown.__init__`](../../src/totum/prover/core/unknowns.py#L94) reduces symbolic wave polynomials.
  [`_settle_waves`](../../src/totum/certificates/formulas.py#L361) independently reduces the circle and exact angles.
- [`Unknown.__add__`](../../src/totum/prover/core/unknowns.py#L170), [`__neg__`](../../src/totum/prover/core/unknowns.py#L196),
  [`__mul__`](../../src/totum/prover/core/unknowns.py#L217), [`_to_whole`](../../src/totum/prover/core/unknowns.py#L309),
  and [the comparisons](../../src/totum/prover/core/unknowns.py#L635) construct arithmetic and the difference
  used in each claim. The trace preserves sums, products, negations, and powers even when they cancel.
- [`Unknown._inverted`](../../src/totum/prover/core/unknowns.py#L360) factors denominators, and
  [`_root`](../../src/totum/prover/core/unknowns.py#L409), [`exponential`](../../src/totum/prover/core/unknowns.py#L449),
  and [`_log_where_above_zero`](../../src/totum/prover/core/unknowns.py#L486) can fold their arguments.
  [`_in_parts`](../../src/totum/prover/core/unknowns.py#L954) gives the polynomial in function atoms.
  Records replay the supported cases, including `exp(0)` and `log(1)`. Compound or
  premise-only divisors and rewrites of partial functions over fractions can still be supplied as
  normalized polynomials, since their domain and denominator algebra belong to the proof.
- [`_angle_of`](../../src/totum/prover/core/waves.py#L70) and [`wave`](../../src/totum/prover/core/waves.py#L284)
  break up angles and expand the addition law. [`_construction_wave`](../../src/totum/certificates/constructions.py#L73)
  checks the supplied split and redoes the expansion without search.
- [`cross`](../../src/totum/algebra/vectors.py#L353) and [`det`](../../src/totum/algebra/vectors.py#L396) retain
  operands for replay before their operations become scalar formulas.
- [`_Table.formula`](../../src/totum/prover/witness/table.py#L394) translates normalized formulas into certificate
  polynomials. [`_Table.construction`](../../src/totum/prover/witness/table.py#L422) writes the separate arithmetic
  record. A normalized entry marks an operation outside the trace or a construction that would
  need to add atoms to a motion or an iteration. Those rules check their supplied formulas and
  may require a fixed atom table for state, rates, and substitutions.
- [`_say`](../../src/totum/prover/witness/book.py#L307) collects the other formulas that a rule uses, such as
  rates, iteration updates, and expressions in side conditions. These are normalized inputs to
  the respective proof rules. Partial derivative residuals
  have their own operation list, written by
  [`_partial_residual`](../../src/totum/prover/witness/statements.py#L36).
- [`power_series_tail`](../../src/totum/prover/series.py#L167) and
  [`gronwall`](../../src/totum/prover/motions/lasting.py#L373) supply auxiliary state and its law of change.
  The checker verifies the resulting recurrences or rates. The interpretations of the starting
  powers and the exponential are described below.

An indexed `repeats` can record its position, family triples (current, first, next), and
fold triples (operation, accumulator, term). The reader checks the state set, the counter that starts
at zero and increments by one, and distinct unrestricted family values. It derives each fold's
empty value and update from its recorded term. Then it checks the ordinary start and step proofs.

Other translations remain explicit assumptions at the API boundary. The `repeats` certificate for
[`power_series_tail`](series.md#power_series_tailpoint-size-shrink-majorant-coefficient-power1-power_size1)
checks its serialized recurrences and claims, not that its supplied initial values are `x^n`, `C q^n`, and
`s^n` for one whole-number index. The `lasts` certificate made by [`gronwall`](growth.md#why-it-is-sound)
checks the rates of its auxiliary `E` and `W` and the resulting bound; it does not identify `E` with
`e^(K t)`. The independent checker sees the printed formulas and proof steps, not the original Python call.

`file` is not printed, and is only asked to be text. A rule or step of no known kind is printed in quotes, as
Python writes text, so that a line break in it shows as `\n`.

## Limits

- A construction record checks the polynomial against its recorded operands. The file supplies
  both the statement and the operations. The connection between those operations and the original
  Python execution depends on the writer. A different, internally consistent file proves its own
  statement. Compare its statement with the one you intend to use.
- A normalized entry preserves the formula for proof checking when there is no replayable
  construction. Any simplification before that entry still depends on the constructor. Rates and
  other rule inputs start at their written polynomials. For a claim about the rate of an energy,
  use `lasts` to have the checker compute the rate itself.
- `there_is` and `refutes` can carry an exact point, which the checker evaluates. `there_is_by` carries polynomial
  terms. The checker substitutes them into the bound givens and goal and checks the proofs, including declared
  bounds. See the [witness term format](certificates/format.md#witness-terms).
- Units are not in the file. The prover has checked them.
- It covers comparisons with an unknown in them, `show`, `lasts`, `happens`, `hits`, `settles`, `settles_at`,
  `repeats`, `joined`, `reaches`, and `same_for_all`, where they are used in a theorem. What a theorem does with them in Python is not in the
  file. Nor are comparisons of numbers, measurements, and claims in an `assert`.
- What Totum asks itself is not in the file as something shown. `sqrt(k)` is only made where `k` is shown not to be
  below zero, and `log(k)` where it is above zero. That is a step, which each claim with that root or log proves
  again, and not what the theorem says. So a theorem reads the same whether its proof takes a root or not.
- For a checked statement with givens, the file supplies an exact rational case and the checker evaluates
  each given in that case. A square root can be bounded by rationals. The checker refuses a given when
  the resulting interval leaves its comparison undecided.
- An event's witness gives a state where its guard, the invariants and the assumptions of the flight hold.
  It gives no guarantee that a motion reaches the event or that a flight can follow it.
- A `reaches` statement accepts unknown, root, reciprocal, exponential, and log atoms.
  An `encloses` statement accepts unknown, reciprocal, exponential, and log atoms. Both
  recompute the function bounds from rational data during replay.
- A file says what follows from a law, and not that nature obeys it.
