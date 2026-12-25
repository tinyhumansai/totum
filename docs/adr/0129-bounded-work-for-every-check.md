# 129. Bounded work for every check

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

The second checker (`src/totum/certificates/`) reads files that anyone may write, and a site runs it with limits on
time and memory: a file that holds it past them gets a wrong "not proved", and a memory kill can end more than the
check. [ADR 127](0127-caps-as-a-proof-file-is-read.md) caps what a file may hold as it is read, and
[ADR 128](0128-a-cap-on-the-exact-numbers-of-a-check.md) the exact numbers that a check works out. Neither bounds
the work under those caps, and small files still held the checker for many seconds:

- **A sum of two large numbers is as much work as their product.** `Fraction` takes the gcd of what it adds, so a
  sum of two fractions of 1,000 words costs about as much as their product. A file of 2.6 KB whose `_vanishes`
  merged such numbers took 18 s, inside every cap.
- **A power of one term grows its number.** Squaring a fact 14 times had `_vanishes` raise 3 y to the power
  16,384,000, from 649 bytes: 11 s.
- **Clearing roots and one over sums multiplies out.** A product of 13 atoms one over a sum, given and checked in
  1,583 bytes, took 20 s and 1.8 GB.
- **Printing repeated itself.** A statement was printed again for each theorem that showed it, and for each entry
  of `shows`.
- **A gzip file unpacks to more.** 20 MB of blanks fit in 19.5 KB, and took 5.6 s to read.

Measured with a2d22974 and with this change, each file alone in a process on CPython 3.14.2, in CPU time, on a
machine running other work at the same time. The times marked * were measured at 4b658945, on the same machine:
what changed between it and a2d22974 does not touch their work.

| File, written by hand | Size | Before | Now |
| --- | --- | --- | --- |
| merges of large numbers in sums | 2.6 KB | 18.0 s | refused, 0.17 s |
| merges of large numbers in one product | 3.4 KB | 17.0 s | refused, 0.16 s |
| merges inside products, 12 by 12 | 9.7 KB | 19.9 s | refused, 0.27 s |
| a fact squared 14 times | 649 B | 11.0 s | refused, 0.00 s |
| a product of 13 atoms one over 1 + x + x^2 | 1.6 KB | 19.8 s, 1.8 GB * | refused, 2.2 s, 235 MB |
| `lasts` of a chain of 18 atoms one over 1 + c + c^2 | 1.4 KB | 14.8 s, 1.5 GB * | refused, 2.7 s, 390 MB |
| the same product, with 20 unused unknowns of 1,000 characters | 21.7 KB | not measured | refused, 3.6 s, 539 MB |
| one open statement shown 100,000 times by 2,000 theorems | 274 KB | over 45 s * | taken, 0.09 s |
| 20 MB of blanks in gzip | 19.5 KB | 5.6 s | refused, 0.07 s |

## Decision

**One unit of work.** A unit is about 0.1 µs of CPython. Each charge is made before the work that it stands for, by
the primitive that does the work, so every rule that calls it is covered, and so is a rule added later. A formula
weighs 10 for each term and 1 for each factor of it, and a number has 1 + (bits of its top and bottom) // 64 words.
In `polynomials.py`: a product costs 10, the weight of each times the terms of the other, and the words of the
numbers of one times those of the other; each merge of two numbers in a product or a sum costs the words of one
times the words of the other, as it comes; a sum costs 10, the weight of both, its merges and, past one word, its
scale times the words of what it scales; a pass over a formula costs 10 and its weight; a power of one term costs
the square of the words of its number to the power, by ADR 98's estimate, before it is made. `work.py` holds the
unit, and an add, subtract, multiply and divide of two numbers, charged 10 and words times words, for a module that
works out its own numbers.

**One budget for each statement, sized by what it writes.** A statement may spend 5,000,000 units and 10,000 for
each byte that it writes, for its reading, its check, its names, its constructions and its words. Its bytes are
those of its compact JSON in UTF-8, worked out without writing it, with each number that names another statement
(`use`, `kept`, `ends`, `at_end`, a link's `statement`, `sides`, `of`, `back`, and a law's uses) counted as 6
bytes, so that numbering the statements of a file again, as `totum` does to check one theorem alone, changes no
allowance. The steps of a motion that `check_file` spools to disk count as the list that they stand for, so the
two readers give one size. The `import` step names a fact of the proof around it, not a statement, and counts as
written. With the charges of the primitives alone, no honest statement spends more than a nineteenth of its
allowance: the nearest, a `partials` of the curvature of a ripple in `cosmos`, spends 21.2 million of 412.8 million,
and the most of `motion`, gravity's energy kept along a central pull, 10.8 million of 251 million.

**Laws are bounded one at a time, as statements are.** Each law gets its own budget of the same size, for its
check, its proofs and the prints of the theorems it uses. This replaces "one of their own (A + k·b of the laws
part)": the prover writes laws one at a time, so an allowance of the whole part would be known only once every law
is written, too late for the prover to refuse first what the checker refuses. `most_work` bounds their total, as it
does the statements'.

**The budget that is spent is the current one.** It lives in a `ContextVar`, so each thread and task has its own,
and none is shared by default. With no budget current, a private function spends nothing, as before; a public one
takes a fresh allowance of 5,000,000 for its call (`work.bounded`), and a public certificate function one sized by
its data (`work.bounded_by_size`), so that a caller who opens no budget is bounded all the same. A budget opened
while another is current is a part of it, so a check inside a check adds no allowance. The prover calls functions
of the checker as it searches, and catches their refusals: `work.unbounded()` marks its own calls, from
`checking.checker.check`, `checker.run`, `Book`, the command and the playground's driver, which spend nothing, so
that a long session does not weaken its proofs. A budget opened inside, as `check` opens one for each statement,
is real.

**What a statement may hold.** No polynomial may weigh more than 4,500,000, one for each term and one for each of
its factors, while it is made: a product or a sum counts its weight as each new term goes in, and is refused there.
What a statement keeps, the facts of its runs and the polynomials of its memos (`work._keeping`), may not weigh
more than that with the one being made. The most that an honest product holds is 414,324, in a `partials` of
`cosmos`. A refused statement keeps none of it: the file's session keeps why it was refused, but without a
traceback, on it or on what is chained to it (`driver._without_frames`), as one holds every frame that the
refusal went through, and so the whole check.

**A cap for the whole file, when it is asked for.** `check(data, most_work=N)` and `check_file(path,
most_work=N)` give the whole file N units, which each statement and law spends from, and which pays 4 units for
each character that `check_file` reads; the check then stops at the first statement refused. There is no flag of
the command for it: a site that runs the checker passes it, and `totum --proofs` prints how many units the file
took, and how near the nearest statement came to its allowance. Without `most_work`, a gzip file may unpack to at
most 1,000 times its size, and 256 MiB: honest proof files compress at most 51 times, and the largest has 67 MB.

**Refusals.** A refusal for work or for size is `work._TooMuchWork`, a `Refused`: nothing turns it into a value,
a skip or a fallback. So is ADR 128's cap on exact numbers, with its own words. A cap with a count of its own,
as ADR 125's products of derivatives in the start, says its own words first when the statement's budget runs out
inside it (`work._within`). The words:

- "the statement asks for more work than its size allows: 5,000,000 and 10,000 for each byte of it; write its
  proof in more, smaller steps", which a rule may say more of first, with `_within`, where it knows the cause;
- "the file asks for more work than this check allows (N)";
- "a formula would have more than 4,500,000 terms and factors"; "a proof keeps more than 4,500,000 terms and
  factors";
- "a compressed proof file unpacks to at most 1,000 times its size, and at most 268,435,456 bytes".

A refused print leaves no theorem beside the problem, as a refusal before printing does. Each statement is
printed once for its file, and each theorem that shows it gets the same lines, which may not be changed; what a
theorem joins, an entry of `shows` and each open statement that one rests on, costs `_TERM` from a budget of its
own, sized by its bytes. A file is told of its first 100 problems word for word, and of how many more, as each
names a theorem of up to 1,000 characters. A statement nested deeper than 200 levels is refused by `check_file`
with its theorem's name, in the words of `check`, and the next is checked: the stream reads past it.

**The prover refuses first, in the checker's words.** `Book.add` and `Book.add_law` check each statement as they
write it, as the file will have it, through the checker's own session (`driver._Session`), which the driver goes
through a file with: read, the rule, the names, the constructions, and the words of each statement that a theorem
shows, under the budget that the checker will give it. A refusal while reading, of the names, the constructions or
the words, or for work or size anywhere, is `NotWritten`, and the statement is not written. What a rule refuses
otherwise is written, and the check of the file says so, as before. A statement that the library writes with
`Book.number` alone, as a motion or a root that it follows, the library checks at once with `check`, so it is not
checked twice, and keeps its own advice ("ask for more digits") with the checker's words. As the rule runs first,
a name over what only the rule binds (what each step of `repeats` has anew, the position of a sum over indices) is
refused before it is written, and the prover prints a shown `same_for_all` as the checker does. A witness that the
prover's own numbers allow, up to 2,000,000 bits, and ADR 128 refuses is refused too, and so is a statement nested
deeper than 200 levels.

**The margin gate.** The library partitions and the examples record what each statement spent as their proofs are
checked again (`work.recording`), with no second check, and fail if any comes within ten times of its allowance.
A denser honest proof must take more steps.

## The formulas

`formulas.py` decides whether two formulas are the same (`_vanishes`), works out how a formula changes along a motion
(`_change`) and what it is at an end (`_at`), and walks what atoms are made of. Every rule leans on it.

**No call in a call.** Each of the three went down nested atoms with a call for each, so a chain of 4,096 atoms,
which a file may write, met Python's limit on nested calls. `_change` keeps what it has still to work out on a list
of its own: a formula asks for the rate of each of its atoms, and an atom for the change of what it is made of.
`_vanishes` keeps the even part of each root waiting while it asks the odd part, and `_at` the atoms still to
rebuild, once one walk has found which atoms the unknown at the end is in. Each takes its steps in the order in
which calls took them, so it gives the same values, adds the same atoms to those needed, and is refused first for
the same reason. The tests hold each to the code before it, copied into them, on 10,000 random lists of atoms with
every kind of atom and every refusal of `_change`, and work out chains 4,096 deep with 300 calls to spare.

**What they spend.** 10 for each atom that a walk visits (`_change`, `_reachable`, `_unknowns`, `_is_smooth`,
`_has_a_value`, `_at`), 10 for each atom of a pass over the atoms of a statement (the other wave of an angle, one
over a root, the next jet, the atom at an end, the parts of a wave of a multiple), and 10 and words times words for
each operation on two numbers that they work out themselves; `polynomials` spends for their products, sums, powers
and passes over a formula. The take-down of sines, which writes sin^(2m) as the m + 1 terms of (1 - cos^2)^m,
worked each binomial out from the start; it makes each from the one before now, with its products and sums spent.
On the 75 smaller honest files these charges add 3.9% to what the statements spend in all. The statement nearest
its allowance is still a `partials` of `cosmos`, which spends 23.5 million of 412.8 million with them, against 21.2
million without: 17.5 times less than it may.

**What they keep.** The rate of each atom that `_change` works out, each atom that `_at` rebuilds, each even part
that `_vanishes` holds while it asks an odd one, and the derivatives that the check of derivatives in the start
keeps from one block to the next count against what the statement may keep. What a caller gives them, as the
rates of a motion, does not.

**Indexes.** ADR 125's index of a statement's atoms, by kind and what each is made of, is read only for the tuple
of atoms that it was made of, so a run over the atoms of a statement that this one cites never reads it, and never
pairs a sine with another angle's cosine. Every other look-up is a pass over the atoms, spent first, or belongs to
one call and ends with it: the pairs of waves are worked out once for a call of `_vanishes`, and only when a sine
is to be taken down. No index is kept from one call or one statement to the next.

**ADR 125's cap.** The check of derivatives in the start keeps its 500,000 products, and its words when they run
out. It spends from the statement's budget too, and when that runs out inside the check the refusal names the check
first: "derivatives in the start too large to check; the statement asks for more work than its size allows: ...".

**A root, cleared.** `_vanishes` clears a root by its square, so each even power of the root is a power of what it is
the root of. A refusal of the statement's budget while it does so says first "a root is cleared by powers of what it
is the root of: write a square of the root as what the root is of", and then the statement's own words: so is the
true statement about r^20 u of the next section refused.

**A wave at an end.** `_at` makes the wave of an angle at an end that has no atom of its own by the laws of waves,
one use of the addition law for each time that an angle of the list goes into it, each use larger than the one
before: a sine at 10^9 times an angle would take 10^9 of them. A wave of more than 1,000 times an angle is refused: "a
wave at an end is more than 1,000 times an angle of the list of atoms: give the wave an atom of its own". No proof
of the library or the examples makes a wave at an end by these laws, and the prover gives a wave of more than ten
times an angle an atom of its own.

Measured with a2d22974 and with this part, each alone in a process, in CPU time:

| Written by hand | Size | Before | Now |
| --- | --- | --- | --- |
| sin(x)^40000, taken down to waves of x | | 96 s | 0.3 s |
| given sin(x)^1000 != 0, squared four times, against 1 > 0 | 608 B | refused, 7.7 s | refused, 0.15 s |
| `lasts` of a claim on e of e of ... of a fixed x1, 4,096 atoms deep | 110 KB | "it cannot be read: RecursionError" | refused for its empty proof, 0.07 s |
| a definition whose rate is a chain of 17 atoms one over 1 + c + c^2 | 31.8 KB | 7.5 s, 722 MB | refused for its size, 2.7 s, 560 MB |

The walks' charges cost the checker 0.1% of its CPU time in all on the 75 smaller honest files, the best of three
runs of each against the change without them, and at most 3% on one file.

## What changes for files

No proof that the prover writes changes. The proof files of the 58 examples and of the 18 layers of `src/lib`
print the same bytes by `python -I -S certificates` of a2d22974 and of this change, and each is taken by both.

Files written by hand change where they ask for more work than their size allows, or hold too much: each file of
the table above is refused, some in other words than before, which refused them later or not at all. A true
statement, that r^20 u >= 0 given r^18 p u >= 0, with r the root of p, a sum of 12 squares, was taken after 30 s
and 786 MB (measured at 4b658945), more than a site's worker holds: it is refused now, in words that say to
write it in more, smaller steps. Two tests of the stream now expect `check`'s words for a statement nested too deep,
and a test of a power of one term sees 2 to the 1,000,000 refused by its size.

The prover checks each statement of a theorem once more as it writes it: `totum --proofs` took 0.3% more CPU time
on `do_they_part`, 5% on `a_spring_goes_round` and 19% on `follow_an_orbit`, whose long orbit is checked again.
The checker takes 3% less CPU time in all than a2d22974 over the proof files of the examples and the layers but
`cosmos`, each checked in turn by both in one process, the best of seven: each within 10%, `particles` and
`quantum` the nearest, at 9.5% and 9.8% slower, and `motion` 22% faster. A statement is measured only once it asks
for more than 5,000,000, or what it spent is reported, and a sum no longer makes a zero and a product by 1 for each
of its terms: that pays for the charge of a small sum or product, about 2 µs.

## Charges outside the primitives

The primitives charge what they make of formulas. The rest of the checker charges its own work in the same unit,
before it does it, so that no rule is bounded only by the formulas that it happens to make:

- **Exact numbers.** Each operation on two numbers of an interval, a witness, a premise's point, a matrix or a
  certificate goes through `work`'s add, subtract, multiply and divide, or is charged as they are: 10, and the words of
  one times those of the other. A product of two intervals costs four products of their largest ends, and 10 for each
  of the six comparisons that find its ends, which cost less than the products at every size measured. A power is
  charged for its top and its bottom apart, as `Fraction` raises them, once ADR 128 has asked its bits: a third of
  the square of the words that the power may have, for its squares, and its products with the part. Each term of
  the series of `exp` and `log` costs its operations on numbers of its grid.
- **What would make nothing new is not made.** An exact point, as at a witness, is one number twice: its power, its
  products, its scale and its sum with another point are made and charged once, and so is each atom of a witness at a
  point. A formula over a box does not multiply its first factor by 1, scale a term by 1, or add its first term to 0.
  A sum of products (`rational._dot`) passes over a pair with a zero in it, and a determinant over a row with a zero
  below its pivot and over each entry under a zero of the pivot's row. The numbers are those that were made before.
- **Matrices and certificates.** Each product of matrices, row reduction and sum is charged by its operations
  (`rational._total` adds in the order that `sum` did), and each row of a determinant once, before it is worked out,
  by the words of its scale and of each entry that changes. The 14 public checks of certificates take an allowance
  sized by their data when no budget is open (`work.bounded_by_size`).
- **Tubes.** Each operation costs 10 for each term that it goes through. A product is charged before it is made, by
  the groups of terms of each power of time and degree: for each pair of terms that it multiplies, 10, the powers of a
  term, and the words of the sizes of their two groups, which bound those of their numbers; for each pair of groups
  that it leaves out, the product of their sizes. With more pairs of groups than powers of time and degree, this is
  summed over the powers, not pair by pair. A product may make no more than a statement may hold, as a formula may not.
- **Runs and walks.** A run's pass over the atoms of its statement, the waves that follow as atoms get a value, each
  atom that a walk visits (keys and shapes, `_carried`, the angles of waves), and each look through the atoms for one
  that is there (`_again`, `_number_at`, `_jets`, `points._instance`) cost 10 an atom. A walk of shapes charges each
  atom that it works out, whatever its table already holds, so that what a statement spends depends on it alone. The
  matching of the endings and premises of another motion in `rules_goes`, and of the lists of each place of a method
  in `rules_methods`, cost 10 for each pair. The public methods of `Run`, `Placed` and `Tube` are bounded
  (`work.bounded`). Each step of a proof costs 10 before it is taken, whatever it makes then (`steps._STEP`):
  `pi_positive` and `gamma_positive` make nothing that a primitive charges, and a million of them, 44 KB of gzip, took
  19 s and 650 MB with 8ad67c17 and spent 1,743 units, which no `most_work` stopped. One takes 3.8 µs, so 10 is about
  the 3 units a µs that honest steps spend.
- **What is kept.** The facts of a run count by their weight toward what a statement may hold for as long as the run
  lasts, however they are set: the facts of every live run count together, also those of the run around the proof of
  an increase or an integral, and a run that is done keeps nothing. So do what a `Placed` puts in for each atom, what
  `_carried` makes again, and what a rule holds across its proofs or links: the shares of `lasts`, what `joined`
  follows and knows, the goals of a matrix rank, what a construction makes for one claim, the values of the example
  and witness fields, the products of tubes that one step of `reaches` makes, and what a table of what atoms name
  holds (`frees._Table`).
- **Laws.** `laws._check_law` checks one law. It may nest no deeper than a statement, also through `check`, and it
  spends from a budget of its own, sized by its bytes, as a part of the current one; what it spent is recorded. The
  prover's book checks each law that it writes so, after the laws before it, through the checker's session, and
  does not write one that the checker would refuse for work or size, in the checker's words.
- **The numbers of a `sum` step** are read by the reader of every number of the file (`core._read_number`).

Three checks do less work for the same answer. The states of a Markov chain that reach a target are found by one
search back from the targets, the same set as passing over every state until none is added: 300 states in a line
took 7.8 s, and take 0.4 s. What a `joined` carries is found in one pass over what leans on what, the same least set
as passing over every rate until none is added, which was cubic in the rates. The value of a number of
`same_for_all` at its witness works out each atom once, with a list of its own and no call in a call, in the order of
the calls that it replaces, so that its value and its first refusal are the same.

Two tests read the source: each `except` of the checker is one of a known few, which refuse or raise again, and no
module but `polynomials` and `work` adds the numbers of a formula into its terms, or sums them from zero, itself.

**What the charges cost.** Measured over the 58 examples and the 17 layers but `cosmos`, each file alone in a
process, alternating which went first, on a machine at a load of about 25. With these charges too, no statement of
them spends more than a seventeenth of its allowance: the nearest, gravity's energy kept along a central pull in
`motion`, spends 14.4 million of 251 million, 3.4 million of them in passes over the atoms of the formulas that
`_vanishes` asks about. The checker took 17.4 s of CPU, and 22.5 s with the charges of the primitives alone:
`cells` takes a third less, as its sums of products pass over their zeros, `bulk` a seventh less and the example
`mutual_limitation_bounds_two_populations` two fifths less, as what would make nothing new is not made. Reckoning
the charges costs 1% on `a_spring_goes_round`, 3% on `motion`, 5% on `quantum`, 7% on `chemistry`, 8% on
`follow_an_orbit` and 13% on `particles`, and 4% on the 68 files that take under half a second each; on `fields`, of
113 laws, 19%, or 20 ms, most of it for a budget of each law.

**Files written by hand.** Measured as above, each alone in a process, with the checker of 7665f2e0, before these
charges, and with them:

| File, written by hand | Size | Before | Now |
| --- | --- | --- | --- |
| three squares of a sum of 301 terms of 51 factors each, kept as facts | 635 KB | 5.3 s, 560 MB | refused, 2.5 s, 366 MB |
| a square kept in a proof, in the proof of an increase inside it, and inside that | 519 KB | 3.1 s, 380 MB | refused, 2.4 s, 354 MB |
| four squares of the square of 1 + x_1 + ... + x_50, with 30 unknowns of 1,000 characters | 34 KB | 25 s, 532 MB | refused, 18 s, 414 MB |
| a Markov chain of 300 states in a line | 362 KB | taken, 7.8 s | taken, 0.4 s |
| a dense Hamiltonian of 24 rows, with `most_work` 5,000,000 | 11 KB | taken, 3.2 s | refused, 0.6 s |

The first three were refused before only once they were made, for another reason. A chain of 26 squarings in a
construction, which took 78 s on 4b658945, is refused at once by the charge of a product of polynomials; a test holds
it, and the files above. What each atom names, freely or as a field, is worked out once for the check of a statement,
in one table that every claim of `same_for_all` asks (`frees._Frees`, `frees._Fields`), and each step of that walk is
spent: 100 claims taken for true of a motion over e of e of ... of k, 2,000 atoms deep, 61 KB, took 5.1 s and 78
million units with 8ad67c17, as each claim walked the chain again with a table of its own, and take 0.5 s and 7.5
million. What such a table holds counts against what the statement may keep, one for each atom and each name: a chain
of 4,000 atoms, each e of the one before and of an unknown of its own, 262 KB, held 8 million names in 485 MB, and is
refused at 0.3 s and 247 MB, where no table of the 75 smaller honest files holds more than 94. Four such
statements in one file, checked without `most_work`, held 906 MB at 4441801a, as the refusal of each kept its table,
and now hold 264 MB: what one holds, and the data of the file. Eight held 1.8 GB and hold 287 MB, and eight
statements of the three squares kept as facts, above, held 2.7 GB and hold 439 MB.

**Dense files under the caps.** A statement may spend about a millisecond of CPython for each byte that it writes,
and some files are dense. A Hamiltonian of complex rows costs a determinant of twice its rows at each of many points,
which grows as the fourth power of its rows, at about 0.1 µs a unit from 8 to 32 rows: of 16 random rows, it is taken
in 1.1 s (10.4 million units of 31.7 million), of 20 in 3.1 s (28.9 of 46.2 million), and of 24 and of 32 rows it is
refused at its allowance, of 64 and 109 million units, after about 6 and 9 s. A file that keeps more than a statement
may hold is refused only once it has made about 4.5 million terms and factors, 22 million units at least: 2 to 18 s
and 350 to 540 MB for the files above and the product of 13 atoms, of 22 to 635 KB, on a machine at a load of 22 to
28. A site that needs a tighter bound sets `most_work`, which refuses each of them when it is reached.

## Printing

**What was left.** The words of a statement were made once for each path to an atom. An open claim about a ladder
of 24 roots, each the root of 1 and the squares of the two before it, 1,487 bytes, printed 2.4 million characters
in 1.7 s, as its first root is reached on 46,368 paths; with 30 roots it printed 43.6 million in 30 s and 512 MB,
and with 40 it ran past a minute. Printing spent nothing. A number went to `str` whatever its size, so one of more
than 4,300 digits, which the folds of names can compute, failed on the interpreter's limit, as "it cannot be read".
The folds of names did their arithmetic outside any budget, and a name's formula was read with `Fraction`, with no
cap on its powers: names A0 = 2 x and Ai = A(i-1)^64, 509 bytes, ran for a minute and took 1.8 GB.

**Each atom once in a print.** `in_words` makes one print (`printing._Print`): the words of each atom are made once for
each set of names that may be used in them, and given again wherever the atom is reached, with its names marked
used as printing it again would. So the words, the names that they use, and what is spent of the names' own cap
are as before, and a print costs what it prints. A print keeps at most 16,000,000 characters of the words of its
atoms; past that, an atom is printed again where it is asked, and spent again. An unknown, a whole number, a box root
and pi print with no step of their own, and what an atom is of is asked only where it is printed. A formula of
59,410 terms prints in 0.5 s, where it took 1.7 s.

**Spent by its steps.** Each text is spent from the current budget before it is joined: 10 units for it and 10 for
each atom that it visits, and 10 for each line of the words. `in_words` called with no budget open takes an
allowance of its own (`work.bounded`). A character that a join copies takes about 0.02 ns, a five-thousandth of a
unit, so the caps below, asked of each text's length before it is joined, bound what a print copies and holds, and
no charge for each character is made. The folds and checks of names spend each operation on two numbers through
`work`, and the products that work out a name's formula are charged by the words of their numbers: a statement that
runs out of its budget there is told the words of the names' own cap first (ADR 124), and that cap on the work of
printing is a refusal for work. So the names above are refused at A4, as A3, of 262,145 bits, has spent 8.4 million
of the 9.3 million units that the statement may. The walks of the words look once at each rate, each name and each
atom. These charges add 3.1% to what the 76 proof files of the examples and the layers spend, and at most 282,994
units to one statement; the least margin of an honest statement, one of `cosmos` that spends 23.6 million of its
412.8 million units, is 17.5 times, against 17.6 without them.

**Caps.** No text of the words, and no statement's words in all, may have more than 16,000,000 characters, 10.5
times the most that an honest statement prints, 1,520,695, a `partials` of `cosmos`: a text is refused before it is
joined, a print once what it has made passes the cap, and the lines at the end. No number in the words may have
more than 14,284 bits in its top or its bottom, which hold at most 4,300 digits, as `str` writes them whatever the
interpreter's limit is by default; the largest number that the library prints has 75 digits and 246 bits. The words:

- "the words of this statement would be longer than 16,000,000 characters";
- "a number in the words would have more than 14,284 bits".

**A name's formula is read as every formula.** Its numbers go through `core._read_number`, with the words they had,
and the power of an atom in it is at most 1,000, as in every formula of a file (ADR 127) and as the prover writes
it. Names were kept without a cap on powers at first, as a power there is never multiplied out; one cap for every
formula is simpler, and matches the prover.

| File, written by hand | Size | 4b658945 | Now |
| --- | --- | --- | --- |
| an open claim about a ladder of 24 roots | 1.5 KB | taken, 1.7 s | taken, 0.00 s |
| the same with 30 roots | 1.8 KB | taken, 30 s, 512 MB | refused by its words, 0.01 s, 84 MB |
| the same with 40 roots | 2.3 KB | killed at 60 s | refused by its words, 0.01 s, 84 MB |
| names A0 = 2 x and Ai = A(i-1)^64, up to A6 | 509 B | killed at 60 s, 1.8 GB | refused at A4, 0.00 s, 35 MB |

What changes for files: the ladder of 30 roots, and a file with a number of 4,300 digits and 14,285 bits or more in
its words, from about 8.1 × 10^4299, which a file may write, are refused, and the prover refuses to write the
second; a name's number with an exponent, a point, `_`, a space or `+` is refused, as every number of a file is;
a name with a power above 1,000 is refused, and a test that wrote x**(10**9) in a name to show that a power is one
factor writes x**1000 now; a name used only in what a wave integral is of, which its words never print, gets no
line. The 76 proof files of the examples and the layers print the same bytes.

Decided against: a print shared by the statements of a file, as what a statement spends depends on it alone;
keeping the words of whole formulas, as looking a formula up costs about as much as printing it; refusing a print
for what it keeps, as atoms nested 4,096 deep keep about 42 million characters of words that print in 20,000; a
unit for each character copied, which would charge the largest honest words 1.5 million units for 0.03 ms of
copying, and bound nothing that the caps do not.

## Decided against

- **A fixed cap for each statement.** Honest statements take from microseconds to 7 s, so a cap ten times above
  them would let a 2 KB file hold the checker for a minute. Work for each byte is what honest proofs keep small.
- **No budget, no charge.** A caller that forgot to open one, or a new rule, would be unbounded, and nothing would
  notice. A public call takes an allowance of its own instead, and only the prover's marked calls spend nothing.
- **A budget for the laws part.** It would be known too late for the prover, as above.
- **Telling a refusal for size by its words.** The prover tells it by its type.
- **Asking how deep a statement nests before measuring it.** Measuring it makes no call for a level, and the
  reader asks the depth first anyway: asking twice took a second on the largest layer.

## What is not done

- **An index of each statement's atoms that every rule reads.** The rules pass lists of atoms, which the reader of
  definitions changes in place once they are read, so an index of a list could be read for atoms that are no longer
  the ones it was made of. It needs the driver to make one of a tuple after reading, and the rules to pass that
  tuple. Until then each look-up of `formulas` is a pass over the atoms, spent.
- **Pyodide** was not measured: none is installed here.
