# 124. Names for formulas in the printed words

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

The checker prints each statement from the formulas it checked ([ADR 68](0068-the-checker-prints-only-what-it-checked.md)),
and two proofs of one statement print one text ([ADR 71](0071-one-statement-prints-one-text.md)). Every product is
printed expanded, and every root, one over something, and log is printed in full at each place where it is. So a
statement about three bodies under gravity prints at 22 to 64 KB, where a consumer that stores two copies of a
statement may cap them at 24 KiB, and a reader cannot see what it says: one claim of such a statement,
`9 M G^6 |rA - r A_inf|^2 <= ...`, is 21 KB.

## Decision

**`let(name, formula)` names a formula for the words.** The value is the formula itself. Every proof, every rule,
and the second checker read it written out, as before. Only the words print the name:

```python totum
x, y, vx, vy, A10, A20 = (unknown(n) for n in ("x", "y", "vx", "vy", "A10", "A20"))
r = let("r", sqrt(x**2 + y**2))


@theorem
def the_eccentricity_vector_stays_put():
    with given(x**2 + y**2 > 0):
        ir = let("ir", 1 / r)
        L = let("L", x * vy - y * vx)
        A1 = let("A1", vy * L - x * ir)
        A2 = let("A2", -vx * L - y * ir)
        orbit = [(x, vx), (y, vy), (vx, -x * ir**3), (vy, -y * ir**3)]
        return lasts(
            orbit,
            [],
            never_falls=[A1 - A10 >= 0, A10 - A1 >= 0, A2 - A20 >= 0, A20 - A2 >= 0],
            throughout=[x**2 + y**2 > 0],
        )
```

```text
each name stands for its formula at each moment
r stands for sqrt(x**2 + y**2)
ir stands for (1 / (r))
L stands for x * vy - vx * y
A1 stands for -x * ir + vy * r * ir * L
A2 stands for -vx * r * ir * L - y * ir
x changes at the rate vx
vx changes at the rate -x * ir**3
y changes at the rate vy
vy changes at the rate -y * ir**3
A10, A20 never change
at every moment: x**2 + y**2 > 0
at first: -r * ir * A10 + A1 >= 0 and r * ir * A10 - A1 >= 0 and -r * ir * A20 + A2 >= 0 and r * ir * A20 - A2 >= 0
so, from then on: -r * ir * A10 + A1 >= 0 and r * ir * A10 - A1 >= 0 and -r * ir * A20 + A2 >= 0 and r * ir * A20 - A2 >= 0
```

`r * ir` is printed because that is the formula that was checked: the prover writes `A1 - A10` over the common
denominator `r`, and a name never hides that.

1. **The program chooses the names** (a host decision). A statement without one prints as before, byte for byte.
2. **Which names a statement has** (`_Table.said_names`). A name of any formula comes from how the statement was
   built: the formulas that what it says was made of, through `Unknown.shape`. A name of one atom may also come from
   the code of its theorem before the statement, for an atom of the statement that no other name has, under a name
   that no other has: so a root that a law of the library writes, such as the distance in `interacting_bodies`,
   takes the program's name, though the program cannot build it with its own. Only formulas made of the statement's
   atoms count. Where the statement was built with two names of one formula, the one given first is kept, and a name
   from the code before it only names what no other name does. A name of a sum or a product therefore never comes
   from a hint, a helper of a proof, or another part, and a name made in another theorem never comes in at all.
3. **Where a name prints.** A name of one atom (a root, one over, an exponential, an integral) prints wherever that
   atom would, also inside other atoms and in formulas that the program never wrote, such as computed rates. Any
   other name prints where `_fold` finds its formula in a formula: the formula is divided by the name's formula,
   from the name of the most terms to that of the fewest, what the name is multiplied by is folded in turn, and the
   name is kept where it prints the formula shorter. That is done a few times over (at most four), so `m * m` can
   come out. Only a name whose formula has no atom that the formula lacks is tried, so no atom comes into a
   formula's words that is not in it.
4. **The lines of the names** come first, `A stands for ...`, in the order of the names, each printed with the
   earlier names alone. Only names that a printed line uses, directly or through another line, are printed. Above
   them, a statement about a motion prints `each name stands for its formula at each moment`, one about steps
   `... at each step`, one about places (`no_closed_orbit`) `... at each place`, one about a point (`there_is`,
   `refutes`) `... at the point below`, and a question `... in every case`.
5. **The convention.** A name stands for its formula wherever it is printed. So a name of what moves moves with it,
   as the unknowns in it do: "at every moment: room > 0", under `room stands for -x + 1`, says that 1 - x > 0 at every
   moment. This is how physics reads "let E = v^2/2 + U(x); E is conserved", and the line above the names says it.
6. **Everything else is worked out from the written-out formulas**, as now: which unknowns never change, what a
   number of `same_for_all` is made of, the bounds.

## The file

A statement may have `let`: a list of `[name, formula]`, where a formula is written as a polynomial whose factors
are atoms, by number, or earlier names, by name: `["T", [["2", [["S", 1]]], ["1", []]]]`. The prover writes each
formula out in atoms. No rule reads it. The second checker works each formula out in atoms alone (`_expanded`), and
keeps it as a `Let` in `Statement.lets`. The statement that every rule reads is the same with `let` or without it;
a test reads both and compares them field by field. For `same_for_all`, `let` is on the statement around, and refused
on the one inside.

**Names hold the atom numbers of the file.** A caller that numbers the atoms of a statement again, as a renderer
that sorts them may, must number the names again too, or leave them out: `in_words(replace(statement, lets=()))`
prints the statement without names, which is the text of the same file with `let` deleted (a test holds that).

There is no `shown` field. The design asked the prover to write each formula with its names, and the checker to
ask that it is the formula exactly. Here the checker folds the names in itself, from the formula alone. So the words
are a function of the checked statement and its names, and of nothing that a proof or a prover writes. A file with
`shown` is refused, as a field that nothing reads. Each folded form is held to be the formula
exactly, as a polynomial (`_ask` in `_Names.shown`): never only where its atoms have a value.

## What the second checker refuses

Each with its message, in `certificates/lets.py` and `certificates/words.py`:

- **A name that could read as something else.** One word, `[A-Za-z][A-Za-z0-9_]*`. No word of the name of an atom
  (an unknown named `x at index` takes `x`, `at` and `index`), of a field or of a motion that defines numbers, also
  one of the statement inside `same_for_all`, whose motions print in the same text. No word that a formula prints
  for a function (`sin`, `sqrt`, `pi`). No word that the lines print (`_LINE_WORDS`): every word of every string of
  `words.py`, which a test holds, so `n`, which "for each n" binds, `each`, `so`, `stands` and `for` are refused,
  and a new word in a template fails that test until it is reserved. The words of the lines planned next are reserved
  too, before any name is released: a later line with a new word would refuse a name in a file that an earlier
  release took. No `d` before the name of the parameter of an integral, as `integral(du du from 0 to 3)` would not
  say which du is the name. In a statement with names, no name of an atom may have the word `stands`. The prover
  refuses the same names, in `let` or when it writes the statement, with the checker's own words, rather than write a
  file that its checker refuses. It also prints each statement with names once, as the checker reads it
  (`_constructed_bounds`), with the checker's own `in_words`: so the budget of printing, and every refusal made while
  printing, are asked before the file is written. What only the
  check of a rule adds to the words, such as bounds that its steps show, what each step of `repeats` has anew, or
  the answer of a question, the checker alone prints and asks. So the prover prints no formula that the checker does
  not, and refuses nothing that the checker takes. That print takes 0.01 s to 0.04 s of CPU for each statement
  measured below, of the 3 s to 6 s that the prover takes for its program.
- **A name of too little.** A number, one unknown, a whole number, pi, or a box root alone: each prints as one word
  already. Two names of one formula: then one formula would print two ways in one text.
- **A name that refers to a later one,** or to what is no atom.
- **A name that is costly to work out or to print.** Each cap weighs a formula in its terms and their factors, one
  for each term and one for each factor of it (`_weight`), so a few terms of hundreds of atoms count as what they
  cost. A name may be a factor of one term at most 64 times; each product is counted before it is made, in pairs of
  terms with the factors of both (`_product_work`), and refused if it could pass 20,000 in weight; the formulas of
  all the names weigh at most 50,000 together; and working them out takes at most a million in work. An atom to a
  power is one factor, and the power is at most 1,000, as in every formula of a file
  ([ADR 127](0127-caps-as-a-proof-file-is-read.md)), which the prover holds a name to as well. Printing is held to
  two million in work in all (`folds._WORK`), for the look of the fold through each formula, its divisions, and the
  check that each form is its formula, which puts back the names alone and leaves each atom's power as it is. A file
  that asks for more is refused, with the name of its theorem. That bounds what the names add; the printing of the
  formulas themselves is as it is without names.
- **A name over what the words bind after its line.** The lines of the names come first. A reader
  who reads `R stands for sqrt(s**2 + x**2)` the usual way, by scope, takes R for a number fixed there, and then
  `integral(R ds from 0 to 1)` is R, which is another claim. So a name may not reach, at any depth, an unknown that a
  part of the statement binds inside it: the parameter of an integral, and what changes along one by parts; the
  numbers that an ending of `tells` or `goes` says there are, and those it is said for each of; the numbers of
  `same_for_all` and the fields it chooses; the points of a premise; the coordinates of a field; the root of
  `root_between`; the values of `there_is` with a witness; what each step of `repeats` has anew; what may be other
  for each n; the unknowns and arguments of a motion that defines numbers; the position and the family values of a
  sum over indices, which `odd stands for 2 * n + 1` above "the sum of odd over indices from 0 up to n" would make
  read as n (2 n + 1) == n**2; and the clock of `emerges`, which its lines run "from 0 to" an end. A name of a whole
  integral is taken: its parameter is bound inside it. `in_words` asks this of every statement that it prints, so
  every caller gets it, and the driver asks it too, once the statement is checked. What each atom names freely is
  worked out once for a statement, from the first atom up (`frees._Frees`), as an atom refers only to atoms before
  it: so the check is linear in the atoms, however many paths lead to one, and however many names there are.
- **Printing, and what names add, refuse nothing for how deeply atoms nest.** Printing makes each formula and
  each atom a step on a list (`printing._run_words`), not a call inside a call, and each walk of the names over the
  atoms keeps a list of its own: so no file ends there at Python's limit on nested calls. Before names, two calls
  for each level stopped a plain `joined` at 495 sines nested in each other; now 20,000 print, in 0.6 s of CPU.
  `_fold` calls itself at most `_FOLD_DEPTH` (8) times, whatever the file.
- **A rule whose words are not made by `in_words` from the checked formulas:** those that write their own words from
  data (a network, a code), `partials`, whose residuals are printed as text made while they are checked, and
  `handover`, which prints the rates of each stage in that stage's own atoms. Where a theorem's words go into the
  words of a law, they are printed without its names, as they stand beside formulas of the law's own atoms.

## Why it cannot print a false text

Delete the lines of the names, and put each name's formula, in brackets, wherever the name is printed. Each formula
of the result is, as a polynomial, the one that the checked statement has there: `_Names.shown` asks that, exactly,
and an atom's name stands for that atom. So the result is the text that the printer prints of the checked statement
without names, but for the order and grouping of terms, and that text is what was checked (ADR 68). That is the
reading that the convention gives, and the line above the names says it. Names are unique in a statement and no name
is a word of anything else in it, so each name means one formula. A reader who reads a name by scope instead, as a
number fixed where its line is, reads the same claim wherever no part binds an unknown of it, and no part does: that
is what is refused above. What moves is not bound by a part, as the line above the names says. No line other than the line
of a name opens with `<word> stands for `: "stands" is in no other text that the words of such a statement print but
the line above the names, which opens with two words, `each name`; no name is "stands" or "each", and no atom's name
has "stands". A theorem's line is one Python name and is not indented.

No rule, link, `Placed`, `use`, `_atom_key`, `same_for_all`, `whether` or step reads a name: they see the statement
as it is without names. So a name cannot make a proof pass, and cannot stand for anything in another statement.

## One statement, one text, and what a goal pins

The text with names depends on the checked statement and on its names. The names are those that the statement was
built with, and the names of one atom that the code of its theorem gave before it. So an open goal and its proof
print one text when both make the same names, and a hint, a helper of a proof or another part never adds a name of
a sum or a product. A hint, a helper run before the statement, or an earlier part that names a root of the statement
does add that name: it is a name of one atom from the code before the statement. So in
`show(let("r", sqrt(x**2 + y**2)) > 0) and show(sqrt(x**2 + y**2) + x**2 > 0)` the second part prints `x**2 + r`,
and in the other order `x**2 + sqrt(x**2 + y**2)`. That changes what a part shows, and not what it says, which is
why a judge should compare texts without names.

**A judge that compares texts should compare them without names.** The text without
names, `in_words(replace(statement, lets=()))`, is byte for byte the text of today, so every goal pinned so far
stays valid. It is the checked statement exactly, with no fold on the path that decides what was proved, and an
answer need not make the goal's names, in the goal's order, to be taken. The text with names is what a page shows:
the checker's own lines for that statement. Comparing named texts is not unsound, as equal named texts mean equal
statements, but it is fragile: an answer that names one thing otherwise is refused, and each change to the fold is a
new pin.

## Measured sizes and times

One copy of the words of each open statement, as the checker prints it, before and after names that the program
gave to its roots, the ones over them, and its repeated sums and products. The programs with names are the programs
without, with `let` lines added and nothing else changed.

| Statement | Without names | With names | Names |
|---|---|---|---|
| A three-body statement: the periapse of the inner pair settles at a rate C over t | 63,702 B | 9,986 B | 20: three roots, five ones over, M, m, YV3, DD3, KE0, uu, qu, s2, reps, rA1-3 |
| A three-body statement: at zero energy, all three part, and every speed tends to 0 | 22,116 B | 8,165 B | 20: six roots, three ones over, M, T0, YV1-3, DD1-3, sp1-3 |
| A three-body statement: two bodies that travel again and again have a common bound | 22,338 B | 6,479 B | 19: six roots, three ones over, M, P, S12, S13, S23, T0, YV1-2, DD1-2 |

A consumer that stores two copies of a statement under a 24 KiB cap takes the first one with names, at 19,972 B,
and not without. The names there could not include `|rA - r A_inf|^2`, as `A_inf` is a number that a way of `goes`
says there is, which the words bind after the lines of the names; the claim is folded through `rA1`, `rA2`, `rA3`,
`M` and `m` instead. With names, the second checker takes 0.06 s of CPU on the first of them against 0.05 s without,
and 0.02 s on each of the others, as without (the best of three runs). Their printing spends at most 48,425 of the two
million of work that it may.

What a hostile file of names cost before the caps on work, and costs now (CPU seconds and peak memory, on one
machine):

| File of names | Before | Now |
|---|---|---|
| a product of two names under the cap, `(S**4)**2` / `(S**5)**2` with S of 10 terms | 1.0 s / 8.6 s | refused at once |
| 16 / 64 / 256 names of 12,870 terms (11 KB of names) | 1.8 s / 13 s / 161 s | refused at once |
| two names of 20,000 terms of about 300 atoms each (11 KB of names) | 8.6 s, 895 MB | refused at once, 43 MB |
| a claim of 700 terms of 300 atoms with 250 names of one long term (4.8 MB) | 24.8 s (1.4 s without) | 0.2 s, refused |
| the same with 160 names, which pass the caps on reading | | 0.7 s, refused by the print budget |
| `x**1000000` in a name (49 bytes) | 2.7 s | 0.0 s |
| a claim with `x**1000000`, with a name beside it | 7.5 s (2.6 s without) | 2.9 s (2.9 s without) |
| 256 names of 46 terms, each dividing a claim of 496 terms, or of 3,003 terms | | 0.7 s, or 1.1 s |
| a ladder of 20 roots, each the root of the two before it, with 100 names (1.5 KB of atoms) | 7.35 s (0.43 s without) | 0.60 s (0.49 s without) |
| a ladder of 22 roots with 256 names | 43.9 s (1.27 s without) | 1.12 s (1.26 s without) |

## What was decided against

- **Shown forms in the file**, written by the prover from the forms that the program wrote (the design). The prover
  writes a formula over a common denominator, so `rA - r Ai`, with `rA` over `m`, is written as `(T - r Ai m) / m`,
  which is not `rA - r Ai` as a polynomial but only where `m (1/m) = 1`. Most forms that a program writes would have
  had no exact shown form, and the text would have depended on how the prover carried them.
- **The printer names atoms by itself** (`{1}`, generated words): it changes every text that is printed now.
- **Names as atoms that the checker reads,** with a defining equation: every reader would have to know them.
- **Names from every `let` of a program,** or of a theorem's code. A name made for one part, or in a hint, would
  change the words of another part, and a program that `use`s the library would print names that the library gave.
  Only names of one atom come from the code before a statement, as nothing else can name a root that a law writes.
- **Names only from how the statement was built,** with none from earlier code: stricter, but then no root that the
  library writes could be named, and the first statement above would stay over a 24 KiB cap.
- **Printing every formula as the program wrote it,** as a tree: one meaning would have many texts.

## What is not done

- Names inside a proof: steps print nothing.
- Names in the words of the rules above that refuse them, and in a law's words.
- Names in statements about a motion followed in boxes (`reaches`, `periodic_orbit`): their atoms are numbered as
  the motion is followed, and no name is taken from what they say. The words print without names.
- The fold is not the shortest form: it divides by one name at a time, in a fixed order, so a formula that is a sum
  of squares of names may print expanded in part. It is always the formula exactly.
- A consumer whose renderer numbers the atoms again must leave the names out of what it pins and compares, as
  above, or number them again for what it shows. That change is the consumer's, and is not made here.
- **A known limit that is older than names.** The words print an atom in full at each place where it is, and so
  print an atom that others share once for each path to it. A ladder of roots, each the root of the two before it,
  prints 52 KB of words at 16 roots and 6.4 MB at 26, from 1.9 KB of atoms, in 6 s: the words grow as the paths do,
  about 2.6 times for each two roots. That is so with or without names, and names of the shared roots are what
  shorten it. A cap on the size of the words is for a change of its own.

## Consequences

A goal of three bodies prints in a third to a sixth of its size, and its lines can be read. Nothing that is printed
now changes. The words of a statement depend on the names that it was built with, and on the names of one atom that
the code before it gave, and on nothing else that is new.
