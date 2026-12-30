# 155. Derivatives in the start, and first derivatives of defined numbers, said and not worked out

- **Status:** Proposed: the pattern "said, not shown" that it uses needs the maintainer's yes
- **Date:** 2026-12-29

## Context

[ADR 125](0125-higher-derivatives-in-the-start.md) lets `joined`, `tells` and `goes` carry derivatives of any order
in the start. The checker works out the rate of every block from the rates of the motion (its step 7) and asks the
written one to equal it, within 500,000 products of terms. For a ball in any potential V of three coordinates that
stops past order 7 ("derivatives in the start too large to check"), as the blocks' rates hold every jet of V up to
order j + K. A goal that only *says* what such a derivative is, and leaves its proof to later, still had to write and
check those rates.

A number that a motion defines ([ADR 119](0119-numbers-a-motion-defines.md)) has a first derivative in an argument
only with `along` tangents in it, at every order ([ADR 149](0149-derivatives-of-any-order-of-numbers-a-motion-defines.md),
review F4), as the step `jet` needs them. A definition that holds another's numbers then needs tangents of both
([ADR 145](0145-definitions-whose-rates-hold-another-definitions-numbers.md) rule 6), and their rates print in full:
a stated goal of a first derivative of such a number could be hundreds of kilobytes of words.

This record adds two forms that are **said, and not shown**, as ADR 149 did for derivatives of order 2 or more. The
trust is in the words: they print exactly the meaning, and the meaning exists. No step reads such a statement as
shown. Whether the project takes this pattern is the maintainer's decision.

## Decision

### Half S: derivatives in the start, said

`tangent(rates, along=..., direction=... | moving=..., said=True)`. The file writes `"said": true` in `in_start`,
with the moves and the blocks, and **no rate and no start of any block**; a block is not fixed. One form: `said` is
`true` or left out ("derivatives in the start that are said write said as true, and others leave it out").

- **Where.** Only in an open `goes` or `tells` ("derivatives in the start that are said, and not worked out, are only
  in a stated goes or tells, so far"). The prover's `tangent` takes it only in a stated `goes` or `tells`, and a
  tangent of a said tangent is said too.
- **Where a block stands.** Only in the `goal`, `always` or `so` of what a way of `goes`, or an ending of `tells`,
  says ("... is only in the goal, always or so of what a way or an ending says, so far"). Not in a claim at first,
  in what is given, at every moment, assumed or said of the past, a premise or its example, a number that a way
  chooses, nor a way's `by`, `first`, `when` or moments. Not in a rate ("the motion leans on a derivative in its
  start"). A block is a plain unknown with no bound.
- **What is asked** (`tangents._check_said_in_start`):
  1. ADR 125's shape (steps 1 to 5 but the starts, shared with the shown form in `_ask_shape`), with no block that
     has a rate or is fixed, and rates made of `_SAID_KINDS` and fields: sums, products, roots, one over, waves, e,
     logs, atan, erf, pi, whole numbers. No Gamma, even of what never changes: Gamma' has no derivative that the
     checker knows, so the walk of one order would not close (the refusal says "and no Gamma, so far").
  2. Each atom that the first derivative of each atom of the motion's rates asks for, along each unknown that moves
     and each moved number, is in those rates or has a value whatever is true (ADR 116's walk, one order).
  3. ADR 138's order for each derivative F^(i) of a field in the rates, at any depth, as written: |i| + K + 1 <= r
     where its arguments hold a tracked unknown or a moved number, |i| + K <= r where they hold only other unknowns
     that move, in the prover's words ("derivatives of order 2 in the start need field V of order 4, one more than
     its derivatives in their rates: declare it so"). The +1 is more than the meaning needs; it is kept so that a
     said goal takes the same fields as its shown form would.
  4. With a moved number, the moved start `x - S == 0` with S of what never changes and `_SAID_KINDS`, and each atom
     that S's first derivative in P asks for in the claims at first or with a value whatever is true.
  5. Each direction has a value at every start (`_ask_said_directions`, review W8 CodeRabbit): each atom of it is in
     what is given or in a claim at first, has a value wherever its parts do, or is one over, a root or a log of a
     formula that a given claim, word for word, says is not 0 or above 0 (`follows._VALUE_KINDS`). A worked form has
     this from its block start `w - d == 0` at first; a said one has no such start, and `1 / c` made inside
     `given(c != 0)` and used after it would define its blocks at c = 0, where they have no value ("a direction of
     derivatives in the start that are said has a value at every start: ..."). A direction of numbers alone spends
     nothing more. The prover counts the numbers of a direction among those the statement speaks of, as a block start
     names them in a worked form, so a number named only there is fixed.
- **The words.** The line of ADR 125 less its parenthesis: "a1, b1, a2, b2 change at the rates that make them the
  derivatives that the line after the start says". "At first" prints no block start, as there is none. The meaning
  line is ADR 125's, word for word. In the said form that line, "so, at each moment, these are derivatives at h = 0
  of ...", is what defines the blocks, their start included: nothing above it gives them a start or a rate. In a
  shown form it follows from the lines above it; here it is the definition. No marker is added (review answer 1): the open status already says "not shown",
  and a future proof that prints the same lines over a checked file can answer the goal by its words.
- **No comparison.** `rules_methods._moves_alike` refuses a said statement by name ("a motion whose derivatives in
  the start are said is matched with no other, so far"). Its callers are the sides of a split (`rules_goes._side`)
  and `goes_by` (`rules_methods._go_by`). A said block has no rate and no start, so a shown motion in which a1 is a
  fixed number would match an open one in which a1 is a derivative, and claim for every a1 what the open one says of
  the derivative. The prover asks the same in its `_side` and `goes_by`.

### Half A: a first derivative, said

In an open statement, `N [jet a=1]` of a number that a motion defines asks for no tangents in a. So does what a stated
`same_for_all` claims of a chosen field, as its statement inside is open
([ADR 156](0156-numbers-a-motion-defines-in-what-is-claimed.md)): `drift.x(Z(q), q) [jet x1=1]`, and its clause says
that it has a value there; a shown one refuses it as the motion is read, and the prover asks it first in what is
claimed. The one check of `follows._check_definitions` that asked for them is asked only of a statement that is
shown; its words are kept ("a derivative in an argument needs the derivatives of the motion in it: give them"). The
prover takes `flight.end(y, by=u1)` with no `along` anywhere. It refuses it in every claim that a proof is asked to
show, with `ends` in `using` or without, in its old words ("a derivative in u1 needs the derivatives of the motion in it: give
them in `along`, ..."): only `jet` gives a first derivative a value, from the tangents. `ends` gives facts only of the
first derivatives whose argument has tangents (`follows._jets`), and the writer of a jet's fact refuses one with none,
in the checker's words. A goal may so build its derivatives before its `stated` block, and a shown lemma that uses
`ends` at the same arguments is shown as before.

The argument of each such derivative is kept on `Definition.said_along`, beside `holds` and `fields`, set when the
definition is checked, and no part of the key. The words read it (`words._Owners`): the jet line moves that argument
after the definition's lines, so a name over a formula of it is refused as for one with tangents ([ADR
136](0136-names-inside-a-definition.md)). The prover writes names through the checker's words, so it refuses the same.

## Why it cannot let a false claim be checked

**Half S.** Let U be the states of the motion, with P near its value, at which every atom of its rates has a value.
Each kind of `_SAID_KINDS` is C^infinity where it has a value, but a root at 0, which step 2 keeps off 0 by asking
one over the root in the rates; and each atom that its derivatives of any order ask for is one that its first asks
for (ADR 149's closure: one over a root changes by -(1/r)^3 p'/2, one over p by -(1/p)^2 p', a wave by the other, e
by itself, one over 1 + p^2 by -(1/(1 + p^2))^2 2 p p'). A whole number and pi have no rate. A field's derivative
with |i| + K <= r is C^K at smooth arguments ([ADR 105](0105-fields-of-unknown-shape-and-first-order-parts.md), 138). So the rates are C^K
in the state and P on the open set U, and the moved start is C^K in P. A motion stays in U, and the flow from
xi(h) = S(p + h_P) + sum h_i d_i is C^K in h near 0 at each moment of the motion (Hartman, *Ordinary Differential
Equations*, V.4). So each block, which the words define as that derivative, has a value at each moment the motion
has, and is one number. Nothing of this needs the blocks' rates: in ADR 125 they are how a proof reasons about the
blocks, and a said statement has no proof. A test walks `_change` to order 6 over rates of every said kind, with whole
numbers, pi and fields, and finds no atom that order 1 does not ask for, and none of another kind.

**Half A.** Each number of a definition has a value exactly on an open set D and is C^1 there: the flow is C^1 (Hartman
V.3.1) and the end moment C^1 by the implicit function theorem (ADR 119), with an inner number held by its value
(ADR 145, by induction on the list), a field with |i| + 1 <= r per atom (ADR 146), order K by ADR 149, and a time
(`at_time`) whose derivatives in each argument are asked (`_check_motion`). None of these uses the tangents. So the
`[jet a=1]` line, "its derivative in its argument a, with the moment at which the motion ends moving too, and it has a
value wherever the number does", is true with none. The checker already relies on it for order-1 bounds of a defined
number in a stated template (`bounded_partials._ask_template`).

**The start and the time without tangents (review T-S2).** Without tangents, `follows._values_needed` leaves out the
atoms that the derivatives of the start and the time ask for, and the value line loses ", and in their derivatives in
the arguments with tangents,". Each such atom has a value wherever the start's or the time's own atoms do, for every
kind a definition takes: a root above 0 gives one over the root; log p with p above 0 gives one over p; one over p with
p not 0 gives one over p squared; one over 1 + p^2 has a value always; erf needs e to a power, which has one always;
a field's jet with |i| + 1 <= r is C^1. A root of 0 has no value in D ([ADR 126](0126-numbers-a-motion-defines-in-claims.md)),
so D is open. Tests: a swing that starts at the speed sqrt(1 + E^2), and one whose time is one over that root, each
with a first derivative in E and no tangents.

**Nothing reads either as shown.** A said statement is open, so every rule that cites one asks `not other.open`, or
reads only rates, fixed numbers and the start. Splits and `goes_by` refuse it by name. A link that cites a `tells`
takes only claims whose unknowns move or are fixed (`rules_joined._common_starting_claims`), and places only those: a
block is in neither. A file whose `joined` links a `tells` made said by hand is refused, "the endings share no claim
from the start", and a `lasts` whose step uses one, "only a claim about every number ... can be used at one moment". Questions, `over`, the past and events refuse any `in_start`; `same_for_all`
chooses only fixed numbers. A shown statement never holds a first derivative without tangents, and a key with
tangents never matches one without (`follow_keys._key`), which is a safe refusal of `use` across the two.

## Kind and field tests checked

`InStart.said` and `Definition.said_along` are new fields; no atom kind or atom field is added (`tests/test_waves.py`
is unchanged). The readers of `in_start`: `statement_reader` (only open goes or tells), `endings._ask_how_it_goes`
and `_ask_what_it_tells` (blocks allowed in ways' and endings' parts, which `_ask_said_placed` already narrowed),
`rules_methods._moves_alike` (refused), `motion_questions` (any `in_start` refused), `extremes`, `endings._ask_its_past`,
`events_in_goes` (any `in_start` refused), `same_for_all` (moved numbers, unchanged), `words._said`, the two words
functions (the said line), `prover/witness/in_start.py` (the said check). The readers of a definition's tangents:
`_Owners` (reads `said_along`), `_values_needed` (none without tangents, as before), `_follow_steps` (proofs only),
`follow_keys._key` (tangents, unchanged).

## Work ([ADR 129](0129-bounded-work-for-every-check.md))

Half S runs only under `"said"`, which no earlier file has (the reader refused the key). It spends `_TERM` for each
block and each move of each block before the shape is walked, and for each name the words join; the walk is of one
order, spent per atom; nothing grows with K but the blocks, so a ball said to order 12 (72 blocks) spends 28,944 units
and to order 2 (12 blocks) 23,006, where working it out was refused past order 7. Half A changes only a branch that
refused, after the same spend. `said_along` is empty, and spends nothing, for every earlier definition. The 212
programs of the wave-7 compare give the same words and the same units as before.

## What was decided against

- **Working the rates out in the checker from a file that omits them**: it brings back the budget.
- **A walk of K levels** in place of the closure: for a field of many arguments the jets explode, and the closure
  gives the same answer per atom.
- **A `said` key on definitions for Half A**: a tangent-less first jet in an open statement is already one form.
- **Refusing a said side only in `_side`**: `_go_by` compares by `_moves_alike` too.
- **Blocks in `throughout`**: sound in meaning, but no goal needs them, and they would widen what a side compares.

## What is not done

- Any fact about a said block or a tangent-less first derivative: no step gives either a value. A shown half needs a
  proof that prints the same words: for S, a flag that leaves out the parenthesis and the block starts over a checked
  file; for A, a definition whose tangents are checked and not printed, nor in its key.
- Said blocks in `throughout`, what `goes` assumes, a premise, `joined`, `lasts` or a question; Gamma in said rates; a
  field in a moved start (ADR 138); moments that move with the start; a said form of ADR 116's `tangent` field.
- A field whose arguments hold a root, as `V(sqrt(1 + x**2))`: the walk of one order asks the next jet to have a value
  whatever is true, and it has one only where the root does, so it is refused ("the rates may have no derivative where
  the motion goes: ..."), as the shown form of ADR 125 refuses it. Sound, and more than the meaning needs.
- The prover writes no definition whose start is a root of what may be 0, as `sqrt(2 * E)`: it asks the root's
  argument above 0 for every case. The lemma above covers it; only the prover's own rule stops it.
- A future shown half of A keeps tangents in its key, so `use` across the two forms is refused, while the words match.

## Consequences

- `InStart.said`, `Definition.said_along`; `tangents._check_said_in_start`, `_ask_shape`, `_ask_said_placed`,
  `_ask_said_fields`; the said line in `words`; the refusal in `rules_methods._moves_alike`.
- `tangent(..., said=True)` in the prover; `Follow.end(x, by=a)` with no `along`, refused in each claim a proof shows.
- `tests/test_derivatives_in_the_start_said.py` holds the programs, the closure walk, and every refusal.
