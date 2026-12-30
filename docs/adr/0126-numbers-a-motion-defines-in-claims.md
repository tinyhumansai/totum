# 126. Numbers that a motion defines, in what a motion says

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

[ADR 119](0119-numbers-a-motion-defines.md) gave claims about numbers the numbers that a motion defines, such as
`top.y(y1, v1)`, the height that a ball thrown up from (y1, v1) with no air reaches.
[ADR 120](0120-numbers-a-motion-defines-in-rates.md) put them in the rates of five rules, by their value. Everywhere
else they were refused: in what a motion says (its start, its claims, what holds at every moment), in `goes`,
`tells` and `same_for_all`. Two things were missing: how such a number changes along a motion, and an exact start
at which a claim with one holds. Physics says such things all the time: "the top that the ball would reach with no
air, from where it is now, never rises along its flight with air".

This record lets these numbers into what a motion says, part by part (Decision 1), differentiates them along a
motion by the chain rule (Decision 2), lets a start and a time have roots, one over something and logs (Decision 3),
writes means and changes over one turn as formulas of them (Decision 4), and opens `same_for_all`, `goes` and `tells`
(Decision 5). Fields inside a definition, and a number of the motion's own future that keeps its value without
derivatives, are left for later ("What is not done").

## Decision 1: where these numbers may be

One row for each rule. A part that is not named holds none (`follows._without_held`, `_ask_where_they_are`), and the
parts are read by their fields, so a formula that two parts share is still asked of in the one that holds none:

| Rule | May hold one | Refused |
| --- | --- | --- |
| `numbers` (`show`) | its claims | `given` |
| `lasts` | rates (by value); `start`, which is the start of `always`; the rest of `always`; `throughout` | `given`; `start` and `throughout` of a motion with events; events; `when`; a share; the level of an event |
| `happens`, `hits`, `eventually` | rates (by value); `throughout` | `given`; what counts down; the goal of `happens` and `eventually`; the start and goal of `hits` (its level and rise) |
| `joined` | rates (by value); `start`, `throughout`, `always`, `once` | `given`; `first`; `by`; a limit |
| `goes` | `start`, `throughout`, what each way and each assumption says | `given`; the rates; a way's `by` and `first`; a number of `some` or `for_each`; `either_fixed` |
| `tells` | what each ending says | `given`, `start`, the rates, an ending's `by` and `first`; all of the method |
| `same_for_all` | the statement inside, by its rule | a number's formula, a claimed given, a list |
| every other rule | nothing | everything |

Since [ADR 137](0137-numbers-a-motion-defines-in-the-rates-of-goes.md), the rates of `goes` may hold one too, by its
value, at arguments that are polynomials in plain unknowns, moving or fixed.

Also refused everywhere: the direction of a derivative in the start (`tangent`), and a derivative (`[jet ...]`) in a
rate. The parts refused are those that a rule reads beside its claims (what counts down, a level, a share, `when`),
or works out at an exact point (the witness of an event, which meets the start and what holds at every moment), and
the moments of `by` and `first`: each would need an argument of its own. Three more rules ride with the table:

1. **Nothing given speaks of one** (as before). The exact witness of what is given cannot work one out.
2. **In `same_for_all`, what is taken for true of the motion keeps a value whatever is chosen.** Its rates (a
   motion obeys them only where they have a value), `start`, `throughout` and what `goes` assumes (in `lasts` the
   claims that last are its start) are hypotheses about every motion. No atom of them that may have no value (a
   number that a motion defines, a root, one over something, a log, an integral) is made of a chosen number or a
   chosen field, at any depth (`same_for_all._ask_hypotheses_keep_a_value`). Else a goal "there is C with which
   every motion from a start with `x + climb.s(C) > 5` ..." is shown by choosing a C at which `climb.s` has no
   value: no start meets it, and any claim follows. In a rate the same holds of `z' = top.s(w, C)` at C = -1, and of
   `sqrt(C - 2)`, `1 / C` or `log(C - 2)` at C = 0, which ADR 110 alone took. A claim that is shown may read one,
   as its proof gives it its value. A moving unknown pinned to C by what holds at every moment (`y - C == 0` with y
   of rate 0), or a polynomial that a choice makes false, is not caught: that is ADR 110's known limit for any
   formula.

   **A root written as a square.** `abs(q)` is written as the root of `q**2`, which has a value wherever q has one,
   for every choice: a window that ends at a chosen moment, `max(1 - g, t - C) >= 0`, is written with it. So
   `_has_a_value` takes the root of what is written, exactly, as the square of a polynomial in atoms, wherever the
   atoms of q have a value. `polynomials._square_root` finds q as a root of a number is worked out digit by digit:
   each term of q from the first term of what is left, with no factoring and no search. Its work is bounded by
   what is written: what is left is kept from step to step; the first and last terms must be squares, and so must
   the values where every atom is 1, -1 or 2; no term of q is below the root of the last term; a root of more terms
   than the radicand, plus one, is not looked for; and q times q is asked again at the end. A forged root of 52
   terms cost the checker 23.9 s when the root found so far was squared again at each step, and costs it 0.05 s
   now. What these bounds refuse is no square, or a square with a longer root: the safe side.

   Each atom is asked once for a statement. `_has_a_value` works an atom out from the answers for the atoms that
   it is made of, which come before it in the list, with no call in a call, and the statement keeps the answers
   (`Statement.values`) for every rule that asks. So a DAG of roots of squares costs one `_square_root` for each
   root, and not one for each way down to it: 16 levels of `sqrt((D + E)^2)` and `sqrt((D - E)^2)` in the rates
   of a `same_for_all`, 3.3 KB, held this rule for 12 s, and are read at once. Where the check of derivatives in
   the start asks (ADR 125), the work of `_square_root` is spent from its budget. It reads the order of the terms
   from each monomial's own atoms, which takes time by the monomial's size, and not by the atoms of the formula.

   This is in `_has_a_value`, and not in this rule alone, because each of its callers means "has a value whatever
   is true" and asks for what a derivative needs apart: this rule; `either`'s claim and the strict claims of
   `lasts`, which need a value at every moment; the level of an event that has to happen, whose change asks for one
   over the root apart; `_check_motion`, `_check_tangents` and ADR 116's `_check_tangent`, which ask the same of one
   over the root, which has no value where q is 0; `lasts_for`'s box, which asks a root to be of what is above zero
   apart; and the prover's writer, which mirrors those. None of them reads it as "the root is smooth". A root of
   what is a square only otherwise, such as `sqrt(1 + C^2)`, or `1 / (1 + C^2)`, has a value for every C too, and
   is still refused: that is a limit (`docs/specs/language/limits.md`); such an atom could later have a `value`
   proof from what is given of the lists alone.

   **The prover asks the same.** It writes what it takes for true of the motion into a table, as the file will be
   written, and asks the second checker's own predicate (`same_for_all._losing_a_value`) of it, with the atoms of the
   numbers and the names of the fields that it chose. So the two refuse the same atoms of every kind: an integral,
   a complex Gamma, a root, one over something or a log of a chosen number in a rate.
3. **What has no motion at hand holds none, by name.** A method works out exact fractions, and its proofs take what
   they read whole (`rules_methods._Method.about`, a step's `fits`, `same_for_all._about_the_lists`, the proof of
   `either_fixed`). None of these runs has the definitions, but a rule that held only for that would break when one
   of them got them, so each refuses such a number by name in `starts`, `keeps`, `ask`, `go_on`, `move_on` and its
   time, `count`, `place`, `so_far`, the `some` of an ending or a way, the `for_each` of an assumption,
   `either_fixed`, and a `stays` or `arrives` that a step cites. A test pins that those runs have no definitions.

The joined that `_say` builds for each answer of `tells` and each way of `goes` now has `follows`, so `ends` can run
in its proofs. An answer from `later` takes `place` whole at its start, so `place` holds none: else such a number
would get a value there at arguments where it has none, and a cited claim about its end could then say anything.

## Decision 2: how such a number changes along a motion

`_change` gives F at arguments a_1 .. a_n the rate `sum_i J_i * (change of a_i)` over the slots whose formula moves,
where J_i is the number of the same definition, the same unknown, with `by = i`, at the same argument formulas as
polynomials (`formulas._follow_change`). F and each J_i used are in `needed`, so a proof that uses the rate gives
them a value, by `ends` and `jet` at the state. Refused, each with its own words:

- a derivative (`by` set) whose arguments move: "the change of a derivative of a number that a motion defines is a
  second derivative, and a definition has order 1, so far";
- a number of a tangent unknown whose arguments move: "a number of a derivative of a motion that defines numbers
  changes by a second derivative, and a definition has order 1, so far";
- no tangents along a moving slot: "... needs its derivative in each argument that moves: give the definition its
  derivatives along it";
- tangents, but no such atom at the same arguments: "... needs its derivative in each argument that moves, at the
  same arguments, among the atoms".

The jet is matched by its definition, key, unknown, `by` and arguments, as polynomials: `p (p - 1) / (p - 1)` is
not `p`, as the two are one only where p is not 1, and a derivative at other arguments is another number. Each
number carries the key that the reader gives it, also in the prover's writer, so the tangents that the change reads
are those of its own definition. A number of the motion's own future, which keeps its value along that motion, gets
no rate 0 here: it needs its derivatives like any other.

## Decision 3: starts and times with roots, one over, waves and logs

The start and the time of `at_time` may be made of `_OWN` atoms of the arguments. `ends` then has a twelfth part,
`values`: one fact for each atom of `follows._values_needed`, in atom order (inner ones first). That list is read
from what is written, and not from the derivatives alone: each root, one over something and log at any depth of
every unknown's start, tangents too, and of the time; and of what their derivatives in each argument with tangents
need. Each fact is compared with what the atom is of, with the arguments put in, as written: a root or a log needs
`>`, one over something `>` or `!=`; `_exists`'s table, which takes `>=` and `==` for a root, is not used, as a root
of 0 has a value and no derivative. So a tangent that starts at `(a - 1)/(a - 1)`, which is the derivative 1
wherever it has a value, needs `a - 1 != 0`, and a root of an exact 0 needs `0 > 0`. ADR 119 took only starts that
are polynomials; for the starts now read, `values` keeps the same hole shut. A start and a time with none keep ten
parts. The words add, before the rest of the value line: "each root and log in the start (and the time) (, and in
their derivatives in the arguments with tangents,) is of what is above 0, each one over something there of what is
not 0".

**The time.** With `timed`, `until` is the clock less the time as written, but the clock may be times what is 1
wherever the time has a value, and is made of nothing else: the prover writes a time with a division, such as
`k1 / (1 + k1^2)` or `erf(k1) + 2` (which is `2/sqrt(pi)` times erf's integral), as one fraction, so the clock comes
times `(1 + k1^2) / (1 + k1^2)`. The time is then the rest of `until`, less, and its words print it as written; the
rate of `until` along the motion is that factor, which is 1 at the arguments (`values`), so the moment is a crossing.
With erf the time prints `2 * erf_integral(k1) * (1 / (sqrt(pi))) + 2 * sqrt(pi) * (1 / (sqrt(pi)))`. It is not
tidied, as the words say what is written, and a tidier text could stand for two keys.

The time, and that factor, are made of the arguments alone, which are fixed along the motion. At A, `values` makes
each root and log they are made of strict, and each one over something not zero; then each atom that a derivative
of the time asks for (one over a root or over what a log is of, one over 1 + p^2, e to the -p^2, the other wave)
has a value at A as well, the time is smooth near A, t*(A) is C^1, and all of these atoms have a value at every
moment of the motion from A. So they are not asked to be in the rates, also where the derivative of a rate asks
for one, as `sqrt(k1) x` does with the time `sqrt(k1)`.

In the prover, a start or a time with such a formula is built where it has a value:
`follow(..., start=lambda: [...], at_time=lambda: sqrt(k1), where=[k1 > 0])`. Nothing rests on `where`; each
`ends` shows `values` at its own arguments. The writer puts in every atom that the checker's derivatives of the
rates, of `until` and (with tangents) of the starts ask for, with or without tangents, and gives each number the
key that the reader gives it. The prover takes no Gamma in a definition, as the checker takes none: it has poles.

## Decision 4: means, changes over one turn, the value at the first maximum

No new atom: each is a formula of numbers of one definition at the same arguments (a quadrature J and the clock s
for a mean J/s, an angle unknown for one turn, `until = -R' >= 0` for the first maximum), and the words print the
formula. A header that says "mean" is for its reviewers to hold to J/s of one definition; no checker can ask it.

## Decision 5: `same_for_all`, `goes` and `tells`

- `same_for_all` reads the definitions once, in the statement inside, as the rule inside is what they are for, and
  prints them first: they are closed, and read no number that is chosen. No unknown or argument of a definition is a
  number or in a list. The prover's book writes `follows` into `inner`.
- A way of `goes` and an ending of `tells` say what a `joined` says. `answers(..., using=[ends(...)])` gives each
  of their proofs what `ends` says at the state; `joined(..., using=[ends(...)])` does too.
- `either`'s claim with such a number needs its `value` proof, which runs with the definitions.

## The prover's guard: `meets`

A claim of `start`, `throughout` or an assumption with such a number has no exact case that the prover can work
out. So `lasts`, `joined` and `goes` take `example=` and `meets=[thm]`, where `thm` is a shown theorem about
numbers, with nothing given, whose claims are exactly those claims with the example's numbers put in;
`@theorem(example=..., meets=...)` takes it for a stated theorem. It is a guard against a theorem about no
motion, not a check of truth, and the second checker reads `thm` like any theorem.

## Why it cannot let a false claim through

Every way into `run.exist` implies that A is in D, the open set where the numbers have a value: `ends` shows it
(now with `values`), `use` reads a claim shown to have a value wherever its given holds, `moving` gives what the
rates have, and a claim is taken whole only at a moment at which it is so. The proofs whose conclusion is about
exact numbers alone read no claim with such a number (rule 3). Each motion rule argues from one moment to the next,
and near a moment at which F has a value it is C^1 in time (D open, F C^1, the state C^1), so a claim with F behaves
as one with a root of what is above zero. Decision 2 is the chain rule: d/dt F(a(t)) = sum_i dF/da_i (a(t)) a_i'(t),
and ADR 119's `jet` facts are dF/da_i with the end moving (Hartman V.3.1 and the implicit function theorem); J_i has
a value wherever F does. A follow atom is read across statements only by its key, also in a way's links and its
sides.

## What was decided against

- **Comparing a jet with F's arguments by `run.same`**, which is equal where both have a value: `p (p - 1)/(p - 1)`
  would then stand for `p`, also at p = 1.
- **Listing `values` from the derivatives alone**: a tangent's start `(a - 1)/(a - 1)` is the derivative 1 wherever
  it has a value, and needs no fact then; written, it needs `a - 1 != 0`.
- **A root of what is not below zero** as giving a value: `sqrt(a)` at a = 0 has a value and no derivative, so the
  set where the numbers have a value would not be open.
- **Taking every root, one over something or log in a hypothesis as safe** when it has a value for most choices: a
  solver chooses, so one bad choice is enough. Only a root written as a square is taken, as no choice can take its
  value away.
- **A tidier print of a time** with a factor that is 1: the words print what is written.

## What is not done

- A number of the motion's own future that keeps its value along that motion without derivatives (it would save
  n^2 tangent unknowns); fields inside a definition, such as the mean of an arbitrary field over one turn;
  derivatives of order 2; such numbers in a premise at every point (in what a stated `same_for_all` claims of a
  chosen field: [ADR 156](0156-numbers-a-motion-defines-in-what-is-claimed.md)).
- These numbers in a `lasts` with events, in `first`, `by`, counts, levels, rises, shares, `when`, the goal of
  `happens`, `either_fixed`, `given`, and a number's formula. The goal of `happens` would be sound, as its proofs
  take the goal's other side only once it has a value, and waits for a prover path. A question about a motion
  ([ADR 132](0132-questions-about-how-a-motion-goes.md)) takes them in the ways and assumptions of what it asks,
  and in nothing that it is given, at first or at every moment.
- `sqrt(1 + C^2)` and `1 / (1 + C^2)` of a chosen number in a hypothesis have a value for every C, and are still
  refused (Decision 1, rule 2).
- In the prover: a root of an argument with no sign at module level needs `where=`, for a start or a time; a rate
  of a definition that divides by its unknowns, or takes a root of them, cannot be built at module level
  (`division by x^2 + v^2, which could be zero`), and is given as a function, built under `where`, since
  [ADR 134](0134-definitions-whose-rates-divide.md); the strict claims of `lasts` with such a number have no `ends`
  in their search yet (a written proof checks); the prover's mirror of ADR 116's tangent check refused a root
  written as a square in a tangent rate that the motion's rates lack, which the second checker now takes: since
  ADR 134, `follow` asks the checker's own rule of a definition instead, and the mirror is asked only of a
  derivative in the start (the safe side); `either` with such a claim has no prover path, so it is tested only by
  its refusal; `go_on`, `move_on` and a cited `stays` or `arrives` are refused by name with no test of their own,
  as forging a method that moves on is not cheap.

## What can now be said

None of these is shown by this record; it lets them be said, and checked once a proof is written.

- **A claim of a motion about a number that another motion defines at the state, as the state moves.** With air, the
  top that a ball would reach with no air, from where it is, never rises: `H - top.y(p, w) >= 0` lasts along
  `p' = w, w' = -c w^2 - 1`, by the chain rule with `top`'s derivatives at the state.
- **A start or a time made of roots, fractions, waves or logs of the arguments.** A drift that ends when its clock
  is `sqrt(k1)`, with the derivative in k1 of how far it goes; a motion that ends at `k1 / (1 + k1^2)`; the bottom
  of a swing of energy E, which starts at the speed `sqrt(2 E)`.
- **A mean over one period, or a change over one turn, of a motion through the state.** The mean kinetic energy over
  one period of an oscillator through the state, as `K / s` of one definition whose clock s and quadrature
  `K' = v^2 / 2` run from 0. The second checker also takes rates that divide by the state, such as those of a
  Kepler motion, or the rate of the angle of an anharmonic orbit; a program builds those since
  [ADR 134](0134-definitions-whose-rates-divide.md).
- **What a way of `goes` or an ending of `tells` says of such a number.** A ball with air stays below its no-air
  top for the rest of its life; a method tells that the time to the top of a free ball from the start is its speed
  there.
- **Constants the same for all, beside such a number.** There is a C, the same for all, with which the time to the
  top is at most `C w`; a constant made of the stiffness alone in a bound on a mean over one period.
- **A window that ends at a chosen moment**, written with `abs`: `max(1 - g, t - C) >= 0` in what holds at every
  moment, inside `same_for_all`.

What still cannot be said: such a number in a premise at every point (an averaged energy in what holds at every
point); a field inside a definition; a fixed point of a return map, or a map's derivatives of high order. (A stated
fixed point of a map at a chosen field: [ADR 156](0156-numbers-a-motion-defines-in-what-is-claimed.md).)

## Consequences

- `goes` and `tells` statements have `follows`; `ends` has an optional twelfth part, `values`.
- The prover's `follow` takes `where=` and a start or a time as a function; `lasts`, `joined`, `goes` and `theorem`
  take `meets=`; `joined` and `answers` take `ends(...)` in `using`.
- Every statement without these prints as before.
