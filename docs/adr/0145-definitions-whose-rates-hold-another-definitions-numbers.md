# 145. Definitions whose rates hold another definition's numbers

- **Status:** Accepted
- **Date:** 2026-12-27

## Context

A motion that defines numbers ([ADR 119](0119-numbers-a-motion-defines.md)) had rates made of sums, products, roots,
one over, waves, e, logs, atan and erf of its own unknowns and arguments. Many numbers that physics defines are made
of another such number at each moment: the change of an averaged orbit over one revolution, whose rates are means over
the fast orbit through the current state; the one-period map of a pendulum whose length drifts at the mean of a fast
oscillator; the time a slow drift takes to reach a level, when its rate is the time a fast motion takes. Each is a
definition (the outer) whose rates hold numbers of another (the inner) at the outer's own state. ADR 137 left it out:
"another such number, as an argument, would need an argument of its own". This is that argument. The design note and
its review (`design-W5-N-definitions-inside-rates.md`, `W5-N-design-review.md`) are the source of this record.

## Decision

`follow(...)`'s rates and `until` may hold a number of a definition written before it, by its value, at arguments
made of plain unknowns alone:

```python
y, v, s, y1, v1 = (unknown(n) for n in ("y", "v", "s", "y1", "v1"))
top = follow(
    "top",
    [(y, v), (v, -1), (s, 1)],
    of=[y1, v1],
    start=[(y, y1), (v, v1), (s, 0)],
    clock=s,
    until=-v >= 0,
)
p, w, z, c, p1, w1 = (unknown(n) for n in ("p", "w", "z", "c", "p1", "w1"))
drift = follow(
    "drift",
    [(p, 0), (w, 0), (z, top.end(s)(p, w)), (c, 1)],
    of=[p1, w1],
    start=[(p, p1), (w, w1), (z, 0), (c, 0)],
    clock=c,
    at_time=1,
)
```

```text
motion top of (y1, v1): y changes at the rate v, v changes at the rate -1, s changes at the rate 1 (its clock); at first: y - y1 == 0 and v - v1 == 0 and s == 0; it ends at the first moment at which -v >= 0
top.y, top.v, top.s of (y1, v1) are y, v, s at that moment; each has a value only where -v is below 0 at the start, the motion goes on until that moment, and the rate of -v is above 0 then
motion drift of (p1, w1): p changes at the rate 0, w changes at the rate 0, z changes at the rate top.s(p, w), c changes at the rate 1 (its clock); at first: p - p1 == 0 and w - w1 == 0 and z == 0 and c == 0; it ends at the moment c is 1
drift.p, drift.w, drift.z, drift.c of (p1, w1) are p, w, z, c at that moment; each has a value only where 1 is above 0, and the motion goes on until that moment
```

No line is new. "The motion goes on until that moment" is what says that each inner number in its rates has a value
along the way: a motion obeys its rates only where they have a value ([ADR 137](0137-numbers-a-motion-defines-in-the-rates-of-goes.md)).
Each definition prints once, in the order of the list, so the inner before the outer. With `along`, the outer's
derivatives hold the inner's first derivatives at the same arguments: `dz changes at the rate dp * top.s(p, w) [jet
y1=1] + dw * top.s(p, w) [jet v1=1]`.

**What the second checker asks** (`follows._check_motion`, `follows._held_numbers`), of a number in the base rates or
`until` of definition number k:

1. **Earlier only.** It is of a definition before k in the list: "a definition holds only numbers of definitions
   before it, so far". So the definitions are a DAG by their order, and none holds itself at any depth.
2. **By value, of the motion itself.** It has no `by`, and is not of a derivative's unknown: "a definition holds a
   number of another by its value, of that motion itself, so far: a derivative, or the value of a derivative of its
   motion, needs a definition of order 2".
3. **Plain arguments.** Every atom reachable from its arguments is an unknown (so no pi, root, wave, whole number, jet
   or other such number): "in a definition, a number of another is at arguments made of plain unknowns alone, so far".
   By the closed rule of ADR 119 those are the outer's own unknowns and arguments.
4. **In `until`, in the rates too:** "a number of another motion in where a definition ends is in its rates too".
5. **The held walk.** The check of ADR 119 step 3 ("each atom that a derivative needs is in the rates or always has a
   value") holds each such number as a variable: it differentiates along each own unknown and argument with the
   numbers still, and along each number (`follows._held_change`). Their own derivatives need no atom.
6. **The derivatives in an argument.** Their rates are worked out by `_change` as before: the chain rule through the
   number by its first jets ([ADR 126](0126-numbers-a-motion-defines-in-claims.md), `_follow_change`), so the inner
   needs its tangents in each argument that moves. Such a jet, at the same definition, unknown, key and arguments as
   a number of the base rates, is taken in those rates. An outer without tangents, whose first derivative is said in
   an open statement ([ADR 155](0155-derivatives-in-the-start-said.md)), has no such rates, and its inner needs none.
7. **The key** (`follow_keys._Nested`) names such a number by its definition's key, as one shape, its unknown, its
   `by` and its arguments' shapes. So two outers alike but for the inner's rates have two keys. Each key is made once,
   right after its definition is checked, so that a later one can name it.
8. **Fresh.** The numbers in a definition's rates are at its own unknowns, and are not "another part of the
   statement". A claim that reaches those unknowns through such a number, and a number at them that no definition
   holds, are refused as before.
9. **No step at an outer's unknowns.** `ends`, `at_end` and `jet` refuse arguments that reach the unknowns of a
   definition that holds another's numbers: "a step is about a number at the unknowns of a motion that defines
   numbers, which only that motion's own rates speak of" (`follow_steps._ask_not_inside`).
10. **No question holds one.** A question about a motion refuses a definition that holds another's numbers: "in a
    question, a number of a definition whose rates hold another's numbers has no side no yet: the answer no needs its
    ends, which a lasts_for cannot give" (`motion_questions._ask_motion_question`).

The prover's `follow` takes such a number in its rates and `until`, and asks the rest by the checker's own
`_check_definition`, given the definition's place in its table, so it refuses in these words.

## Why it cannot let a false claim be checked

**Each number has a value on an open set, and is C^1 there.** By induction on the order of the list. The first
definition holds no other's number, so ADR 119 holds of it as it is. Take an outer whose inners N_j are C^1 on open
sets D_j. Its rates are f(x, a) = R(x, a, N_1(P_1(x, a)), ...), with each P_j a polynomial (rule 3). The set U where
every atom of f has a value is open, as each condition is. On U, df/dy = R_y + sum_j R_(n_j) (grad N_j . dP_j/dy):
R_y and R_(n_j) are what the held walk works out, and each atom they need is in the rates or always has a value
(rule 5), so they are continuous on U; grad N_j is continuous on D_j; dP_j/dy is a polynomial. So f is C^1 on U, and
so is `until` (rule 4). That is all ADR 119's argument asks: the motion from the start at A is the only one, it stays
in U while it obeys its rates, the end moment is C^1 by the implicit function theorem, and the flow is C^1 in its
start and arguments (Hartman, *Ordinary Differential Equations*, V.3.1). So the outer's numbers have a value exactly
on an open set and are C^1 there. At the boundary of D_j, N_j has no value, so the outer's motion ends before it gets
there, and the outer has no value where its path would touch it.

The walk never looks inside N_j or its arguments. That is why rules 2 and 3 are needed: a derivative's value at the
end, or a jet, is only continuous for a definition of order 1, and a root in an argument has no derivative where it
is of 0 (`top.s(p, sqrt(w^2 + p^2))` was taken by the walk without rule 3).

**The derivatives.** With `along`, the outer's tangents solve the variational equations of f (rule 6). Their rates
hold the inner's first jets, continuous where the inner has a value, so they go on as long as the motion does, and by
Hartman V.3.1 they are the derivatives of the flow; the `jet` step is the implicit-function derivative at the moving
end, as in ADR 119.

**Facts.** Nothing new gives a fact about such a number.

- `ends` for an outer cites a `lasts_for` with its rates, which takes no number that a motion defines. So no `ends`
  of an outer can be shown, so far, and the step says so in its own words: "a definition whose rates hold another's
  numbers has no `ends` yet: its `goes` would be a lasts_for with such a rate, which takes none".
- `at_end` and `jet` carry what they cite through `_carried`, which makes again only the kinds of `_OWN`. So a claim
  at the end that holds an inner number, and the jet fact of an unknown whose rate holds one, are refused: "it speaks
  of an atom of a kind that the motion does not take". A `jet` of the clock whose `until` reaches no such rate, and an
  `at_end` claim free of inner numbers, are taken; nothing needs either yet.
- `moving` gives an outer number in the rates of a motion a value at each moment, which is true.
- Rule 9 shuts the one door rule 8 opened: an inner number is in the list of atoms at the outer's bound unknowns, and
  a step about it there would be sound (no claim names those unknowns, so a fact there holds for every value of
  them), but nothing needs it, and refusing is the safe side.

**Readers.** `Placed` reads a number only as one of a definition with the same key; an inner number is at the outer's
own unknowns, which no substitution reaches, and the outer's key holds the inner's. ADR 126 rule 2 of `same_for_all`
refuses an outer number at a chosen number in a hypothesis, as any such number. Methods and `tells` refuse these
numbers in what they work out (ADR 126 rule 3). A question (rule 10) could take one in a way, as ADR 132 takes a
number that a motion defines there, but its side no would need the outer's `ends`: it could be answered yes and
never no, which ADR 137 decided against for a rate.

**Names.** A name ([ADR 136](0136-names-inside-a-definition.md)) whose formula holds an inner number and the outer's
unknowns prints in the outer's block: an inner number's members are bound by the outer's first line, and the inner's
block prints before it, so the scope rule, which reads what a name reaches, places it there. A name of the inner's own
unknowns stays in the inner's block.

**Work** ([ADR 129](0129-bounded-work-for-every-check.md)). Rule 1 reads the definitions in one pass; each key is made
once and enters an outer key as one interned shape. The held walk adds one `_change` pass a formula for each number it
holds, spent as any. The jets of rule 6 are matched through an index of the numbers, spent per match. A statement
with no such number spends exactly what it spent before: a chain in which each definition holds two numbers of the one
before costs the same at each level (`test_a_chain_of_definitions_is_read_in_work_linear_in_its_depth`).

## What was decided against

- **Asking the inner for tangents in every argument that moves**, so that `_change` could run the chain rule in the
  walk: C^1 is a fact of every definition, and the tangents would cost the time and words of a derivative block.
- **A cap on the depth.** The list bounds it, and the work is linear in it.
- **A definition that holds its own number**, a fixed point: its key would be infinite.
- **Letting `_carried` make an inner number again at the end** (`top.s(drift.p(a, b), drift.w(a, b))`): a number at
  arguments that are such numbers needs its own argument (where it has a value, and that it is the right one).
- **Facts at an outer's own unknowns** (rule 9): sound, but nothing needs them.

## What is not done

- An inner number in an outer's start or time; at arguments that are not plain unknowns; a jet or a derivative's value
  of one by value in the base rates (order 2).
- `ends` of an outer (a `lasts_for` with such a rate), so every proof of a claim about an outer's value; `at_end` and
  `jet` facts that hold an inner number; a question with an outer.
- Fields inside a definition: [ADR 146](0146-fields-inside-a-definition.md).

## Consequences

- `Definition` has `holds`, and `Statement` and `Run` have `nested`. `follows._check_definition` takes the place of
  the definition and gives back the numbers it holds. Every file taken before reads, prints and spends as before: on
  18 goals that use `follow`, 6 library programs and 4 spot checks, the proof files, the words and the work are byte
  for byte those of the commit before.
- `follows.py` was split first, along what it does: reading and checking (`follows.py`), what a number is as written
  (`follow_keys.py`), and the steps (`follow_steps.py`).
- `tests/test_definitions_inside_rates.py` holds the programs and every refusal.
