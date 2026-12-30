# 156. Numbers that a motion defines in what is claimed of a chosen field

- **Status:** Proposed. It is said, not shown: the maintainer decides if that pattern is taken. Part D2 widens ADR
  153's part 2, which is proposed too (see "What rests on ADR 153 part 2").
- **Date:** 2026-12-29

## Context

A stated `same_for_all` may say that there is a field, and claim of it what holds at every point
([ADR 121](0121-fields-known-to-exist.md)). A number that a motion defines
([ADR 119](0119-numbers-a-motion-defines.md)) was refused there, by the prover and the second checker:

```text
what is claimed at every point names drift.x(F(q), q), which is not in the list of what it is claimed of, nor one of its points
a premise at every point is a polynomial in unknowns, whole numbers and fields, with e to a power or a log of fixed numbers alone
```

So a fixed point of a one-unit map, `drift.x(Z(q), q) == Z(q)`, could not be said of a chosen place Z(q), nor the
inverse of a map, `W(drift.x(p, q), q) == p`. The same number at a chosen field's value already states in a way of a
stated `goes` ([ADR 126](0126-numbers-a-motion-defines-in-claims.md), Decision 1), at formulas, at moving formulas,
at another such number, and as a first derivative there. Those are unchanged.

A stated `show` of such a number at an argument that holds a field, `show(top.y(F(a), b) - F(a) >= 0)`, was taken by
the second checker but refused by the prover at its example: "cannot substitute into field applications".

## Decision

No new word, rule, step, atom kind or file field. One new record on a checked statement, `Statement.valued`.

### D1: the checker

1. **Where.** In the claims (not `where`) of a premise that a **stated** `same_for_all` claims of what it chooses,
   a number that a motion defines may stand, with or without a derivative, at arguments made of the points, the
   chosen fields' jets, the numbers of the lists, and other such numbers. So may a chosen field at arguments that hold
   such a number, `W(drift.x(p, q), q)`. Around and inside them the premise is a polynomial: no root, one over, wave,
   e to a power or log (`claimed_values._ask_valued_shape`):

   ```text
   a number that a motion defines, in what is claimed at every point, is in a polynomial at arguments made of the points, the fields, the lists and other such numbers, so far: no root, one over, wave, e to a power or log around it or inside it
   ```

   `_check_premises` gets `stated=True` from `same_for_all._check_open_claim` alone, under one choice for each claim;
   every other caller, and a premise that is taken for true, keeps the words above.
2. **No field through a motion.** A claimed premise, of a field or of a number alone, reads no field through the
   motion of a number in it, at any depth (`claimed_values._field_through`). The walk starts from every such number
   that the premise reaches, also inside another's arguments, and goes to each definition whose numbers the base
   rates or `until` of one met hold, each once, charged. A field's line prints after the line of what is chosen, so
   the words would say that what is chosen is the same for every such field. Chosen fields are never held by a
   definition, so until fields are chosen after fields, this is any field. The words name the first field by name,
   with the first motion by name that holds it, so they do not depend on the order of the list:

   ```text
   what is claimed of what same_for_all chooses reads field D through motion push: a field that a motion holds is not read there, so far
   ```

3. **Its value is claimed.** `premises._check_defined` asks every atom of a premise's claims to have a value, so that
   "at every point" is not said of nothing. Of such a premise it leaves out the numbers that a motion defines and the
   jets of fields at them, and nothing else: a log beside them, or inside a jet beside them, is asked as before.
4. **Said, not shown.** In a shown `same_for_all` it is refused, as no step gives such a number a value at a witness
   (`ends` takes no field, ADR 145, 146). Item 2 is asked first (`_ask_premises_claimed`):

   ```text
   a number that a motion defines, in what is claimed of what same_for_all chooses, is said, not shown, so far
   ```

5. **The words.** `premises._ask_shape` notes, on the statement inside, each such premise with those atoms
   (`Statement.valued`). The words read the note, and print the numbers, once each in atom order, before the claims:

   ```text
   there is a field Z of (q) through order 3, made of (q) alone, defined at every point, with which at every point q: drift.x(Z(q), q) and drift.x(Z(q), q) [jet x1=1] have a value, and -Z(q) + drift.x(Z(q), q) == 0 and -drift.x(Z(q), q) [jet x1=1]**2 + 1 > 0, and all that follows is so
   ```

   A premise with no such number prints as before.

**The convention.** A comparison with a number that has no value is not so. ADR 126's ways and claims read it so;
this ADR states it as a rule. So a field at which the number has no value meets no such claim, and a solver cannot
win by choosing one. The clause says it in the words, so the line stands on its own, and it is exactly what item 3
does not show.

### D2: the prover

A claim that holds a number that a motion defines at an argument that holds a field, at any depth, joins ADR 152's
claims that no theorem of `meets` can serve (`prover/core/given._at_a_field`): no case puts numbers into a field's
value there, and `ends` takes no field. A stated `show` of one needs no checked instance. A formula argument with no
field keeps its instance and its `meets`. The prover asks of `claimed_everywhere` what items 1, 2 and 4 ask, in the
checker's words and order (`prover/core/claimed_values.py`): one over such a number, a root or a wave of it, and a
root or e to a power inside it all get item 1's words. Two refusals keep their older words, as the checker's come
first there too: a plain unknown outside the lists, also inside such a number, is named ("what is claimed at every
point names drift.x(Z(q), b), ..."), where the checker says its words of the lists; and e to a power or a log of
one gets the words of a power in a premise. Its proof that a claimed premise has a value leaves out what item 3
leaves out.

## Why it cannot let a false claim be checked

- It is only in an open statement, whose inner is open and has no proof. A shown one is refused (item 4). No rule
  takes an open statement as a fact: what cites one rests on it (ADR 74), and `use` takes no statement with
  premises.
- A claimed premise is part of what is said to be there, not a hypothesis. A premise that names nothing chosen is a
  hypothesis and keeps its refusal.
- It is not vacuous (the convention): the premise says that the number has a value at each point.
- The words print each definition whole, before the line of what is chosen (ADR 126, Decision 5), and the number at
  its arguments as written. Item 2 keeps the order of "there is" and "for every" true.

## What rests on ADR 153 part 2

ADR 153 part 2 (b46071e65, merged with wave 7, #1058, and still proposed) skips, under premises at every point, a
goal that no case can work out, and checks the rest of the example. D2 adds a kind of such goal, so it widens part 2
too. If part 2 is dropped:

- D1 is unchanged.
- D2 without premises stands without part 2: a stated claim at a field's value with no premise and no example needs
  no instance, by ADR 152's path, which part 2 does not touch.
- Under premises, D2's goals (a claim or a bound at a field's value) are refused at the example again. The tests
  that need part 2 say so by name (`test_under_a_premise_rests_on_the_example_rule_of_b_prime`).

## Work

A program that does not use it spends the same units (ADR 129): the numbers are looked for only in what a stated
`same_for_all` claims, among the atoms that `_ask_shape` already reached; the walk of item 2 reuses the reach of
`_ask_premises_claimed`, and runs only where a premise holds such a number; the words read the note. With it:
10 for each such number and each jet at one, the walks of their arguments, and 10 for each definition met.

## Tests

`tests/test_defined_numbers_at_field_arguments.py`: the words of each form (a cycle with its stretch, where it holds,
a field at the number, a nested definition, under one choice), with the second checker run by itself; and each file
changed by hand, checked by the second checker alone, with its words:

| Way | Refused by |
|---|---|
| in a shown `same_for_all` | item 4 |
| shown, and reading a field through a motion | item 2, asked first |
| a field through a motion; claimed of a number alone; one motion down; inside another's arguments | item 2 |
| in a premise that names nothing chosen | the shape of a premise, as before |
| at a number not in the list; a chosen number inside it | ADR 121, ADR 110, as before |
| one over it, a root of it, a wave of it, a root inside it | item 1 |
| item 2 in the second claim under one choice; item 4 in a shown choice's claim | items 2 and 4, in each claim |
| in `where` | ADR 162: it names the chosen field, so it is refused in ADR 162's words, first |
| a log beside it; a field at a log beside it | item 3 skips nothing else |
| a field at it and a log | item 1 |
| a first derivative without tangents, in a shown `same_for_all` | ADR 155, as the motion is read: before item 4 |
| a second derivative of a motion of order 1 | as before |
| in a bound's template claimed of what is chosen (ADR 159), at Z, Z at it, a first derivative with or without tangents | ADR 147's class P at every point, as the atom is read |
| as the size of a bound claimed of what is chosen (ADR 159), and its first derivative with no tangents | taken: the size is outside the template, a part of what is claimed; shown, item 4 or the tangents |

D2: a claim and a bound at a field with no instance; the orders of a bound's atoms at the boundary (F and the motion
of order 3 taken through order 3, each of order 2 refused, also in a file changed by hand); under a premise (part 2);
and a formula argument with no field still needs its instance, and `meets` at the example given. Five ways that stated before are pinned.

**With ADR 155 (Half A).** A claimed premise is in the open statement inside a stated `same_for_all`, so a first
derivative there, as `drift.x(Z(q), q) [jet x1=1]`, asks for no tangents: the number is C^1 wherever it has a value
without them, the jet line says so, and the clause of item 5 says that it has a value at Z(q), word for word as with
tangents; only the lines of the tangents are gone. A name over a formula of x1 is refused, as the jet line moves x1
(`Definition.said_along`), also when only a later claim under one choice holds the derivative. In a shown
`same_for_all` the statement inside is not open, so the checker refuses the missing tangents as it reads the
motion, before item 4; the prover asks them first in what is claimed (`_ask_tangents_when_shown`), in its words for
them ("... give them in `along`, ...").

**With ADR 159.** The size of a bound claimed of a chosen field is outside its template: it is a part of what is
claimed, so a stated `same_for_all` may hold such a number there, as `bound=drift.end(x)(Z(q), q)**2 + 1`, or its
first derivative with no tangents. The clause says that it has a value at each point, and the bound's sentence that
the partials are not above it: "drift.x(Z(q), q) has a value, and Z(q) and each of its partial derivatives in q
through order 1 has a value, not above drift.x(Z(q), q)**2 + 1 and not below -drift.x(Z(q), q)**2 - 1". Shown, item
4 refuses it, or the tangents first. In the template it is refused, as every template at every point is a polynomial
in its slots and in jets at polynomials of them.

## What is not done

- Such numbers in a premise taken for true (ADR 113), in `where`, in a `goes` start, or with a root, one over, wave
  or log around or inside them.
- In a shown `same_for_all`: it needs a value at a witness's values, and `ends` takes no field.
- A field that a motion holds, read by what is claimed: that needs fields chosen after fields, whose line prints
  first.
- Such a number in the template of a bound claimed of what is chosen ([ADR 159](0159-a-bound-claimed-of-a-chosen-field.md)):
  a bound at every point is of a polynomial in its slots and in jets at polynomials of them, so both checkers refuse
  it as the atom is read, before item 1.
- An argument of a definition as a point of a claimed premise, `drift.x(Z(q), q) - Z(x1) == 0` at (q, x1), binds x1
  twice in the words: "motion drift of (x1, w1)" and "at every point (q, x1)". The definition is closed, so the
  meaning is one; this is older than W8-D (ADR 150's check of it is for claims about numbers alone).
- `Definition.fields` holds the fields of the base rates, `until` and the start, not of the tangent rates. A field in
  a tangent rate alone is in a term that is 0 wherever it has a value, as `_check_tangents` pins each tangent rate to
  the change of the base rates, so no number reads it, and item 2 needs it not; only the printed motion names it.

## Decided against

- **Reading "no value" as "no claim".** A solver would meet the premise by choosing a field at which the number has
  no value.
- **A new atom kind for a number at a field.** The number's atom already holds any formula as an argument, and every
  reader keys it by its whole definition.
- **The convention alone, with no clause.** Shorter, but the reader must know a rule that the line does not show.
- **Words that name the first definition in the list.** They would change with the order of the list.

## Consequences

- A fixed point, an inverse, or an equation of a map at a chosen field's value can be stated, and its words say that
  the map has a value there.
- [ADR 126](0126-numbers-a-motion-defines-in-claims.md)'s "such numbers in a premise at every point" is now taken in
  what a stated `same_for_all` claims.
