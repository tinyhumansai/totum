# 157. A field chosen after fields of the statement

- **Status:** Proposed. It is said, not shown: the maintainer decides if that pattern is taken.
- **Date:** 2026-12-29

## Context

A stated `same_for_all` may say that there is a field Z, made of its coordinates and a list of unknowns
([ADR 121](0121-fields-known-to-exist.md)). A field of the statement, such as a push D taken for true with
`everywhere`, prints after the line of what is chosen, so Z is the same for every D. Many claims need the other order:
"for every small push D there is a place Z(q) where the spring meets it", `k Z(q) - D(Z(q)) == 0`. A place chosen
before D is one place for every push, which is false: the push moves it. ADR 121 left it out: "A field cannot be made
of an earlier chosen number or of another field." The prover printed a Python name for such a list member.

## Decision

In a **stated** `same_for_all`, the list of a chosen field may hold fields of the statement:
`same_for_all([Z], of=[(Z, [k, eps, D])], show=...)`. No new word.

### The file and the reading

`chosen_fields` keeps its shape; a list may hold field names as strings, `["Z", [2, 3, "D"]]`. They are read apart,
into `Statement.fields_listed`, so every list of `fields_chosen` still holds atoms alone. The reader asks, in order:

```text
a field made of another field is said, not shown, so far
a field in a list is not a field here
a list names a field twice
a polynomial is made of no field, so far
a list holds a field that same_for_all chooses, so far: list what it is made of instead
```

The first is asked of a statement that is not open: a shown one never meets the rest. A number's list holds atoms
alone, as before ("a number is a plain unknown, and each that it is made of is a plain unknown or a whole number").

### What is asked of the statement inside

Only where some list holds a field (the gate):

1. **What is claimed.** A premise that names a chosen field may name the fields in the lists of the chosen fields it
   names, as ADR 121 lets it name their unknowns. A number that a motion defines in it may read those fields through
   its motion ([ADR 156](0156-numbers-a-motion-defines-in-what-is-claimed.md) item 2 widened to the union of the named
   lists). Any other field keeps its refusal, in the words of ADR 121 or ADR 156.
2. **Premises of the lists.** A premise taken for true that names a field of some list is a premise of the lists
   (`words._premises_of_the_lists`, one helper for the checks and both printers; its places are noted in
   `Statement.of_the_lists`). It names no field but those of the lists, and no unknown but what the lists hold and
   its own points:

   ```text
   a premise of a field that a chosen field is made of names what no list holds, so far: put it in the list
   ```

3. **Its example and value** are shown from what is given of the lists alone, their bounds and its `where`, by the
   proof of a claimed premise (`_about_the_lists`), and not from what is claimed of the numbers or from the rest.
   The example of each field of the lists is a polynomial in its coordinates and what the lists hold, so the proofs
   show such a field for every value of the lists:

   ```text
   the example of a field that a chosen field is made of is a polynomial in its coordinates and what the lists hold, so far
   ```
4. **No given names a field:**

   ```text
   a given names no field where a list holds one, so far: say it in a premise
   ```

5. **Under one choice** ([ADR 140](0140-several-claims-under-one-choice.md)) each claim has the same premises of the
   lists, compared by their atoms, points too:

   ```text
   each claim under one choice has the same premises of the lists
   ```

### The words

The line of each field of a list prints first (after the whole numbers), then the motions that define numbers, what
never changes, what is given of the lists, the premises of the lists, and then the line of what is chosen. Fields of
the list come first in "made of", by name, as "the field D", then the unknowns by atom:

```text
field D of (y) through order 2, defined at every point
k, eps never change
given: k > 0 and eps > 0
at every point y: eps**2 - D(y)**2 >= 0
there is a field Z of (q) through order 1, made of the field D, k, eps alone besides (q), defined at every point, with which at every point q: k * Z(q) - D(Z(q)) == 0, and all that follows is so
```

Under one choice they print once, above the line of what is chosen, and not again in any claim.

### The prover

`same_for_all` takes a `Field` in a field's own list (or in one list for fields alone), and asks what the checker asks,
in its words: shown, twice, polynomial, a chosen field, a given of a field (before `show` runs too), the premises of
the lists, claimed premises, and ADR 156's walk. A premise of the lists has its example met from the lists' givens
alone, and its proofs written so. A `Field` in a number's list: "a number's list holds no field, so far" (it printed a
Python name before).

## Why it cannot let a false claim be checked

It is only in an open statement, which no rule takes as a fact (ADR 74), and no rule reads `same_for_all` (ADR 110).
So the trust is in the words, which say: for every value of the lists that meets what is given of them, and every
field D of its line that meets the premises of the lists, there is Z, made of D and the list (two cases that agree on
them give one Z), with its claims, and then the rest.

- D is bound before "made of the field D" names it, and before any claim reads it (1).
- Every premise that names D and nothing chosen prints before the "there is" line (2), so it gates the choice; one
  that names more would print after it and claim Z's properties of every D, met or not, so it is refused.
- "For every D with P" is about some D: P's example is shown from what is given of the lists alone (3). From what
  is claimed of a number, it would lean on a claim that holds only if some D exists (review C-B1).
- A given prints by its unknowns, above or below the line of what is chosen, so a field in it could be named before
  its line (4).
- Under one choice the words print one set of premises of the lists (5).

ADR 122 refused a number's formula that reads a field, as "there is C, made of k alone, for every F" would print what
is not so. Here the list names D and D's lines print first, so the words say what is meant. A number still reads no
field.

## Work

A program that does not use it spends the same units (ADR 129): each new walk and charge is reached only where a list
holds a string, which every older file is refused for. With it: a term for each atom for the field lines, for each
formula of a premise for the split, for each given, and the premise keys under one choice.

## Tests

`tests/test_fields_chosen_after_fields.py`: the words (one push; two fields in any list order; a whole number and a
field; under one choice; a list with no field, as before; the page of choices), and each file changed by hand,
checked by the second checker alone, with its words:

| Way | Refused by |
|---|---|
| shown, one claim and under one choice | the reader |
| a chosen field, no field, a field twice, a polynomial's list | the reader |
| a number's list holds a field | the reader, as before |
| a claim names D, D in no list; names G, only D listed; names D through W made of k | 1 |
| a premise of D names an unknown or a field in no list | 2 |
| D's example misses its premise | the example check, as before |
| D's example names an unknown in no list (a bounded one, in the prover) | 3 |
| a prover that writes D's example or value from a claimed given, or from the rest | 3 |
| a given names D, with and without premises | 4 |
| claim 2 without D's premise, or with it at another point | 5 |
| a fixed point of a motion that holds D, one and two definitions down, D not listed | 1 (ADR 156's words) |

The prover's refusals in its words; `using` it is refused as before; a choice whose lists hold no field spends the
units of the base.

## What is not done

- **The shown half.** A witness that reads D (a polynomial in jets of D at Z's coordinates) needs `_check_field_choice`
  to take those jets, an order rule, an example made from D's, and claimed proofs that read D's premises. Nothing the
  claims need is such a witness.
- A number made of a field (ADR 110, 122), a chosen field made of another chosen field, a field in a polynomial's
  list, a premise of the lists that names something outside every list.
- The prover's check under one choice has no program that reaches it: a premise block cannot open inside `show`. It
  is kept to match the checker.
- A definition that holds a field of the rest still prints before that field's line, as before (review C-N1).

## Decided against

- **A separate statement key for list fields.** Two lists that could drift from the words, which print one.
- **Printing a premise of a list field after the "there is" line.** It would claim Z's properties of every D.
- **Sorting givens by their fields too.** Refusing a given of a field is shorter, and a premise says the same.
