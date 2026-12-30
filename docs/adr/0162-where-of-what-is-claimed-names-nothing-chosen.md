# 162. The `where` of what is claimed names nothing that is chosen

- **Status:** Accepted
- **Date:** 2026-12-29

## Context

[ADR 121](0121-fields-known-to-exist.md) lets `same_for_all` choose a field, and `claimed_everywhere(claims, at=[y],
where=[...])` claim of what it chooses that the claims hold at every point at which all of `where` holds. Each claim
is shown with the witnesses and formulas put in, at every point of `where`, from what is given of the lists alone.

`where` is taken for true of the points. Until now it could name a chosen number or field, and then the choice could
leave it no point. A spring that hardens, with the slope U'(y) = k y + 1, which is false at every point for U = 0:

```python
same_for_all(
    [(C, -1), (U, 0)],
    of=[k],
    show=lambda: claimed_everywhere(
        [partial(U(y), y) - k * y - 1 == 0], at=[y], where=[C - y**2 > 0], show=lambda: lasts(...)
    ),
)
```

With C = -1 no y has C - y^2 > 0, so the claim held for nothing. The prover showed it, and the second checker took
it and printed "there are a number C, made of k alone, and a field U ..., with which at every point y with
C - y**2 > 0: -k * y + U(y) [jet q=1] - 1 == 0, and all that follows is so". The words are true, but a reader takes
them to say that U has that slope on some band.

Totum already refuses a choice that would empty what is taken for true: what holds at every moment, at first, or at
an event names what moves too (ADR 110, ADR 121); a number that a motion defines, or a root, keeps a value whatever
is chosen ([ADR 126](0126-numbers-a-motion-defines-in-claims.md)); a moment assumed to come names nothing chosen
([ADR 133](0133-a-moment-that-is-assumed-to-come.md)). Nothing guarded the `where` of a claimed premise.

## Decision

The `where` of a premise that is claimed of what `same_for_all` chooses names no chosen number and no chosen field:
only its own points and what the lists of the chosen things that the premise names hold. The second checker refuses
any other in `_ask_premises_claimed`, shown or stated, by name:

> the `where` of what is claimed at every point names C, which is chosen: a choice could leave no point there, and
> the claim would say nothing. Name in `where` its points and what the lists hold alone

The prover asks the same of its own names in `claimed_everywhere`, before it writes a file, with the same words
(`fields_chosen._chosen_in_where`). A jet of a chosen field in `where`, also at a chosen number, names the field. A
chosen number that is named only in `where` is now refused by this rule; one named in a claim stays as it was.

The check is made only where a claimed premise has a `where`, so a program without one spends what it spent before
([ADR 129](0129-bounded-work-for-every-check.md)). One with a `where` pays one more look through its atoms.

## Why that is enough

Take values of the lists that meet what is given of them. With only the points and what the lists hold in it, the
set of points at which `where` holds is fixed by those values before anything is chosen, and the words print it as
it is. So the claim says of the chosen things what it holds on that set, and no choice can make the set smaller. If
the set is empty for some values of the lists, the statement says so in its words, as any claim does that holds
"at every point y with k - y**2 > 0" for a k that the lists allow.

The other parts of a claimed premise cannot empty it the same way:

- The claims are what is shown at each point, not taken for true: a choice that makes one false is refused by its
  proof.
- The points are unknowns that may be any number, in no other part of the statement (ADR 113), so none is a chosen
  number, which is in its own given.
- `where` is a polynomial in unknowns, whole numbers and jets (ADR 113), so it holds no bound and no template. A
  bound on partial derivatives of a chosen field may be claimed ([ADR 159](0159-a-bound-claimed-of-a-chosen-field.md)),
  but in what is claimed only: one moved into `where` is refused (the test J-F13 pins it).

## What was decided against

- **Only the plain case,** as for what is taken for true of a motion: refuse a part of `where` that names something
  chosen and no point. `C - y**2 > 0` names y, and empties `where` all the same.
- **A chosen thing in `where` where `where` is shown to have a point for every choice.** That needs a point for each
  value of the lists, given as formulas of them and of the chosen numbers, and a proof that `where` holds there. Such
  a point is often not a polynomial: the inverse distance 1/|q| of a chosen place q is a root. It is a new kind of
  proof with its checker part, and nothing in the library needs it yet.

## What is not done

- A goal that names a chosen number or field in `where` and keeps it non-empty by what it claims of the numbers is
  refused, though such a goal says what it means. It may be written at chosen numbers instead: the point chosen as
  numbers, what holds there claimed of them in `given`, and the field at them in the claims.
- **The example of a premise around the numbers.** Its proofs may take what is claimed of the numbers, as `taken`
  holds every given but the formulas (ADR 122). That is right while such a premise prints after the "there is" line,
  as it does: what is claimed holds there. A change that prints premises of the lists before that line has to prove
  their examples from what is given of the lists alone.

## Consequences

- `certificates/fields_chosen.py` asks it in `_ask_premises_claimed`, and `language/choices.py` in
  `_claimed_premise`, in the words of `_chosen_in_where`.
- No word, rule, atom or field of a file is new. Every statement that was taken before prints as before; one whose
  claimed `where` names a chosen number or field is refused.
- `tests/test_claimed_where.py` holds the spring on its band, the refusals of the prover, and the refusals of files
  changed by hand, shown and stated.
