---
description: What a specification in this folder holds, and a list of the pages that specify the language and its library.
---

# Specifications

A specification says what the system must do before implementation details take over. Write one for behavior
that changes a public API, crosses module boundaries, introduces a durable data format, or has real
operational constraints.

Use a short kebab-case filename such as `retry-policy.md`. A specification has these parts:

1. Status and owner: Draft, Accepted, Implemented, or Superseded.
2. Problem: the user or system need, without prescribing a solution.
3. Goals and non-goals: the exact boundary of the work.
4. Proposed behavior: public API, inputs, outputs, errors, and examples.
5. Invariants and constraints: properties every implementation must keep.
6. Acceptance criteria: externally observable pass or fail conditions.
7. Open questions: unresolved decisions that block acceptance.

A page that grows past about 250 lines becomes a short parent page with parts in a folder of the same name, as
`language.md` does with `language/`.

## The pages

- [`language.md`](language.md): the language, with its parts in `language/`.
- [`values.md`](values.md): the kinds of value that its words give back.
- [`tables.md`](tables.md): CSV tables with units, measurement bounds, and sources.
- [`networks.md`](networks.md): formal reactions, mass-action rates, and conserved combinations.
- [`command.md`](command.md): what the `totum` command does, its options, and how the Python in a program
  differs from Python elsewhere.
- [`world.md`](world.md): the map of what the library covers.
- [`ranges.md`](ranges.md): the ranges that its laws check, and the shortcuts that were compared with raw
  physics.
- [`records.md`](records.md): how a search keeps its guesses.
- [`sorry.md`](sorry.md): how to leave a step of a proof open.
- [`every-case.md`](every-case.md): how to prove something for every number at once.
- [`every-case-trust.md`](every-case-trust.md): what such a proof assumes, and what to trust in it.
- [`worlds.md`](worlds.md): how a world moves in time, with its rules.
- [`cases.md`](cases.md): how such a proof takes cases at an `if`.
- [`each-n.md`](each-n.md): how it uses what holds for each n.
- [`mechanisms.md`](mechanisms.md): how to describe a kind of reaction.
- [`sequences.md`](sequences.md): how to write DNA, RNA, and proteins, and how a genome file is read.
- [`growth.md`](growth.md): how to bound how far two nearby motions drift apart.
- [`integrals.md`](integrals.md): how a definite integral is taken from the fundamental theorem.
- [`angle-lift.md`](angle-lift.md): how a point that goes round the origin has an angle that moves with it.
- [`exp-log.md`](exp-log.md): how `exp` and `log` of an unknown are proved, and when a log is refused.
- [`finite-sets.md`](finite-sets.md): how the least and the greatest of finitely many numbers are shown.
- [`intervals.md`](intervals.md): how the mean value theorem and Taylor bounds are shown for a polynomial.
- [`series.md`](series.md): how to bound a sum of any length, and the tail of a power series, with `repeats`.
- [`flows.md`](flows.md): how one motion from an exact start is held in boxes, with its existence and
  uniqueness checked.
- [`first-hits.md`](first-hits.md): how to show that something first comes to zero, and by when.
- [`roots.md`](roots.md): how to show that a formula has exactly one root between two ends.
- [`vectors.md`](vectors.md): how a vector or a small matrix is written out as scalar formulas, so that every
  claim about one is an ordinary claim.
- [`linear-motions.md`](linear-motions.md) gives checked matrix exponentials and state formulas.
- [`geometry.md`](geometry.md): exact points, squared distances, cosines, and the crystallographic trace restriction in two and three dimensions.
- [`discovery.md`](discovery.md): how Totum looks for what a motion never changes, and for why something lasts.
- [`orbits.md`](orbits.md): how every motion from a box is followed in steps, with a bound on each error.
- [`rounds.md`](rounds.md): how a motion that is back where it began is shown to go round for ever.
- [`methods.md`](methods.md): how one method is shown to say how a motion ends, for every exact start, and to always stop.
- [`certificates.md`](certificates.md): how a proof is written down and checked by a program that shares no code
  with the prover.
- [Causal structure](../adr/0087-causal-structure.md) sets the scope of claims along light
  rays and in spherical symmetry.
