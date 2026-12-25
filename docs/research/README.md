# Research

Every serious attempt to turn chemistry, physics, or biology into something a machine can
execute, and what Totum should learn from each. This is a literature review, written to
be read before the next design decision, not a survey for its own sake.

The thesis the project is built on is in [`narrative.md`](narrative.md): a result that
cannot be executed is prose, so the laws of nature should be programs that a checker
accepts or rejects. Read that first, then
[`conclusions.md`](conclusions.md), which is what nine of the topics below agree on, where
they disagree, and the order the work should be done in. The topic folders are the
evidence behind it.

## Why this exists

Totum is young and the questions ahead are large: molecules as real structures rather
than ordered atom lists, organisms described from their DNA, disease followed as a
mechanism, and all of it checked quickly. Each of those has been attempted before, often
several times, usually by people who hit a wall worth knowing about in advance. These pages
record what was tried, what worked, where it stopped, and why.

## The topics

| Topic | What it covers |
| --- | --- |
| [`narrative.md`](narrative.md) | The thesis: executable science, and what Totum takes from it |
| [`conclusions.md`](conclusions.md) | What the reviews agree on, and a staged plan with the decisions it needs |
| [`molecules/`](molecules/README.md) | Describing molecules and reactions: SMILES, InChI, SELFIES, graphs, stereochemistry |
| [`synthesis/`](synthesis/README.md) | Making matter: XDL and the chemputer, lab protocol languages, retrosynthesis |
| [`reaction-networks/`](reaction-networks/README.md) | Chemistry as computation: CRN++, DNA computing, Kappa, rule-based modelling |
| [`flat-molecules/`](flat-molecules/README.md) | A search of our own: laws about the electron levels of flat molecules, with proofs by an AI that nobody else has checked, open claims, and what went wrong |
| [`invented-forces/`](invented-forces/README.md) | A search of our own: which made-up forces give two bodies a rhythm, with proofs by an AI that no mathematician has reviewed, open questions, and what went wrong |
| [`proof-search/`](proof-search/README.md) | A benchmark of our own: claims that the search for proofs refused or was slow on, with times before and after |
| [`quantum-chemistry/`](quantum-chemistry/README.md) | Computing chemistry from electrons: electronic structure, MD, learned potentials |
| [`physics/`](physics/README.md) | Physics as a language: Modelica, UFL, units type systems, simulation DSLs |
| [`quantum-computing/`](quantum-computing/README.md) | States, operators, measurement: QASM, Silq, verified quantum, exact amplitudes |
| [`biology/`](biology/README.md) | Sequence to cell to phenotype: SBOL, SBML, whole-cell models, disease maps |
| [Classic black hole and gravitational wave papers](gravity/papers.md) | The checked theorems, their premises, and the remaining gaps |
| [The tide of a far body on a close pair](gravity/far-body-tides.md) | A design note: the multipole laws of a far body's tide, its averaged form, what each is checked against, and where it stops |
| [`coverage/`](coverage/README.md) | What the library says against what is known: an audit, with the gaps in order |
| [`formal-science/`](formal-science/README.md) | Proving it: PhysLean, Lean and Isabelle physics, verified numerics |
| [`competitors/`](competitors/README.md) | Programs that discover things, how often they are right, and where Totum could: with a catalogue of 348 programs |
| [`compilation/`](compilation/README.md) | Staying fast while staying exact: caching, exact arithmetic, embedded-DSL design |

Each folder has a `README.md` that opens with its conclusions, compares the systems in a
table, treats the important ones in depth, and ends with `## What Totum should take`,
`## Open questions`, and `## Sources`. Longer material is split into sibling files and
linked from there.

## How to read it

- **The recommendations are proposals.** Syntax in a `What Totum should take` section is
  a sketch for discussion, not a feature. What the language actually accepts today is only
  in [`docs/specs/language.md`](../specs/language.md); what its library covers is only in
  [`docs/specs/world.md`](../specs/world.md).
- **Nothing here overrides a rule or an ADR.** Where a recommendation conflicts with one,
  the page says so. Changing a decision means writing a new ADR, as
  [`docs/adr/0001`](../adr/0001-record-architecture-decisions.md) requires.
- **Claims carry their evidence.** Dates, numbers, benchmarks, and capabilities are cited
  inline. A claim an author or vendor makes is reported as their claim, and the pages say
  what has been independently reproduced and what has not. Where a source could not be
  opened, or only an abstract was read, it says so.
- **Code samples** come from the source linked beside them, or are labelled as the page's
  own illustration.

## Keeping it useful

- One topic per folder, and one fact in one place: link rather than repeat.
- Keep every file at 500 lines or fewer, as [`docs/README.md`](../README.md) requires.
- A page that shaped a decision should be cited from the ADR that records it.
- Research goes stale. When a page's recommendation is implemented, superseded, or
  disproved, say so in the page rather than deleting the reasoning.
