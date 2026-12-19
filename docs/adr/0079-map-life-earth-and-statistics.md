# 79. Map living systems, the Earth, and statistics

- **Status:** Accepted
- **Date:** 2026-12-19

## Context

The library contains chemistry and genetics, but its map leaves population biology, physiology,
ecology, climate, geology, and statistics outside. Problems that ask about epidemics, ecosystems,
weather, and inference therefore have no shared laws to build on. The map's prose describes gaps,
but the checker requires every mapped program to exist, so those proposals cannot be recorded beside
the defined programs.

## Decision

- Add `life`, `earth`, and `statistics` as areas in the map. The first planned programs cover
  populations and epidemics, measurable physiology and neuron models, planetary energy balance and
  greenhouse layers, oceans and rocks, estimation, tests, regression, and finite Bayesian updates.
- Give every proposal a planned row naming what it describes, what it claims, when it may hold, and
  which mapped theory it builds on. A planned row records intent and creates no law or guarantee.
- Keep claims about diagnosing, treating, or predicting the health of a person outside the library.
  Population and physiology laws describe specified models and measured groups. They do not infer
  an individual's health from a genome or a measurement.
- Keep the existing rules for sources, measured bounds, law ranges, and exact checking. Each future
  program must satisfy them when it is written.

## What was decided against

- Leaving the fields outside the map would keep the library's scope clear, but would leave every
  formalization in these areas to invent its own state and laws.
- Adding broad labels without planned rows would not tell later work what the first programs need
  or where their claims stop.
- A library that makes personal medical predictions would need evidence and validation beyond the
  formal laws mapped here, and could make uncertain associations look like individual diagnoses.

## Consequences

- [The planned-program map](../specs/world/gaps.md#planned-programs) lists proposed gaps and
  new first programs by layer. When a program is written, move its row to the main
  [world map](../specs/world.md). Library tests require the programs in the main tables to exist.
- Future life, Earth, and statistics programs need a row before implementation, sourced quantities,
  computed ranges where possible, and the same independent certificate checks as other laws.
- The scope stays at laws and models. It excludes clinical advice and personal health predictions.
