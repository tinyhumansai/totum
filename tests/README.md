# tests

One file per area. Tests are deterministic and offline.

| File | Covers |
| --- | --- |
| `test_amplitudes.py` | Complex quantum amplitudes: arithmetic, phases, comparison. |
| `test_astronomy.py` | Planets, tides, stars and how they burn, distances, dead stars, and black holes, on cases that the library does not try itself. |
| `test_balls.py` | The bounds of inexact arithmetic, checked against exact fractions. |
| `test_biochemistry.py` | What the programs on metabolites, pathways, and their energy refuse, and sums beyond their theorems. |
| `test_bonding.py` | Drawing molecules with bonds, and telling them apart. |
| `test_checker.py` | Checking programs: problems found, examples, `@main`, exactness rewriting. |
| `test_chemistry.py` | Building molecules, mixtures, and reactions out of variables. |
| `test_error_bounds.py` | How quantities that are not exact combine, compare, and print. |
| `test_experiments.py` | What the raw sums in the experiments must get right beyond the cases that the programs show. |
| `test_events.py` | Motion with events, such as a ball that bounces: what lasts through flights and jumps, and what is refused. |
| `test_evidence.py` | What passing claims rest on, and when agreement is too weak to count. |
| `test_finite_sets.py` | The least and greatest of finitely many numbers: what is shown, what is refused, forged proof files, and random claims against the true least. |
| `test_functions.py` | Roots, exponentials, logarithms, and waves, against published digits. |
| `test_genetics.py` | What the programs on genes, proteins, DNA melting, and changes of one base refuse, and cases beyond their theorems. |
| `test_graphs.py` | Telling graphs apart, where symmetry or size makes it hard. |
| `test_language.py` | The vocabulary of the language: elements, units, theorems, laws. |
| `test_laws_once_in_part.py` | Pascal, Gay-Lussac's volumes, Joule, and Beer and Lambert: cases that the library does not try itself, and what is refused. |
| `test_library.py` | `use`, and that the whole library of laws in `src/lib/` checks. |
| `test_library_edges.py` | Library programs at the edges of their range: bounds that must hold, and where they stop. |
| `test_limits.py` | Where something settles: what is shown of a limit, and what `joined` and the second checker refuse. |
| `test_many_particles.py` | What the programs on many particles, spins, light, and real qubits refuse, and that estimates carry no bound. |
| `test_molecules.py` | Common molecules that need no definition. |
| `test_moving_results.py` | What the programs on errors and lost interference refuse. |
| `test_named_laws.py` | Laws named after people: cases that their programs do not try, and what they refuse. |
| `test_notation.py` | Reading SMILES and InChI, and writing SMILES. |
| `test_derivatives_in_the_start.py` | `tangent` of the first order (ADR 116): what `joined`, `tells` and `goes` say of it, and files changed by hand that the second checker refuses. |
| `test_higher_derivatives_in_the_start.py` | Derivatives of any order, along several directions and in moved numbers (ADR 125): their words, and what is refused, by the prover and by the second checker. |
| `test_reference_time.py` | Limits in seconds, which hold on a slow machine and still stop a check that runs away. |
| `test_work_of_derivatives_in_the_start.py` | That the second checker's work for derivatives in the start is bounded: files that would hold it for minutes are refused, or taken, in seconds. |
| `test_density.py` | Molecules from the density of their electrons: against PySCF, where bonds are refused, and what wrong input says. |
| `test_dynamics.py` | What the programs on states that change in time refuse, and the bounds that they promise. |
| `test_exactness.py` | Integer-only arithmetic helpers: exact products and sums, and refusal of floats or numeric fallbacks. |
| `test_precision.py` | Keeping more digits than usual, and bounds that stay true when numbers of both kinds meet. |
| `test_proof_search.py` | The search for proofs: signs, what is not zero or equal, squares of sums, single cases read from what is given, and the exact linear programs. Random claims against exact fractions. |
| `test_prover.py` | Claims about every case: what is proved, and above all what has to be refused. |
| `test_branches.py` | Taking cases at an `if` on unknowns: each path is shown, one claim on every path is joined, and what cannot be run again is refused. |
| `test_choices_stay_inside.py` | A claim that chose by what is given in it, or by a side it took, and changed something outside itself, is refused; caches forget. |
| `test_quantum.py` | What the quantum programs refuse, rather than answer wrongly. |
| `test_quantum_computing.py` | What sending, searching, tables of checks, and codes refuse. Random circuits and measurements against plain lists of complex numbers, which share no code with them. |
| `test_qubits.py` | What the programs on qubits and mixed states refuse, and drawing from them. |
| `test_records.py` | Guesses of a search, the questions that judge them, and the record of their fate. |
| `test_reductions.py` | Formulas that stand in for raw physics, and how they are held against it. |
| `test_sequences.py` | DNA, RNA, and proteins as letters; FASTA files; and genome files, what they refuse, and that no message shows a genotype. |
| `test_sos.py` | Supplied exact sums of polynomial squares: replayed proofs, wrong decompositions, and refused weights or units. |
| `test_sorry.py` | Proofs with a missing step, what rests on them, and how the command lists or refuses them. |
| `test_stability.py` | Exact Lyapunov discovery, reusable Routh–Hurwitz evidence, and rational eigenpair witnesses of instability for polynomial equilibria; mutated certificates are rejected. |
| `test_strange_mixtures.py` | How `mix` in `examples/` picks between heats from bonds and from electrons, with a made-up table in the place of the electrons. |
| `test_things.py` | Things that exist, and drawing outcomes at random. |
| `test_titrations.py` | What the program on titrations refuses: amounts below zero, solutions past the search, missing activity coefficients, and laws outside their range. |
| `test_truth_values.py` | `True` and `False` where a program counts: each function is called as the library calls it, with one number replaced. |
| `test_turns.py` | Exact amplitudes, against bounded arithmetic and the rules of algebra. |
| `test_units.py` | Exact quantities with units. |
| `test_weak_attraction.py` | The pull between atoms and molecules without a bond: against numpy and PySCF, empty orbitals, and what wrong input says. |
| `test_wells.py` | Flat wells in one dimension: against a round well of `nuclear_force`, and what they refuse. |
| `test_world.py` | The map in `docs/specs/world.md` and the library must tell the same story. |

## Running

From the repository root:

```sh
uv run pytest --cov=totum                                   # everything, with coverage
uv run pytest tests/test_graphs.py                             # one file
uv run pytest tests/test_graphs.py::test_the_order_of_atoms_never_matters  # one test
```

## Rules

- Name tests after behavior: `test_rejects_floats_before_running_anything`.
- Cover failure paths, including the message. Every bug fix starts with a failing test.
- A limit in seconds is for the reference machine. Use `within_seconds` of `reference_time.py`, or
  `check_alone` of `checker_alone.py` for a hostile proof file in a process of its own. Both time
  some arithmetic beside the work and allow a slower machine as much longer. Do not compare a clock
  with a number yourself: CI runners have been three times as slow as where the limits were measured.
- CI requires 90% line coverage overall.
