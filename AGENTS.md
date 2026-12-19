# Repository Guidelines

This file is the single source of truth for how humans and coding agents work in
this repository. `CLAUDE.md` is a symlink to it.

Totum is a simple programming language to understand our entire world, with the laws of nature
built in. It is embedded in Python, and programs are `*.totum.py` files. Read
[`docs/specs/language.md`](docs/specs/language.md) before changing what they can say, and
[`docs/specs/world.md`](docs/specs/world.md) before changing what the library covers.

## Project Structure

```text
src/totum/
├── __init__.py     # everything a program is given, without importing it
├── language.py     # that vocabulary: molecule, reaction, theorem, mass, show_gene_reaction, ...
├── law_derivations.py  # frozen law declarations and proofs from named premises
├── law_values.py  # evaluates certified comparisons on bounded quantities
├── chemistry.py    # Structure, Species, Mixture, Reaction, and what they conserve
├── networks.py     # stoichiometry, rates, exchange bounds, and steady-state production proofs
├── bonding.py      # drawing molecules with bonds, and which bonds atoms can form
├── graphs.py       # molecules as graphs, and when two are the same
├── drawings.py     # every standard way to draw one molecule, for mechanisms to look at
├── mechanisms.py   # kinds of reactions: which atoms take part, and where electrons go
├── matching.py     # pairs up atoms, to place double bonds
├── smiles.py       # reading and writing SMILES
├── inchi.py        # reading InChI
├── sequences.py    # DNA, RNA, and proteins as letters, FASTA files, and annotated gene tables
├── genotypes.py    # a person's genotypes, from the raw files of 23andMe and AncestryDNA
├── atoms.py        # one variable for each element: H, He, Li, ...
├── molecules.py    # common molecules, ready to use: water, methane, glucose, ...
├── solver.py       # finds balancing coefficients
├── elements.py     # the periodic table
├── checker.py      # runs a program and collects its problems
├── exact_limits.py # size checks for exact numeric results
├── exactness.py    # keeps whole-number division exact, and floats out of comparisons
├── units.py        # quantities with units, and bounds on their error
├── fitting.py      # records the data an already fitted formula used
├── tables.py       # reads tabular measurements and NIST ASD levels with units and sources
├── prelude.pyi     # editor types for the names supplied to every program
├── evidence.py     # what each claim rests on: measurements, agreement, steps in time, ...
├── balls.py        # whole-number arithmetic on those bounds
├── amplitudes.py   # complex quantum amplitudes
├── turns.py        # exact amplitudes, made of turns around a circle
├── functions.py    # roots, exponentials, logarithms, and waves
├── prover.py       # imports for unknown numbers and their proof rules
├── prover_core.py  # symbolic arithmetic, proof search, and the context shared by the rules
├── prover_proofs.py # records of how a proof was found, used by the prover
├── prover_events.py # events that interrupt a motion and proofs that claims survive each jump
├── prover_finite_sets.py # least and greatest of finite sets of formulas
├── prover_integrals.py # definite integrals, integration by parts, and interval proofs
├── prover_iterations.py # proof from claims for each natural number and one large enough
├── prover_motion.py # records of what a motion claim showed
├── prover_motions.py # rates, invariants, timed goals, and convergence proofs
├── branches.py     # taking cases: each way through an `if` on unknowns, run by itself
├── outside.py      # what a claim can reach outside itself, and whether it changed it
├── monotone.py     # bigger term by term: shows the parts of a claim, and gives them to its proof
├── witness.py      # writes proofs down, step by step
├── certificates.py # checks written proofs, and shares no code with what found them
├── box_roots.py    # certifies and names the unique root of a rational polynomial system
├── vectors.py     # exact vectors and matrices, with checked rank and kernel witnesses
├── geometry.py    # Euclidean coordinates and checked planar and spatial lattice rotations
├── linear_motions.py # checked symbolic matrix exponentials, Taylor bounds, and linear states
├── linear_programs.py # finds and checks rational optimum and infeasibility witnesses
├── markov.py      # exact transition probabilities and rates on finite states
├── stability.py   # checks a quadratic Lyapunov witness at an exact equilibrium
├── states.py      # explicit Boolean transition graphs and checked graph claims
├── sums.py        # checks identities and closed forms for indexed sums and products
├── periodic.py     # proves a fixed point of a planar return map
├── hopf.py         # checks local planar Hopf bifurcations
├── joins.py        # puts theorems about one motion together, and says when it goes round
├── methods.py      # shows that one method tells how a motion ends, for every exact start
├── discovery.py    # looks for what a motion never changes, and for why something lasts
├── orbits.py       # follows every motion from a box, for `certificates.py` to check each step
├── gaps.py         # writes the rates of a motion with the gaps between unknowns, such as x - y
├── flows.py        # follows one motion with elementary rates from an exact start in boxes
├── roots.py        # `root_between`: one root between two ends, from a sign change and a rise
├── polynomials.py  # exact polynomials, and the search for proofs with them
├── sos.py         # optional search for polynomial squares, checked by the prover
├── reductions.py   # formulas that stand in for raw physics, once compared with it
├── claims.py       # what a search may guess: comparisons that cannot run code
├── questions.py    # cases that judge each guess, once they give the known answers
├── records.py      # keeps every guess and its fate in a file, and judges it again
├── worlds.py       # things with state, rules for how it changes, and a clock
├── states.py       # finite Boolean state tables, reachability, and attractors
├── library.py      # `use`: one program building on another
├── cli.py          # the `totum` command
└── errors.py       # ChemError and TheoremError
src/lib/            # the laws of nature, written in the language, one folder per layer
tests/              # one file per area
examples/           # complete programs, checked in CI; experiments/ runs the library
                    # (each folder has a README.md that lists what is in it)
docs/learn.md      # a tour for newcomers; a test runs each of its programs
docs/specs/, docs/adr/, docs/research/
llms.txt            # links for agents, in the form of llmstxt.org; made by site/scripts/llms.py
hatch_build.py      # puts `totum/llms-full.txt`, made from the pages, into each wheel
site/               # the documentation site, deployed to GitHub Pages
```

## Build And Test

Run these from the repository root. CI runs them too, on Python 3.14, the oldest that Totum
supports.

```sh
uv run ruff format --check .
uv run ruff check .
uv run mypy
uv run pytest -n 4 --dist loadgroup --cov=totum
```

The tests take over an hour on one core, so run them on several, as CI does. Each process checks the
library programs that its own tests need, so mark a test that needs all of them with
`@pytest.mark.xdist_group("library")`, which keeps those in one process. That needs pytest-xdist 3.9
or later: older ones ignore the mark under pytest 9.2, and each process checks the whole library.

The tests also do what `uv run totum --no-sorry --proofs proofs.json src/lib examples` does. They check
the library that way, and run each example once, with nothing unfinished and its proofs checked again.
So CI does not run the command, and neither need you. Do not add a job that checks every example a
second time.

CI splits the tests into four parts, each on its own machine, with `--shard 1/4` to `--shard 4/4`.
The parts are made as alike in time as `tests/durations.json` says. A file of tests, or a group,
stays in one part, so that a part checks each library program it needs once. When a test becomes
much slower or faster, write the times again with `uv run pytest -n 4 --dist loadgroup
--write-durations`. Old times only make the parts less even: every test still runs in one of them.
Use `--write-library-profile FILE` to record each checked library program's own time and the library
programs it reached through `use`. The collected dependencies describe that test run.
The `library` group cannot be split, so its part takes as long as checking the whole library. That
is the least that CI takes, so keep the programs of the library quick.

The site is a Vite app. It imports `docs/`, `examples/`, and `src/lib/` directly, so edit those
rather than copying them. Pages for laws and theorems are made from their names and docstrings.
The site build uses Python 3 to read declarations with `site/scripts/law_graph.py`.
The library tests compare its links with the laws in the checked programs.
Programs on the site are checked in the browser by Totum itself, on Pyodide. The build writes
each page as HTML, with its Open Graph tags and the picture that a shared link shows, which
`site/scripts/card.mjs` draws. The front page shows answers of the checker that
`uv run python site/scripts/scenes.py` wrote down, and a test keeps them up to date. The
address of the site is `homepage` in `site/package.json`. It ends in the name of the repository, so
change it when the repository is renamed; CI refuses a build for another name. Check the site from
`site/`:

```sh
npm ci
npm run lint
npm run build
```

Never skip, ignore, or delete a failing test to make a command pass.

## No Cheap Tricks

Do not hack things up, here or in the library. No hot fixes and no shortcuts.

- **Find the root cause first.** Before changing code to fix a bug, be able to say what is wrong,
  where it starts, and why it was not caught. Reproduce it with a failing test, fix it where it
  starts, and look for the same mistake elsewhere. Write the root cause in the pull request.
- **Never treat the symptom.** Do not special-case the failing input, catch and drop an error,
  retry until it works, or add a fallback that hides the problem.
- **Never bend a claim until it passes.** Do not widen a tolerance, raise an uncertainty, drop a
  data point, or weaken a theorem because it is false. Find out which is wrong: the
  measurement, the formula, its range, or the language. If nature disagrees with the formula, say
  so in the program.
- **Never assume what you set out to show.** An experiment compares a formula with a measurement
  that did not use it. Numbers come from the source, not from the formula worked backwards. Say
  so if the two are not fully independent.
- If the proper fix is too large for the change at hand, stop and say so. Do not leave a hack.

## Rules Specific To This Project

- **Stay exact, or bound the error.** Use `int`, `Fraction`, and `Quantity`. An inexact
  `Quantity` carries a bound, and code that makes one must explain why the bound holds. For a
  measurement it rests on an assumption, so never drop the `measured` mark. A float may only
  appear when printing.
- **Do not trust the solver.** `solve` checks its answer with `Reaction.imbalances`
  before returning it. Keep that check.
- **Do not trust the search either.** `graphs.match` checks each pairing of atoms with `holds`,
  which does not rely on how the pairing was found. Keep it that way.
- **Do not trust the prover either.** `certificates.py` imports nothing but the standard library and searches
  for nothing. A new rule for proofs comes with its part there. Never make that file laxer so that a proof passes.
- **Reject, do not guess.** Unreadable or unknown input raises `ChemError` with a
  message that says what to change.
- **Register measurement sources.** Use a key from `src/lib/foundations/sources.totum.py`
  for library measurements. Record reported organism, exact temperature, and exact pH on
  biochemical measurements with `measured`.
- **Laws belong in `src/lib/`,** not in `src/totum/`. Each has a docstring that says what it claims
  and, if it is an approximation, when it holds. Each program proves a theorem or two
  against known values, and says where measured numbers come from.
- **Map first.** Give a proposed library program a row under its layer in
  [the planned-program map](docs/specs/world/gaps.md#planned-programs) before writing it.
  Move the row to `docs/specs/world.md` and mark it `defined` in the change that writes it.
  Experiments wait until every program they need is `defined`.
- **A range is never optional.** Give a law its range with `@law(when=...)` if it can be
  computed. List it in `docs/specs/ranges.md` in the words of its docstring, and show the library
  a case on each side of it. Never add a way to switch a range off or turn it into a warning.
- **Nothing unfinished in the library.** `sorry` marks a missing step while work is under way. CI refuses it in
  `src/lib/` and `examples/`. Never replace one with a few cases if it stands for every case.
- **Examples start from `@main`.** Each program in `examples/` has one, named for what it does,
  prints nothing outside it, and shows what it prints in a `# Prints:` comment just above
  `@main`, which a test keeps true. Library programs do not need one.
- **Hold a shortcut against what it replaces.** If a formula stands in for things that interact, and
  they can be simulated in about a second, state it with `@reduction`. The raw physics must not use
  the formula it checks. List it in `docs/specs/ranges.md` in the words of the code.
   When a reduction proves its error bound against an exact model, keep the numerical trials
   and say which observable and reading time the proof and the simulation share.
- **No required runtime dependencies.** Adding a dependency needs an ADR. The `sos` extra finds
  candidates for exact checking, as described in [ADR 97](docs/adr/0097-search-for-sums-of-squares.md).
- A new word in the language goes in `language.py`, `__init__.py`, and
  `docs/specs/language.md` in the same change, with tests.

## Coding Style

- `ruff` decides formatting and lint; `mypy` runs in strict mode. Fix the cause
  rather than adding an ignore.
- Public modules, classes, and functions have docstrings.
- Prefer small frozen dataclasses and plain functions.
- A function in the library that remembers its results takes its arguments by place only, without
  defaults: `def _solved(species, wide, /)`. To a cache, `f(x, True)` and `f(x, wide=True)` are two cases.

## Testing

- Name tests after behavior: `test_rejects_floats_before_running_anything`.
- Cover failure paths, including the message. Every bug fix starts with a failing test.
- Load library programs with `use` inside a test or fixture. Pytest collects every module in
  each worker before choosing a shard, so module-level loads repeat those program checks in workers
  that may never run the test.
- Tests are deterministic and offline. CI requires 90% line coverage overall.

## Git And Pull Requests

- Never commit directly to `main`. Use one branch, in a git worktree, per change.
- Commit subjects are concise and imperative: `Add hydrates to the notation`.
- Open pull requests ready for review. Say what changed and why, call out changes to
  the language, and list the checks you ran.
- Never commit secrets, force-push a shared branch, or bypass hooks.

## Releases

Run the workflow "Cut a release" from the Actions tab, or:

```sh
gh workflow run cut-release.yml -f bump=minor   # or patch, or major
```

It needs CI to have passed on the last commit of `main`. It raises the version, commits that to
`main`, and tags it. This is the one commit that does not come from a pull request. Then
`.github/workflows/release.yml` runs on the tag: it checks, builds, publishes to PyPI, and creates
a GitHub release. The publish step waits for approval. A version can never be replaced on PyPI.

If "Cut a release" stops half way, run it again with the same bump. The commit it pushes gets no CI
of its own, so a run that finds its own version commit last on `main` does not bump again: it asks
for CI on the commit before it, then makes the tag and starts the Release workflow, whichever of the
two is missing. It never moves a tag or starts a second Release run on one tag. The logic is in
`.github/scripts/cut_release.py`, with its tests in `tests/test_cut_release.py`.

If the release fails after the tag is made, fix the cause and cut a new patch. If the cause was not
in the code, run the failed jobs again instead.

## Documentation

Documentation is part of a change, and not something to add later. A change is not done until
someone who has never seen the code can read what it does, how to use it, and where it stops.

**Where it goes.** Each change updates everything that applies, in the same pull request:

| When you change | Update |
| --- | --- |
| a word of the language, or what one does | `docs/specs/language.md`: its row under Vocabulary, its section, and Limits |
| a kind of value, or what can be read from one | `docs/specs/values.md`; a test holds it to every class that `totum` gives |
| an option of the command, what it prints, or the Python that a program may use | `docs/specs/command.md`; a test holds it to `totum --help` |
| a program in `src/lib/` | its docstrings, which are its page on the site, its row in `docs/specs/world.md`, and its ranges and reductions in `docs/specs/ranges.md` |
| something a newcomer should meet early | a section with a program in `docs/learn.md` |
| what the project can do | `README.md`, with a short example, and `ROADMAP.md` |
| a kind of claim, or what claims rest on | how the site shows it, in `site/src/`; look at its pages and its playground |
| a page that an agent should read, or a library program or law | nothing by hand for a program or a law: `llms-full.txt` is never checked in, and the site build, the wheel build, and `totum --llms` make it from the pages. `llms.txt` lists documents only; if you change the title or description of one it links to, run `uv run python site/scripts/llms.py`, and a test fails if it is old |
| a module, a command, or a way of working | this file |
| something that is hard to reverse | a new record in `docs/adr/`, with what was decided against and why |

**How to write it.**

- Start with what it is for, then show the shortest program that does it, then explain.
- Run every program you show, and copy output from a real run. A test runs those in `README.md` and
  `docs/learn.md`.
- Say what it does not do. Give the range, the size of the error, and what is refused, with numbers
  that you measured.
- Say why in an ADR or a docstring, and not only what. Give the source of every number and claim.
- Use plain words and short sentences, as the rest does. Explain a term where it first appears.
- When behavior changes, search for what used to be true: `git grep` the old name and the old
  claim. A page that is wrong is worse than one that is missing.

**Before you open the pull request,** read the pages you changed as a newcomer would. List them
under Documentation in its description. If nothing needed documentation, say why there.

Also:

- Links in `README.md` are absolute, because PyPI shows that file too.
- Keep every Markdown file at 500 lines or fewer.
