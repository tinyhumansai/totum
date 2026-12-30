# The prover

This package finds proofs that a claim holds in every case, for numbers that nobody has chosen,
and writes each proof down so that `totum.certificates` can check it again.

```python
from totum import *

x = unknown("x", above=0)
assert x + 1 / x >= 2  # for every positive number, not for a few
```

`unknown` makes a name for a number. The arithmetic of names gives a formula, a comparison of
formulas gives a `Claim`, and asking whether a claim is true asks for a proof. A proof of `N > 0`
is a list of parts that add up to `N`, each a product of things that are known to be at or above
zero. The search finds the list. Nothing in this package is trusted for having found it.

## The search and the checker are two programs

| | Here (`totum.prover`) | There (`totum.certificates`) |
| --- | --- | --- |
| Job | find a proof, and write it down | check a written proof, and nothing else |
| May be wrong | yes: it can lose a proof, or fail to find one | no: a false proof must not pass |
| Imports | everything it needs | the standard library only |
| Search | linear programs, cases, facts | none |

Every proof found here passes through `witness`, which writes it as plain data: the formulas as
polynomials in numbered atoms, how each root, log, wave, and integral was made, and the steps of
each rule. `certificates.check` reads that data and does the arithmetic again with code that
shares nothing with this package. So a fault in the search can lose a proof but cannot make a
false one. What is still trusted here is the arithmetic of formulas (`core/arithmetic.py`,
`core/unknowns.py`, `polynomials.py`), the rules that build a name from others, and the rules of
the motion words (`motions/`), as far as `witness` writes them down. `docs/specs/certificates.md`
lists each place, and `docs/specs/every-case-trust.md` says what is left to trust.

`certificates/` never imports from this package. Do not add an import there to make a proof pass.

## Modules

`core/`, `motions/`, `witness/`, and `integrals/` are folders. Inside each folder, a module imports
only the ones before it in the table, with a few exceptions that a function says in a comment
where it imports. A folder's `__init__.py` has its own table and a longer account.

### `core/`: unknowns, claims, and proof search

| Module | What it is |
| --- | --- |
| `core/state.py` | the names that were made, and what a thread takes for true |
| `core/arithmetic.py` | polynomials of names: products, powers, squares of roots, the circle |
| `core/unknowns.py` | `Unknown`, a formula in unknown numbers, how a formula is read, and `_let`, a name for one in the words |
| `core/constructors.py` | `unknown`, `unknown_like`, `measured_unknown` |
| `core/waves.py` | sines, cosines, and the functions that are known by name |
| `core/cases.py` | single cases that meet what is given, to see that a claim can fail |
| `core/search.py` | the fact database and the search for proofs of `N > 0` |
| `core/signs.py` | what each search for a sign answered while a definition is built, so that each is made once |
| `core/substitution.py` | formulas put in for unknowns |
| `core/domains.py` | where a formula has a value |
| `core/claims.py` | `Claim`, the choices that its answers make, and their guard |
| `core/given.py` | `given`, examples, and the start of a motion |
| `core/fields.py` | `partial`, `first_order`, and fields with their jets |
| `core/premises.py` | `everywhere`: what holds of fields at every point, its instances at a point, and what a premise around a claim about numbers may name, asked as `certificates/` asks it (ADR 150) |
| `core/claimed_values.py` | numbers that a motion defines in what `claimed_everywhere` claims, asked as `certificates/` asks it (ADR 156) |
| `core/bounds.py` | `partials_at_most`: a bound on every partial derivative of order a to b at once, and its partials at an example |
| `core/placement.py` | theorems used in other places: `Usable`, `Placed` |
| `core/show.py` | `show`, `there_is`, `refutes` |
| `core/repeats.py` | `repeats`, `for_each_n`: claims for each step and each n |

### `motions/`: the words about motion

| Module | What it is |
| --- | --- |
| `motions/system.py` | `Motion`, `motion`, its fixed points, and `change` |
| `motions/eventually.py` | `eventually`, `happens`, `returns`, and the claims in proportion |
| `motions/lasting.py` | `lasts`, `gronwall`, `lift_angle`, `no_closed_orbit` |
| `motions/stretch.py` | `lasts_for`: a motion goes on for a time, in a box where its rates are smooth |
| `motions/follows.py` | `follow`, `ends`, `at_end`: numbers that a motion defines, at the moment that it ends, and names of parts of its rates for the words (`names=`, ADR 136) |
| `motions/limits.py` | `hits`, `settles`, `settles_at` |

### `integrals/`: definite integrals

| Module | What it is |
| --- | --- |
| `integrals/records.py` | `_Integral`, `_Open`, and the facts and predicates that read them |
| `integrals/definite.py` | `integral`, `integral_substitution`, `by_parts` |
| `integrals/windows.py` | `abs_wave_integral`: the integral of the absolute value of a wave |

### `witness/`: writing proofs down

| Module | What it is |
| --- | --- |
| `witness/definitions.py` | asks the second checker's rule for the definition of a number that a motion defines |
| `witness/at_the_end.py` | what the second checker makes of a step about numbers that a motion defines, and which of its facts it reads as the prover does |
| `witness/table.py` | `_Table`: the atoms of one statement, and formulas written in them |
| `witness/writer.py` | `_Writer`, `_Inside`: the steps of one proof, each fact before its use |
| `witness/motions.py` | writers of statements about motions |
| `witness/statements.py` | writers of statements about numbers, and facts with their own witness |
| `witness/paths.py` | writers of statements that follow a motion through boxes |
| `witness/book.py` | `Book`: the theorems of a program, and the writer for each statement; what `add` and `add_law` write is checked as written by the second checker's session, which refuses first what the checker would (ADR 129) |

### Modules of one file

| Module | What it is |
| --- | --- |
| `__init__.py` | the public facade: every name that the rest of Totum imports from `totum.prover` |
| `polynomials.py` | exact polynomials, and the linear programs that search for proofs |
| `proofs.py` | the records that describe how a claim was proved (`Proof`, `Sum`, `Use`, ...) |
| `motion.py` | the records that describe what a motion claim showed (`Shown`, `Steps`, ...) |
| `events.py` | sudden changes in a motion, and proofs that claims survive each jump |
| `finite_sets.py` | `least` and `greatest` of finite sets of formulas, with their facts |
| `iterations.py` | the proof step for claims that hold for every n from some point on |
| `branches.py` | taking cases: each way through an `if` on unknowns, run by itself |
| `outside.py` | what a claim can reach outside itself, and whether it changed it |
| `second_run.py` | a second run, with the bounds of pi, of a claim that was not shown |
| `monotone.py` | bigger term by term: shows the parts of a claim and gives them to its proof |
| `intervals.py` | a polynomial that does not fall on an interval, the mean value theorem, Taylor bounds |
| `roots.py` | `root_between`: exactly one root on an interval |
| `series.py` | sums of any number of terms with a bound: geometric sums and power series tails |
| `sums.py` | identities of indexed sums and products, by replaying induction |
| `complex_gamma.py` | certified Euler integrals and reflection for complex Gamma |
| `sos.py` | optional numerical search for sums of squares, which the prover then checks exactly |

## Where an import comes from

`totum.prover` re-exports what the rest of Totum uses, private names included, so that
`from totum.prover import Unknown` works. Code inside this package imports from the module that
defines a name, as `from totum.prover.core.claims import Claim`, so that the order in which
modules load is plain. Tests that replace a function with `monkeypatch` replace it in each module
that imports it by name: `_searched` and `_found` are used in `core/search.py` alone, and
`_a_case` in six modules of `core/`.

Two names are shared state and not copies. `core.state._any_waves` is set once a wave has been
made, and `core/arithmetic.py` reads it as `state._any_waves`, never as an imported name.

## Reading order

1. `polynomials.py`, `proofs.py`: the data that a proof is made of.
2. `core/state.py`, `core/arithmetic.py`, `core/unknowns.py`: what a name and a formula are.
3. `core/claims.py`, `core/search.py`: what asking a claim does, and how a proof is found.
4. `core/given.py`, `core/show.py`: how a program says what it assumes and what it shows.
5. `motions/system.py`, `motions/lasting.py`: a motion, and what stays true along it.
6. `witness/table.py`, `witness/writer.py`, `witness/book.py`: how a proof is written down.
7. `docs/specs/certificates.md`: what the checker does with it.

## Changing it

- A new rule of proof comes with its part in `certificates/`. Never make that file laxer so
  that a proof passes. See `docs/specs/certificates.md`.
- A new word that a program uses goes in `totum/language/`, `totum/__init__.py`, and
  `docs/specs/language.md` as well.
- A module that grows past about 1,500 lines is split along the lines of its table above.
