# The checker of written proofs

`totum --proofs proofs.json program.totum.py` writes down each proof that the prover found. This
folder reads that file and checks every step again, with exact fractions and whole numbers. It is
a second, smaller checker for a reader who does not trust the prover. It searches for nothing: if a
proof is wrong, or only the prover thought it was right, the file is refused.

## The trust boundary

- Every module here imports only the Python standard library, or a sibling in this folder by a
  relative import (`from .formulas import _vanishes`). It never imports the prover, the language,
  the library, or any other part of Totum.
- It shares no code with what found the proofs. `prover/witness/` writes the file, and nothing
  of the prover is read back.
- A test holds this to every module: `test_shares_no_code_with_what_it_checks` in
  `tests/test_certificates.py` reads each `*.py` here and refuses any import that is not the
  standard library or a sibling. A second test copies the whole folder to an empty directory and
  runs it with `python -I -S certificates`, with no site packages and Totum not installed.
- Never make a module laxer so that a proof passes. A new rule for proofs comes with its part
  here, and it argues itself in its docstring.

What has to be trusted, then, is this folder: the steps in `steps.py`, and the rules that are
listed in `driver.py`. That the formulas written down are the formulas of the program is up to
`prover/witness/`, and a claim says nothing of units, as the prover has checked those.

## Replaying a proof file on its own

From a checkout of Totum:

```sh
uv run totum --proofs proofs.json examples/gene_to_growth.totum.py
uv run python -m totum.certificates proofs.json       # from the installed package
```

Without Totum, copy the folder to any directory and run it from the directory that holds it:

```sh
mkdir work && cp -r src/totum/certificates work/certificates && cp proofs.json work/
cd work
python -I -S certificates proofs.json              # also reads proofs.json.gz
```

The command prints what each theorem says, written from the formulas it checked, and exits with 1
if anything is refused. `certificates.check_file(path, cache_dir=...)` does the same from Python,
and can keep a verdict on disk: the cache key holds the bytes of the file, the proof format, the
source of every `*.py` in this folder (so any change to the checker drops old verdicts), and the
Python version.

Each statement may do 5,000,000 units of work, a unit being about 0.1 µs, and 10,000 more for each
byte that it writes, and is refused past that (ADR 129). A site that checks files that anyone
writes should also cap the whole file: `certificates.check(data, most_work=40_000_000)` and
`certificates.check_file(path, most_work=...)` stop at the first statement refused, and the second
pays for what it reads. `certificates.report(data)` gives what each statement spent and was allowed,
and `with certificates.recording() as spent:` what each statement checked meanwhile did. The prover
marks its own calls `with certificates.unbounded():`, which spend nothing.

## Modules

Each module has a docstring that says what it checks and what it trusts. Imports only point to
earlier rows of the same table, so there are no cycles. The table is in the order of the layers.

### Shared words

| Module | Lines | What it is |
| --- | --- | --- |
| `core.py` | 173 | Types of a formula (`Polynomial`, `Claim`, `Interval`), the file format, `Refused`, `_ask`, the reader of every number (`_read_number`), and how deep a statement may nest (ADR 127) |
| `work.py` | 883 | The unit of work and the budgets (ADR 129): one for each statement and each law, sized by its bytes, one for a file with `most_work`, a fresh one for a public call, `unbounded()` for the prover's own calls, what a statement may keep, the size of a statement, and a record of what each spent |
| `names.py` | 124 | Plain names for theorems and unknowns, of at most 1,000 characters; refuses hidden and mixed-alphabet text |
| `stream.py` | 362 | Reading plain or gzip JSON as a stream, spooling motion steps with their size, to as many levels as a statement may nest, past a statement nested deeper; what gzip may unpack to; `read` |
| `atoms.py` | 249 | `Atom` and `Jet`: what an atom is, as data |
| `intervals.py` | 378 | Exact interval arithmetic, bounds on `exp`, `log` and pi (ADR 135), and the cap on the size of an exact number (ADR 128), a refusal for size |
| `polynomials.py` | 571 | Exact arithmetic on polynomials in atoms, and their weight in terms and factors; each product, sum, power and pass charged before it is done (ADR 129); powers of at most 1,000 in what is read |
| `rational.py` | 154 | Exact rational lists and matrices for the standalone certificates |

### What a formula is and what is true of it

| Module | Lines | What it is |
| --- | --- | --- |
| `shapes.py` | 359 | What an atom or a formula is, as one `Shape` that is compared at once however deep it nests: the keys that `Placed`, `goes` and `tells` compare, and formulas of a definition as written; each atom worked out once, with no call in a call |
| `formulas.py` | 1,295 | When two formulas are the same (`_vanishes`), their change along a motion (`_change`), their value at an end (`_at`), and what atoms are made of, each worked out with no call in a call and its work spent (ADR 129) |
| `wave_integrals.py` | 234 | Waves split where they change sign, and the end of a wave |
| `box_roots.py` | 189 | The Krawczyk test that a box holds one root, for `box_root` atoms |
| `atom_reader.py` | 1,076 | Reads atoms, jets, integrals, and motions from the file, and refuses what is not well formed, or nested deeper than 4,096 atoms, or of a field above order 32 |
| `statements.py` | 614 | `Statement`, `Premise`, `Ending`, `Says`, `Jump`, `Moment`, `Emergence`, `Move`, `InStart`, `Let`, and `_Cited` (what a proof reads) |
| `tangents.py` | 618 | Derivatives in the start of any order (ADR 116, ADR 125): that each block of a `joined`, `tells` or `goes` is the derivative of its unknown in the start, moved along directions or in numbers |
| `follow_keys.py` | 313 | What such a number is, as written: the key of a definition, shapes, what such an atom of another statement stands for here, and one formula of a table made again in another (`_carried`) |
| `follows.py` | 1,091 | Numbers that a motion defines: reading and checking definitions, and which parts of a statement may hold such a number |
| `follow_steps.py` | 528 | The steps `ends`, `at_end` and `jet`, which give such numbers a value and facts |
| `extremes.py` | 298 | The least or greatest of a formula over a window of such a motion, and the steps `over` and `inside` that give it a value and facts (ADR 148) |
| `bounded_partials.py` | 663 | A bound on every partial derivative of order a to b at once (ADR 147): where such an atom may be, its template, the steps `partial` and `all_partials`, and what an example meets of it |
| `bounds_shape.py` | 39 | the one shape of a claim that holds such a bound, `B - P >= 0` |
| `steps.py` | 1,339 | The steps of a proof: `Run`, which goes through them; the largest part to trust |
| `points.py` | 252 | A premise at every point, at one point: the steps `at_point` and `differentiated`, and what a statement that builds on one takes |
| `placed.py` | 437 | `Placed`: another statement, with formulas put in for its atoms, and what each atom may stand for |
| `premises.py` | 522 | What holds of fields at every point: reading it, the steady numbers that it may name around a claim about numbers (ADR 150), and the example fields that meet it |
| `lets.py` | 391 | Names for formulas in the words (`let`, ADR 124): reading them, and what is refused; the words of the caps of printing, and of names that no line of a definition's block can hold (ADR 136) |
| `folds.py` | 252 | Folding a formula into the names of its statement's words (ADR 124): dividing by each name's formula (`_divided`) and putting names back (`_put_names`), within a work of their own and the statement's budget |
| `printing.py` | 651 | A formula in words, with the names that its statement has (`_Names`, folded by `folds`), those of a definition only in its block (ADR 136); each atom printed once in a print for the names offered (`_Print`), within caps on the words (ADR 129) |
| `frees.py` | 199 | The unknowns that the words of formulas name freely, and the fields that they name, each atom of a list worked out once (`_Table`) |
| `words.py` | 1,522 | What a statement says, in words, from the checked data, each formula printed by `printing`, what its names may not reach, and in which definition's block a name is printed (ADR 136) |
| `constructions.py` | 327 | The construction of each claim: the exact operations that make its formula from the atoms, rebuilt and held to the formula written, before any proof is read |
| `endings.py` | 510 | The endings of `tells` and the ways and assumptions of `goes`, as read, and the moments that a part or a "joined" speaks of: by a deadline, the first of something, and one after another (ADR 130); what each has to be, whatever its proof is |
| `statement_reader.py` | 1,157 | Reads a statement: how deep it nests, its fields, claims, construction (by `constructions`), endings and moments (by `endings`), and names |
| `witnesses.py` | 273 | What every rule shares: running a proof, bounds of unknowns, and witnesses |

### Rules

A rule is one kind of statement. Its function is `_check_<rule>`, and `driver.py` has the table.

| Module | Lines | Rules |
| --- | --- | --- |
| `rules_numbers.py` | 520 | `numbers`, `partials` |
| `rules_cases.py` | 235 | `there_is`, `there_is_by`, `refutes`, `cases`, `each_n` |
| `moments.py` | 318 | moments one after another in a `joined`: each stretch, its marker and its proofs (ADR 130) |
| `rules_motion.py` | 1,094 | `lasts`, with events that choose (ADR 142), `eventually`, `happens`, `returns`, `hits`, `root`, `settles`, `settles_at`, `no_closed_orbit`, `repeats` |
| `rules_joined.py` | 598 | `joined`, with what a link may assume of a `goes`, a moment by a deadline or the first of something, and moments one after another (by `moments`) |
| `tubes.py` | 863 | `reaches`, `periodic_orbit`, with the `Tube` it follows |
| `rounds.py` | 285 | `handover`, `comes_back` |
| `questions.py` | 147 | `whether`: a question about numbers, and the earlier statement that shows its side |
| `motion_questions.py` | 1,150 | `whether` about a motion: what it asks, a side yes that says it all, and a side no of a point, the motion from it that goes the other side, which is formed here, and how long it goes on (ADR 132) |
| `rules_methods.py` | 798 | `tells`, with a method that follows the motion (`move_on`) |
| `stretches.py` | 256 | `lasts_for`, with an event and its counter (ADR 144) |
| `rules_goes.py` | 302 | `goes` |
| `events_in_goes.py` | 183 | the one event of a `goes`, and the links of its ways (ADR 143) |
| `same_for_all.py` | 781 | `same_for_all`, which checks the statement inside it by that one's rule, from the table |
| `fields_chosen.py` | 296 | a field in `same_for_all`: its witness, the premise that says it, and what is claimed of it |
| `claimed_values.py` | 128 | numbers that a motion defines in what a stated `same_for_all` claims of a chosen field: their shape, the fields read through their motions, and the words of a refusal (ADR 156) |
| `encloses.py` | 237 | `encloses` |
| `emerges.py` | 402 | `emerges` |
| `laws.py` | 345 | Laws derived from other laws |
| `finite_states.py` | 316 | `finite_states`, and the Markov and state-graph certificates |
| `gene_reaction.py` | 115 | `gene_reaction` |
| `lyapunov.py` | 310 | `hopf`, and the stability, instability, and Routh-Hurwitz certificates |
| `spectral_certificates.py` | 181 | `finite_spectrum`, of at most 32 rows, and its density certificate |
| `linear_programs.py` | 132 | `linear_program`, and the linear-program certificate |
| `network_production.py` | 497 | `network_production`, knockouts and exchange bounds |

### Separate certificates

These have a public `check_..._certificate(data)` and no proof file: Totum's own classes hand them
a JSON-safe record, and they replay it.

| Module | Lines | Certificate |
| --- | --- | --- |
| `rank_certificates.py` | 156 | Matrix rank, and a formal partial derivative |
| `exponentials.py` | 197 | Matrix exponentials, and linear motions |
| `crystallographic.py` | 75 | The integer trace of a lattice isometry |
| `network_certificates.py` | 204 | A reaction network's matrix, conservation basis, and deficiency |

### Driver and command

| Module | Lines | What it is |
| --- | --- | --- |
| `driver.py` | 513 | `check`, which goes through a file in order with a `_Session`, each statement under its own budget, and `_check`, the table of rules; `Checked`; `report` |
| `files.py` | 201 | `check_file`: the bytes of a file, the on-disk cache of verdicts, and the budget of a whole file |
| `cli.py` | 35 | `main`, which prints what each theorem says |
| `__main__.py` | 19 | `python -m certificates` |
| `__init__.py` | 116 | The package docstring (what a formula and a proof are, and how much work a check may do), and the public names |

## Reading order

1. `__init__.py`: what a formula is and what a proof is.
2. `core.py`, `atoms.py`, `polynomials.py`: the data.
3. `formulas.py`: how two formulas are told to be equal. Every rule leans on this.
4. `steps.py`: the steps. Read `Run.sum` first, as nearly all the work is done there.
5. `statements.py`, `statement_reader.py`, `witnesses.py`: what a statement is and how it is read.
6. `driver.py`: the table of rules, and `check`.
7. The rule you care about, with its docstring. The more a rule is about motion, the further it
   leans on `formulas.py` and `witnesses.py`.

## Changing it

- Do not rename a public name. `__init__.py` has the ones that the rest of Totum and the tests use.
  Code elsewhere that needs a private helper imports it from the module that defines it, for
  example `from totum.certificates.gene_reaction import _check_gene_reaction`.
- A new rule is a module, or a function in the module of its family, with its row in the table of
  `driver.py:_check` and its fields in `_FIELDS` of `statement_reader.py`. Registries live in the
  driver so that the rule modules never import each other in a circle.
- A new module imports only the standard library and earlier rows of the tables above. The test
  that reads every `*.py` here will refuse anything else.
- `docs/specs/certificates.md` and `docs/specs/certificates/` describe the format and each rule.
