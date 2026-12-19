---
description: How the totum command checks and runs programs, its options, and which Python a program may use.
---

# The command

`totum` checks programs. It runs each one, says what is false or wrong in it and on which line, and then
starts it from its `@main`. This page covers the command, its options, and how the Python in a program
differs from Python elsewhere.

```sh
totum burn.totum.py
```

```text
CH4 + 2 O2 -> CO2 + 2 H2O
burn.totum.py: ok (1 assertions, 1 theorems)
```

The first line is what the program printed from its `@main`. The second is what the command says of it.
`python -m totum` is the same command, and `uvx totum` runs it without installing anything.
Install with `pip install "totum[sos]"` to enable [optional sum-of-squares search](every-case.md#finding-a-sum-of-squares).
The written proof uses the ordinary format and replays with the standard-library checker.

## What it does

`totum PATH...` takes programs and folders. A folder stands for every `*.totum.py` file in it, at any depth,
in the order of their names. For each program:

1. It reads the file. A rounded number in it, or a misplaced `@main`, stops here, before anything runs.
2. It runs the statements from the top. Every `assert` and `@theorem` that is false is reported, and the
   program goes on. Any other error stops the program at that line, since what comes after may need what
   failed.
3. If nothing was wrong, it starts the function marked `@main`, if there is one.
4. It prints one line for the program.

A program loaded with `use` has its claims checked once in a run. The exit rules below apply to
programs selected by the command's paths.

Checking a program runs it, as Python, with everything your account may do. Check only programs that you
trust.

## What it prints

A program with nothing wrong gets one line, on standard output:

```text
rests.totum.py: ok (1 assertions, 1 theorems; resting 1 on measurements, 1 on assumptions)
```

In the brackets are the laws, reductions, questions, assertions, and theorems that the program defines. A
count of zero is left out, except for theorems. After the semicolon is how many of its claims
[rest on more than their own numbers](language/claims.md#what-a-result-rests-on). It says `not finished` instead of
`ok` if a step of a proof is [still missing](sorry.md).

Each problem gets one line, on standard error, as `file:line: error: message`:

```text
wrong.totum.py:1: error: this is false: mass(water) == 18
wrong.totum.py:2: error: this is false: charge(water) == 1 (water has no charge)
wrong.totum.py:3: error: NameError: name 'watr' is not defined
```

Here two assertions were false, and then line 5 stopped the program. An assertion on line 6 was never tried.
A message of Totum's own stands alone. Any other Python error has its name in front, as `NameError` does.

| Exit code | When |
| --- | --- |
| 0 | every program was `ok` or `not finished` |
| 1 | a program had a problem, a folder had no programs, or an option below refused something |
| 2 | the command itself was wrong, such as no path or an unknown option |

By default, a program with theorems must have a theorem with no unfinished steps, a checked
instance, or a passing top-level assertion. A gap inherited from another theorem counts as an unfinished
step. If no claim was checked, the command exits with 1 and asks for a checked instance, a lemma,
or an assertion. Use `--sorries` to list the gaps in a plan that checks nothing yet.
`--no-sorry` reports each gap as an error.

A path that is not a program is a problem too: `notes.py:1: error: the name of a program must end in
'.totum.py'`, or `empty: error: no *.totum.py programs here` for a folder.

Programs used to end in `.chem.py`. Such a file is not run, but refused with the name to give it:
`burn.chem.py:1: error: programs end in '.totum.py' now: rename 'burn.chem.py' to 'burn.totum.py'`. A
folder lists these files too, so none of them is passed over, and `use` finds one beside the
program that asks for it ([ADR 54](../adr/0054-programs-end-in-totum-py.md)).

## Options

Options may come before or after the paths. `--cache-verdicts` goes with `--proofs`.

| Option | What it adds |
| --- | --- |
| `--evidence` | under each program, what each assertion and theorem rests on, and the unknowns named by each theorem |
| `--laws` | each law's standing, with its source or the law applications it uses |
| `--certified` | an error for a theorem that does not have certified evidence |
| `--reductions` | how far each formula was from the raw physics, and how much time it saves |
| `--records` | each record of a search, with the claims that no case broke |
| `--frozen` | an error if a search would change the file of its record |
| `--sorries` | each missing step of a proof, and the claims that wait for it |
| `--no-sorry` | an error for each missing step; the program is then not started |
| `--proofs FILE` | writes each proof about every case to `FILE`, and checks them all again from that file |
| `--cache-verdicts DIR` | reuses successful proof-file replay verdicts in `DIR` when the exact certificate bytes, checker, format, and Python version match; off by default |
| `--llms` | prints the guide for an agent, and checks nothing; give it no path |

`--evidence`, `--laws`, and `--reductions` add detail to the output. `--certified`, `--frozen`,
`--no-sorry`, and `--proofs` can make the command exit with 1. CI holds them in its tests: it checks
`src/lib` with `--no-sorry --proofs`, and runs each example once, held to all three.

`--cache-verdicts` is an opt-in shortcut for repeated independent replay. The program still runs and
writes the proof file on every command; only replay of identical proof bytes may be reused. Keep the
directory trusted: a stored passing verdict stands in for running the independent checker again.

`--evidence` lists every claim, its trust label, and the qualified names of outside modules the
program imports while checking, including imports made by programs it loads with `use`:

```text
rests.totum.py: ok (1 assertions, 1 theorems; resting 1 on measurements, 1 on assumptions)
  assert electron_mass < quantity("1e-30 kg"): rests on measurements [computed, law]
    source: CODATA 2022
  theorem 'a_number_above_one_is_below_its_square': rests on assumptions [certified]
    given: '- 1 + x > 0'
    parameter: x (no description)
```

The theorem's unknowns are grouped by role and include their declared descriptions. An unknown fixed
by a linear `given` equality is marked as a candidate for a formula definition.

`--laws` prints the derivation graph as a list of laws with their dependencies. Core laws
name their sources and empirical laws name their fitted data. A law written with the
concrete form can cite a source or fitted data without providing a symbolic premise. With `--proofs FILE`,
classified declarations and derivation proofs are written and checked again.

`--reductions` goes with [reductions](language/laws.md#reductions):

```text
fall.totum.py: ok (1 reductions, 0 theorems)
  reduction 'fall_time': 2 cases tried, off by at most 0.00016, about 500 times faster
```

`--records` and `--frozen` go with [records of a search](records.md). Without `--frozen`, a program that tries
a new claim writes it to the file of its record, and the command says so: `2 entries written to
hydrocarbons.jsonl`. With it, nothing is written, and a claim that the file lacks is an error. Use it where the
file must not change, as in CI.

```text
search.totum.py: ok (1 question, 0 theorems)
  record 'hydrocarbons': 2 claims tried: 1 rejected, 0 undecided, 1 holds
    hydrogen <= 2 + 2 * carbon: holds in all 4 cases
    known, but never tried: hydrogen <= 4 * carbon
```

`--sorries` and `--no-sorry` go with [unfinished proofs](sorry.md):

```text
plan.totum.py: not finished (1 theorems; resting 1 on sorry)
  plan.totum.py:8: theorem 'carbon_holds_few_hydrogens'
    to show: one more carbon makes room for at most two more hydrogens
```

`--proofs FILE` goes with [written proofs](certificates.md). It writes one file for all the programs of the
run. Then it reads the file back and checks each proof with a checker that shares no code with what found
them, and adds a line:

```text
proofs.json: ok (1 theorems about every case, checked again)
```

Certificates also carry [existential witnesses and refutations](language/claims.md#existential-claims-and-refutations).
The proof reader displays the chosen terms or point values and whether the comparison holds or fails.

A theorem about every case whose proof cannot be written down is an error. Theorems that only work with
numbers have no proof to write, and are not counted.

`--llms` prints one text file, which a wheel carries (made when it was built) and a checkout makes from its own pages: how to write and check a program, the
language reference, the command, the tour, a list of the decisions, and an index of the library with its
laws. An agent that was given the package and no network can read it with `totum --llms`. The same text is
[`llms-full.txt`](https://tinyhumansai.github.io/totum/llms-full.txt) on the site, next to a short
[`llms.txt`](https://tinyhumansai.github.io/totum/llms.txt) of links. Both are made from these pages by
`site/scripts/llms.py`. Only `llms.txt` is checked in, and a test keeps it current; the full text lists every
program of the library, so the site build and the wheel build make it fresh. It exits with 0, and refuses no input.

## Python in a program

A program is Python, so functions, loops, classes, and the standard library all work. Totum changes only
what would let a rounded number decide a claim:

```python totum
# Dividing whole numbers gives an exact fraction, and so does a negative power.
assert 1 / 10 + 2 / 10 == 3 / 10
assert 10**-1 == 1 / 10

# `//` and `%` still count whole things: 7 is three 2s, and 1 left over.
assert 7 // 2 == 3 and 7 % 2 == 1

# Dividing in place is exact too.
share = 6
share /= 4
assert share == 3 / 2
```

In Python alone the first line is false, because `1 / 10` is rounded there.

| Write | What happens |
| --- | --- |
| `18.015`, `1e-3` | refused before anything runs: `18.015 is a rounded float; write exact("18.015") instead` |
| `2j` | refused the same way: write `amplitude(0, 2)` |
| `a / b` of whole numbers | an exact fraction; by zero it is the error `division by zero` |
| `a ** b` of whole numbers | exact, also when `b` is negative |
| `2 ** (1 / 2)` | an error: `2 to the power 1/2 is not exact; use sqrt(x), or exp(y * log(x)) for x ** y` |
| `quantity("3 m") ** exact("2")` | a power that comes to a whole number is taken, however it is written; `quantity("4 m^2") ** exact("1/2")` is the error above |
| `p ** y`, `2 ** n` of an unknown | a formula: [a power that is not a whole number](exp-log/powers.md) |
| `x /= y`, `x **= y` | exact as well, and only on a plain name; write `box.size = box.size / 4` in full |
| `math.sqrt(2)` | gives a float, as in Python; printing it is fine |
| `==`, `<`, `in` with such a float | an error, also if it is inside a list, tuple, set, or dictionary |
| `assert` outside a function | must be `True` or `False`; every false one is reported, with its reason after the comma |
| `assert` inside a function | Python's own: the first false one stops the program with `AssertionError` |
| `@main` | once, outside any function or class, and with no `assert` inside it |

A float that reaches a comparison gets this message, whichever way it was made:

```text
2.0000000000000004 is a rounded float, so it cannot be compared; use exact(...), or the functions that come with Totum
```

`sqrt`, `exp`, `log`, `sin`, `cos`, and `pi` come with Totum. Each gives a quantity with a bound on its
error, and never a float. [Error bounds](language/numbers.md#error-bounds) says how those compare.

## Limits

- There is no option that checks a program without running it, and none that keeps it from reading or writing
  files.
- Only the program is changed. A Python module that it imports divides as Python does, so a float can be made
  there. It is caught only where the program compares it.
- A float that is never compared is not caught. `math.floor(math.pi) == 3` passes, since `floor` gives a
  whole number, and `if x:` does not compare `x`.
- Problems in a program stop it from being started, so its `@main` prints nothing then.
- `--frozen` guards the files of records only. A program can still write any other file.
- The command has no option for one theorem or one line. It checks whole programs.

## Let your editor know the names

Totum supplies its names when it checks a program. To make those names visible to your editor,
install Totum in the editor's Python environment and import the names your program uses.

```python totum
from totum.prelude import mass, water

assert mass(water) > 0
```

The prelude's type stub declares every name Totum supplies. Editors and mypy can also read
`from totum.prelude import *`. Import names individually so Ruff can flag undefined names.

If your Ruff configuration requires docstrings, you can relax that rule for Totum programs
in `pyproject.toml` and keep undefined-name checks enabled.

```toml
[tool.ruff.lint.per-file-ignores]
"*.totum.py" = ["D1"]
```

For mypy, list the files you want checked in `pyproject.toml`. This example checks programs under
`programs/`. Use the same Python environment where Totum is installed.

```toml
[tool.mypy]
files = ["programs/**/*.totum.py"]
explicit_package_bases = true
```
