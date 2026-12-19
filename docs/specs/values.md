---
description: What kind of value each word of the language gives back, what it holds, and what you can do with it.
---

# Values

Every word of [the language](language.md) gives back a value. This page says what kind each value is, what it
holds, and what can be done with it. A program rarely writes the name of a kind. An error message does, and
so does a test such as `isinstance(x, Quantity)`.

## The kinds

| Kind | Made by | What it is |
| --- | --- | --- |
| `int`, `Fraction` | a whole number, `1 / 3`, `exact`, `mass`, `count`, `charge` | an exact number |
| `Quantity` | `quantity`, `measured`, `sqrt`, `exp`, `log`, `sin`, `cos`, `pi` | a number of SI units, with a bound on its error |
| `TemperaturePoint` | `celsius` | an absolute temperature stored in K; subtracting points gives a K `Quantity` difference |
| `LogReading` | `ph`, `decibels` | a bounded value on a named logarithmic scale, not a dimensionless quantity |
| `Algebraic` | `turn` | an exact number made of turns, which may be complex |
| `Amplitude` | `amplitude`, `phase` | a complex number whose two parts are quantities |
| `Unknown` | `unknown`, `angle`, `integer`, `integral`, indexed family members and prefixes, and arithmetic with them | a formula in numbers that nobody has chosen |
| `Motion` | `motion`, `+` | immutable state and rate pairs; addition sums rates of shared states; `model.equilibrium(state)` derives a coordinate of a nonsingular affine system of up to six states |
| `Vector`, `Matrix` | `vector`, `matrix`, `cross`, `transpose`, `@` | a fixed list or grid of numbers or formulas; vectors also admit exact algebraic entries for Hermitian dot products |
| `Structure` | `H * 2 + O` | a formula: which atoms, and not how they are joined |
| `Species` | `molecule`, `ion`, `read_smiles`, `read_inchi`, `water` | one substance |
| `Mixture` | `2 * hydrogen + oxygen` | whole amounts of substances |
| `Reaction` | `>>`, `reaction`, `balance` | one mixture that turns into another |
| `ReactionNetwork` | `network` | reactions with exact stoichiometry, with optional atomic composition and a boundary |
| `Exchange` | `exchange` | one species crossing a network boundary, with exact uptake and secretion limits |
| `Medium` | `medium` | a named group of exchange bounds |
| `Mechanism` | `mechanism` | a kind of reaction |
| `Sequence` | `dna`, `rna`, `protein`, `read_fasta` | a strand of DNA or RNA, or a protein, as letters |
| `Gene` | `read_gene_set` | one coding region and its annotated protein on a stated reference build |
| `Genotypes`, `Genotype` | `read_genotypes` | a person's genotypes from a raw file, and one row of them |
| `Source` | `source` | the named edition of a publication cited for measured values |
| `MeasurementContext` | `measured` | exact temperature and pH readings, with optional sample and organism labels |
| `Table`, `Column` | `read_csv_table`, `read_nist_levels` | columns with their units, cells as quantities or text, and source citations for measurements |
| `Theorem`, `Law`, `Reduction`, `Main` | `@theorem`, `@law`, `@reduction`, `@main` | what a marked function becomes |
| `Thing`, `World`, `Rule` | `thing`, `world`, `@rule` | what exists, when, and how it changes |
| `FiniteStates` | `finite_states` | explicit Boolean states and permitted transitions |
| `MarkovChain`, `ContinuousMarkovChain` | `markov_chain`, `continuous_markov_chain` | exact finite transition probabilities or rates, with checked absorption probabilities and expected hitting times |
| `OptimumCertificate`, `FarkasCertificate` | `optimum`, `infeasible` | a primal point and dual weights for an optimum, or nonnegative weights that prove infeasibility |
| `RootBox` | `root_in` | the exact `bounds`, a Krawczyk `certificate`, and symbolic `coordinates` for the unique common root in variable order |
| `StableEquilibrium` | `stable_at` | an exact polynomial equilibrium with a checked supplied or discovered quadratic Lyapunov witness and reusable Routh–Hurwitz evidence |
| `RouthHurwitzEvidence` | `stable_at` | the exact Jacobian, characteristic coefficients, and leading Hurwitz determinants, with a certificate the independent checker can replay |
| `UnstableEquilibrium` | `unstable_at` | an exact polynomial equilibrium with a positive rational eigenvalue and a nonzero rational eigenvector checked against its Jacobian |
| `CrystallographicRotation` | `crystallographic_restriction` | an integer rotation of a 2D or 3D lattice, with its matrix trace, exact order, and certificate |
| `MatrixExponential`, `LinearMotion`, `MotionState` | `expm`, `linear_motion` | a matrix exponential with a checked bound or an exact formula, a linear system, and its state at a rational time. At symbolic time, `LinearMotion.at` returns a `Vector` of scalar formulas |
| `Question`, `Verdict`, `Record` | `@question`, `judge`, `record` | the cases of a search, and the fate of a guess |
| `ChemError`, `TheoremError` | any word, and the checker | what is wrong with a program |

Two kinds have no name to import. A drawing, such as `H - O - H`, becomes a `Species` when `molecule` or `ion`
takes it. A comparison of unknowns, such as `x > 0`, is a claim: [asking whether it is true](every-case.md) asks
for a proof.

No value can be changed after it is made: each word gives another one. The one exception is a `Record`,
which grows as claims are tried.

## Numbers

```python totum
# Python's exact fractions, to ask what kind a number is.
from fractions import Fraction

# The gas constant, as an exact number, and the measured electron mass.
gas_constant = quantity("8.314 J/mol/K")
electron_mass = measured("9.1093837139(28)e-31 kg", "nist-codata-2022")
gauge = source("gauge-a", "Illustrative gauge calibration")
calibration = measured(
    "1.000(1) m",
    gauge,
    temperature=quantity("293 K"),
    ph=7,
    sample="gauge A",
)

# Masses and quotients are exact fractions.
# A quantity has a value, a unit, and an error.
assert isinstance(mass(water), Fraction) and isinstance(1 / 3, Fraction)
assert gas_constant.error == 0 and gas_constant.to("kJ/mol/K") == exact("0.008314")
assert gas_constant.dimension == (1, 2, -2, 0, -1, -1, 0)

# A measurement keeps its mark, and its error bounds it on each side.
assert electron_mass.measured and not gas_constant.measured
assert electron_mass.least < electron_mass.value < electron_mass.most
assert electron_mass.most - electron_mass.value == electron_mass.error
assert (2 * calibration).contexts == calibration.contexts
assert calibration.sources == {gauge}

# A root has an error, as it has endless digits.
# A turn and a phase are amplitudes.
assert isinstance(sqrt(2), Quantity) and sqrt(2).error > 0
assert isinstance(turn(1 / 4), Algebraic) and turn(1 / 4).im == 1
assert isinstance(phase(1), Amplitude) and isinstance(phase(1).re, Quantity)
```

Exact numbers are Python's whole numbers and fractions. [A program divides exactly](command.md#python-in-a-program),
so `1 / 3` is a `Fraction`. Exact division and powers, exact quantities, and their unit conversions
follow the [size limit for exact results](language/numbers.md#size-of-exact-results).

A `Quantity` is a number of SI base units. What it holds is exact, even when the number is not: the bounds
are fractions. Some units also name a physical kind. `quantity("1 Hz")` is a frequency and
`quantity("1 Bq")` is an activity; `quantity("1 J")` is energy. A torque can be made as
`quantity("1 N m", kind="torque")`. Kinds with the same dimensions cannot be added, subtracted, compared,
or used as each other's conversion unit. Use `q.as_kind("activity")` or `q.as_kind("torque")` to make that
interpretation explicit; this changes the kind and not the value. Use `q.as_kind(None)` to explicitly remove
a kind. A dimension-only quantity keeps its existing behavior and can combine with a named quantity; the
result keeps the named kind. Only two different named kinds refuse to combine.

`celsius(20)` is an absolute temperature point. It cannot be added to another point; subtracting two points
gives a temperature difference as an ordinary `Quantity` in K. Add or subtract a K `Quantity` to shift a point.
Existing K quantities keep their ordinary addition and subtraction, so `quantity("2 K") + quantity("3 K")`
is a difference of 5 K.

`ph(quantity("1e-7 mol/L"))` makes a `LogReading` with scale `"pH"`; `decibels(quantity("100"))` makes one
with scale `"dB"`. Read `.level` for the logarithm as a dimensionless `Quantity` with a guaranteed error bound.
pH uses `-log10(concentration / 1 mol/L)`. dB uses `10 log10(power ratio)`; it is specifically a power ratio,
not a sound-pressure ratio. Log readings do not have ordinary arithmetic because their reference and scale
matter.

| Read | Gives |
| --- | --- |
| `q.value`, `q.error` | the middle of the bounds, and how far the true value can be from it, in SI base units |
| `q.least`, `q.most` | the lowest and the highest that the true value can be |
| `q.measured` | whether a number from `measured` went into it |
| `q.contexts` | exact `MeasurementContext` values recorded with its measurements |
| `q.dimension` | the power of each base unit, in the order kg, m, s, A, K, mol, cd |
| `q.kind` | the named quantity kind, or `None` when only dimensions are known |
| `q.as_kind("activity")`, `q.as_kind(None)` | the same bounded value with an explicit kind, or dimension-only |
| `q.to("kJ/mol")` | the exact number of that unit, where both the quantity and the conversion are exact and the units and kinds fit; `kind=` names an ambiguous target |
| `q.show("kJ/mol")` | prints it in that unit, with its error if it has one; `kind=` names an ambiguous target |
| `q.re`, `q.im`, `q.conjugate`, `q.probability` | itself, zero, itself, and its square, so that it can stand where an amplitude does |

`+`, `-`, `*`, `/`, `**`, `abs`, and the comparisons work on quantities, and with exact numbers. [Error
bounds](language/numbers.md#error-bounds) says when a comparison of inexact ones is an error.

An `Algebraic` is what `turn` gives, and arithmetic on it stays exact. It has `.re`, `.im`, `.conjugate`,
and `.probability`, which are exact too. `.is_real` says whether it has no imaginary part. `.fraction` is the
number as a fraction, or `None` if it is not one. `.rounded()` is a `Quantity` or an `Amplitude` with a bound.
[Exact amplitudes](language/numbers.md#exact-amplitudes) says what they are for.

An `Amplitude` has `.re` and `.im`, which are quantities, and `.conjugate` and `.probability`. It adds,
subtracts, multiplies, and divides. It has no order, so `<` is an error.

Inside an [indexed invariant](series.md#indexed-families-sums-and-products), the index exposes
its `position`, a `family` member and the current `sum` or `product`. Each is an `Unknown` and
can take part in a comparison. The bound index interprets those formulas during induction.

An `Unknown` is a formula. Arithmetic on it gives another formula, and nothing is worked out until a claim
is asked. `sqrt`, `exp`, `log`, `sin`, `cos`, `abs`, `change`, `partial`, and the
[other real functions](language/functions.md) take and return formulas. It prints as it would be written: `x**2 + 1` prints as `1 + x^2`. `**` takes a whole number, another exact number, or a formula as
the power, and [a power that is not whole](exp-log/powers.md) is a root, or e to a
log: `p ** y` prints as `exp(y log(p))`.

## Chemistry

```python totum
# A reaction that balances, and one that does not, which `reaction` refuses.
burn = reaction(methane + 2 * oxygen >> carbon_dioxide + 2 * water)
short = methane + oxygen >> carbon_dioxide + water

# A formula is a Structure, a substance a Species, an amount of them a Mixture.
assert isinstance(H * 2 + O, Structure) and isinstance(water, Species)
assert isinstance(2 * water, Mixture) and isinstance(short, Reaction)
assert water.mass == mass(water) and water.charge == 0
assert water.atoms == (H * 2 + O).atoms

# What a reaction takes and makes, and which atoms do not add up.
assert burn.reactants == methane + 2 * oxygen
assert burn.reverse().products == burn.reactants
assert burn.imbalances == []
assert short.imbalances == ["H: 4 on the left, 2 on the right", "O: 2 on the left, 3 on the right"]

# Firing it once uses up what it takes, and gives None if there is not enough.
assert burn.fire(methane + 3 * oxygen) == oxygen + carbon_dioxide + 2 * water
assert burn.fire(methane + oxygen) is None
```

| Kind | Read | Gives |
| --- | --- | --- |
| `Structure`, `Species`, `Mixture` | `x.atoms` | how many atoms of each element it has |
| `Species`, `Mixture` | `x.mass`, `x.charge` | the molar mass in g/mol, or the grams of a mixture read as moles; and the net charge |
| `Reaction` | `r.reactants`, `r.products` | the two mixtures |
| `Reaction` | `r.reverse()` | the reaction the other way |
| `Reaction` | `r.imbalances` | what it fails to conserve, in words; empty if it is balanced |
| `Reaction` | `r.fire(mixture)` | the mixture after the reaction ran once, or `None` if a reactant is short |
| `ReactionNetwork` | `.species`, `.reactions`, `.stoichiometry` | the species and reactions in matrix order, and the net changes in each reaction |
| `ReactionNetwork` | `.conservation`, `.deficiency`, `.weakly_reversible` | exact left-kernel basis, graph deficiency, and whether each reaction belongs to a cycle |
| `ReactionNetwork` | `.internal_species`, `.boundary_species` | species without and with exchange columns, in matrix row order |
| `ReactionNetwork` | `.exchange_columns`, `.medium`, `.composition` | the zero-based index and exchange for each boundary column, its optional named medium, and optional molecules or ions in row order |
| `Exchange` | `.species`, `.taken_up`, `.given_off`, `.bounds` | the species name and unsigned limits with units, and the inclusive signed interval |
| `Exchange`, `Medium` | `.allows(flux)`, `.allows(species, flux)` | whether a declared exchange admits the exact signed flux |
| `Medium` | `.name`, `.exchanges` | the medium's name and its exchanges in declaration order |
| `ReactionNetwork` | `.certificate` | a JSON-safe record whose matrix, full conservation basis, deficiency, and reversibility are independently replayed by `totum.certificates.check_network_certificate` |
| `ReactionNetwork` | `.rates(states, constants)` | mass-action rates that motion proofs take |

Use [network conservation checks](networks.md#check-what-a-network-conserves) for
positive conserved weights, chemical balance, and closed ATP flux.
The [production predicates](networks.md#production-at-steady-state) take a `ReactionNetwork`.
They return Booleans and keep their checked witnesses in proofs.

`>>` makes a reaction whether it is balanced or not. `reaction` refuses one that is not, and `balance` finds
its coefficients. `mass`, `charge`, and `count` are the words for the first rows, and take a formula or a
drawing too. Printing any of these gives the usual formula, such as `2 H2 + O2 -> 2 H2O`.

A `Mechanism` is called with molecules, and gives every way that it happens to them.
[Kinds of reactions](mechanisms.md) is its page.

## Sequences and genomes

| Kind | Read | Gives |
| --- | --- | --- |
| `Sequence` | `s.kind`, `s.letters`, `len(s)`, `s[i]`, `s[i:j]`, `s + t` | `"DNA"`, `"RNA"`, or `"protein"`; the letters; how many; one letter or a stretch, as a sequence; the two joined |
| `Sequence` | `s.complement()`, `s.reverse_complement()`, `s.transcribed()` | the bases that pair with each; those read the other way; the RNA a strand of DNA is copied into |
| `dict[str, Gene]` | `genes["demo"]` | the gene named `demo` in an [annotated gene set](sequences.md#annotated-gene-sets) |
| `Gene` | `g.name`, `g.build`, `g.contig`, `g.start`, `g.end`, `g.strand` | the gene name, reference build, reference sequence name, 1-based inclusive coordinates, and strand |
| `Gene` | `g.sequence`, `g.protein` | the DNA in coding order and the protein given by the file, both `Sequence` values |
| `Genotypes` | `g.source`, `g.build`, `len(g)`, `"rs671" in g`, `g.called("rs671")` | the company, the reference genome, the rows, whether it has a row, and whether that row has a genotype |
| `Genotypes` | `g["rs671"]` | a `Genotype`: `.rsid`, `.chromosome`, `.position`, `.build`, `.alleles` |

Printing a `Gene` shows its annotation fields other than the DNA and protein sequences.
Printing a `Genotypes` or a `Genotype` never shows a genotype. [Sequences and genomes](sequences.md)
is their page, with what each refuses.

## Vectors

A `Vector` has a length, `len(v)`, and its entries are `v[0]`, `v[1]`, and so on. A `Matrix` has `m.shape`,
the number of its rows and of its columns, and `m.rows`. Both add, subtract, and take a number as a factor,
and `m @ v` multiplies. [Vectors](vectors.md) has the words that take them.

## Claims

`integral` returns an `Unknown` formula in the unit of the antiderivative.
`integral_substitution` returns a pair of these formulas, with the original first.

```python totum
def slow(energy, mass, speed):
    """The speed is below a tenth of the speed of light."""
    return speed * 10 < quantity("299792458 m/s")


@law(when=slow)
def newton_kinetic(energy, mass, speed):
    """The energy of motion is half the mass times the speed squared."""
    return energy == mass * speed**2 / 2


@theorem
def a_thrown_ball():
    """A ball of 1 kg at 2 m/s has 2 J."""
    return newton_kinetic(quantity("2 J"), quantity("1 kg"), quantity("2 m/s"))


# A ball at a third of the speed of light, outside the range of the law.
fast = (quantity("2 J"), quantity("1 kg"), quantity("100000 km/s"))

# A marked function becomes a Law or a Theorem, with a name and a statement.
assert isinstance(newton_kinetic, Law) and isinstance(a_thrown_ball, Theorem)
assert a_thrown_ball.name == "a_thrown_ball"
assert a_thrown_ball.statement == "A ball of 1 kg at 2 m/s has 2 J."

# Calling one says whether it holds. `applies` says whether the law may be used.
assert a_thrown_ball()
assert not newton_kinetic(quantity("3 J"), quantity("1 kg"), quantity("2 m/s"))
assert not newton_kinetic.applies(*fast)
```

A marked function is no longer a function. Each kind has `.name` and `.statement`, which is its docstring.

| Kind | Calling it | It also has |
| --- | --- | --- |
| `Theorem` | gives `True`, and only inside another theorem or an `assert`, which then rests on what it rests on | `.evidence`, which says [what it rests on](language/claims.md#what-a-result-rests-on) |
| `Law` | tests a concrete case with `True` or `False`, or gives a comparison on unknown numbers after proving its range. Agreement laws compare concrete quantities within their bounds | `.applies(case)` for a concrete range check, `.standing` for core, empirical, or derived, and `.source` for a citation |
| `Reduction` | uses the formula; outside its range it is an error | `.raw(case)`, `.gap(case)`, `.within`, `.trials`, `.speedup`, and `.proof` (a checked theorem or `None`), as [Reductions](language/laws.md#reductions) says |
| `Main` | is not called by a program: [the command](command.md) starts it | nothing more |

`newton_kinetic(*fast)` is this error, and not `False`:

```text
law 'newton_kinetic' does not cover this case; it holds when: The speed is below a tenth of the speed of light.
```

## Things, worlds, and searches

A `Thing` has a `.name`, and each of its properties is read as `photon.spin`. Reading one that it does not
have is an error that lists those it has: `photon has no 'colour' on record, only: charge, spin`.

A `World` and its `Rule`s are in [Worlds](worlds.md), with all that a world can be asked. A `Question`, the
`Verdict` on a claim, and a `Record` of them are in [Records of a search](records.md).

## Errors

A `ChemError` is anything wrong with a program that Totum found: a reaction that is not balanced, units that
do not add, a law outside its range, a comparison that the bounds do not settle. A `TheoremError` is a
`ChemError` for a theorem or an `assert` that is false. [The command](command.md#what-it-prints) prints each
with its line.

A program may catch one, as any Python error. Then the claim that caught it says nothing about why:

```python totum
# A mistake raises ChemError, and its message says what is wrong.
try:
    reaction(methane + oxygen >> carbon_dioxide + water)
    refused = False
except ChemError as error:
    refused = str(error).startswith("not balanced: CH4 + O2 -> CO2 + H2O")

assert refused
```

## Limits

- This page lists what a program may read. Anything whose name starts with `_`, and any method that is not
  listed here or on the page of its kind, may change without notice.
- `isinstance` is the only use for most of these names. `Quantity(...)`, `Species(...)`, and the others are not
  meant to be called: use the words, which check what they are given.
- A drawing and a claim have no name to import, so `isinstance` cannot ask for them.
- `Fraction` is Python's. It is the one name here that a program is not given, so a program
  that needs it writes `from fractions import Fraction`.
