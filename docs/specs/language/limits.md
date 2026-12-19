---
description: What the language does not do, in groups by topic, with a link from each limit to the page that explains it.
---

# Limits

Every tool stops somewhere. This page lists where Totum stops, so that you can tell a claim it cannot make from a
claim it got wrong. Read it before you build on a word you have not used yet, or when a program is refused and you
want to know whether that is a mistake or a limit.

This page is part of [the language reference](../language.md). Most limits are also on the page of the word they
belong to, and each group below links there.

A limit is a refusal with a message, and not a quiet guess. Here are three of them, as a program meets them:

```python totum
def refused(make):
    try:
        make()
    except ChemError as error:
        print(error)


@main
def three_refusals():
    """Print what Totum says when it is asked for more than it can give."""
    # Two reactions in one: the coefficients have no smallest answer.
    refused(lambda: balance(hydrogen + oxygen >> hydrogen_peroxide + water))
    # A SMILES line is one substance, so a line with two is refused.
    refused(lambda: read_smiles("CC.O"))
    # An exact amplitude of a 1009th of a turn would take too long to write down.
    refused(lambda: turn(1 / 1009))
```

It prints:

```text
the coefficients are not unique: this combines independent reactions
cannot read the SMILES 'CC.O': it holds several substances; read each part between dots on its own
an exact amplitude cannot hold 1009 steps around the circle, as it would be too slow; use phase(angle), which has a bound on its error
```

## Laws and models

A law in the library is a statement of what people have found. Totum checks what follows from it.

- Only [symbolic declarations](laws.md#core-derived-and-empirical-laws) with polynomial
  comparisons can serve as proof premises. A citation alone records provenance. A derivation
  can share model variables across its premises, but cannot hide a condition on a caller's
  arguments in its proof context.
- Totum takes core laws as given. Testing a case against a law does not show that nature obeys it, and several laws are
  approximations, as their docstrings say. Each law has its range in [laws](laws.md#laws-and-the-library) and in
  [shortcuts and ranges](../ranges.md).
- The raw physics behind a [reduction](laws.md#reductions) is itself a model, such as molecules as hard balls. It
  may cut time or space into steps, and its bounds then do not cover the size of the steps.
- `@fit` marks an already fitted formula and the table cells used to choose it. Totum does not find the
  coefficients; it refuses to compare predictions with those same cells, including arithmetic copies.
  See [fitting a formula](../tables.md#fitting-a-formula).
- A file of proofs says what follows from a law, and not that nature obeys it. See
  [the second checker](../certificates.md#limits).

## Searches and worlds

[Finite state graphs](../finite-states.md) have up to 4,096 explicitly listed Boolean states with one to 64 coordinates each. A claim about a graph is relative to its transition table.

The [finite-state projection bound](../markov.md#finite-markov-chains) proves an escape-probability bound only from outward-rate bounds supplied by the caller. It does not derive those bounds or model a countable process.

These words look for something, or follow things in time. They give data, and a result of "nothing found" is not a
proof.

- `kept`, `rising`, and `reasons` give data, not proofs. An empty list does not show that nothing is kept
  or rises, and `rising` looks at only some sums. See [finding what lasts](../discovery.md).
- `simulate` fires the first reaction in the list whose reactants are all present. It has no rates,
  temperatures, or equilibria.
- `Motion.equilibrium` solves affine rates for at most six states when their matrix is provably
  nonsingular. It refuses nonlinear rates or a matrix that may be singular. A zero rate at the
  derived point does not show that the motion approaches it or is stable. See
  [laws and worlds](laws.md#reusing-a-motion-in-proofs).
- [`settles_at`](../every-case/in-the-end.md#approach-a-named-equilibrium) takes autonomous
  polynomial rates with a closed bound on each moving coordinate. It checks the first Lyapunov
  derivative and up to four more derivatives. It gives no arrival time and takes no events or
  assumptions about what holds throughout a motion.
- A world knows no events, such as a collision, other than what its rules do at each tick. See
  [worlds](../worlds.md).

## Numbers and amplitudes

- `celsius(x)` makes a temperature point from a plain Celsius coordinate. Kelvin `Quantity` values are
  differences, and pH and dB readings are separate bounded log values. See [values](../values.md#numbers)
  and [the number words](vocabulary.md#numbers-units-and-errors).
- `turn` refuses numbers that would need over 256 fractions to write, such as a 1009th of a turn, or a 101st plus
  a 103rd. They would be too slow. Use `phase(angle)`, which has a bound on its error. See
  [exact amplitudes](numbers.md#exact-amplitudes).
- `exact_log(2)` has no digits, so it is not compared with a decimal, and bounds on it are shown by hand. A time
  cannot be given as equal to it. See [the log of a number](../exp-log/exact-log.md).

## Proofs for every case

The [rank and kernels of a formula matrix](../vectors.md#rank-and-kernels-of-formula-matrices) need
enough pivots that are provably nonzero and a kernel basis valid throughout the current givens.

[Symbolic matrix exponentials](../linear-motions.md#use-a-state-in-a-theorem) use a dimensionless
time formula and require the full rational spectrum of a rational matrix of size one to six.
A nilpotent matrix uses rate zero by default.

These limits are about what the prover can show for numbers that nobody has chosen. The prover also refuses a
claim that it cannot show, with a case if it finds one.

- `increases`, `mean_value`, and `taylor_bound` are for polynomials, waves, roots, quotients, `exp`, and `log`,
  where the proof shows that each denominator, each root, and each log has a value between the ends. They give an
  inequality and no point `c`, and no strict form. A root is refused at a point where it is zero. `show` does not
  look for the formula whose rate gives a claim: you write it. See [intervals](../intervals.md).
- A power of an unknown that is not a whole number or a half is `exp` of a `log`, so its base has to be shown above
  zero, and `(-1) ** n` is refused for a whole `n`. Six of its laws need a hint. See
  [a power that is not a whole number](../exp-log/powers.md).
- `show(..., sos=...)` checks a supplied sum of positive rational multiples of polynomial squares. The claim has
  to be polynomial and `>= 0`; squares must use plain unknowns and have the same unit when squared. Their exact
  sum must equal the claim. With `totum[sos]`, `sos=True` searches for squares under the same rules. It considers
  at most 48 monomials before filtering by units. See [finding a sum of squares](../every-case.md#finding-a-sum-of-squares).
- A claim that chose by what is given in it, or by the side of an `if`, must change nothing outside itself. It
  is looked at through names, lists, dicts, sets, objects, classes, functions, iterators, and generators, but not
  into objects of Totum, objects written in C, or an error that the program catches. A cache of `functools`
  forgets instead. See [ADR 69](../../adr/0069-choices-stay-in-their-claim.md).
- `least` and `greatest` are of finitely many written-out polynomials in unknowns. There is no set type, no index
  range with a symbolic length, and no change of a least, and it cannot be put in for another name. See
  [least and greatest](../finite-sets.md).
- A theorem that speaks of unknowns has to show something about them on some path, or it is refused. An unproved
  theorem also needs `@theorem(example=[x == 2, ...])`; Totum checks the givens and goals at those exact values.
  This catches a false goal but does not prove it for every value. `encloses` also checks an exact start against
  its verified tube, and `reaches` checks a verified path from its starting box. With `example_time`,
  `happens` checks the endpoint goal and `settles` checks its bound and direction over a finite run.
  These runs use the [enclosure checker](../flows.md), with polynomial bounds and rates that can include division, exponential, and log. The check reads names
  in the theorem and in functions it calls. An unknown reached only through an attribute, as in
  `state.x is not state.y`, is not seen. See [ADR 67](../../adr/0067-a-theorem-has-to-show-what-it-speaks-of.md)
  and [examples for unknowns](../language.md#examples-for-unknowns).
- A root or a log that cancels is still asked to have a value, as a division that cancels is. See
  [what cancels still counts](../every-case-trust.md#what-cancels-still-counts).
- The rate added up by [`returns`](../returns.md) must be a polynomial in the countdown with
  fixed coefficients. A division by the countdown or dependence on another moving unknown is refused.

## Integrals

An `integral` is for a narrow set of formulas, and the page on integrals gives the exact edge. The short version:

- An `integral` is for polynomials and e to a power of them, with a separate path for polynomials in `t`,
  `sin(t)`, and `cos(t)` (also multiplied by e to a polynomial) on the exact rate map `t' = 1`. That path has
  only zero, fixed ordinary-angle, and whole-turn ends.
- With a log, a division, or a root, an integral has its value only between ends in a known order, where each of
  them has a value, and it does not move in a motion.
- Waves do not mix with logs, division, or roots. Positive infinity needs an exponential tail
  with negative rational slope. Substitution of the integration variable uses a polynomial map
  with finite ends. Theorem placement uses the endpoint value of a total integral.
  See [definite integrals](../integrals.md).
- `abs_wave_integral` splits only at the half multiples of pi, takes no `t` in its factor, and gives a symbolic
  end a value only for an antiderivative that is zero where the wave is. See
  [the size of a wave](../integrals/waves.md#what-it-does-not-do).
- `by_parts` is the only rule that lets an unknown change along an integral, and it leaves one of its two
  integrals open. See [integration by parts](../integrals/by-parts.md#what-it-does-not-do).

## Lattice rotations

- The [crystallographic check](../geometry.md#rotations-of-periodic-lattices) takes integer matrices of determinant
  one in two or three dimensions, with a matching positive definite rational Gram matrix. It checks a supplied
  rotation of the lattice. Finding symmetries of a crystal's atomic arrangement requires more information.

## Chemistry and drawings

- A molecular drawing has no coordinate data, so it cannot report a molecule's distances or angles. Exact Euclidean
  points, squared distances, and cosines are available separately in [geometry](../geometry.md). A drawing cannot
  show a bond shared by three atoms, as in diborane, or handedness other than at an atom with four neighbours or
  three and a lone pair. See [bonds](chemistry.md#bonds).
- Two molecules that differ only in where their double bonds are count as one.
- InChI gives an amino acid and its form with a charge at each end the same text, so `read_inchi` gives the one
  with the fewest charges.
- Masses use the abridged IUPAC standard atomic weights and neglect the mass of electrons that ions gain or lose.
- `balance` fails if the coefficients are not unique up to scale.

## Sequences and genomes

- A sequence is letters, not atoms. `read_genotypes` reads only the raw files of 23andMe and AncestryDNA, and does
  not move positions from one reference genome to another. See [sequences and genomes](../sequences.md).

## The checker and Python

- The `totum` command supplies the names a program is given. For plain Python and editor tools, import
  those names from `totum.prelude`. See the [editor setup](../command.md#let-your-editor-know-the-names)
  and [how Totum runs Python](../command.md#python-in-a-program).
- `--evidence` records imported modules while a program runs, including modules imported with
  `__import__` and modules reached through `use`. The allowed standard-library roots are `array`, `bisect`,
  `collections`, `copy`, `dataclasses`, `fractions`, `functools`, `itertools`, `operator`, `textwrap`, `types`,
  and `zlib`, as well as `totum`. Direct imports of `comb`, `factorial`, `gcd`, `isqrt`, `lcm`, and `perm`
  from `math` are allowed. `import math`, other imports from `math`, `random`, and `decimal` are outside imports.
  This records imports observed during execution. `--certified` independently rechecks a theorem that
  directly returns a supported proof word. The return can be inside `with given(...)` and use the
  original Totum words. Other Python control flow remains in the execution of the program.

## Existential claims

Explicit witnesses for `there_is` use exact polynomials in ordinary or whole unknowns, with
matching units. Bind each chosen unknown once. Terms are substituted simultaneously, so a term
may refer only to unbound unknowns. A bound whole unknown takes a whole constant. Claims that
use roots, waves, divisors with unknowns, or other derived atoms fall outside this rule.

Without a witness, `there_is` and `refutes` search finitely many exact points and refuse the claim
if the search finds none. A `refutes` witness assigns an exact constant to every unknown in the
target's givens and comparison. Point certificates support plain and whole unknowns.
Existential claims and refutations cannot be used as universal comparisons in `show`.
