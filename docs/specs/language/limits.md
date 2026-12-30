---
description: What the language does not do, in groups by topic, with a link from each limit to the page that explains it.
---

# Limits

Every tool stops somewhere. This page lists where Totum stops, so that you can tell a claim it cannot make from a
claim it got wrong. Read it before you build on a word you have not used yet, or when a program is refused and you
want to know whether that is a mistake or a limit.

This page is part of [the language reference](../language.md). Most limits are also on the page of the word they
belong to, and each group below links there.

A limit is a refusal with a message, and not a quiet guess. Here are four of them, as a program meets them:

```python totum
def refused(make):
    try:
        make()
    except ChemError as error:
        print(error)


@main
def four_refusals():
    """Print what Totum says when it is asked for more than it can give."""
    # Two reactions in one: the coefficients have no smallest answer.
    refused(lambda: balance(hydrogen + oxygen >> hydrogen_peroxide + water))
    # A SMILES line is one substance, so a line with two is refused.
    refused(lambda: read_smiles("CC.O"))
    # An exact amplitude of a 1009th of a turn would take too long to write down.
    refused(lambda: turn(1 / 1009))
    # This exact power needs a denominator with over two million bits.
    refused(lambda: quantity("0.5") ** 2_000_000)
```

It prints:

```text
the coefficients are not unique: this combines independent reactions
cannot read the SMILES 'CC.O': it holds several substances; read each part between dots on its own
an exact amplitude cannot hold 1009 steps around the circle, as it would be too slow; use phase(angle), which has a bound on its error
exact result exceeds 2000000 bits; keep the calculation in smaller numbers
```

## Real functions

[Incomplete Gamma](functions.md#incomplete-gamma) takes an exact dimensionless shape
above zero and at most 64. The median requires a shape from 1 to 64. These two words
operate on numbers and quantities.

## Laws and models

A law in the library is a statement of what people have found. Totum checks what follows from it.

- A [derived law](laws.md#core-derived-and-empirical-laws) can use symbolic law declarations
  and checked numerical comparisons from a theorem. The law's range must establish the
  theorem's hypotheses. Unfinished theorems are refused. The theorem and law share the same
  unknown objects. Analytic expressions must use declared unknowns and have a value in the
  range. Bounded agreement laws still use polynomials. Only extra model variables can be
  constrained by the proof context.
- Totum takes core laws as given. Testing a case against a law does not show that nature obeys it, and several laws are
  approximations, as their docstrings say. Each law has its range in [laws](laws.md#laws-and-the-library) and in
  [shortcuts and ranges](../ranges.md).
- The raw physics behind a [reduction](laws.md#reductions) is itself a model, such as molecules as hard balls. It
  may cut time or space into steps. A proved reduction bounds the error against a positive
  exact reference at a stated time. The motion must exist up to that time. The proof covers
  neither the discretization error of a trial nor departures from the model in nature.
- `read_nist_levels` reads local ASD CSV in cm⁻¹ with the uncertainty column enabled. It refuses
  qualified levels and missing uncertainties unless the caller explicitly allows rounding bounds.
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
- An [event that has to happen](../every-case/lasts.md#events-that-have-to-happen-and-clocks-that-start-again)
  (`first=`) is the only event of its `lasts`, takes `>=` or `<=` only, and is refused where its level may come to zero
  with no change and be left so. Nothing is said after events pile up, and `joined` does not take such a `lasts`. Its
  level takes no field, and a whole number in it is fixed. Inside `same_for_all`, a `when` of `so` names something
  that moves.
- A [`goes` with an event](../goes.md#a-motion-with-an-event) has one, that has to happen, and assumes nothing of
  what it steps; a `lasts_for` with one counts it. It has no past: `before=` with `events=` is refused, as the event
  comes at the first moment after the start and the past would need each of its steps undone. See
  [ADR 143](../../adr/0143-one-event-in-goes.md) and [ADR 144](../../adr/0144-questions-with-events.md).
- A step that [chooses](../every-case/lasts.md#events-that-choose) (`choose`) has at most eight guards, the same in
  every `choose` of its event, each a polynomial of plain unknowns with a rate or fixed, with `>=`, `<=`, `>` or `<`.
- [`settles_at`](../every-case/in-the-end.md#approach-a-named-equilibrium) takes autonomous
  polynomial rates with a closed bound on each moving coordinate. It checks the first Lyapunov
  derivative and up to four more derivatives. It gives no arrival time and takes no events or
  assumptions about what holds throughout a motion.
- [`periodic_orbit`](../rounds.md#a-return-map-on-a-section) takes two autonomous polynomial rates
  and a coordinate section with a transverse crossing. It certifies an orbit from some point
  in the interval. [`hopf_at`](../hopf.md) takes a planar rational polynomial family with one
  parameter and an exact point. It requires a nonzero trace derivative and Lyapunov coefficient.
- A world knows no events, such as a collision, other than what its rules do at each tick. See
  [worlds](../worlds.md).

## Numbers and amplitudes

- Pass numeric library arguments as exact numbers, quantities with the required units, or
  formulas where the law supports them. A Boolean in a numeric argument raises `ChemError`
  naming that argument before the law checks its range. For example, use the number `1`
  for a Mach number of one. A range query with `.applies(...)` returns `False` for a Boolean
  in a numeric argument. Parameters declared to accept truth values, such as flags, still take
  `True` and `False`.

- Exact division and powers in a program, exact quantities, and their unit conversions
  allow up to 2,000,000 bits in each part of a reduced result. See [size of exact
  results](numbers.md#size-of-exact-results).
- The second checker allows 131,072 bits in each part of a number that it works out exactly, as at a witness, and
  asks a power by its size before it makes it. The prover's exact quantities allow more, so it refuses first, in
  the checker's words, a case that the checker would refuse, as `x == 3**200` given `x**1000 > 0`: see
  [ADR 128](../../adr/0128-a-cap-on-the-exact-numbers-of-a-check.md). Each statement of a proof file may do 5,000,000
  units of work, about half a second, and 10,000 more for each byte it writes: see [ADR 129](../../adr/0129-bounded-work-for-every-check.md).
  The checker's own numbers, matrices, tubes, runs and walks are charged too, and what its runs keep counts: see [those charges](../../adr/0129-bounded-work-for-every-check.md#charges-outside-the-primitives).

- `celsius(x)` makes a temperature point from a plain Celsius coordinate. Kelvin `Quantity` values are
  differences, and pH and dB readings are separate bounded log values. See [values](../values.md#numbers)
  and [the number words](vocabulary.md#numbers-units-and-errors).
- `measured` refuses unregistered citations. A program cannot load two different declarations
  under one key. See [sources and conditions](numbers.md#sources-and-conditions).
- `turn` refuses numbers that would need over 256 fractions to write, such as a 1009th of a turn, or a 101st plus
  a 103rd. They would be too slow. Use `phase(angle)`, which has a bound on its error. See
  [exact amplitudes](numbers.md#exact-amplitudes).
- The numerical error function needs its whole input interval in `[-1, 1]`. Gamma
  takes a positive exact number or a formula proved positive. Tangent needs a
  nonzero cosine. See [the real function domains](functions.md).
- `exact_log(2)` has checked rational bounds. An equality that would give a rational witness an
  irrational value, such as `given(t == exact_log(2))`, has no such witness. See
  [the log of a number](../exp-log/exact-log.md).

- [Fresnel integrals](functions.md) take numeric dimensionless arguments. Each output radius
  includes the input radius, since neither integrand exceeds one in magnitude.

## Proofs for every case

The limits of proofs for every case, of motions, matrices, methods and the numbers that a motion defines, are on
[a page of their own](proof-limits.md), with those of moments one after another, of claims at the moments of `when`,
of questions about how a motion goes, of a moment that is assumed to come, of definitions whose rates divide, of the
least or greatest over a window, and of bounds on pi. Those of a bound on every partial derivative at once (`partials_at_most`) are on
[its page](bounds.md#where-it-stops): only in `show` and `everywhere`, an upper bound alone, and no prover step yet.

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
- [`gamma_integral`](../integrals.md#power-law-integrals-with-an-oscillating-tail) handles the
  power-law family with `Re s > 0` and `Re b > 0`, or nonzero purely imaginary `b` of known sign.
  The latter requires `Re s < 1` for ordinary convergence, or `abel=True` for the Abel limit.
  Only the principal branch is supported. Complex Gamma rules have no numeric examples, rates
  with changing arguments, or substitution into their arguments.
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

- [Exchange flux limits](../networks.md#a-network-with-a-boundary) are exact amounts per time,
  optionally per mass. They constrain individual boundary columns. They give neither reaction
  rates nor the fluxes that can occur together at steady state.
- [Network conservation checks](../networks.md#check-what-a-network-conserves) use exact
  rational arithmetic. Chemical balance requires formulas and charges. The ATP check
  covers one named ATP hydrolysis pool per call, with all exchanges closed and
  nonnegative flux in each declared direction.

- [Steady-state production proofs](../networks.md#production-at-steady-state) speak about the
  given matrix and limits. Ordinary reactions run forward. Use `weakly_producible` for
  the reversible, bound-free question. `at_most` requires a feasible steady state with a finite
  maximum. `blocked` and `coupled` require both signed bounds to be attained and zero.
  The exact search is for small
  networks and gives no performance guarantee at genome scale.

- A molecular drawing has no coordinate data, so it cannot report a molecule's distances or angles. Exact Euclidean
  points, squared distances, and cosines are available separately in [geometry](../geometry.md). A drawing cannot
  show a bond shared by three atoms, as in diborane, or handedness other than at an atom with four neighbours or
  three and a lone pair. See [bonds](chemistry.md#bonds).
- Two molecules that differ only in where their double bonds are count as one.
- InChI gives an amino acid and its form with a charge at each end the same text, so `read_inchi` gives the one
  with the fewest charges.
- Masses use the abridged IUPAC standard atomic weights and neglect the mass of electrons that ions gain or lose.
- `balance` fails if the coefficients are not unique up to scale.

- A [knockout](../networks.md#gene-essentiality) needs a gene in the supplied rules.
  The intact network must attain a finite positive maximum. A feasible knockout must
  attain a finite nonnegative maximum. Positive reaction lower bounds can make the
  knockout infeasible, which requires a Farkas certificate.

## Sequences and genomes

- `show_gene_reaction` retains its input coding sequences in the proof file, and its words print the
  code, each coding sequence, and each protein in full. Supply public reference sequences. A gene name,
  organism, or citation with a line break or another character that is not printable is refused. Translation needs a whole coding sequence, and the reaction needs an explicit
  organism and citation for each assignment.

- `read_gene_set` reads a local table with one contiguous DNA coding region and one annotated protein
  sequence per row. It requires a reference build in the file and a whole number of codons in every
  coding sequence. Use the library to check translation.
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
  The library and examples also test their import statements against this list, including statements in
  functions that checking does not call. `--certified` independently rechecks a theorem that
  directly returns a supported proof word. The return can be inside `with given(...)` and use the
  original Totum words. Other Python control flow remains in the execution of the program.

- `use("name")` looks beside the calling program and then in the library. A local program with the same
  name as a library program is refused, not preferred: `use` raises a `ChemError` that says to rename the
  local one. Every library file name is unique, so the name alone says which program is meant. A library program
  that uses its own sibling is not a collision. See [how `use` finds a program](../../../src/lib/README.md#how-use-finds-a-program).
- [Linear programs](../linear-programs.md) take constraints `A x <= b` with `x >= 0` and rational numbers.
  An unbounded optimum and a feasible system have no certificate of the other kind, and the search raises
  `ValueError`. The exact simplex suits small programs: sparse systems of 72 by 95 took 0.03 s, 150 by 200
  took 3 s, and 300 by 400 took 255 s.
- The [`statistics`](../../../src/lib/statistics/statistics.totum.py) program refuses floats. Its fits, updates and tests
  describe the stated model and exact data only, with no measurement error, selection, or model chosen after
  seeing the data. Poisson tails carry the error bound of `exp`, and a line fit needs two different x values.

## Existential claims

Explicit witnesses for `there_is` use exact polynomials in ordinary or whole unknowns, with
matching units. Bind each chosen unknown once. Terms are substituted simultaneously, so a term
may refer only to unbound unknowns. A bound whole unknown takes a whole constant. Claims that
use roots, waves, divisors with unknowns, or other derived atoms fall outside this rule.

Without a witness, `there_is` and `refutes` search finitely many exact points and refuse the claim
if the search finds none. A `refutes` witness assigns an exact constant to every unknown in the
target's givens and comparison. Point certificates support plain and whole unknowns.
Existential claims and refutations cannot be used as universal comparisons in `show`.

A question (`whether`) about numbers asks about one claim about numbers, and not about an unknown
with a bound below or a range, whose bound the words could not say. Its side no is one
exact point, as for `refutes`, so its claim and what is given are polynomials in plain or whole
unknowns; its side yes is a claim that `show` proves with `using`, not with `sos=`. It takes no field,
no partial derivative, no root of a box, and no unknown named pi, whose words would read as those of
another question. A question is not a fact that `show`, `using`, a law, or `joined` may use, even
one answered yes. `joined` builds only on claims about numbers and on the motion rules that the
second checker takes as links; it refuses `there_is`, `there_is_by`, `refutes`, `root_between`, and
every other rule. A question about a motion has its own limits, in
[proof limits](proof-limits.md#questions-about-how-a-motion-goes).

## Numbers the same for all

[`same_for_all`](claims.md#numbers-the-same-for-all) says that there are numbers, each made of its own list alone.
[ADR 110](../../adr/0110-numbers-the-same-for-all.md) says why each of these is so.

- A formula is made of the unknowns of its list by sums, products, and divisions, with exact numbers, so far. A root,
  pi, `exp`, `log`, a wave, a field, a whole number not in its list, a floor, a least, or an integral in it is
  refused, as the second checker works each number out exactly at the exact witness of the statement. In `tells`
  that stays so.
- A list holds plain unknowns and whole numbers that do not move, and no number: write out what an earlier number is
  made of. A number is a plain unknown, never a whole number.
- Several claims under one choice are 2 to 32, of one rule, all with `exact` or none, with one list of what is given
  of the lists, and the motions that define numbers written once
  ([ADR 140](../../adr/0140-several-claims-under-one-choice.md)).
- What is claimed of the numbers, and the bound of a number, is shown from what is given of the lists alone, with
  each number as a plain factor. What is taken for true at every moment, at first, or at an event, and names a
  number, has to name something that moves, and so does the comparison of `first`.
- In the rates, and in what is taken for true at first, at every moment, or of each motion of `goes`, no root, one
  over something, log, integral, or number that a motion defines is made of a number or a field that is chosen
  ([ADR 126](../../adr/0126-numbers-a-motion-defines-in-claims.md)): `sqrt(C - 2)` in a rate has no value at C = 0,
  and then no motion is spoken of. A polynomial that a bad choice makes false is not caught, nor a number that a
  motion defines at an unknown of rate 0 that starts at a chosen number
  ([ADR 137](../../adr/0137-numbers-a-motion-defines-in-the-rates-of-goes.md)). A root of what is
  written as a square, as `abs(x - C)` is, is taken. `sqrt(1 + C**2)` and `1 / (1 + C**2)` have a value for every
  C too, and are still refused, as only a square is read as written.
- `show` says one claim, with `show`, `lasts`, `happens`, `hits`, `eventually`, `settles`, `joined`, `tells`, or
  `goes`. It takes no cases, and a comparison that it asks says a second claim, which is refused: ask it around the
  word. Around `goes`, what is assumed of each motion and names a number has to name something that moves, and with
  `exact` a formula is made so that each number is a fraction, as in `tells`.
- No theorem can build on numbers the same for all yet, shown or stated. Only one around `show`, `tells`, or `goes`
  can be stated, as with `stated` alone.
- Premises at every point may stand around numbers alone
  ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)), but none may name a chosen number: a claim of
  the numbers alone at every point is said in `given`. A bound on a field made of a chosen number, as
  `F(y)^2 <= delta` in the epsilon-delta form, is said through one more fixed number d: the premise `F(y)^2 <= d` and
  the given `delta - d >= 0`, which names delta and something outside its list, so it is taken for true with the rest,
  as any such given is. Their example proofs take what is given but the formulas.
- A field that is chosen ([ADR 121](../../adr/0121-fields-known-to-exist.md)) has a witness that is a polynomial in
  its coordinates and its list: a division, a root, a jet, or another function is refused, even of the list alone, and
  so is a region on which the witness alone has a value. It may have whole powers of exact numbers above zero made of
  whole numbers of its list, as `2 ** -N`, and not `c ** N`, `2 ** (N / 2)` or `q ** N`
  ([ADR 123](../../adr/0123-whole-numbers-in-premises.md)); one said to be a polynomial has none of them
  ([ADR 139](../../adr/0139-a-chosen-field-said-to-be-a-polynomial.md)). A list holds no number, and a field only
  inside `stated`, and not a chosen one or in a polynomial's list
  ([ADR 157](../../adr/0157-a-field-chosen-after-fields.md)): what is taken for true of that field names nothing
  outside the lists, and nothing shows such a choice yet. It is chosen
  only for a motion of `lasts`, `happens`, `hits`, `eventually`, `joined`, `tells`, or `goes`. What is
  claimed of it names nothing outside the lists and its points, with a chosen number as a plain factor, and its
  `where` names no chosen number or field ([ADR 162](../../adr/0162-where-of-what-is-claimed-names-nothing-chosen.md));
  a premise that names it and something else is refused. A field that exists by an argument, as a fixed point or an
  invariant curve, can be stated, with a number that a motion defines at its value, and not shown
  ([ADR 156](../../adr/0156-numbers-a-motion-defines-in-what-is-claimed.md)): such a number reads no field through
  its motion but one in the list of a chosen field that the premise names, and has no root, one over, wave or log
  around or inside it.

## What a proof file may hold

The second checker reads a proof file within caps, so that a small file cannot make it work long, and
the prover refuses first what it would write past one, in the checker's words
([ADR 127](../../adr/0127-caps-as-a-proof-file-is-read.md),
[the sizes of a file](../certificates/format.md#the-sizes-that-a-file-may-have)). A name has at most
1,000 characters: of an unknown, a field, a whole number, a family, a motion of `follow`, a theorem
or a law. A field has an order of at most 32, or every order (`order=None`), and a jet an index of
at most 32. A proof is not written for a formula with a power above 1,000 or a number with more
than 4,300 digits in a part, for atoms nested deeper than 4,096, nor for a Hamiltonian of more
than 32 rows.
How long a statement's words may be, and its numbers, is in [ADR 129](../../adr/0129-bounded-work-for-every-check.md#printing).

## Names in the printed words

[`let`](claims.md#names-in-the-printed-words) names a formula for the words alone. What a name may be, what it
may not stand for, and how much the names may cost are listed with it, under
[the limits of names](claims.md#the-limits-of-names).
[ADR 124](../../adr/0124-names-in-the-printed-words.md) says why each of these is so.
