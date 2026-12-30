---
description: Every word a program is given, in tables by topic, with what each returns.
---

# Vocabulary

This page is the dictionary of the language. Look here when you meet a word, or when you want to know what a
program may say. It is part of [the language reference](../language.md).

A function that takes a substance or mixture also takes a formula or drawing, as in `mass(H * 2 + O)`.
[Values](../values.md) says what kind each result is, and what can be read from it.

Here a few words together, from chemistry and from numbers:

```python totum
@theorem
def burning_methane_keeps_its_carbon():
    """The carbon of methane is all in the carbon dioxide, and water weighs 18.015."""
    burn = balance(methane + oxygen >> carbon_dioxide + water)
    return count(C, burn.reactants) == count(C, burn.products) and mass(water) == exact("18.015")
```

The tables below hold every word, grouped by what it is for.

## Chemistry

Substances, reactions, and kinds of reaction. [Chemistry](chemistry.md) says how to write them.

| Name | Result |
| --- | --- |
| `molecule(atoms)`, `ion(atoms, charge)` | a substance; a drawing gives its own charge |
| `formula(x)` | what a substance is made of, without its bonds |
| `same_bonds(x, y)` | whether two drawings have the same bonds, ignoring hands and sides |
| `read_smiles(text)`, `read_inchi(text)` | a substance from a database |
| `dna(text)`, `rna(text)`, `protein(text)`, `read_fasta(path, kind)` | a strand or a protein as its letters, and a [FASTA file](../sequences.md) of them |
| `read_gene_set(path, dna)` | a local [table of annotated coding regions](../sequences.md#annotated-gene-sets), looked up by gene name |
| `read_genotypes(path)`, `read_genotypes(path, build=...)` | a person's [genotypes](../sequences.md#genomes), looked up by rsid: `genome["rs671"].alleles` |
| `read_nist_levels(path, source, allow_rounding=False)` | [NIST ASD energy levels](../tables.md#nist-energy-levels) with sourced wavenumbers and bounds |
| `read_csv_table(path, source)` | a table whose numeric columns carry the units in their headings and the source of measured cells |
| `write_smiles(x)` | a SMILES for a drawn substance |
| `reaction(x)` | the reaction; an error unless it is balanced |
| `network(reactions, composition=..., medium=...)` | a [reaction network](../networks.md) with exact stoichiometry and conservation, with optional atom balance and a boundary |
| `exchange(species, taken_up=..., given_off=...)` | one [boundary column](../networks.md#a-network-with-a-boundary) with unit-bearing limits |
| `medium(name, exchanges)` | a named set of [exchange bounds](../networks.md#a-network-with-a-boundary) |
| `consistent(model)` | positive rational weights conserved by every internal reaction, or a refusal |
| `check_balance(model, composition=...)` | a balance message, or a refusal for an imbalance or missing formula or charge |
| `no_atp_cycle(model, atp, adp, phosphate, proton, water, composition=...)` | `True` with [certified zero ATP hydrolysis flux](../networks.md#check-for-a-closed-atp-cycle) when every exchange is closed, or a refusal |
| `without(model, gene)` | remove ordinary reaction columns whose gene rule loses every alternative |
| `essential(model, medium, gene, flux_bounds=...)` | certify [loss of an objective](../networks.md#gene-essentiality) at steady state after deleting a gene |
| `at_most(model, medium, formula, flux_bounds=...)` | the maximum of a [linear flux formula](../networks.md#flux-bounds-at-steady-state), in exact units |
| `blocked(model, reaction, medium=..., flux_bounds=...)` | whether the stated reaction or exchange is always zero at steady state |
| `coupled(model, left, right, ratio, medium=..., flux_bounds=...)` | whether the left flux always equals the right flux times an exact rational ratio |
| `cannot_make(model, medium, species, flux_bounds=...)` | whether a [certificate](../networks.md#production-at-steady-state) rules out positive net production in the stated model |
| `weakly_producible(model, nutrients, species)` | whether reversible internal fluxes and the named nutrients can give positive net production, with a checked flux or conservation witness |
| `balanced(x)` | whether a reaction conserves every element and the charge |
| `balance(x)` | the reaction with its smallest whole coefficients |
| `mass(x)` | exact molar mass in g/mol; an error for elements with no standard weight |
| `charge(x)` | net charge |
| `count(element, x)` | number of atoms of an element, whatever their isotopes |
| `amount(species, x)` | how much of a species a mixture holds |
| `conserved(x, y)` | whether two mixtures have the same atoms and charge |
| `site(C, joined=4)`, `site(Cl, Br, I)` | an atom that takes part in a kind of reaction; `charge`, `unpaired`, `joined`, and `hydrogens` narrow it |
| `arrow(a, a - b)`, `arrow(a - b, b, electrons=1)` | a pair of electrons, or one, that moves |
| `mechanism(sites, *arrows)` | a kind of reaction; call it with molecules for all it can do to them |
| `simulate(reactions, start, steps)` | the mixture after up to `steps` firings |
| `describe(x)` | a printable summary |

A reaction also has `.reactants`, `.products`, and `.reverse()`.

## Numbers, units, and errors

Exact numbers, numbers with a unit, and numbers with a bound on their error. See [numbers](numbers.md).

| Name | Result |
| --- | --- |
| `exact(text)` | an exact number; a whole number or fraction stays as it is |
| `quantity(text, kind=...)` | an exact number with units; `kind` explicitly names a quantity kind where dimensions are ambiguous |
| `measured(text, source_key, temperature=..., ph=..., sample=..., organism=...)` | a measured number with a registered citation and optional exact conditions, sample and organism |
| `source(key, title, ...)`, `source(key)` | register or retrieve a named edition with a year, DOI, or URL |
| `celsius(value)` | a `TemperaturePoint` in °C; use a K `Quantity` for a temperature difference |
| `ph(concentration)` | a bounded `LogReading` from a concentration in mol/L |
| `decibels(power_ratio)` | a bounded `LogReading` from a dimensionless power ratio, using 10 log₁₀ |
| `agrees(x, y)` | whether two quantities could be equal, given their errors |
| `agrees(x, y, within=z)` | the same, if their errors together are at most `z` |
| `with digits(n):` | keeps `n` digits of inexact numbers, from 48 to 3000, instead of 48 |
| `sqrt(x)` | square root; also of a quantity whose unit is a square |

## Waves, powers, e, and log

Functions of a number or of an unknown. See [real functions with bounds](functions.md) for the series, derivatives, and domains.

| Name | Result |
| --- | --- |
| `exp(x)`, `log(x)` | e to a power, and the natural logarithm. Of an unknown, `exp(x)` has any `x` without a unit, and `log(x)` is made only where `x > 0` is shown: [exp and log of an unknown](../exp-log.md) |
| `x ** y` | a power. A whole number as the power is the product. Of an unknown, a half is `sqrt`, and any other power is `exp(y * log(x))`, for a base that is shown above zero: [a power that is not a whole number](../exp-log/powers.md) |
| `exact_log(n)` | the natural logarithm of an exact number above zero, with checked rational bounds, for proofs: `exact_log(2) / k` is a half-life. `log(2)` has digits and a bound: [the log of a number](../exp-log/exact-log.md) |
| `sin(x)`, `cos(x)`, `pi`, `pi_angle`, `angle(name)`, `integer(name)`, `whole_turn(k)` | waves, with angles in radians; `pi` is bounded for numeric arithmetic and uses `pi_angle` when multiplied by a formula |
| `atan(x)` | the arctangent of a dimensionless number or formula; numeric results carry a guaranteed bound |
| `erf(x)` | the error function of a dimensionless formula; a numeric input interval must lie in `[-1, 1]` |
| `fresnel(x)` | the bounded Fresnel integrals C and S at a dimensionless number |
| `complex_gamma(a, y)` | real and imaginary formulas for Gamma of `a + i*y` in the right half-plane and on the nonzero imaginary axis |
| `gamma_axis_norm(y)` | the squared magnitude of Gamma of `i*y`, with checked reflection for nonzero `y` |
| `lower_gamma(a, x)`, `gamma_median(a)` | bounded area below an endpoint and the endpoint at half the complete Gamma area |
| `gamma(x)` | Gamma of an exact positive number or of a dimensionless formula shown positive |
| `tan(x)` | `sin(x) / cos(x)`; a formula needs `cos(x) != 0` to be shown, and a quantity needs a cosine interval that excludes zero |
| `sinh(x)`, `cosh(x)` | `(exp(x) - exp(-x)) / 2` and `(exp(x) + exp(-x)) / 2`; `x` is dimensionless |
| `tanh(x)` | `(exp(x) - exp(-x)) / (exp(x) + exp(-x))`; `x` is dimensionless, and the existing exponential facts prove the denominator is nonzero |

## Claims and proofs

The plainest claims, and the words that begin a proof for every case. See [claims](claims.md) and [proofs for every case](../every-case.md).

| Name | Result |
| --- | --- |
| `assert x == y` | checks one line, without a name |
| `@theorem`, `@theorem(example=[x == 2, ...], example_time=...)` | checks that a function returns `True`; a theorem can be called inside another claim. An example checks its stated goals at exact values or against a verified bounded motion path, but is not a proof for every value. For `happens` and `settles`, `example_time` asks for a verified finite run from those values |
| `there_is(claim, witness=None)`, `refutes(theorem, witness=None)` | [exhibit a polynomial term](claims.md#existential-claims-and-refutations) meeting a claim, or exhibit an exact point where a numerical theorem fails. Either can search for an exact rational point when the witness is omitted; the certificate checker evaluates the point again |
| `same_for_all(numbers, of=..., show=..., polynomial=[...])` | shows that there are [numbers the same for all](claims.md#numbers-the-same-for-all), each made of its own list alone, with which what `show` says is so; `numbers` pairs each with its formula, which is in the certificate and not in the words, and inside `stated` they are the numbers alone. It may choose a [field](claims.md#fields-that-are-known-to-exist) too, paired with a polynomial witness, and `polynomial` lists the fields it [says are polynomials](../choices.md#a-field-that-is-a-polynomial). `show` may give a [list of claims](../choices.md#several-claims-under-one-choice) under the one choice. No theorem builds on it yet |
| `claimed_everywhere(claims, at=[y, ...], where=[...], show=...)` | inside the `show` of `same_for_all`, [claims what holds at every point](claims.md#fields-that-are-known-to-exist) of a field that it chooses, shown with the witness put in from what is given of the lists alone; inside `stated` it may hold [a number that a motion defines](../choices.md#a-number-that-a-motion-defines-at-what-is-chosen) at the field's value; `show` then says the claim that may use it, or a list of them, each of which has it |
| `whether(claim, yes=False, no=None, using=())` | [asks a question](claims.md#questions): whether a claim holds in every case. `yes=True` shows it, and `no=[(x, 1)]` (or `no=True`, to search) gives an exact point at which it fails. The words are the same either way; the side is the last line |
| `whether(lambda by: goes(..., by=by), yes=..., no=fails_at(point, clock, fails, shown_by, lasting, sure))`, `fails(form, part, claim, then, each, deadline, after, moment)`, `other_side(ways, fails, clock, assuming, sure)` | [asks how each motion goes](../goes.md#questions-about-how-a-motion-goes): `yes` shows the `goes`, and `no` gives a point, a `goes` from it that goes `other_side(...)`, and a `lasts_for` that says how long it goes on, or for ever; `sure=[(i, j, D)]` gives a moment that what is asked assumes to come a deadline D |
| `let(name, formula)` | the formula itself, with a [name that the printed words use](claims.md#names-in-the-printed-words): a line `name stands for ...` first, or in the lines of the motion whose own unknowns it is of, then the name wherever its formula is |
| `sorry(why)` | stands in for a step of a proof that is [still missing](../sorry.md) |
| `with stated(why):` | `show`, `tells`, `goes`, and `whether` inside it, and `same_for_all` around `show`, `tells`, or `goes`, [state a piece](../sorry.md#stating-a-piece) for every case and show nothing; what is shown from it rests on it, also in the [certificate](../certificates.md#open-statements) |
| `unknown(name, unit, above=, below=, between=, whole=, role=, description=, definition=)` | an unknown with a role and meaning, and optional strict bounds, a closed interval, or whole-number kind; `definition` makes a derived name return its formula directly |
| `measured_unknown(name, value)` | an unknown within a measured quantity's closed bounds; proofs that use it rest on the measurement |
| `motion([(state, rate), ...])`, `motion_a + motion_b` | reusable state rates accepted by motion proofs; addition sums rates of shared states; `model.equilibrium(state)` derives a coordinate of a nonsingular affine system of up to six states |
| `follow(..., at_time=t1, least={"m": f}, greatest={"top": g})`, `definition.bound("m")(A)`, `over_window(definition, "m", at=[...], by=theorem)`, `in_window(definition, "m", at=[...], by=theorem)` | [the least or greatest over a window](../every-case/least-over-a-window.md): the greatest number that f is not below (or the least that g is not above) at any moment from the start at A to the time, while the motion goes on; `over_window` gives it a value and facts from a `lasts` about the motion, and `in_window` one more from a `lasts_for` ([ADR 148](../../adr/0148-the-least-or-greatest-over-a-window.md)) |
| `follow(name, rates, of=[...], start=[(x, X), ...], clock=s, until=g >= 0)`, `follow(..., at_time=tau, along=[(a, [(x, dx), ...])], names=[let(...), ...], order=K)`, `ends(definition, at=[...], first=theorem, goes=theorem)`, `at_end(definition, at=[...], first=theorem)` | [numbers that a motion defines](../every-case/numbers-a-motion-defines.md): `definition.end(x)(A)` is x at the first moment at which g >= 0, from the start at A, and `definition.end(x, by=a)(A)` its derivative in a, `by=[a, a]` one of order 2 through K, said and not shown; `ends` and `at_end` in `using` of `show` give them a value and facts from a `joined` with `first` and a `lasts_for` about the motion |
| `tangent(rates, along=[(x, dx, ...), ...], direction=[...] or moving=L)` | a motion with [derivatives in the start](../every-case/joining.md#derivatives-in-the-start) up to order 12: each derivative changes by the variational equations, along a direction or in a number moved wherever it is; a tangent of a tangent gives mixed ones; its rates may hold fields, of one order more than their derivatives in the rates of the derivatives. `joined`, `tells` and `goes` start each where it has to and say what it is |
| `given(x > y)`, `show(x > y, using=[...])`, `show(x > y, using=[...], rates=..., start=[...])`, `show(x >= y, sos=[(weight, polynomial), ...])`, `show(x >= y, sos=True)`, `change(x, rates)`, `lasts(rates, always)`, `lasts(rates, always, so, when)`, `event(steps, when)`, `event(steps, first)`, `choose(cases, otherwise)`, `happens(goal, rates, counts_down, by)`, `returns(goal, rates, cycles, by)`, `eventually(goal, rates, by, throughout)`, `hits(level, rates, rising_by, clock, deadline)`, `settles(formula, rates, at, within, never_below)`, `gronwall(g, rates, grows_by, adds, starts_below, growth, total)`, `lift_angle(x, z, rates, theta, throughout)`, `no_closed_orbit(rates, weight, where)`, `joined(theorems, rates, always, once)`, `joined(..., by=(clock, deadline))`, `joined(..., first=g >= 0)`, `joined(..., first=g >= 0, after=True, comes=theorem, up_to=[...])`, `joined(..., then=[moment(...)])`, `repeats(steps, start, keeps, using=[earlier])`, `for_each_n(count, claim, each, large)`, `geometric_sum(ratio, first)`, `counted_geometric_sum(ratio, first)`, `power_series_tail(point, size, shrink, majorant, coefficient, power, power_size)` | claims, searches for exact counterexamples, proofs [for every case](../every-case.md), and after any number of steps; `hits` shows a [first hit](../first-hits.md), and by when; `joined` with `by` says that its moment comes by a deadline, and with `first` that it is the first at which something is so ([joining](../every-case/joining.md#by-a-deadline-and-the-first-moment-of-something)), with `after` the first after the start, with `comes` that it comes, with `up_to` what is so up to it, and with `then` [moments one after another](../every-case/joining.md#moments-one-after-another), `always` from the last one on; an `if` on unknowns [takes cases](../cases.md) |
| `settles_at(formula, rates, at=, within=, lyapunov=, box=, always=)` | [a bounded polynomial motion continues forever and approaches a named equilibrium](../every-case/in-the-end.md#approach-a-named-equilibrium) |

## Intervals, integrals, vectors, and finite sets

Claims about how a formula changes between two points, about the sum of a change, and about a few small kinds of value. See [intervals](../intervals.md) and [integrals](../integrals.md).

| Name | Result |
| --- | --- |
| `increases(F, by=u, start=a, end=b, strict=True)`, `mean_value(f, by=u, start=a, end=b, lower=m, upper=M)`, `taylor_bound(f, by=u, at=a, end=b, order=n, bound=M)` | claims that a formula does not fall (or strictly rises with `strict=True`) on an interval, the [mean value theorem](../intervals.md) as an inequality, and the Taylor remainder bound; Taylor can find a conservative polynomial bound when `bound` is omitted |
| `field(name, unit, of=[x, ...], order=n)` | a callable scalar [field of unknown shape](../language.md#fields-of-unknown-shape) with continuous derivatives through order `n`, at most 32, or of every order with `order=None` |
| `with everywhere(claims, at=[y, ...], where=[...], example=[(F, polynomial), ...]):` | takes for true that claims about [fields hold at every point](claims.md#what-holds-at-every-point) `y` where `where` holds, for the motion claims inside, and for a claim about numbers that `show` makes ([premises around numbers](premises-around-numbers.md)); the example fields show that it can be met |
| `partials_at_most(f, of=[x, ...], orders=(a, b), bound=B)` | the claim that each partial derivative of `f` (a formula or a list) in `x, ...` of order `a` to `b` has a value and is at most `B` in size, for `show` and `everywhere`: see [a bound on every partial](bounds.md) |
| `first_order(f, eps)` | the coefficient of `eps` at zero in a smooth formula, including field applications and partial derivatives, holding the other inputs fixed. With `factored=True`, gives the value and coefficient as a pair that preserves sums and products |
| `partial(f, x)` | a formula for the derivative in the real unknown `x`, holding other independent unknowns fixed and differentiating through field applications. Use it again for repeated or mixed derivatives. Use it in `given` to restrict a [jet at the application point](../language.md#fields-of-unknown-shape). |
| `pulled_back(metric, to)` | express a metric at `x = to(y)` on the new coordinates `y` using the Jacobian of `to`. |
| `root_between(f, by=u, start=a, end=b, rising_by=c, at=r)` | claims that `f` is zero at exactly one number `r` between the ends, from a sign change and a rise: the intermediate value theorem and the mean value theorem, see [roots](../roots.md); `f` is as for `increases`, `c` is above zero, and `r` is a new unknown that nothing else speaks of |
| `along_segment(f, [x, y], [a, b], [c, d], by=t)` | `f` at the point `(a, b) + t * ((c, d) - (a, b))`, as a formula of `t`, so that `increases`, `mean_value`, and `taylor_bound` from 0 to 1 are about `f` between two points |
| `indexed(n, invariant)`, `i.position`, `i.family(name, unit)`, `i.sum(term, through=False)`, `i.product(factor, through=False)` | prove comparisons of [sums and products over indexed families](../series.md#indexed-families-sums-and-products) for every length |
| `sum_prefix(term, by=n, closed=formula)`, `product_prefix(factor, by=n, closed=formula)` | proves the stated closed form for the first n indexed terms, using [induction](../series.md#closed-forms-for-indexed-prefixes) |
| `vector(x, y, z)`, `matrix([a, b], [c, d])`, `dot(u, v)`, `cross(u, v)`, `norm_squared(u)`, `det(m)`, `transpose(m)`, `m @ v` | [fixed-size vectors and matrices](../vectors.md), written out as scalar formulas; `dot` conjugates the left vector for exact algebraic entries |
| `integral(F, rates, by=x, start=a, end=b)` | the definite integral of how fast the exhibited `F` changes along `rates`, from `a` to `b`, by [FTC part 2](../integrals.md); `F` is a polynomial in `x` and fixed names, with e to a power of these, or in the narrow fragment `x`, `sin(x)`, `cos(x)` and fixed ordinary coefficients; with a log, a division, or a root it needs the order of its ends and a value at each point between them. Use `end=None` for positive infinity with a checked exponential tail. |
| `gamma_integral(a, y, r, w, abel=False)` | real and imaginary parts of the principal-branch Euler integral with `s = a + i*y` and `b = r + i*w`, with ordinary and Abel convergence rules |
| `integral_substitution(F, by=x, via=(u, g), start=a, end=b)` | two definite integrals related by the polynomial map `x = g(u)`, with checked derivatives and ends |
| `by_parts(u, v, rates, by=x, start=a, end=b, at_start=[(e, e_a)], at_end=[(e, e_b)])` | integration by parts: the open integral of `u v'` and the integral of `u' v`, whose value is `[u v]` at the ends less the first; see [integrals](../integrals/by-parts.md) |
| `abs_wave_integral(F, rates, by=t, wave=sin(t), start=a, end=b, factor=P)` | the integral of `P * \|sin t\|` or `P * \|cos t\|`, split where the wave changes sign, with `F` changing at `P * wave`; `F=None` gives a window with no value, bounded by another by [the window rule](../integrals/waves.md) |
| `least(a, b, c)`, `greatest(a, b, c)` | the least, or the greatest, of finitely many written-out polynomials in unknowns: a number that is one of them and not above (or below) any of them, as in [finite sets](../finite-sets.md); only for claims about numbers |

## Linear programs

| Name | Result |
| --- | --- |
| `show_gene_reaction(data, enabled=True)` | certify translation and a Boolean gene rule given cited protein assignments, using data prepared by `cells_gene_reactions` |
| `optimum(objective, constraints)`, `infeasible(constraints)` | the exact optimum or a Farkas proof of infeasibility for constraints `A x <= b`, `x >= 0`; search returns primal and dual witnesses that are checked again: [linear programs](../linear-programs.md) |
| `inverse(m)`, `rank(m)`, `null_space(m)`, `left_kernel(m)`, `char_poly(m)`, `rank_certificate(m)` | [exact matrix operations](../vectors.md); formula rank and kernels need proven pivots and a provable null basis. Formula inverses need a proven nonzero determinant. `rank_certificate` writes a standalone rational rank witness |
| `point(x, y)`, `distance_squared(p, q)`, `cosine(u, v)`, `crystallographic_restriction(transform, metric)` | [exact geometry](../geometry.md), with a check of the possible orders of 2D and 3D lattice rotations |
| `root_in(equations, variables, box)` | a [unique polynomial root in a box](../roots.md#a-unique-root-in-a-box), with exact symbolic `coordinates` for later proofs |
| `stable_at(rates, variables, point, lyapunov=None)` | [local asymptotic stability](../stability.md) of a polynomial equilibrium with a supplied witness or an exactly discovered rational Lyapunov matrix, with reusable exact Routh–Hurwitz evidence |
| `unstable_at(rates, variables, point, eigenvalue, eigenvector)` | checks a supplied positive rational eigenpair of the exact Jacobian as a sufficient witness of local instability |
| `expm(matrix, time)`, `linear_motion(matrix, initial)` | a [matrix exponential](../linear-motions.md), with a rational value and bound at rational time, or an exact formula at symbolic time with supplied rational eigenvalues, and the motion from an initial state |
| `two_state_relaxation(forward, reverse)` | equilibrium population and decay rate for a [two-state process](../markov.md#two-state-relaxation) |
| `markov_chain(rows)`, `continuous_markov_chain(rates)`, `expectation(probabilities, values)`, `finite_state_projection_bound(outward_rate, duration)`, `finite_state_projection_certificate(outward_rates, initial, duration)` | [finite Markov processes](../markov.md), with exact expectations and independently checked bounds from supplied outward rates |
| `check_krawczyk_certificate`, `check_stability_certificate`, `check_routh_hurwitz_certificate`, `check_instability_certificate`, `check_crystallographic_certificate` | independently check a recorded witness for a root, stable equilibrium, Routh–Hurwitz condition, unstable equilibrium, or lattice rotation in 2D or 3D |
| `check_linear_program_certificate`, `check_exponential_certificate`, `check_linear_motion_certificate`, `check_markov_certificate` | independently check recorded exact witnesses for optimization, matrix exponentials, linear states, and finite stochastic systems |
| `check_partial_derivative_certificate` | independently check a standalone polynomial partial derivative in exact dimensionless variables |
| `check_rank_certificate` | independently check rational matrix rank from a nonzero minor and an identity-normalized null basis |

## Following motions and searching for what lasts

Words that look for what a motion keeps, or follow a motion from a box. See [finding what lasts](../discovery.md).

| Name | Result |
| --- | --- |
| `kept(rates)`, `rising(rates, during)`, `reasons(rates, always, start)` | [searches](../discovery.md) for what a motion never changes, and for why something lasts |
| `reaches(rates, start, goal, within)`, `arrival(rates, start, goal, within)` | [follows](../orbits.md) every motion from a box to a goal, with a bound on each error; rates can include division, roots, exp, and log; `reaches` shows it, while `arrival` only gives the bounds, which show nothing until they are passed to `reaches` |
| `encloses(rates, start, time, goal, always)`, `enclosure(rates, start, time, of)` | [holds](../flows.md) the one motion from an exact start in boxes for a stretch of time, showing that it exists and is the only one; rates can include division, exp, and log; `enclosure` only gives the bounds |
| `emerges(rates, clock, series, until, goal, remainders)` | [shows](../singular.md) that one motion is regular at a singular point, as its series plus a remainder in a box, and where it is when the clock is `until`; for rates that have a denominator that is 0 where the motion begins |
| `periodic_orbit(rates, section=state, level=number, interval=(low, high), within=time)` | [shows](../rounds.md#a-return-map-on-a-section) that some nonconstant planar orbit starts on the section interval and returns to itself |
| `comes_back(theorem, rates, clock=None)` | [shows](../rounds.md) that a motion goes round for ever. Supply a clock for an exact start, or a `periodic_orbit` theorem for an existential return |
| `handed_over(first, second)` | [puts together](../orbits.md#rates-that-change) two `reaches` theorems whose rates differ, the second going on from the goal of the first. What the second starts from has to follow from the first, and the evidence no longer lists it |
| `hopf_at(rates, variables, parameter, point, kind=..., crossing=...)` | [shows](../hopf.md) a nondegenerate planar Hopf bifurcation and the direction of its trace crossing |
| `tells(rates, start, endings, method)` | [shows](../methods.md) that one method says how a motion ends, for every exact start, and always stops |
| `ending(name, says(...), some)`, `says(once, always, for_each, by, first, after, then, comes, up_to, so, when, sure)`, `moment(once, first, after, by, comes, up_to)` | [one way](../methods.md#what-an-ending-is) in which a motion can go, and what that means; `then` holds later moments, each made with `moment`, [one after another](../every-case/joining.md#moments-one-after-another); `so` with `when` is what is so [at the moments](../methods.md#claims-at-some-moments) at which all of `when` is; `sure=True` is for what `goes` assumes: [the moment comes](../goes.md#a-moment-that-is-assumed-to-come) |
| `asks(claim, yes, no)`, `goes_on(to)`, `goes_by(theorem)`, `answers(ending, because, some)` | [what a method is made of](../methods.md#what-a-method-is): a question, a step, the method of another theorem, and an answer |
| `goes(rates, start, ways, assuming, throughout, by, exact, before)`, `goes(..., events=[event(steps, first)])` | [shows](../goes.md) that each motion from a start, that goes as `assuming` says, goes one of `ways` for the rest of its life, with no method; `before` says what each was [before its start](../goes.md#a-motion-with-a-past), of the motion run back; its rates and ways may have [fields](../goes.md#fields-and-premises), with premises at every point, and its rates [numbers that a motion defines](../goes.md#numbers-that-a-motion-defines-in-the-rates), by their value |
| `either_fixed(claim, yes, no)`, `either(claim, yes, no, bounded, for_good, clock, after)` | [a split](../goes.md#splits) for `by` of `goes`: of the fixed numbers by a comparison, or of the motions by the whole life of a claim, each side a theorem that used `goes` |
| `that_says.where([(N, f)])` | a part of what `goes` assumes, with a formula of what never changes for each number of its `for_each`, for `because` of a way |
| `lasts_for(until, rates, clock, box, at_end, always, never_falls)` | [shows](../methods.md#a-method-that-follows-the-motion) that a motion goes on until its clock is `until`, as `lasts` keeps it in a closed box where its rates are smooth, and what is so then |
| `moves_on(to, by, because)`, `answers(..., later=True)`, `tells(..., place, so_far, tau)` | [a method that follows the motion](../methods.md#a-method-that-follows-the-motion): a step that follows it for a time to a new place, and an answer from where it is |

## Laws and reductions

Words that state a rule of nature, and a formula that replaces a simulation. See [laws, searches, and worlds](laws.md).

| Name | Result |
| --- | --- |
| `@law` | tests a concrete case, or gives a comparison when called with unknown numbers |
| `@law(when=range)` | the same, for a law whose range can be computed |
| `@law(over=..., source=...)`, `@law(over=..., fitted_on=...)` | declare a [core or empirical law](laws.md#core-derived-and-empirical-laws) |
| `@law(over=..., from_=...)` | prove a [derived law](laws.md#core-derived-and-empirical-laws) from symbolic laws and checked theorems |
| `@law(always=reason)` | states why a law has no narrower range |
| `@law(..., context=..., assuming=...)`, `@law(..., agreement=True)` | share variables in a derivation, or compare observations with bounded error |
| `@reduction(of=raw, tried=cases, within=share)` | states a formula that replaces a simulation, with trials and an optional proof against an exact motion |
| `@fit(using=data)` | records the table cells used by an already fitted formula; those cells cannot test it |
| `thing(name, ...)` | something that exists, with its properties, which nobody can change later: `thing("photon", charge=0, spin=1)` |

## Amplitudes and chance

Complex quantum amplitudes, and random outcomes that repeat. See [exact amplitudes](numbers.md#exact-amplitudes).

| Name | Result |
| --- | --- |
| `amplitude(re, im)` | a complex quantum amplitude, with `.probability` and `.conjugate` |
| `phase(angle)` | the amplitude of size one at an angle in radians |
| `turn(share)` | the exact amplitude of size one at a share of a whole turn: `turn(1 / 4)` is i |
| `sample(chances, n, seed)` | `n` random outcomes, the same every time for one seed |

## Worlds and records of a search

Things with a clock and rules, and the record of a search. See [worlds](../worlds.md) and [records](../records.md).

| Name | Result |
| --- | --- |
| `world(tick)` | an empty world with a clock, which ticks in 1 ms unless told otherwise |
| [`finite_states`](../finite-states.md) | an explicit Boolean graph with checked claims about paths and attractors |
| [`check_state_certificate`](../finite-states.md) | whether reachable states and components agree with a graph record |
| `@rule`, `@rule(reverses=True)` | says how fast things in a world change |
| `@question(holds=claims, fails=claims)` | lists cases that judge the guesses of a search, once it gives the known answers |
| `record(question, file)` | keeps every guess of a search, and what became of it |

## Programs

The words that start a program, and that build one program on another.

| Name | Result |
| --- | --- |
| `@main` | marks the function that the program starts from |
| `use(name)` | checks another program and returns a namespace of its public names |
