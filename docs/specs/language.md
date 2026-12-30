---
description: The language reference. How a program is written and run, with a map of its parts and every word.
---

# The language

Totum programs are Python files that check science. This page says how a program is written and started. The
other pages, listed at the end, cover chemistry, numbers, claims, laws, and the limits.
The [real functions](language/functions.md) include `atan`, `erf`, `gamma`, `tan`, `sinh`, `cosh`,
and `tanh`, with numeric bounds and derivative rules for formulas. The numeric functions
`lower_gamma` and `gamma_median` enclose the incomplete Gamma area and its half-area endpoint.
Use `fresnel(x)` for the two bounded Fresnel integrals at a numeric, dimensionless argument.

[Integrals](integrals.md) can change variables by a polynomial map, or extend to positive infinity
when the antiderivative has a checked exponential tail. The [Euler integral rule](integrals.md#power-law-integrals-with-an-oscillating-tail)
also checks ordinary convergence and Abel limits for oscillating power laws, using [complex Gamma](language/functions.md#complex-gamma).

A [derived law](language/laws.md#core-derived-and-empirical-laws) names checked theorems
and symbolic laws in `from_=`. The [limits for laws](language/limits.md#laws-and-models)
describe the proof obligations and supported formulas.

## Programs

A program is a Python file named `*.totum.py`. It is given every word of Totum, every element, and every
common molecule without importing them, as if it began with `from totum import *`. A name the program
defines itself, such as its own `water`, replaces Totum's from then on. For editor completion and type
checking, a program can [import its names from `totum.prelude`](command.md#let-your-editor-know-the-names).

`totum FILE...` runs each program and reports problems as `file:line: error: message`. It exits with 1 if
there were any. Given a folder, it checks every program inside.

Every false theorem or assertion is reported. Any other error stops that program, because later lines may
depend on the one that failed. Float literals are rejected before the program runs: `18.015` is not exactly
18.015, so write `exact("18.015")`.

Two operators differ from Python, which would round them to floats. Dividing whole numbers gives an exact
fraction, so `1 / 10 + 2 / 10 == 3 / 10` is true. A negative power, such as `10**-1`, is exact too. Comparing
a float made any other way, such as by `math.sqrt(2)`, is an error. Printing one is fine.
[Exact division and powers have a size limit](language/numbers.md#size-of-exact-results).

[The command](command.md) has its options, what it prints, and every way that Python differs in a program.

A [law](language/laws.md) tests a concrete case. A law expressed as a comparison can also
be evaluated on unknown numbers after its range has been established in the proof. A classified
law names its source, fitted data, or the laws from which it follows.

A numerical claim can exhibit a [witness or counterexample](language/claims.md#existential-claims-and-refutations).
Use a polynomial term to choose a value for each admissible input to an existential claim.

## Numbers the same for all

`same_for_all(numbers, of=..., show=...)` shows that there are numbers, each made of the unknowns of its own list
alone, with which what `show` says is so: one bound for every start of a spring, or for every eps a delta made of eps
alone. `numbers` pairs each number with its formula, and `show` runs with each formula given. The formulas are in the
file of proofs and not in the words, so two proofs with two formulas print one text, and a goal stated with the
numbers alone prints it too. A formula is made of sums, products, and divisions, so far, and no theorem builds on
the result yet. See [the claims page](language/claims.md#numbers-the-same-for-all), its
[limits](language/limits.md#numbers-the-same-for-all), and [ADR 110](../adr/0110-numbers-the-same-for-all.md).

It may choose a field too, with a witness that is a polynomial in its coordinates and list: "there is a field U,
made of k alone besides (q), with which at every point y: U'(y) == k y, and ...". `claimed_everywhere(claims,
at=[...], show=...)` inside `show` says what is claimed of it, shown with the witness put in
([claims](language/claims.md#fields-that-are-known-to-exist), [ADR 121](../adr/0121-fields-known-to-exist.md)).
Inside `stated` it may hold a motion's number ([ADR 156](../adr/0156-numbers-a-motion-defines-in-what-is-claimed.md)),
and its list a field of the statement, `of=[(Z, [k, D])]`: "made of the field D, k"
([fields made of fields](choices.md#a-field-made-of-fields-of-the-statement)). `polynomial=[U]`: a polynomial with
fractions for its coefficients ([choices](choices.md#a-field-that-is-a-polynomial)). `show` may give a list of
claims, each so with the one choice ([several claims](choices.md#several-claims-under-one-choice)). A `with
everywhere` block may stand around numbers alone too: "there is C, made of k alone, such that for every push F with
|F| <= eps ...", if no premise names a number ([ADR 122](../adr/0122-premises-around-numbers-and-in-goes.md)).

`let(name, formula)` names a formula for the printed words: `r stands for sqrt(x**2 + y**2)`, then `r` wherever that
root is. A name of a motion's own unknowns, in the rates of `follow`, is printed inside that motion's lines. See
[names in the words](language/claims.md#names-in-the-printed-words) and
[names inside a definition](language/claims.md#names-inside-a-definition).

## Measurements in proofs

`measured_unknown(name, value)` turns a measured `Quantity` into an unknown whose possible values
are the quantity's closed bounds. Its unit, citation, and reported conditions remain part of
the proof.

```python totum
gravity = measured("6.67430(15)e-11 m^3 kg^-1 s^-2", "nist-codata-2022")
G = measured_unknown("G", gravity)
assert G >= quantity("6.6738e-11 m^3 kg^-1 s^-2")
```

The interval uses the uncertainty rule documented for [`measured`](language/numbers.md). Both
endpoints are possible values, and evidence for a passing claim says that it rests on measurements.

## Examples for unknowns

An unknown may be declared as a `state`, `parameter`, `constant`, or `tolerance`, with a short
`description`. The default role is `parameter` for existing programs. `totum --evidence` shows the
unknowns named by each theorem grouped by role and meaning. A formula that is only a name for an
expression can use `unknown("name", unit, role="derived", description="...", definition=formula)`;
the formula itself is used in proofs, so it adds no independent value.

An exact example checks that a theorem's goal is true at one chosen value. It catches a false goal
before anyone tries to prove it, but it does not show that the goal holds for every value:

```python totum
x = unknown("x")


@theorem(example=[x == 2])
def x_is_positive():
    with stated("x is positive"):
        return show(x > 0)
```

Write one equality for each unknown in the case, as in `given(..., example=[...])`. The
checker reads each as an unknown and its exact value, the same assignment format as the
rational witnesses in a [proof file](certificates.md). It checks the givens and then the goals.
An unproved theorem about unknowns needs a checked example. Its proof still has to cover every
value that the theorem claims to cover. The one exception is a theorem that shows only methods
(`tells`, `goes`): no exact instance follows a method, or a whole life, through time, so it stays a listed
gap with no example.

### Examples of motion

For `happens` and `settles`, give an exact positive `example_time` in the units of the
motion. The checker starts at the example's values, checks the givens there, and follows
the motion for that time in [verified boxes](flows.md).

```python totum
x = unknown("x")


@theorem(example=[x == 0], example_time=2)
def passes_one():
    return happens(x > 1, [(x, 1)], counts_down=1 - x, by=1)
```

Here `x` is 2 at the end of the run, so the goal `x > 1` holds there. Pick a time at which the
goal is true. The example tests the endpoint, so a goal that was true earlier and became
false again can fail the example. The run also checks `throughout` over the whole interval.

A `settles` example checks `throughout`, the floor or ceiling, and the direction of change
over the interval. Supply the start and the fixed inputs of the motion. The `at` unknown names
a limit and `within` names an arbitrary margin. Neither needs a value in the example. The
finite run leaves later behavior and the value of the limit to the general proof.

The run uses the rates supported by [`encloses`](flows.md), including division, exponential,
and log, and checks polynomial bounds. If the checker cannot
establish a comparison from its boxes, it refuses the example. For a theorem using `encloses`
or `reaches` directly, the already verified path supplies the check and the example must meet
its exact start or starting box. Other motion goals have no bounded example check.

## Partial derivatives

Give each coordinate its own real `unknown`, then build a formula from them. `partial(f, x)`
differentiates `f` in `x`, holding the other unknowns fixed. The result is a formula with the
unit of `f` divided by the unit of `x`. To take another derivative, apply `partial` again.

```python totum
@theorem
def a_polynomial_solves_the_heat_equation():
    x, t = unknown("x"), unknown("t")
    u = x**2 + 2 * t
    return show(partial(u, t) == partial(partial(u, x), x))
```

The theorem holds for every real `x` and `t`. A [written proof](certificates.md) retains the
derivatives and checks them along with the equation. Give domain conditions before
differentiating, for example a strictly positive time for the heat kernel. See the
[limits](language/limits.md) for what formulas and claims can be used.

## Fields of unknown shape

Use `field` to prove a pointwise claim for every sufficiently differentiable scalar profile.
Declare the field's value unit, its ordered coordinates, and the highest derivative order needed.
Call the field at a point to get a formula that `partial` can differentiate by the chain rule.

```python totum
@theorem
def every_traveling_profile_solves_the_wave_equation():
    x, t = unknown("x"), unknown("t")
    F = field("F", "1", of=[x], order=2)
    u = F(x - t)
    return show(partial(partial(u, t), t) == partial(partial(u, x), x))
```

This proves the unit-speed wave equation for a traveling profile with two continuous derivatives.
`order=None` is "through every order", with each index at most 32 ([ADR 160](../adr/0160-fields-of-every-order.md)).
At a point, the field's value and its derivatives form a *jet*. Each derivative has one count per
coordinate. Reversing the order of mixed partials gives the same counts and the same jet entry.
Each differentiation divides the unit by the unit of the axis. A counterexample can assign an
exact coordinate point and exact values to the jet entries there.

Use `given` to restrict a derivative at the field's application point. An explicit example
can use the derivative itself to name one jet entry. Here `slope == 0` in the example assigns
the first derivative of `F` at `x == 0`.

```python totum
@theorem
def a_flat_profile_is_stationary_at_its_phase():
    x, t = unknown("x"), unknown("t")
    F = field("F", "1", of=[x], order=1)
    u = F(x - t)
    slope = partial(u, x)
    with given(slope == 0, example=[x == 0, t == 0, slope == 0]):
        return show(partial(u, t) == 0)
```

Give an exact number for each coordinate and each jet entry in the premises. An assignment
must isolate one entry, such as a field value `F(x)` or its derivative `partial(F(x), x)`.
Applications of the same field at the same evaluated point share every jet entry. If the
profile slope vanishes on a neighborhood, the theorem applies at every phase in that
neighborhood. A premise about one point supplies only the jet at that point.

A field may be in the rates and claims of `lasts`, `happens`, `hits`, `eventually`, `joined`,
`tells`, and `goes`, and `with everywhere(...)` takes for true what holds of it at every point: see
[fields in motions](language/claims.md#fields-in-motions) and
[what holds at every point](language/claims.md#what-holds-at-every-point). The block may stand around a claim
about numbers that `show` makes too: see [premises around numbers](language/premises-around-numbers.md). One claim
`partials_at_most(f, of=[...], orders=(a, b), bound=B)` bounds every partial derivative of order `a` to `b` at
once: see [a bound on every partial](language/bounds.md).

## First-order parts

Use `first_order(f, eps)` for the coefficient of a small parameter `eps` about zero.
For a pendulum with time scaled so that gravity divided by length is one, its angular
acceleration is `-sin(angle)`. Its linear term is `-angle`.

```python totum
@theorem
def pendulum_acceleration_near_rest():
    angle = unknown("angle")
    return show(first_order(-sin(angle), angle) == -1)
```

Totum differentiates the formula in the selected real unknown and evaluates the
derivative at zero, holding the other inputs fixed. The coefficient has the unit of
`f` divided by the unit of `eps`. Multiply by `eps` to get the linear term in the unit of
`f`. The [written proof](certificates.md#partial-derivatives-and-evaluation-at-zero)
replays both steps and checks that the source is smooth at zero. If building the source
needs a condition, such as a positive denominator, give it while building the formula.
The zero-slice check uses only givens independent of the selected parameter. For a
[field application](#fields-of-unknown-shape), the chain rule raises the derivative index in
each moving argument's slot. Evaluation then puts the parameter at zero in every argument
of each field value or derivative. A source can include `partial` steps, which the written
proof replays before extracting the coefficient.

Use `factored=True` when the source is a large sum of products. Lift each factor once,
then add, subtract, negate or multiply the resulting pairs. Each pair gives its
`.value` and `.coefficient` at zero. The checker uses the sum and product rules directly.
If a factor vanishes at zero, only its coefficient times the other factor's value
contributes to the product coefficient.
A pair cannot be divided or raised to a power, a pair cannot be subtracted from a number
(lift the number first), and a pair is not compared: compare its `.value` or `.coefficient`.
Each of these raises an error that says so.

```python totum
@theorem
def coefficient_of_a_factored_product():
    eps = unknown("eps")
    left = first_order(2 + eps, eps, factored=True)
    right = first_order(3 * eps + eps**2, eps, factored=True)
    product = left * right
    return show(product.value == 0) and show(product.coefficient == 6)
```

## Derivatives in the start

Use `tangent(rates, along=[(x, dx), ...], direction=[...])` to follow how a motion's state at a
time changes with its start. Each `dx` gets the rate that the chain rule gives, the first
variational equations, and `joined` starts it at its part of the direction:

```python totum
q, w, u, z, t = unknown("q"), unknown("w"), unknown("u"), unknown("z"), unknown("t")
swing = tangent([(q, w), (w, -sin(q)), (t, 1)], along=[(q, u), (w, z)], direction=[1, 0])


@theorem
def it_grows_at_most_as_e_to_twice_the_time():
    return lasts(swing, always=[], never_falls=[1 - (u**2 + z**2) * exp(-2 * t) >= 0])


@theorem
def a_pendulum_let_go_higher_swings_at_most_e_to_the_time_as_far():
    return joined(
        [it_grows_at_most_as_e_to_twice_the_time],
        swing,
        always=[exp(2 * t) - u**2 - z**2 >= 0],
        start=[t == 0],
    )
```

The written proof says that u and z are the derivatives of q and w at the same time after a start
moved along (1, 0), and the second checker differentiates the rates again. The words print one line
for the rates of u and z, which `--evidence` lists. Give more unknowns for higher orders,
`along=[(q, u, uu), (w, z, zz)]`, and `moving=L` in place of `direction` for the derivative in a
number that never changes, moved wherever it is; a tangent of a tangent gives mixed derivatives. The
rates may hold a field: of one order more than its derivatives in the rates of the derivatives where the start
moves its arguments or they hold the moved number, and of at least j + K at a clock the start does not move, for a
derivative of order j in the rates and derivatives in the start of order K
([ADR 138](../adr/0138-fields-in-the-rates-of-derivatives-in-the-start.md)). With `said=True`, only in a stated
`goes` or `tells`, no rate or start of a derivative is written: any order to 12 is said and not worked out, and only
the goal, always or so of a way speaks of one ([ADR 155](../adr/0155-derivatives-in-the-start-said.md)). The
moment is held: see [joining theorems](every-case/joining.md#derivatives-in-the-start),
[ADR 116](../adr/0116-derivatives-in-the-start.md) and
[ADR 125](../adr/0125-higher-derivatives-in-the-start.md).

## Numbers that a motion defines

`follow(name, rates, of=[...], start=[(x, X), ...], clock=s, until=g >= 0)` names a motion whose unknowns, at the
first moment at which g >= 0, are numbers of its arguments: `flight.end(s)(u, h)` is how long a ball thrown at u
from the height h is in the air. A claim of `show` may speak of them, with `ends(flight, at=[u, h], first=...,
goes=...)` in `using`, which gives them a value from a `joined` with `first` and a `lasts_for` about the motion, as
it is written. `along=[(u1, [(y, dy), ...])]` adds derivatives in an argument, and `flight.end(y, by=u1)(u, h)` is
the derivative of the landing height, with the moment moving too, and `names=[let(...), ...]` names parts of the rates
of those derivatives for the words; with `order=K`, `by=[u1, u1]` is a derivative of order 2, said and not shown.
Inside `stated`, `by=u1` is said too, and needs no `along` ([ADR 155](../adr/0155-derivatives-in-the-start-said.md)).
Such numbers may be in the rates of a motion (of `goes` at arguments that are
polynomials in plain unknowns, moving or fixed), in what it says, as `H - top.end(y)(p, w) >= 0` that lasts, and in
`goes`, `tells` and `same_for_all`, with `example` and `meets=[...]` for a start; the start and the time may have roots
of the arguments, built with `where=[...]`. So may rates that divide, as `lambda: [(x, 1 / x), (s, 1)], where=[x > 0]`:
a wrong `where` is not refused, and `max(x, -x)` is then x. A definition's rates may hold numbers of an earlier
definition, by value at plain unknowns (ADR [145](../adr/0145-definitions-whose-rates-hold-another-definitions-numbers.md)),
and fields of the statement (ADR [146](../adr/0146-fields-inside-a-definition.md)). See
[numbers that a motion defines](every-case/numbers-a-motion-defines.md), and ADRs
[119](../adr/0119-numbers-a-motion-defines.md), [120](../adr/0120-numbers-a-motion-defines-in-rates.md),
[126](../adr/0126-numbers-a-motion-defines-in-claims.md), [134](../adr/0134-definitions-whose-rates-divide.md),
[136](../adr/0136-names-inside-a-definition.md), [137](../adr/0137-numbers-a-motion-defines-in-the-rates-of-goes.md)
and [149](../adr/0149-derivatives-of-any-order-of-numbers-a-motion-defines.md).
With `at_time`, `least={"m": f}` (or `greatest=`) names the least of f over the window up to that time, shown by
`over_window` and `in_window`: see [the least or greatest over a window](every-case/least-over-a-window.md).

## Changing metric coordinates

Use `pulled_back(metric, to)` to express a metric in new coordinates. If `x = to(y)`,
the result at `y` is `Jᵀ g(x) J`, with each Jacobian entry computed by `partial`.

```python totum
@theorem
def stretching_one_coordinate_changes_its_metric_entry():
    y = unknown("y")
    metric = pulled_back(lambda x: [[1]], lambda y: (2 * y,))
    return show(metric(y)[0][0] == 4)
```

Pass one distinct real unknown per new coordinate and give the map and metric
domains before evaluating the pull-back. The tensor formula works for a singular
Jacobian too. To identify two coordinate charts, establish a smooth local inverse
on their overlap. The [cosmos library](world/cosmos.md#the-cosmos) uses the formula for
Schwarzschild and for a plane wave with a Rosen coordinate singularity.

## Periodic motions and bifurcations

[`periodic_orbit`](rounds.md#a-return-map-on-a-section) checks that some start on a planar section
returns to itself after a positive time. Pass the theorem to `comes_back` to prove it repeats
for ever. [`hopf_at`](hopf.md) checks a local bifurcation at an exact equilibrium by checking
the trace crossing and the sign of the first Lyapunov coefficient.

## Motions whose rates change

`reaches` follows one set of rates. A law that changes where something crosses a mark, such as a density that jumps at a
pressure, is two sets, and two `reaches`. [`handed_over(first, second)`](orbits.md#rates-that-change) says that the
second goes on from where the first ends, and checks that the second's start follows from the first's goal.

## Named limits of motions

Use [`settles_at`](every-case/in-the-end.md#approach-a-named-equilibrium) to prove that a
polynomial motion continues forever and approaches a chosen equilibrium. It checks a compact
bound and a Lyapunov polynomial. See the [limits](language/limits.md#searches-and-worlds).

## Where a program starts

Mark the function that a program starts from with `@main`:

```python totum
# `balance` finds the smallest whole numbers that make the reaction balance.
burn = balance(methane + oxygen >> carbon_dioxide + water)


@theorem
def nothing_is_lost():
    """Mass is kept: what reacts weighs as much as what it makes."""
    return mass(burn.reactants) == mass(burn.products)


@main
def burn_methane():
    """Print the balanced reaction."""
    print(burn)
```

`totum FILE` first runs the file from top to bottom, checking each claim. Then, if there were no
problems, it calls the `@main` function, wherever in the file that is. What a program shows never rests on
a claim that turned out false.

Write what the program prints in a comment just above `@main`, so a reader sees the result without running it:

```python
# Prints:
#
#     C3H8 + 5 O2 -> 3 CO2 + 4 H2O
#
@main
def burn_propane():
    print(balance(propane + oxygen >> carbon_dioxide + water))
```

Every program in `examples/` does this, and a test fails if the comment differs from what it really prints.

- `use` checks a program but does not start it, so a program can be run by itself and also be built on by
  others. It returns a namespace of that program's public names. A local program cannot share a name with
  a library program, so it cannot silently replace one.
- A program has at most one `@main`. It takes no arguments and is not inside anything else.
- An `assert` inside it is an error, because `use` would skip it. Write claims outside.
- It is optional. A program that only defines laws, or only tests claims, does not need one.

## Exchanges and media

`exchange(species, taken_up=..., given_off=...)` gives a network column that crosses the
boundary. `medium(name, exchanges)` names unit-bearing limits that a theorem can use.
In a [network with a boundary](networks.md#a-network-with-a-boundary), internal reactions
conserve atoms and charge. The [limits](language/limits.md#chemistry-and-drawings) say
which fluxes the checker can compare.

## Network conservation

`consistent(model)` gives positive rational weights conserved by every internal
reaction. `check_balance(model)` checks atoms and charge and refuses missing data
with a separate diagnostic. `no_atp_cycle(model, atp, adp, phosphate, proton, water)`
certifies that a named ATP pool cannot support sustained hydrolysis with every
exchange closed. See [network conservation](networks.md#check-what-a-network-conserves)
for the inputs and the witnesses.

## Gene rules in proofs

To read a local table of annotated coding regions, use [`read_gene_set(path, dna)`](sequences.md#annotated-gene-sets).

Use `use("cells_gene_reactions")` to associate a protein with a reaction using `catalyses`.
Its `gene_reaction_data` prepares public coding sequences and cited assignments for
`show_gene_reaction(data, enabled=True)` in a theorem. The checker replays translation and the Boolean rule.
See [gene rules and their evidence](cell-model-limits.md#gene-rules-and-their-evidence).

Pass `gene_rules` and an `objective` to `network` to check a single gene deletion.
`without(model, gene)` removes each reaction that loses every alternative.
`essential(model, medium, gene)` proves a positive intact objective together with zero
after deletion or an infeasible knockout. Use it as the direct return of a theorem for
`--certified`. See [gene essentiality](networks.md#gene-essentiality)
for the scope and proof inputs.

## Production at steady state

Use `cannot_make(model, medium, species)` as a theorem's direct return to certify a production ceiling or infeasibility
under the stated bounds. Use `weakly_producible(model, nutrients, species)` to check the
matrix with every internal reaction reversible. [Production in a network](networks.md#production-at-steady-state)
shows what each certificate says.

Use `at_most(model, medium, formula)` to find the exact maximum of a linear flux formula.
Use `blocked(model, reaction)` to certify zero flux and `coupled(model, left, right, ratio)`
to certify a fixed relation between two fluxes. See [flux bounds at steady state](networks.md#flux-bounds-at-steady-state).

## The parts of the reference

Use `show(claim, sos=True)` with `totum[sos]` to search for an exact sum of squares for a
polynomial inequality. See [the example and limits](every-case.md#finding-a-sum-of-squares).

Each page below is a part of this reference. Start with the one that matches what you want to do.

- [Chemistry](language/chemistry.md): how to write a formula, a bond, a reaction, and a sequence, and which
  molecules come ready to use.
- [Vocabulary](language/vocabulary.md): every word of the language in tables by topic, with what each
  returns. Look here when you meet a word.
- [Numbers](language/numbers.md): quantities with units, numbers with a bound on their error, and exact
  amplitudes made of turns, affine temperature points, and logarithmic readings.
- [Real functions with bounds](language/functions.md): numeric domains and exact derivative rules.
- [Vectors and matrices](vectors.md): fixed-size exact vectors and matrices, including ranks and kernels of formula matrices with replayable proof identities.
- [Exact geometry](geometry.md): squared distances, cosines, and checked rotation orders of 2D and 3D lattices.
- [Matrix exponentials and linear motions](linear-motions.md): exact state formulas for theorems and Taylor bounds at rational times.
- [Tables](tables.md): read unit-labeled CSV and NIST ASD energy-level exports with bounds and sources.
- [Claims](language/claims.md): unit tests with `assert`, and the things that a passing claim can rest on.
  [Joining theorems](every-case/joining.md#what-each-proof-contributes) explains what `show` and
  `joined` can use from earlier proofs.
- [Laws, searches, and worlds](language/laws.md): a law and its range, a reduction with trials or a proved error bound,
  a search for new laws, and a world with a clock.
- [Indexed sums and products](series.md#indexed-families-sums-and-products): prove a comparison
  for every finite prefix of a family.
- [Limits](language/limits.md): what the language does not do, in groups by topic, with a link to the page that
  explains each limit. It also states the `use` rule that a local program
  cannot hide a library program, and the limits of [linear programs](linear-programs.md) and the `statistics` program.
  [ADR 105](../adr/0105-fields-of-unknown-shape-and-first-order-parts.md) records fields of unknown shape and the design for first-order parts.
  [ADR 112](../adr/0112-fields-in-motions.md) to [ADR 114](../adr/0114-differentiate-an-identity-on-an-open-set.md)
  record fields in motions, what holds at every point, and its derivatives.
- [Limits of proofs for every case](language/proof-limits.md): where proofs for every case stop, of motions,
  matrices and methods, of moments one after another, of claims at the moments of `when`, of questions about how a
  motion goes, of motions with a past, of a moment that is assumed to come, of definitions whose rates divide, and of
  bounds on pi.

- [Finite state graphs](finite-states.md) describes explicit Boolean states, paths, and attractors.
- [Finite Markov processes](markov.md) describes exact finite transition matrices, two-state relaxation, and checked escape bounds.

[Values](values.md) says what kind of value each word gives back.
The reusable `Motion` value and the exact affine equilibria it can derive are described under
[laws and worlds](language/laws.md#reusing-a-motion-in-proofs).
