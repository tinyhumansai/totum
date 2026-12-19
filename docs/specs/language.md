---
description: The language reference. How a program is written and run, with a map of its parts and every word.
---

# The language

Totum programs are Python files that check science. This page says how a program is written and started. The
other pages, listed at the end, cover chemistry, numbers, claims, laws, and the limits.
The [vocabulary](language/vocabulary.md) includes numeric `atan`, bounded-domain `erf` and `gamma`, and real
`tan`, `sinh`, `cosh`, and `tanh` formulas made from the checked sine, cosine, and exponential operations.

[Integrals](integrals.md) can change variables by a polynomial map, or extend to positive infinity
when the antiderivative has a checked exponential tail.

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

[The command](command.md) has its options, what it prints, and every way that Python differs in a program.

A [law](language/laws.md) tests a concrete case. A law expressed as a comparison can also
be evaluated on unknown numbers after its range has been established in the proof. A classified
law names its source, fitted data, or the laws from which it follows.

A numerical claim can exhibit a [witness or counterexample](language/claims.md#existential-claims-and-refutations).
Use a polynomial term to choose a value for each admissible input to an existential claim.

## Measurements in proofs

`measured_unknown(name, value)` turns a measured `Quantity` into an unknown whose possible values
are the quantity's closed bounds. Its unit and the fact that the bounds came from a measurement
remain part of the proof:

```python totum
gravity = measured("6.67430(15)e-11 m^3 kg^-1 s^-2", "CODATA 2022")
G = measured_unknown("G", gravity)
assert G >= quantity("6.67425e-11 m^3 kg^-1 s^-2")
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
value that the theorem claims to cover.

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
- [Vectors and matrices](vectors.md): fixed-size exact vectors and matrices, including ranks and kernels of formula matrices with replayable proof identities.
- [Exact geometry](geometry.md): squared distances, cosines, and checked rotation orders of 2D and 3D lattices.
- [Matrix exponentials and linear motions](linear-motions.md): exact state formulas for theorems and Taylor bounds at rational times.
- [Tables](tables.md): read CSV columns as quantities, with their units, bounds, and sources.
- [Claims](language/claims.md): unit tests with `assert`, and the seven things that a passing claim can rest on.
- [Laws, searches, and worlds](language/laws.md): a law and its range, a reduction that replaces a simulation,
  a search for new laws, and a world with a clock.
- [Limits](language/limits.md): what the language does not do, in groups by topic, with a link to the page that
  explains each limit.

- [Finite state graphs](finite-states.md) describes explicit Boolean states, paths, and attractors.
- [Finite Markov processes](markov.md) describes exact finite transition matrices and a checked escape bound from supplied outward-rate bounds.

[Values](values.md) says what kind of value each word gives back.
The reusable `Motion` value and the exact affine equilibria it can derive are described under
[laws and worlds](language/laws.md#reusing-a-motion-in-proofs).
