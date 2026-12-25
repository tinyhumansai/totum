<div align="center">

<a href="https://tinyhumansai.github.io/totum/"><img src="https://tinyhumansai.github.io/totum/cards/home.jpg" alt="Totum, a formal programming language to understand our entire world, beside models of methane and water" width="800"></a>

# Totum

**A formal programming language to understand our entire world, with the laws of nature built in.**

[![PyPI](https://img.shields.io/pypi/v/totum?style=flat-square)](https://pypi.org/project/totum/)
[![CI](https://img.shields.io/github/actions/workflow/status/tinyhumansai/totum/ci.yml?branch=main&style=flat-square&label=CI)](https://github.com/tinyhumansai/totum/actions/workflows/ci.yml)
[![License: GPL-3.0](https://img.shields.io/badge/license-GPL--3.0-f4c430?style=flat-square)](https://github.com/tinyhumansai/totum/blob/main/LICENSE)

[Learn it in fifteen minutes](https://tinyhumansai.github.io/totum/learn/) ·
[Try it in your browser](https://tinyhumansai.github.io/totum/play/) ·
[Documentation](https://tinyhumansai.github.io/totum/) ·
[Discord](https://discord.tinyhumans.ai/)

</div>

Write down a claim about the world, and Totum checks whether it holds. Does this reaction balance?
Does this satellite stay in orbit? If a claim is false, Totum points to the line and says why.

Programs are Python files that end in `.totum.py`. They can use a library of over 300 programs
that state the laws of nature, from quarks to the expansion of the universe.

## A first program

This one burns methane, the main part of natural gas. Save it as `burn.totum.py`:

```python totum
methane = molecule(C + H * 4)
oxygen = molecule(O * 2)
carbon_dioxide = molecule(C + O * 2)
water = molecule(H * 2 + O)
# `>>` is the arrow of a reaction. This line is an error unless both sides have
# the same atoms and the same charge.
burn = reaction(methane + 2 * oxygen >> carbon_dioxide + 2 * water)

assert mass(water) == exact("18.015")  # Compare with an exact decimal.


# A theorem is a claim with a name, and can take several steps.
@theorem
def oxygen_runs_out():
    """5 methane burn in 6 oxygen until the oxygen is gone. 2 are left."""
    # Start with 5 methane and 6 oxygen, and let the reaction happen until it stops.
    after = simulate([burn], 5 * methane + 6 * oxygen, steps=100)
    # Each methane uses two oxygen, so three burn and two are left over.
    return amount(oxygen, after) == 0 and amount(methane, after) == 2


# The program starts here, but only if every claim above is true.
@main
def burn_methane():
    """Print the reaction balanced, with the smallest whole numbers."""
    # `balance` finds the numbers for you.
    print(balance(methane + oxygen >> carbon_dioxide + water))  # CH4 + 2 O2 -> CO2 + 2 H2O
```

Then check it. With [uv](https://docs.astral.sh/uv/) there is nothing to install first:

```sh
uvx totum burn.totum.py
```

```text
CH4 + 2 O2 -> CO2 + 2 H2O
burn.totum.py: ok (1 assertions, 1 theorems)
```

Now forget the two numbers in the reaction, and write
`burn = reaction(methane + oxygen >> carbon_dioxide + water)`. The checker counts the atoms and
tells you which ones do not add up:

```text
burn.totum.py:7: error: not balanced: CH4 + O2 -> CO2 + H2O
  H: 4 on the left, 2 on the right
  O: 2 on the left, 3 on the right
```

## Install it

Totum needs Python 3.14 or later and has no other dependencies.

```sh
uv tool install totum   # the `totum` command, on its own
pip install totum       # or into an environment you already have
```

Run `totum burn.totum.py` to check a file, or `totum my_programs` to check a folder. Checking a
program runs it as Python, so only check programs you trust.

If you work with a coding agent, `totum --llms` prints a guide to the whole language for it. The
[agents page](https://tinyhumansai.github.io/totum/agents/) explains how to set that up.

## What you can do with it

Each program below runs as it is, so paste one into the
[playground](https://tinyhumansai.github.io/totum/play/) and change it. The one about oxygen takes most of
a minute on a laptop, so run that with the command.

### Calculate with units

Units follow every step, and adding joules to kelvin is an error. Division is exact, so `1 / 10` is one tenth.
A measured number carries its error with it, and if that error is too large to decide a claim, the
checker says so.

```python totum
# How long does a kettle take to heat a mug of water from 20 to 100 degrees?
water_in_mug = quantity("250 g")
heat_needed = quantity("4.184 J/g/K")  # to warm one gram by one degree
kettle = quantity("2 kW")

time = water_in_mug * heat_needed * quantity("80 K") / kettle
# Grams and degrees cancel, and watts are joules per second, so a time is left.
assert quantity("41 s") < time < quantity("42 s")
```

[More on numbers and units](https://tinyhumansai.github.io/totum/specs/language/numbers/)

### Prove something for every case

`unknown` is a number that nobody has chosen, so a claim shown with it holds for all of them. If you
fire a bullet forward on a train, and both move at nearly the speed of light, does the bullet pass
light? This proves that it never does, at any pair of speeds:

```python totum
spacetime = use("spacetime")
c = use("constants").speed_of_light
bullet = unknown("u", "m/s", role="parameter", description="speed of the bullet on the train")
train = unknown("v", "m/s", role="parameter", description="speed of the train on the ground")


@theorem
def the_bullet_never_passes_light():
    """Any two speeds between -c and c add up to a speed below c."""
    with given(bullet < c, bullet > -c, train < c, train > -c):
        return show(spacetime.add_speeds(bullet, train) < c)
```

[Proofs for every case](https://github.com/tinyhumansai/totum/blob/main/docs/specs/every-case.md)

### Let time run

Some things have no formula. Put them into a world, say which rules act on them, and go to any
moment, forwards or backwards:

```python totum
bodies = use("moving_bodies")
# A ball of 1 kg, 20 metres up, not moving yet.
ball = bodies.body(quantity("1 kg"), [quantity("20 m")], [quantity("0 m/s")])
# Two rules act on it: it moves, and it falls.
start = world().add("ball", ball).let(bodies.moves, bodies.falls)

# Two seconds later it has almost reached the ground.
later = start.after(quantity("2 s"))
assert later.ball.place[0] < quantity("0.4 m")

# Run time backwards, and everything is where it was.
assert later.before(quantity("2 s")) == start
```

Totum can also prove things about a motion, such as that it
[stays in a region for a whole time](https://github.com/tinyhumansai/totum/blob/main/docs/specs/flows.md) or
[goes round forever](https://github.com/tinyhumansai/totum/blob/main/docs/specs/rounds.md).

### Build molecules from nuclei and electrons

The library can solve atoms and small molecules from quantum mechanics. You give it the nuclei, how
far apart they are, and how many electrons are unpaired. Here it finds out why liquid oxygen sticks
to a magnet:

```python totum
orbitals = use("molecular_orbitals")

distance = exact("2.28")  # As measured. The unit is the size of a hydrogen atom.

# Electrons are small magnets. In pairs they cancel, and two unpaired ones do not.
magnetic = orbitals.in_pairs(O, O, distance, unpaired=2)
all_paired = orbitals.in_pairs(O, O, distance)

# Nature takes the lower energy, so oxygen is magnetic.
assert magnetic.energy < all_paired.energy
```

[The chemistry library](https://github.com/tinyhumansai/totum/blob/main/src/lib/chemistry/README.md) goes on to bond strengths, molecular
shapes, vibrations, and heats of reaction.

### Qubits

Finding a ball in four boxes can take three classical looks. Grover's search needs one, and Totum
keeps the usual gates exact, so the answer has a chance of exactly 1:

```python totum
q, tricks = use("qubits"), use("quantum_algorithms")
mix = q.hadamard(0), q.hadamard(1)
# Two qubits name all four boxes at once. Then comes the only look: is the ball in this box?
state = tricks.asked(q.run(q.start(2), *mix), lambda box: box == (1, 0))
# So far the answer is only a sign, which nobody can see. This turns it into a chance.
state = tricks.asked(q.run(state, *mix), lambda box: box == (0, 0))
for box, chance in q.chances(q.run(state, *mix)).items():
    print(box, float(chance))  # (1, 0) 1.0
```

Totum simulates perfect circuits of up to 12 qubits and can export them to OpenQASM 3.
[The quantum information library](https://github.com/tinyhumansai/totum/blob/main/src/lib/information/README.md) also covers error correction.

## The laws of nature

The library in [`src/lib/`](https://github.com/tinyhumansai/totum/tree/main/src/lib) is written in Totum itself, and `use("gases")` brings in one
program by name. Browse it [on the site](https://tinyhumansai.github.io/totum/library/), or pick a layer:

| Scale | Layers |
| --- | --- |
| The smallest things | [particles](https://github.com/tinyhumansai/totum/tree/main/src/lib/particles), [quantum mechanics](https://github.com/tinyhumansai/totum/tree/main/src/lib/quantum), [quantum information](https://github.com/tinyhumansai/totum/tree/main/src/lib/information), [nuclei](https://github.com/tinyhumansai/totum/tree/main/src/lib/nuclei), [atoms](https://github.com/tinyhumansai/totum/tree/main/src/lib/atoms) |
| Molecules and life | [chemistry](https://github.com/tinyhumansai/totum/tree/main/src/lib/chemistry), [biochemistry](https://github.com/tinyhumansai/totum/tree/main/src/lib/biochemistry), [genetics](https://github.com/tinyhumansai/totum/tree/main/src/lib/genetics), [cells](https://github.com/tinyhumansai/totum/tree/main/src/lib/cells), [populations and epidemics](https://github.com/tinyhumansai/totum/tree/main/src/lib/life) |
| Things you can touch | [matter in bulk](https://github.com/tinyhumansai/totum/tree/main/src/lib/bulk), [fields and light](https://github.com/tinyhumansai/totum/tree/main/src/lib/fields), [motion](https://github.com/tinyhumansai/totum/tree/main/src/lib/motion) |
| The sky | [the Earth](https://github.com/tinyhumansai/totum/tree/main/src/lib/earth), [astronomy](https://github.com/tinyhumansai/totum/tree/main/src/lib/astronomy), [the cosmos](https://github.com/tinyhumansai/totum/tree/main/src/lib/cosmos) |
| Tools for all of them | [foundations](https://github.com/tinyhumansai/totum/tree/main/src/lib/foundations), [statistics](https://github.com/tinyhumansai/totum/tree/main/src/lib/statistics) |

A law says when it holds. Where that range can be computed, using the law outside it is an error.
Some formulas are shortcuts for things that happen step by step, and the library compares those with
a simulation: Kepler's law with two stars pulling on each other, the ideal gas law with molecules
colliding in a box. The [derivation graph](https://tinyhumansai.github.io/totum/derivations/) shows which laws follow from which.

## Famous experiments

[`examples/experiments/`](https://github.com/tinyhumansai/totum/tree/main/examples/experiments) repeats experiments that changed physics and
chemistry. Each compares the library with a published measurement or a simulation, and says where they
disagree. This is the eclipse of 1919, which made Einstein famous. The angles are how far the Sun
bends starlight at its edge, in arcseconds:

```text
Newton:    0.88 arcseconds
Einstein:  1.75
Sobral:    1.98 ± 0.55
Principe:  1.61 ± 1.4
```

Sobral in Brazil and the island of Principe are where the two teams took their photographs. The
[program](https://github.com/tinyhumansai/totum/blob/main/examples/experiments/eclipse_of_1919.totum.py) also shows that Principe could not have
settled the question alone. Others cover the
[double slit](https://github.com/tinyhumansai/totum/blob/main/examples/experiments/double_slit.totum.py), the
[first chain reaction](https://github.com/tinyhumansai/totum/blob/main/examples/experiments/chicago_pile.totum.py), and the
[first picture of a black hole](https://github.com/tinyhumansai/totum/blob/main/examples/experiments/picture_of_a_black_hole.totum.py).

## What "ok" means

Totum decides claims by exact computation or with guaranteed bounds on the error. It does not guess:
if it cannot decide a claim, the claim fails.

What follows from a law is checked, but the law itself is a statement of what people have found.
`totum --evidence` shows which measurements and sources each theorem rests on.

You need not trust the prover either. `totum --proofs proofs.json my_program.totum.py` writes proofs down,
and a [second checker](https://github.com/tinyhumansai/totum/blob/main/docs/specs/certificates.md) that shares no code with the
prover goes through them again. It covers claims for every case and other proofs with written steps,
not every exact calculation.

A few laws in the library about [flat molecules](https://github.com/tinyhumansai/totum/blob/main/docs/research/flat-molecules/README.md) and
[invented forces](https://github.com/tinyhumansai/totum/blob/main/docs/research/invented-forces/README.md) were found by a search. An AI wrote
their proofs, no mathematician has checked them, and we do not know whether they are new.

The [limits page](https://tinyhumansai.github.io/totum/specs/language/limits/) lists what Totum cannot do, and the
[roadmap](https://github.com/tinyhumansai/totum/blob/main/ROADMAP.md) says what is missing.

## Documentation

- [Learn](https://tinyhumansai.github.io/totum/learn/) is the tour for newcomers.
- [`examples/`](https://github.com/tinyhumansai/totum/blob/main/examples/README.md) has complete programs, with what each one prints.
- The references cover the [language](https://github.com/tinyhumansai/totum/blob/main/docs/specs/language.md), its
  [values](https://github.com/tinyhumansai/totum/blob/main/docs/specs/values.md), and the [command](https://github.com/tinyhumansai/totum/blob/main/docs/specs/command.md).
- The [map of the world](https://github.com/tinyhumansai/totum/blob/main/docs/specs/world.md) lists what each library program claims and where it
  stops.

## Contributing

```sh
git clone https://github.com/tinyhumansai/totum
cd totum && uv sync
uv run totum examples/combustion.totum.py
```

[CONTRIBUTING.md](https://github.com/tinyhumansai/totum/blob/main/CONTRIBUTING.md) has the checks to run before a pull request. Bring questions to
the [forum](https://github.com/tinyhumansai/totum/discussions) or
[Discord](https://discord.tinyhumans.ai/), and bugs to the
[issues](https://github.com/tinyhumansai/totum/issues).

Totum used to be called Chemlean. To move an older program, rename `x.chem.py` to `x.totum.py` and
delete its `from chemlean import *` line.

## License

[GPL-3.0-only](https://github.com/tinyhumansai/totum/blob/main/LICENSE)
