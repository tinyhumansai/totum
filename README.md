# Totum

**A formal programming language to understand our entire world, with the laws of nature built in.**

Totum checks claims such as whether a reaction balances or whether a satellite stays in orbit.
It names the line and explains what went wrong when a claim fails. Programs are Python files with
the extension `.totum.py`. They can build on over 180 programs for the laws of nature, from quarks
to the expansion of the universe.

Euclidean points have exact coordinates. The squared distance from `(0, 0)` to `(3, 4)` is `25`.
The `tumour_populations` library checks mathematical claims under stated assumptions. See the [limits of cell models](https://tinyhumansai.github.io/totum/specs/cell-model-limits/).

- [Learn it](https://tinyhumansai.github.io/totum/learn/) in fifteen minutes
- [Try it in your browser](https://tinyhumansai.github.io/totum/play/), with nothing to install
- [Read the documentation](https://tinyhumansai.github.io/totum/)
- [Use it with an agent](https://tinyhumansai.github.io/totum/agents/) with [llms.txt](https://tinyhumansai.github.io/totum/llms.txt) or the [full guide](https://tinyhumansai.github.io/totum/llms-full.txt), also available through `totum --llms`
- [Ask in the forum](https://github.com/tinyhumansai/totum/discussions) or [on Discord](https://discord.tinyhumans.ai/)

## A first program

This one burns methane, the main part of natural gas. Save it as `burn.totum.py`:

```python totum
# Build molecules from atoms. `H * 4` is four hydrogen atoms.
methane = molecule(C + H * 4)
oxygen = molecule(O * 2)
carbon_dioxide = molecule(C + O * 2)
water = molecule(H * 2 + O)

# `>>` is the arrow of a reaction. This line is an error unless both sides have
# the same atoms and the same charge.
burn = reaction(methane + 2 * oxygen >> carbon_dioxide + 2 * water)

# An assert is a claim on one line. `exact` keeps 18.015 from being rounded.
assert mass(water) == exact("18.015")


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
burn.totum.py:9: error: not balanced: CH4 + O2 -> CO2 + H2O
  H: 4 on the left, 2 on the right
  O: 2 on the left, 3 on the right
```

Common molecules, these four included, are already defined, so the examples below use them.

An [integral](https://tinyhumansai.github.io/totum/specs/integrals/) can reach positive infinity when
the checker can show that the tail decays. Here the derivative of `-exp(-t)` is `exp(-t)`.

```python totum
t = unknown("t")
assert integral(-exp(-t), [(t, 1)], by=t, start=0, end=None) == 1
```

## Install it

```sh
uv tool install totum   # the `totum` command, on its own
pip install totum       # or into a Python 3.14 or later environment
```

It has no other dependencies. Totum used to be called Chemlean. To move an older program, rename
`x.chem.py` to `x.totum.py` and delete its `from chemlean import *` line.

Give it a file or a folder:

```sh
totum burn.totum.py
totum my_programs
```

Checking a program runs it as Python, so only check programs you trust.

## What you can write

### Molecules with bonds

A formula is enough to balance a reaction or weigh something. But drinking alcohol and an old
anaesthetic have the same formula, and only their bonds tell them apart. Draw bonds with `-`:

```python totum
# Brackets hang atoms from another atom, so `C(H * 3)` is a carbon with three hydrogens.
drinking_alcohol = molecule(C(H * 3) - C(H * 2) - O - H)
anaesthetic = molecule(C(H * 3) - O - C(H * 3))

# The same atoms, joined differently.
assert formula(drinking_alcohol) == formula(anaesthetic)
assert drinking_alcohol != anaesthetic

# SMILES is how chemists write molecules as text. It can be read too.
assert drinking_alcohol == read_smiles("OCC")
```

`network([({"A": 1}, {"B": 1})])` gives the exact stoichiometry, conserved pools, and mass-action rates of a [formal reaction network](https://github.com/tinyhumansai/totum/blob/main/docs/specs/networks.md).

### Numbers with units

Units follow along in every step. Adding joules to kelvin is an error. Dividing whole numbers is
exact: `1 / 10` is one tenth, and not the nearest number a computer can store. Use `//` to count
whole things.

Some units also name a kind: hertz is frequency, becquerel is activity, and joule is energy. Totum keeps
those separate even where their dimensions match; write `quantity("1 N m", kind="torque")` for torque and
use `.as_kind(...)` when a change of interpretation is intended.

```python totum
# How long does a kettle take to heat a mug of water from 20 to 100 degrees?
water_in_mug = quantity("250 g")
heat_needed = quantity("4.184 J/g/K")  # to warm one gram by one degree
kettle = quantity("2 kW")

time = water_in_mug * heat_needed * quantity("80 K") / kettle

# Grams and degrees cancel, and watts are joules per second, so a time is left.
assert quantity("41 s") < time < quantity("42 s")
```

Measured numbers carry their error with them. If the error is too large to decide a claim, the
checker says so and does not guess.

## The laws of nature

`use` brings in a program by name from [the library](https://github.com/tinyhumansai/totum/blob/main/src/lib), which covers topics from particles to the cosmos.
[Derived laws](https://tinyhumansai.github.io/totum/reference/laws/#core-derived-and-empirical-laws) carry proofs from named premises, shown in the [derivation graph](https://tinyhumansai.github.io/totum/derivations/).

```python totum
gases = use("gases")
phases = use("phases")
# The two-state binding equations give half occupancy at unit activity.
assert use("catalysts").hill_occupancy(1, 1 / 2, 1 / 2)
# A square lattice returns after four quarter turns.
assert use("crystals").crystallographic_restriction(((0, -1), (1, 0)), ((1, 0), (0, 1)), 4)

# How much room does a mole of gas take, at freezing point and normal pressure?
volume = gases.ideal_gas_volume(quantity("1 bar"), quantity("1 mol"), quantity("273.15 K"))
assert quantity("22.7 L") < volume < quantity("22.8 L")

# Is it a liquid or a gas in an ordinary room?
assert phases.state(water) == phases.liquid
assert phases.state(oxygen) == phases.gas
```

The checker refuses a law outside its stated range when the range can be computed.
The [map of the world](https://github.com/tinyhumansai/totum/blob/main/docs/specs/world.md) lists each program's range, deeper theory, and open gaps.

The library checks Maxwell's equations and computes spacetime curvature. For example,
`Curvature(kerr(M, 0), (t, r, u, angle))` with unknown coordinates gives zero Ricci curvature
for every Schwarzschild event with `M > 0`, `r > 2 * M`, and `-1 < u < 1`.

### Formulas, compared with the real thing

A formula can replace a simulation. The library checks its shortcuts against simulations of light
bouncing between mirrors, molecules colliding in a box, and stars orbiting each other. Once checked,
the formulas answer on their own, often thousands of times faster.

```python totum
orbits = use("orbits")
sun = orbits.sun

# Two stars as heavy as the Sun, three times as far apart as the Earth and the Sun,
# on an orbit that is stretched a little (0.3, where 0 is a circle).
stars = quantity("3 au"), exact("0.3"), sun.pull, sun.pull

# How long one round takes, by the formula.
year = orbits.two_body_period(*stars)

# `gap` also moves the stars step by step, and says how far the formula is off.
assert orbits.two_body_period.gap(*stars) < exact("0.0001")
```

A single motion from an exact start can be shown to exist, to be the only one, and to stay in boxes
for a whole time. `encloses` follows it in steps, and the checker works every box out again.

```python totum
# Where a weight on a spring is, and how fast it moves.
x, v = unknown("x"), unknown("v")


@theorem
def the_spring_after_one_unit():
    """Let go from 1 at rest, one unit later it is near cos(1) = 0.5403."""
    # x changes at v, and v at -x: the spring pulls back as far as it is drawn.
    return encloses(
        [(x, v), (v, -x)],
        start=[x == 1, v == 0],
        time=1,
        steps=100,
        goal=[x > exact("0.5402"), x < exact("0.5404")],
        always=[x > 0, x < 2],
    )
```

`encloses([(x, exp(-x))], start=[x == 0], time=1, steps=32, goal=[x > 2/3])`
checks an exponential rate. Division and log work where their domains can be established, in boxes and in tubes.
[`comes_back`](https://github.com/tinyhumansai/totum/blob/main/docs/specs/rounds.md) shows from one turn that a stiff spring goes round forever. And
[`tells`](https://github.com/tinyhumansai/totum/blob/main/docs/specs/methods.md) shows that one method says, for
every exact start, whether a ball thrown up from a planet comes back, and that it always stops.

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

Other rules tie bodies together with springs, drag them through the air, or
[steer a charge with a magnet](https://github.com/tinyhumansai/totum/blob/main/src/lib/fields/charges_in_fields.totum.py).

[Sand sinks through whirling water](https://github.com/tinyhumansai/totum/blob/main/examples/world_in_time.totum.py) in a cell-by-cell Navier–Stokes model with checked drag.
The [logistic growth example](https://tinyhumansai.github.io/totum/play/?program=logistic_growth) uses
`settles_at` to prove convergence from a positive starting interval to carrying capacity.

### Finite state graphs

List the states and allowed steps of a switch. Totum checks that `on` is reachable from `off`
and is the only attractor, a group of states that can reach each other and have no way out.

```python totum
off, on = (False,), (True,)
switch = finite_states([off, on], [(off, on), (on, on)], asynchronous=True)


@theorem
def on_is_an_attractor():
    return switch.reaches([off], on) and switch.has_attractors([[on]])
```

Graphs may have up to 4,096 states with one to 64 Boolean values each. Save this as `switch.totum.py` and run `totum --proofs switch.json switch.totum.py` to write and independently check the proof. See [finite state graphs](https://github.com/tinyhumansai/totum/blob/main/docs/specs/finite-states.md).

### Molecules from nothing but nuclei and electrons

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

Electrons also dodge each other, and that helps to hold molecules together. In nitrogen, taking it
into account makes the bond more than three times stronger:

```python totum
orbitals = use("molecular_orbitals")
correlation = use("electron_correlation")

# First each electron feels only the average of the others. Then they dodge each other.
nitrogen = orbitals.in_pairs(N, N, exact("2.07"))
dodging = correlation.correlated(nitrogen, cutoff=exact("1e-4"))
# The strength of a bond is the energy it takes to pull the atoms apart.
apart = 2 * orbitals.alone(N, unpaired=3)
assert apart - dodging.energy > 3 * (apart - nitrogen.energy)
```

Benzene has 24 million billion ways to arrange its electrons, but `coupled_clusters` only needs each
separate event. [`benzene`](https://github.com/tinyhumansai/totum/blob/main/examples/benzene.totum.py)
finds how much stronger benzene is than its bonds, and
[`carbon_monoxide_and_steam`](https://github.com/tinyhumansai/totum/blob/main/examples/carbon_monoxide_and_steam.totum.py)
works out a heat of reaction where bond energies fail (five such heats were 4 to 14 kJ/mol off).
[`bond_strengths`](https://github.com/tinyhumansai/totum/blob/main/examples/bond_strengths.totum.py)
compares three density functionals: nitrogen comes out at 994 kJ/mol, where 958 is measured, and the
library refuses them for bonds that are pulled apart.

Two molecules that share no bond still pull on each other, because their electrons sway together. For two
hydrogen atoms far apart, at a distance R, the pull is C / R^6. The Schrodinger equation alone puts C
between two exact fractions, here in atomic units (hartrees, with R in Bohr radii of 0.0529 nm):

```python totum
# C lies between these two exact numbers, which the library works out.
low, high = use("far_atoms").london_constant()
assert exact("6.4990") < low < high < exact("6.4992")
```

This leaves out terms that are 10% at 14 Bohr radii (0.74 nm), and the pull falls faster beyond some
hundred. For real molecules it is added to density functional theory
([example](https://github.com/tinyhumansai/totum/blob/main/examples/why_methane_condenses.totum.py)).

Molecules also find their own shape. Put the nuclei of ammonia down unevenly, and their electrons
push them into a low pyramid. Chemists get nearly the same angle by counting groups of electrons,
which keep as far apart as they can. Totum holds that rule against the nuclei:

```python totum
bond_angle = use("bond_angles").bond_angle

# One nitrogen with three hydrogens, which move until nothing pushes them any more.
simulated = bond_angle.raw(N, (H, H, H))  # 104 degrees, and 106.7 when measured
counted = bond_angle(N, (H, H, H))  # 109.5 degrees, for 3 bonds and 1 pair of electrons
assert abs(counted / simulated - 1) < exact("0.06")
```

Nor do molecules sit still. The library pushes each nucleus a little, asks the electrons how the energy
rises, and finds how fast the whole swings, which is the infrared light that it takes in. With few
orbitals, the swings of [water](https://github.com/tinyhumansai/totum/blob/main/src/lib/chemistry/molecule_vibrations.totum.py)
come out 8 to 32% too fast, and those of
[molecules of any shape](https://github.com/tinyhumansai/totum/blob/main/src/lib/chemistry/normal_modes.totum.py) up to 55%.

### Qubits

The usual gates are kept exactly, so a chance of 1 means never anything else. A ball is in
one of four boxes. Opening them one by one can take three looks, but a quantum computer needs only one
([Grover's search](https://github.com/tinyhumansai/totum/blob/main/src/lib/information/quantum_algorithms.totum.py)):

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

This works out what a perfect machine would do, for up to 12 qubits with every outcome in play.
[Learn](https://tinyhumansai.github.io/totum/learn/) has a program that entangles two.

### Laws that a search found

One search looked at every way to link up to 14 carbon atoms in a flat molecule, and at the levels
of their shared electrons. Another made up forces, and asked which give two bodies a rhythm. An AI
wrote the proofs, and no mathematician has checked them:

```python totum
flat, forces = use("flat_molecules"), use("invented_forces")

links = [(a, (a + 1) % 10) for a in range(10)] + [(0, 5)]  # naphthalene: two rings share a side
# At most (11 + 1) / 3 levels lie higher than the empty level of a double bond.
assert flat.one_high_level_takes_three_links(10, links)

# Pairs that grow and turn near u = 0 and w = 2 are caught between two fences, and keep a rhythm.
assert forces.rhythms_shown(forces.turning_drag, (0, 2), [1, exact("2.5")], 200) == 1
```

We do not know whether they are new. The stories of [the molecules](https://github.com/tinyhumansai/totum/blob/main/docs/research/flat-molecules/README.md)
and [the forces](https://github.com/tinyhumansai/totum/blob/main/docs/research/invented-forces/README.md) say where we looked, what is open, and how the searches fooled us.

### Stars, planets, and black holes

The same laws reach the sky. A white dwarf, the rest of a star like the Sun, is held up only by
electrons that refuse to share a state, and comes out about as large as the Earth. Light that comes
too close to a black hole is caught, which gives the shadow in the pictures of 2019 and 2022. A star
like the Sun gets 94% of the real power, once one number is set to give it the right size:

```python totum
dead_stars, paths, stars = use("compact_stars"), use("black_hole_paths"), use("ageing_stars")

# This one weighs 0.573 suns, as much as 40 Eridani B, a white dwarf near us.
dwarf = dead_stars.white_dwarf_of(exact("0.573") * use("stars").solar_mass)
assert abs(dwarf.radius / use("orbits").sun.radius - exact("0.0130")) < exact("0.0003")

# How far to the side of the hole light is aimed. The unit is half the radius of the hole.
assert paths.is_caught(exact("5.19")) and not paths.is_caught(exact("5.20"))

young = stars.new_star(1)
for star in (young, stars.older(young, stars.sun_age)):  # at birth, and today
    print(stars.look(star).power, "suns")  # 0.6716474599 suns, and then 0.9395577095 suns
```

With the force between neutrons taken from experiments on nuclei, the heaviest neutron star has 1.5
to 2.1 suns. The [planets](https://github.com/tinyhumansai/totum/blob/main/src/lib/astronomy/solar_system.totum.py)
turn each other's orbits a little, and leave 42 arcseconds a century of Mercury's to Einstein.
[Eleven nuclear reactions](https://github.com/tinyhumansai/totum/blob/main/src/lib/cosmos/light_nuclei.totum.py)
leave the young universe with the helium that is seen, and three times too much lithium.

## Famous experiments

[`examples/experiments/`](https://github.com/tinyhumansai/totum/blob/main/examples/experiments)
repeats experiments that changed physics and chemistry, such as the eclipse that made Einstein
famous, the first chain reaction, and the first teleportation. Each compares the library with a
published measurement or a step-by-step simulation, and says where they disagree.

In the [double slit](https://github.com/tinyhumansai/totum/blob/main/examples/experiments/double_slit.totum.py),
electrons are fired one at a time at a wall with two slits. This is the heart of it:

```python totum
matter_waves = use("matter_waves")
superposition = use("superposition")
decoherence = use("decoherence")
electron = use("particles").electron

# Electrons are also waves. This is the length of theirs, at the energy of the real experiment.
wavelength = matter_waves.wavelength_at_energy(electron.mass, quantity("600 eV"))
slit_width, screen_distance = quantity("62.3 nm"), quantity("240 mm")


def through(slit_position, spot):
    """The amplitude to reach a spot through one slit. Squared, it is a chance."""
    return matter_waves.opening_amplitude(
        slit_position, slit_width, spot, screen_distance, wavelength, strips=24
    )


# Look at one spot, 20 micrometres from the middle of the screen. There are two ways to it.
spot = quantity("20 um")
ways = [through(quantity("-136.3 nm"), spot), through(quantity("136.3 nm"), spot)]

# If nothing records which slit the electron took, the two ways almost cancel: a dark stripe.
unseen = superposition.chance(ways)
# If something does record it, the chances add, and the stripe is gone.
seen = superposition.chance_if_recorded(ways)
assert unseen < seen / 4

# If half of the interference is left, the stripe is only faint.
faint = decoherence.chance(ways, exact("1/2"))
assert unseen < faint < seen
```

The full program fires 3000 of them and draws where they land:

```text
Both slits open, 3000 electrons
                                          ##
                               #         ###         #
                              ####      #####       ####
                   ###       ######    #######    ######        ##
                  ######    #######   ########    #######    ######
     ######### ###########################################  ########## ########
```

## What a checked claim means

Totum checks claims by exact computation or with guaranteed error bounds. A theorem can cover [every mass, distance, or speed](https://github.com/tinyhumansai/totum/blob/main/docs/specs/every-case.md), [split into cases at an `if`](https://github.com/tinyhumansai/totum/blob/main/docs/specs/cases.md), or [every motion from a box](https://github.com/tinyhumansai/totum/blob/main/docs/specs/orbits.md), and a [second checker](https://github.com/tinyhumansai/totum/blob/main/docs/specs/certificates.md) can replay its proof. For example, `rank(matrix([unknown("x"), 1]))` is 1 for every `x`. See [ranks and kernels of formula matrices](https://github.com/tinyhumansai/totum/blob/main/docs/specs/vectors.md#rank-and-kernels-of-formula-matrices).
Use `linear_motion([[-2]], [1]).at(t, rates=[-2])` with an unknown `t` to put an [exact state formula](https://github.com/tinyhumansai/totum/blob/main/docs/specs/linear-motions.md) in a theorem. Use `@theorem(example=[x == 0], example_time=2)` on a `happens` theorem to [follow one exact start](https://github.com/tinyhumansai/totum/blob/main/docs/specs/language.md#examples-of-motion) for two time units and check the goal at the endpoint.
In a theorem, `return there_is(y > x, witness=[(y, x + 1)])` exhibits a larger number for any `x`; a numerical claim can also be [refuted with an exact point](https://tinyhumansai.github.io/totum/specs/language/claims/#existential-claims-and-refutations).
Totum checks reaction balance and derived laws. Programs can [search for laws](https://github.com/tinyhumansai/totum/blob/main/docs/prove.md#search-and-keep-every-guess). See [how to leave a proof step open](https://github.com/tinyhumansai/totum/blob/main/docs/specs/sorry.md). Install `totum[sos]` to [find an exact sum of squares](https://github.com/tinyhumansai/totum/blob/main/docs/specs/every-case.md#finding-a-sum-of-squares) with `show(x**4 + y**4 - x**2 * y**2 >= 0, sos=True)`. The [language limits](https://github.com/tinyhumansai/totum/blob/main/docs/specs/language/limits.md) describe what a proof covers, and the [roadmap](https://github.com/tinyhumansai/totum/blob/main/ROADMAP.md) lists what is missing.

## Use it with an agent

Give your agent [`llms.txt`](https://tinyhumansai.github.io/totum/llms.txt). The checker reports every false claim as `file:line: error: message` and exits with code 1.

## Work on Totum

```sh
git clone https://github.com/tinyhumansai/totum
cd totum
uv sync
uv run totum examples                      # every program in a folder
uv run totum examples/combustion.totum.py   # one program
```

See the [language](https://github.com/tinyhumansai/totum/blob/main/docs/specs/language.md), [value](https://github.com/tinyhumansai/totum/blob/main/docs/specs/values.md), and [command](https://github.com/tinyhumansai/totum/blob/main/docs/specs/command.md) references.
Find full programs in [`examples/`](https://github.com/tinyhumansai/totum/blob/main/examples) and contribution steps in [CONTRIBUTING.md](https://github.com/tinyhumansai/totum/blob/main/CONTRIBUTING.md).

GPL-3.0-only. See [LICENSE](https://github.com/tinyhumansai/totum/blob/main/LICENSE).
