# Totum

**A formal programming language to understand our entire world, with the laws of nature built in.**

Totum checks whether a reaction balances or a satellite stays in orbit. If a claim fails, it points to the line and explains why. Python files ending in `.totum.py` can build on over 180 programs, from quarks to the expansion of the universe. For example, `use("transport")` checks [how scattering rates add](https://tinyhumansai.github.io/totum/library/). Euclidean points use exact coordinates, so the squared distance from `(0, 0)` to `(3, 4)` is `25`. The `tumour_populations` library checks mathematical claims under stated assumptions. The [excited-state ladder example](https://github.com/tinyhumansai/totum/tree/main/src/lib/chemistry#fluorescence-yield) computes exact photon yields from decay rates. See the [limits of cell models](https://tinyhumansai.github.io/totum/specs/cell-model-limits/).

- [Learn it](https://tinyhumansai.github.io/totum/learn/) in fifteen minutes
- [Try it in your browser](https://tinyhumansai.github.io/totum/play/), with nothing to install
- [Read the documentation](https://tinyhumansai.github.io/totum/)
- [Use it with an agent](https://tinyhumansai.github.io/totum/agents/) with [llms.txt](https://tinyhumansai.github.io/totum/llms.txt) or the [full guide](https://tinyhumansai.github.io/totum/llms-full.txt), also available through `totum --llms`, which includes what annotated library unknowns mean
- [Ask in the forum](https://github.com/tinyhumansai/totum/discussions) or [on Discord](https://discord.tinyhumans.ai/)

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

Now forget the two numbers in the reaction, and write `burn = reaction(methane + oxygen >> carbon_dioxide + water)`. The checker counts the atoms and tells you which ones do not add up:

```text
burn.totum.py:7: error: not balanced: CH4 + O2 -> CO2 + H2O
  H: 4 on the left, 2 on the right
  O: 2 on the left, 3 on the right
```

An [integral](https://tinyhumansai.github.io/totum/specs/integrals/) can reach positive infinity when the checker can show that the tail decays. Here the derivative of `-exp(-t)` is `exp(-t)`.

```python totum
t = unknown("t")
assert integral(-exp(-t), [(t, 1)], by=t, start=0, end=None) == 1
```

For two equivalent p electrons with j = 3/2, `use("atomic_terms").jj_terms([(1, exact("3/2"), 2)])` gives `[(0, 1), (2, 1)]` as the (J, count) pairs. For a positive-energy massless state of helicity 2, `use("massless_limits").momentum_needs_helicity_up_to_one(2, quantity("0 kg"), 1, True)` returns `False` under the [Weinberg–Witten stress-tensor hypotheses](https://tinyhumansai.github.io/totum/specs/ranges/). For electronic mass stopping power in liquid water at 10 MeV, call `use("stopping").proton_mass_stopping_power(quantity("10 MeV"))`.

## Install it

```sh
uv tool install totum   # the `totum` command, on its own
pip install totum       # or into a Python 3.14 or later environment
```

It has no other dependencies. Totum used to be called Chemlean. To move an older program, rename `x.chem.py` to `x.totum.py` and delete its `from chemlean import *` line. Run it on a file with `totum burn.totum.py` or a folder with `totum my_programs`. Checking a program runs it as Python, so only check programs you trust.

## What you can write

[Indexed sums](https://tinyhumansai.github.io/totum/specs/series/#indexed-families-sums-and-products) can prove a formula for every prefix length.

```python totum
n = unknown("n")


@theorem
def odd_numbers_add_to_a_square():
    return indexed(n, lambda i: i.sum(2 * i.position + 1) == n**2)
```

### Molecules with bonds

A formula is enough to balance a reaction or weigh something. But drinking alcohol and an old anaesthetic have the same formula, and only their bonds tell them apart. Draw bonds with `-`:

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

`network([({"A": 1}, {"B": 1})])` gives the exact stoichiometry, conserved pools, and mass-action rates of a [formal reaction network](https://github.com/tinyhumansai/totum/blob/main/docs/specs/networks.md). With `use("cells_gene_reactions")`, the public baker’s yeast ADH1 coding sequence enables ethanol oxidation under a [cited enzyme assignment](https://github.com/tinyhumansai/totum/blob/main/docs/specs/cell-model-limits.md#gene-rules-and-their-evidence).

```python totum
cells = use("cells_gene_reactions")
assert cells.the_adh1_gene_enables_ethanol_oxidation()
```

For local input, `read_gene_set("genes.tsv", dna)["demo"]` reads the coding DNA, position, and annotated protein for a named gene from a [table with a reference build](https://github.com/tinyhumansai/totum/blob/main/docs/specs/sequences.md#annotated-gene-sets). A network can also declare what crosses its boundary. For example, `exchange("feed", taken_up=quantity("2 mmol/s"))` caps uptake at 2 mmol/s. A named [medium](https://github.com/tinyhumansai/totum/blob/main/docs/specs/networks.md#a-network-with-a-boundary) groups these bounds.

With `model = network([({"A": 1}, {"B": 1})])`, `cannot_make(model, medium("empty", []), "B")` proves that the empty medium cannot supply B. The [network reference](https://github.com/tinyhumansai/totum/blob/main/docs/specs/networks.md#production-at-steady-state) covers stoichiometry, conserved pools, mass-action rates, and exchange limits such as `exchange("A", taken_up=quantity("2 mmol/s"))`. For example, `consistent(network([({"A": 2}, {"B": 1})]))` gives weights 1 and 2. Totum also checks chemical balance and certifies [whether a closed network can sustain ATP hydrolysis](https://github.com/tinyhumansai/totum/blob/main/docs/specs/networks.md#check-what-a-network-conserves).

### Numbers with units

Units follow every step. Adding joules to kelvin is an error. Division is exact for whole numbers, so `1 / 10` is one tenth. Use `//` to count whole things. Very large exact results can hit the [size limit](https://tinyhumansai.github.io/totum/specs/language/numbers/#size-of-exact-results). Some units name a kind. Hertz is frequency, becquerel is activity, and joule is energy. Kinds stay distinct when dimensions match. Write `quantity("1 N m", kind="torque")` for torque and use `.as_kind(...)` to change the interpretation.

```python totum
# How long does a kettle take to heat a mug of water from 20 to 100 degrees?
water_in_mug = quantity("250 g")
heat_needed = quantity("4.184 J/g/K")  # to warm one gram by one degree
kettle = quantity("2 kW")

time = water_in_mug * heat_needed * quantity("80 K") / kettle
# Grams and degrees cancel, and watts are joules per second, so a time is left.
assert quantity("41 s") < time < quantity("42 s")
```

Measured numbers carry their error with them. If the error is too large to decide a claim, the checker says so and does not guess.

## The laws of nature

They are built in. [`src/lib/`](https://github.com/tinyhumansai/totum/blob/main/src/lib) describes the world in the language itself. There is a folder each for particles, quantum mechanics, nuclei, atoms, chemistry, the chemistry of life, genes, information, matter in bulk, fields, motion, astronomy, and the cosmos. `use` brings in one program by name. [Derived laws](https://tinyhumansai.github.io/totum/reference/laws/#core-derived-and-empirical-laws) carry a proof from named premises. Follow them in the [derivation graph](https://tinyhumansai.github.io/totum/derivations/). [Guided waves](https://github.com/tinyhumansai/totum/blob/main/src/lib/fields/guided_waves.totum.py) covers transmission lines, rectangular guides and cavities, and Gaussian beams. The Michaelis–Menten [reduction](https://tinyhumansai.github.io/totum/reference/laws/#reductions) carries a proved 0.5% error bound against exact mass action in its range. In [wave theory](https://github.com/tinyhumansai/totum/blob/main/src/lib/motion/waves.totum.py), `use("waves").linear_dispersion(quantity("6 Hz"), quantity("2 m^-1"), quantity("3 m/s"))` checks the dispersion of a traveling wave. In a cold dilute condensate, `use("paired_excitations").excitation_energy(quantity("1 eV"), quantity("1 eV"))` gives √3 eV. The [paired excitations program](https://github.com/tinyhumansai/totum/blob/main/src/lib/quantum/paired_excitations.totum.py) checks the canonical mixing behind that spectrum and compares the sound speed with sodium pulse measurements.

For [two-state relaxation](https://github.com/tinyhumansai/totum/blob/main/docs/specs/markov.md#two-state-relaxation), `two_state_relaxation(2, 3)` gives equilibrium population `2/5` and decay rate `5`. The [Sokolov–Ternov program](https://github.com/tinyhumansai/totum/blob/main/src/lib/quantum/self_polarizing_beams.totum.py) uses these identities for electron beams.

```python totum
gases = use("gases")
catalysts = use("catalysts")
assert catalysts.turnover_rate.proof is not None
assert catalysts.hill_occupancy(1, 1 / 2, 1 / 2)
assert catalysts.saturation(1, 1, 2, 1) == 1  # Half speed at the Michaelis constant.
assert use("crystal_shapes").axis_intercepts((2, -3, 0), 6) == (3, -2, None)
assert use("crystals").crystallographic_restriction(((0, -1), (1, 0)), ((1, 0), (0, 1)), 4)
assert use("membranes").sphere_minimizes_bending(1, 0, True)  # Round sphere: W / (4 pi) = 1.
assert use("foams").minimum_faces_in_lattice_foam((14,), True, True)  # One Kelvin cell per period.
assert use("klein_gordon").schrodinger_limit(42 / 440, 2 / 440)  # Free scalar wave at low momentum.

# A one-electron transfer reaches zero Marcus barrier at ΔG° = −λ.
electrodes = use("electrode_kinetics")
reorganization = quantity("50 kJ/mol")
assert electrodes.marcus_barrier(reorganization, -reorganization) == quantity("0 J/mol")

# How much room does a mole of gas take, at freezing point and normal pressure?
volume = gases.ideal_gas_volume(quantity("1 bar"), quantity("1 mol"), quantity("273.15 K"))
assert quantity("22.7 L") < volume < quantity("22.8 L")
phases = use("phases")  # Liquid or gas at room conditions.
assert phases.state(water) == phases.liquid
assert phases.state(oxygen) == phases.gas
assert use("guided_waves").characteristic_impedance(
    quantity("2 ohm"), quantity("4 H/m"), quantity("1 F/m")
)
# Isotropic elasticity gives the tensile stress under a small uniform dilation.
assert use("elasticity").bulk_modulus(quantity("90 MPa"), quantity("90 GPa"), exact("1/1000"))
assert use("bent_metals").basquin(quantity("497 MPa"), 4000)  # Plain 2024-T3 at 2000 cycles.
# A refrigerator can remove at most one joule per joule of work at these temperatures.
assert use("thermodynamics").refrigerator_carnot_limit(1, quantity("600 K"), quantity("300 K"))
# At Mach 2, ideal air heats by a factor of 9/5 when brought to rest.
assert use("compressible_flow").stagnation_temperature_ratio(exact("7/5"), 2, exact("9/5"))
# At Mach 3, monatomic gas through a 45-degree shock turns and gains pressure.
turn, pressure, density, downstream = use("leaning_shocks").oblique_jump(exact("5/3"), 3, 1)
assert turn == exact("7/17") and pressure == exact("43/8")
# A free rigid body spinning about its middle principal axis is unstable.
rigid = use("rigid_bodies")
inertia, spin = quantity("1 kg m^2"), quantity("1 s^-1")
growth_squared = rigid.intermediate_axis_growth_squared(2 * inertia, 3 * inertia, 4 * inertia, spin)
assert growth_squared == spin**2 / 8
assert blocked(use("cells_metabolism").atp_open_network, "atp")  # At steady state.
# Free fall in flat spacetime keeps the time momentum.
q = tuple(unknown(n) for n in "txyz")
p = tuple(unknown("p_" + n) for n in "txyz")
assert change(p[0], use("geodesics").rates(use("einstein_equations").flat, q, p)) == 0
```

The [map of the world](https://github.com/tinyhumansai/totum/blob/main/docs/specs/world.md) lists each program, its range, and what takes over there. The checker enforces computed ranges. Crystal faces have rational intercepts along the cell axes, and the square lattice returns after four quarter turns. The geometry calls take stated assumptions about a smooth closed membrane and a dry equal-pressure Plateau foam. Two zero-energy states have a partition sum of two, as `use("canonical_ensemble").partition([quantity("0 J")] * 2, quantity("300 K"))` finds. For a bounded glass index, use `use("optics").fused_silica_index(quantity("550 nm"))`. See the [refraction example](https://github.com/tinyhumansai/totum/tree/main/src/lib/fields#bounded-refraction). The library certifies Michaelis–Menten saturation, DNA melting and membrane voltage monotonicity, Hodgkin–Huxley gate bounds, and the Jukes–Cantor forward equation. It also checks Maxwell's equations and works out the exact curvature of spacetime around a black hole, at one event or for every event at once, with the coordinates as unknowns. It also proves that Kerr is empty and that Kerr–Newman solves Einstein and Maxwell at every event in the subextremal exterior chart. Use `use("einstein_equations").kerr_newman(2, 1, -1)` for the metric of a black hole with mass 2, spin parameter 1, and charge −1. The [glycolysis network](https://github.com/tinyhumansai/totum/blob/main/src/lib/cells/cells_metabolism.totum.py) certifies conserved pools and bounds steady-state lactate fermentation at two ATP per glucose. For a Morse well 8 J deep with a 4 J harmonic step, `use("semiclassical").morse_level(3, quantity("8 J"), quantity("4 J"))` gives 7.875 J above the bottom. For measured enzyme turnover at stated assay conditions, use `use("enzymes").turnover("glucokinase")`. Unlisted names raise an error. See [oblique shocks and wall reflection](https://github.com/tinyhumansai/totum/blob/main/src/lib/bulk/leaning_shocks.totum.py). For a chemostat with cell-free feed, `assert use("cells_growth").biomass_change(2, 1, 1) == 0` checks that two units of biomass stay steady at equal net growth and dilution. The [cell library](https://github.com/tinyhumansai/totum/tree/main/src/lib/cells#growth-in-a-chemostat) proves the converse for positive biomass and records Monod and Pirt as fits.

For a [hovering puddle](https://github.com/tinyhumansai/totum/blob/main/src/lib/bulk/hovering_drops.totum.py), set `drops, plate = use("hovering_drops"), quantity("473.15 K")` and `liquid = drops.boiling_water`. Then `drops.film_gap(quantity("5 mm"), plate, liquid, drops.steam_in_the_gap(plate, liquid))` gives a flat-film gap of about 72 micrometres. The [settling program](https://github.com/tinyhumansai/totum/blob/main/src/lib/bulk/settling.totum.py) moves eight particles to counts of six and two in one closed-grid step with `use("settling").drift_diffusion([1, 1], [1], [1], [0], 1, 1 / 4, [8, 0], 1)`.

### Waves in a conducting plasma

A small shear wave travels along a uniform magnetic field. Totum derives its speed from ideal plasma momentum and induction. For a warm, collisionless plasma, Totum compares the decay of a density ripple with moving sheets of charge. A positive rate means decay, in units of the plasma frequency.

```python totum
waves = use("plasma_waves")
assert waves.alfven_dispersion(
    quantity("3 m/s"), quantity("3 T"), quantity("1 kg/m^3"), quantity("1 N/A^2")
)
assert use("charged_crowds").warm_wave_damping() > exact("0.15")
```

See the [map of the world](https://github.com/tinyhumansai/totum/blob/main/docs/specs/world.md) for the plasma and radiation laws and their ranges.

### Formulas, compared with the real thing

A formula is a shortcut for something that happens step by step. The library checks its shortcuts against a simulation: light bouncing between pushed mirrors must give E = m c^2, molecules colliding in a box the ideal gas law, and two stars pulling on each other Kepler's law. After that the formula answers alone, often thousands of times faster. For fixed-energy paths, `use("fixed_energy_paths").midpoint_by_action("kepler")` finds the symmetry crossing of a Kepler arc by comparing bounded actions and returns `159/400` in the example’s length units.

```python totum
orbits = use("orbits")
sun = orbits.sun
# Two stars as heavy as the Sun, three times as far apart as the Earth and the Sun,
# on an orbit that is stretched a little (0.3, where 0 is a circle).
stars = quantity("3 au"), exact("0.3"), sun.pull, sun.pull
year = orbits.two_body_period(*stars)  # Period from the formula.
# `gap` also moves the stars step by step, and says how far the formula is off.
assert orbits.two_body_period.gap(*stars) < exact("0.0001")
```

A single motion from an exact start can be shown to exist, to be the only one, and to stay in boxes for a whole time. `encloses` follows it in steps, and the checker works every box out again.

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

`encloses([(x, exp(-x))], start=[x == 0], time=1, steps=32, goal=[x > 2/3])` checks an exponential rate. Division and log work where their domains can be established, in boxes and in tubes. [`comes_back`](https://github.com/tinyhumansai/totum/blob/main/docs/specs/rounds.md) shows from one turn that a stiff spring goes round forever. And [`tells`](https://github.com/tinyhumansai/totum/blob/main/docs/specs/methods.md) shows that one method says, for every exact start, whether a ball thrown up from a planet comes back, and that it always stops.
### Phase transitions and magnetic order

The Landau model gives a zero-field susceptibility of 1/2 one degree above the critical temperature when the slope is 2. The square Ising model at zero field with an all-plus boundary has a [two-spin correlation bound](https://tinyhumansai.github.io/totum/specs/ranges/) of 1/2 at sufficiently low temperature.

```python totum
assert use("landau_order").landau_curie_weiss(2, 3, 5, 4, 1 / 2)
ising = use("statistical_mechanics")
assert ising.ising_low_temp_correlation(1 / 2, quantity("10 meV"), quantity("140 K"))
```

A [return map](https://github.com/tinyhumansai/totum/blob/main/docs/specs/rounds.md#a-return-map-on-a-section) certifies a Brusselator orbit at fixed feeds. [`hopf_at`](https://github.com/tinyhumansai/totum/blob/main/docs/specs/hopf.md) certifies small attracting or repelling orbits near a bifurcation.

```python totum
x, y, mu = unknown("x"), unknown("y"), unknown("mu")


@theorem
def a_supercritical_hopf():
    r_squared = x**2 + y**2
    rates = [-y + x * (mu - r_squared), x + y * (mu - r_squared)]
    return hopf_at(rates, [x, y], mu, [0, 0, 0], kind="supercritical", crossing="increasing")
```

### Let time run

Some things have no formula. Put them into a world, say which rules act on them, and go to any moment, forwards or backwards:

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

Other rules tie bodies together with springs, drag them through the air, or [steer a charge with a magnet](https://github.com/tinyhumansai/totum/blob/main/src/lib/fields/charges_in_fields.totum.py).

[Sand sinks through whirling water](https://github.com/tinyhumansai/totum/blob/main/examples/world_in_time.totum.py) in a cell-by-cell Navier–Stokes model with checked drag. The [logistic growth example](https://tinyhumansai.github.io/totum/play/?program=logistic_growth) uses `settles_at` to prove convergence from a positive starting interval to carrying capacity. The [life-model library](https://github.com/tinyhumansai/totum/tree/main/src/lib/life) also certifies SIR thresholds and conservation, Lotka–Volterra conservation, and Hardy–Weinberg frequencies. For a shared gamete pool where one allele has frequency 1/4, `use("populations").hardy_weinberg_heterozygote_frequency(3 / 8, 1 / 4)` checks the mixed-pair frequency.

### Finite state graphs

List the states and allowed steps of a switch. Totum checks that `on` is reachable from `off` and is the only attractor, a group of states that can reach each other and have no way out.

```python totum
off, on = (False,), (True,)
switch = finite_states([off, on], [(off, on), (on, on)], asynchronous=True)


@theorem
def on_is_an_attractor():
    return switch.reaches([off], on) and switch.has_attractors([[on]])
```

Graphs may have up to 4,096 states with one to 64 Boolean values each. Save this as `switch.totum.py` and run `totum --proofs switch.json switch.totum.py` to write and independently check the proof. See [finite state graphs](https://github.com/tinyhumansai/totum/blob/main/docs/specs/finite-states.md).

### Molecules from nothing but nuclei and electrons

The library can solve atoms and small molecules from quantum mechanics. For measured spectra, `use("stripped_atoms").binding_ladder("Si IV")` reads the 12 labeled binding wavenumbers from [NIST ASD 5.12](https://www.nist.gov/pml/atomic-spectra-database). You give it the nuclei, how far apart they are, and how many electrons are unpaired. Here it finds out why liquid oxygen sticks to a magnet:

```python totum
orbitals = use("molecular_orbitals")

distance = exact("2.28")  # As measured. The unit is the size of a hydrogen atom.

# Electrons are small magnets. In pairs they cancel, and two unpaired ones do not.
magnetic = orbitals.in_pairs(O, O, distance, unpaired=2)
all_paired = orbitals.in_pairs(O, O, distance)

# Nature takes the lower energy, so oxygen is magnetic.
assert magnetic.energy < all_paired.energy
```

Electrons also dodge each other, and that helps to hold molecules together. In nitrogen, taking it into account makes the bond more than three times stronger:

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

Benzene has 24 million billion ways to arrange its electrons, but `coupled_clusters` only needs each separate event. [`benzene`](https://github.com/tinyhumansai/totum/blob/main/examples/benzene.totum.py) finds how much stronger benzene is than its bonds, and [`carbon_monoxide_and_steam`](https://github.com/tinyhumansai/totum/blob/main/examples/carbon_monoxide_and_steam.totum.py) works out a heat of reaction where bond energies fail (five such heats were 4 to 14 kJ/mol off). For example, `use("reaction_heats").measured_heat(acetylene + hydrogen >> 1 * ethylene)` gives a central value of −166.97 kJ/mol at 0 K. The same program estimates heats from electrons and measured swings for eleven gases. [`bond_strengths`](https://github.com/tinyhumansai/totum/blob/main/examples/bond_strengths.totum.py) compares three density functionals: nitrogen comes out at 994 kJ/mol, where 958 is measured, and the library refuses them for bonds that are pulled apart. Two molecules that share no bond still pull on each other, because their electrons sway together. For two hydrogen atoms far apart, at a distance R, the pull is C / R^6. The Schrodinger equation alone puts C between two exact fractions, here in atomic units (hartrees, with R in Bohr radii of 0.0529 nm):

```python totum
# C lies between these two exact numbers, which the library works out.
low, high = use("far_atoms").london_constant()
assert exact("6.4990") < low < high < exact("6.4992")
```

This leaves out terms that are 10% at 14 Bohr radii (0.74 nm), and the pull falls faster beyond some hundred. For a methane pair, `cloud_attraction.hold(pair, 5, functionals.sloped, dispersion="d3")` adds D3(BJ) to PBE ([example](https://github.com/tinyhumansai/totum/blob/main/examples/why_methane_condenses.totum.py)).

Molecules also find their own shape. Put the nuclei of ammonia down unevenly, and their electrons push them into a low pyramid. Chemists get nearly the same angle by counting groups of electrons, which keep as far apart as they can. Totum holds that rule against the nuclei:

```python totum
bond_angle = use("bond_angles").bond_angle

# One nitrogen with three hydrogens, which move until nothing pushes them any more.
simulated = bond_angle.raw(N, (H, H, H))  # 104 degrees, and 106.7 when measured
counted = bond_angle(N, (H, H, H))  # 109.5 degrees, for 3 bonds and 1 pair of electrons
assert abs(counted / simulated - 1) < exact("0.06")
```

Nor do molecules sit still. The library pushes each nucleus a little, asks the electrons how the energy rises, and finds how fast the whole swings, which is the infrared light that it takes in. With few orbitals, the swings of [water](https://github.com/tinyhumansai/totum/blob/main/src/lib/chemistry/molecule_vibrations.totum.py) come out 8 to 32% too fast, and those of [molecules of any shape](https://github.com/tinyhumansai/totum/blob/main/src/lib/chemistry/normal_modes.totum.py) up to 55%.

### Qubits

The usual gates are kept exactly. Finding a ball in four boxes can take three classical looks, but [Grover's search](https://github.com/tinyhumansai/totum/blob/main/src/lib/information/quantum_algorithms.totum.py) needs one:

```python totum
q, tricks = use("qubits"), use("quantum_algorithms")
mix = q.hadamard(0), q.hadamard(1)
# Two qubits name all four boxes at once. Then comes the only look: is the ball in this box?
state = tricks.asked(q.run(q.start(2), *mix), lambda box: box == (1, 0))
# So far the answer is only a sign, which nobody can see. This turns it into a chance.
state = tricks.asked(q.run(state, *mix), lambda box: box == (0, 0))
for box, chance in q.chances(q.run(state, *mix)).items():
    print(box, float(chance))  # (1, 0) 1.0

limits = use("limits")
assert limits.product_phase_information([1 / 2, 1 / 2]) == 2
assert limits.pure_phase_information(2, {0: 1 / 2, 2: 1 / 2}) == 4
```

Totum simulates perfect circuits of up to 12 qubits. For phase estimation, two balanced independent probes have quantum Fisher information 2, and an equal superposition of both probes in 0 and both in 1 has information 4. [Learn](https://tinyhumansai.github.io/totum/learn/) shows how to entangle two. For two ideal pulses 2 seconds apart, `use("driven_atoms").ramsey_width(quantity("2 s"))` gives a fringe width of 0.25 Hz. [Quantum and atomic ranges](https://tinyhumansai.github.io/totum/ranges/quantum/)

### Laws that a search found

One search looked at every way to link up to 14 carbon atoms in a flat molecule, and at the levels of their shared electrons. Another made up forces, and asked which give two bodies a rhythm. An AI wrote the proofs, and no mathematician has checked them:

```python totum
flat, forces = use("flat_molecules"), use("invented_forces")

links = [(a, (a + 1) % 10) for a in range(10)] + [(0, 5)]  # naphthalene: two rings share a side
# At most (11 + 1) / 3 levels lie higher than the empty level of a double bond.
assert flat.one_high_level_takes_three_links(10, links)

# Pairs that grow and turn near u = 0 and w = 2 are caught between two fences, and keep a rhythm.
assert forces.rhythms_shown(forces.turning_drag, (0, 2), [1, exact("2.5")], 200) == 1
```

We do not know whether they are new. The stories of [the molecules](https://github.com/tinyhumansai/totum/blob/main/docs/research/flat-molecules/README.md) and [the forces](https://github.com/tinyhumansai/totum/blob/main/docs/research/invented-forces/README.md) say where we looked, what is open, and how the searches fooled us.

### Stars, planets, and black holes

The same laws reach the sky. A [fixed vacuum dipole](https://tinyhumansai.github.io/totum/library/neutron_stars/#vacuum_dipole_braking_index) has braking index 3. For the Crab pulsar, `use("neutron_stars").crab_braking_index` gives the independent timing result of 2.519(2) for the six years up to the 1975 glitch. A white dwarf, the rest of a star like the Sun, is held up only by electrons that refuse to share a state, and comes out about as large as the Earth. Light that comes too close to a black hole is caught, which gives the shadow in the pictures of 2019 and 2022. A star like the Sun gets 94% of the real power, once one number is set to give it the right size:

```python totum
dead_stars, paths, stars = use("compact_stars"), use("black_hole_paths"), use("ageing_stars")
# This one weighs 0.573 suns, as much as 40 Eridani B, a white dwarf near us.
dwarf = dead_stars.white_dwarf_of(exact("0.573") * use("stars").solar_mass)
assert abs(dwarf.radius / use("orbits").sun.radius - exact("0.0130")) < exact("0.0003")
# How far to the side of the hole light is aimed. The unit is half the radius of the hole.
assert paths.is_caught(exact("5.19")) and not paths.is_caught(exact("5.20"))
assert use("hawking_quanta").entropy_share == exact("1/4")
young = stars.new_star(1)
for star in (young, stars.older(young, stars.sun_age)):  # at birth, and today
    print(stars.look(star).power, "suns")  # 0.6716474599 suns, and then 0.9395577095 suns
crust = use("neutron_star_crust").build(quantity("1e18 kg m^-3"))
assert crust.core_radius < crust.drip_radius < crust.radius
```

With the force between neutrons taken from experiments on nuclei, the heaviest neutron star has 1.5 to 2.1 suns. The [SLy4 crust model](https://github.com/tinyhumansai/totum/blob/main/src/lib/astronomy/neutron_star_crust.totum.py) finds where neutrons drip out of nuclei and where the nuclei dissolve into the core. The [planets](https://github.com/tinyhumansai/totum/blob/main/src/lib/astronomy/solar_system.totum.py) turn each other's orbits a little, and leave 42 arcseconds a century of Mercury's to Einstein. [Eleven nuclear reactions](https://github.com/tinyhumansai/totum/blob/main/src/lib/cosmos/light_nuclei.totum.py) leave the young universe with the helium that is seen, and three times too much lithium. [Horizon mode mixing](https://github.com/tinyhumansai/totum/blob/main/src/lib/cosmos/hawking_quanta.totum.py) gives Hawking and Unruh temperatures. The Kerr first law then fixes the entropy per Planck area. The [Friedmann constraint](https://tinyhumansai.github.io/totum/library/expansion/#friedmann_constraint) counts matter, radiation, curvature, and vacuum energy. [Sérsic profiles](https://github.com/tinyhumansai/totum/blob/main/src/lib/cosmos/galaxy_shapes.totum.py) give bounded light fractions with `use("galaxy_shapes").light_inside(4, 1)` enclosing one half. For radiation alone at half today's size, `use("expansion").friedmann_constraint(1, exact("1/2"), 0, 1, 0, 0)` checks that a⁴(H/H₀)² is one. The [Schwarzschild metric](https://tinyhumansai.github.io/totum/derivations/) gives the still-clock rate and the radii of the photon sphere and marginally stable orbit, in units with G = c = 1. For a massless scalar wave, the metric gives a positive radial potential whose peak approaches the photon sphere as the spherical harmonic degree grows. Use `use("black_hole_fields").schutz_will_frequency(1, 30, 0)` for the fundamental scalar mode in units with G = c = 1. The GW150914 benchmark gives about 241 Hz and 3.48 ms for a 68-solar-mass detector-frame remnant. [Scalar ringing example](https://github.com/tinyhumansai/totum/tree/main/src/lib/cosmos#scalar-ringing). The static vacuum converse checks the mass and clock normalization of a supplied spherical metric. Two perpendicular boosts at 3/5 and 5/13 of light speed leave a Thomas–Wigner rotation with tangent 15/112. [Einstein equations](https://github.com/tinyhumansai/totum/blob/main/src/lib/cosmos/einstein_equations.totum.py), [relativity](https://github.com/tinyhumansai/totum/blob/main/src/lib/motion/relativity.totum.py).

The [Carter constant example](https://github.com/tinyhumansai/totum/blob/main/examples/carters_constant.totum.py) finds the extra invariant of Kerr geodesics with `kept`. Run `uv run totum examples/carters_constant.totum.py`. The library proves it is conserved throughout the subextremal exterior away from the polar axis.

## Famous experiments

[`examples/experiments/`](https://github.com/tinyhumansai/totum/blob/main/examples/experiments) repeats experiments that changed physics and chemistry, such as the eclipse that made Einstein famous, the first chain reaction, and the first teleportation. Each compares the library with a published measurement or a step-by-step simulation, and says where they disagree.

In the [double slit](https://github.com/tinyhumansai/totum/blob/main/examples/experiments/double_slit.totum.py), electrons are fired one at a time at a wall with two slits. This is the heart of it:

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

[Near-field diffraction](https://github.com/tinyhumansai/totum/blob/main/src/lib/fields/near_diffraction.totum.py)
adds spherical wavelets across an aperture and encloses their sum. For the straight edge, a
closed form gives a quarter of the unobstructed intensity on the edge of the geometric shadow.

```python totum
diffraction = use("near_diffraction")
edge = diffraction.edge_intensity(quantity("0 m"), quantity("2 m"), quantity("500 nm"))
assert edge == 1 / 4
```

## What a checked claim means

Totum checks claims by exact computation or with guaranteed error bounds. A reading such as `measured("9.1093837139(28)e-31 kg", "nist-codata-2022")` keeps its citation through arithmetic. Run `totum --evidence` to see each theorem's sources. A theorem can cover [every mass, distance, or speed](https://github.com/tinyhumansai/totum/blob/main/docs/specs/every-case.md), [split into cases at an `if`](https://github.com/tinyhumansai/totum/blob/main/docs/specs/cases.md), or [every motion from a box](https://github.com/tinyhumansai/totum/blob/main/docs/specs/orbits.md), and a [second checker](https://github.com/tinyhumansai/totum/blob/main/docs/specs/certificates.md) can replay its proof. For example, `rank(matrix([unknown("x"), 1]))` is 1 for every `x`. See [ranks and kernels of formula matrices](https://github.com/tinyhumansai/totum/blob/main/docs/specs/vectors.md#rank-and-kernels-of-formula-matrices). The proof reader also replays recorded formula construction. For example, it checks the double-angle expansion in `show(sin(2 * x) == 2 * sin(x) * cos(x))` for an unknown `x`. The comparison `show(exact_log(2) > 69 / 100)` uses a [checked logarithm bound](https://tinyhumansai.github.io/totum/specs/exp-log/exact-log/). Another: `(r,) = root_in([x**3 - 2], [x], [(1, 2)]).coordinates` with `x = unknown("x")` lets a theorem prove `show(r**3 == 2)`. See [certified roots](https://github.com/tinyhumansai/totum/blob/main/docs/specs/roots.md). Use `linear_motion([[-2]], [1]).at(t, rates=[-2])` with an unknown `t` to put an [exact state formula](https://github.com/tinyhumansai/totum/blob/main/docs/specs/linear-motions.md) in a theorem. Use `@theorem(example=[x == 0], example_time=2)` on a `happens` theorem to [follow one exact start](https://github.com/tinyhumansai/totum/blob/main/docs/specs/language.md#examples-of-motion) for two time units and check the goal at the endpoint. For example, `show(x > 3 / 2, using=[bounded], rates=rates, start=[x == 1])` proves a comparison at the endpoint certified by `bounded`. [Joining theorems](https://github.com/tinyhumansai/totum/blob/main/docs/specs/every-case/joining.md#what-each-proof-contributes) has the full program. Use `partial(u, t)` for the derivative of a field in time and `partial(partial(u, x), x)` for its curvature in space. The written [Gaussian heat equation proof](https://github.com/tinyhumansai/totum/blob/main/src/lib/bulk/diffusion.totum.py) replays both. In a theorem, `return there_is(y > x, witness=[(y, x + 1)])` exhibits a larger number for any `x`; a numerical claim can also be [refuted with an exact point](https://tinyhumansai.github.io/totum/specs/language/claims/#existential-claims-and-refutations). Totum checks reaction balance and derived laws. Programs can [search for laws](https://github.com/tinyhumansai/totum/blob/main/docs/prove.md#search-and-keep-every-guess). See [how to leave a proof step open](https://github.com/tinyhumansai/totum/blob/main/docs/specs/sorry.md). Install `totum[sos]` to [find an exact sum of squares](https://github.com/tinyhumansai/totum/blob/main/docs/specs/every-case.md#finding-a-sum-of-squares) with `show(x**4 + y**4 - x**2 * y**2 >= 0, sos=True)`. The [language limits](https://github.com/tinyhumansai/totum/blob/main/docs/specs/language/limits.md) describe what a proof covers, and the [roadmap](https://github.com/tinyhumansai/totum/blob/main/ROADMAP.md) lists what is missing.

## Use it with an agent

Give your agent [`llms.txt`](https://tinyhumansai.github.io/totum/llms.txt). The checker reports every false claim as `file:line: error: message` and exits with code 1.

## Work on Totum

```sh
git clone https://github.com/tinyhumansai/totum
cd totum && uv sync
uv run totum examples                      # every program in a folder uv run totum examples/combustion.totum.py   # one program
```

See the [language](https://github.com/tinyhumansai/totum/blob/main/docs/specs/language.md), [value](https://github.com/tinyhumansai/totum/blob/main/docs/specs/values.md), and [command](https://github.com/tinyhumansai/totum/blob/main/docs/specs/command.md) references. Find full programs in [`examples/`](https://github.com/tinyhumansai/totum/blob/main/examples) and contribution steps in [CONTRIBUTING.md](https://github.com/tinyhumansai/totum/blob/main/CONTRIBUTING.md). GPL-3.0-only. See [LICENSE](https://github.com/tinyhumansai/totum/blob/main/LICENSE).
