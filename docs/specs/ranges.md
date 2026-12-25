---
description: How far each formula and law in the library can be trusted, and how each was compared with the physics it replaces.
---
# Shortcuts and ranges

The [map of the world](world.md) says what each program of the library claims. This page says how far two kinds of claims can be trusted: formulas compared with the physics they replace, and laws that refuse cases where they fail. For the hypotheses of the exact Gaussian and two-species Fourier-mode theorems, see [Matter in bulk](world/bulk.md#matter-in-bulk). The exact rotating proofs in [`einstein_equations`](world/cosmos.md#the-cosmos) use the exterior chart with `-1 < u < 1` and `r > M` with `Δ > 0`. Kerr has `M > 0`, `a² < M²`, and `Δ = r² - 2 M r + a²`. Kerr–Newman has `M > 0`, `a² + Q² < M²`, and `Δ = r² - 2 M r + a² + Q²`. The axis and horizon are outside this chart. The Carter constant in `geodesics` is conserved exactly for arbitrary initial momenta while a Kerr geodesic stays in this subextremal exterior chart. The proof includes timelike and null geodesics. `geodesics.rates` uses a smooth symmetric metric with entries that Totum can differentiate and a determinant shown to be nonzero. Conservation holds while the path stays in that chart. For an equatorial timelike Schwarzschild circle at radius 4 around a unit mass, the rates are constant and there is no Runge–Kutta truncation error. The first eight steps preserve the sampled energy, angular momentum, and mass shell exactly. See [metal fit ranges](ranges/metal-fits.md) for tensile hardening, hot compression, and fatigue. See [laws with no narrower range](language/laws.md#laws-with-no-narrower-range) for identities and definitions. See [mechanical wave ranges](ranges/mechanical-waves.md) for sound and water waves. The [radiation and plasma ranges](ranges/radiation-and-plasma.md) include the checked ranges for magnetic-dipole radiation and pulsar spin-down. See the [quantum ranges](ranges/quantum.md) for free waves, step transmission, isolated poles, and driven systems. See [horizon mode mixing](ranges/horizon-mode-mixing.md) for the Hawking and Unruh ranges. The Kerr last-orbit energy has a strict local minimum at fixed spin for `1 < r/M <= 9`. At `r/M = 1` the timelike formula is singular and the extremal exterior energy has a one-sided minimum. Above `r/M = 9` the formula gives a spin with magnitude greater than the mass. Both equatorial light rings use `M > 0` and `|a| < M`.

See [cell population ranges](ranges/chemistry-and-life.md#cell-populations) for the shared-substrate proofs, mixed populations under treatment, and tumour fits.

In `ecoli_core`, the knockout result uses steady state, the published biomass drain, the cited
Boolean reaction rules, and the aerobic glucose model medium. Glucose, ammonium, and phosphate
uptake are each capped at 1 mmol/s. Oxygen uptake is capped at 2 mmol/s. The Keio comparison
reports growth in a different K-12 strain using the readings in Baba et al. Figure 6 and
Supplementary Table 3. See [the cell model limits](cell-model-limits.md#core-knockout-comparison).

In `cells_growth`, positive biomass and zero biomass change force net growth to equal nonnegative dilution in a fixed-volume, well-mixed vessel with cell-free feed and no retention. Washout satisfies the balance even when growth and dilution differ. At steady carbon balance with positive biomass carbon, nonnegative fluxes, and glucose as the sole carbon input, growth times biomass carbon is at most six times the glucose uptake cap. Other carbon outflow can lower biomass yield.

The modified Monod and Pirt fits use aerobic, glucose-limited E. coli K-12 MG1655 at 37 °C and pH 7. Modified Monod accepts residual glucose at or above the adopted minimum of 12 µg/L. The Pirt range is 0.10 to 0.40 per hour, the reported chemostat span. The parameter bounds give no bound on prediction error. See [the cell library](../../src/lib/cells/README.md#growth-in-a-chemostat) for the independent yield comparison and the fit sources. See [glycolysis](ranges/chemistry-and-life.md#glycolysis) for the conserved pools and ATP ceiling. See [guided-wave ranges](ranges/fields.md) for lines, conducting guides and cavities, and Gaussian beams. See [Ranges in cosmology](ranges/cosmology.md) for expansion, inflation, and the oldest light. See [nuclear ranges](ranges/nuclei.md) for nuclear structure, decay, and fission. See [molecular dispersion ranges](ranges/chemistry-and-life.md#molecular-dispersion) for finite molecular pairs.

In `relativity`, `first_order_energy_is_newtons_kinetic_energy` gives an exact coefficient at zero squared-speed scale. The scale `eps` multiplies v² in the Lorentz factor. At `eps = 0` the square root has argument one for every finite speed parameter. The finite-speed relativistic energy still requires a subluminal speed.

## Shortcuts that were compared

Each reduction was compared with the raw physics it replaces and differed by at most the share under "Within". The library checks these comparisons again each time it runs. The raw physics may not call the formula it checks, even through another function. The model proofs for Michaelis–Menten, DNA melting, Jukes–Cantor and membrane transport state their assumptions in the [map of the world](world.md). The Michaelis–Menten reduction below proves its 0.5% bound against the exact instantaneous mass-action rate at the stated reading time. The time-stepping trials give a separate numerical comparison.

| Reduction | Program | Raw physics it replaces | Within | Holds when |
| --- | --- | --- | --- | --- |
| `pressure_of_molecules` | `gases` | Let molecules fly, collide, and bounce off the walls, and add up what the walls are given. | 0.02 | The molecules fill less than 1/500 of the box. |
| `oblique_turn` | `leaning_shocks` | March the steady Euler fluxes through 256 cells normal to a planar front, with energy diffusion. | 1e-09 | Exact rational inputs, a heat-capacity ratio from 11/10 to 5/3, and normal Mach squared from 3/2 to 16. |
| `front_radius` | `moving_gas` | Cut the air into shells of 1 m, heat the innermost, and let them push each other. | 0.03 | The pressure behind the front is over 10 times the pressure `outside`, ahead of it. |
| `film_gap` | `hovering_drops` | Sum the six rings' pressure load and solve its inverse-fourth-power height dependence. | 1e-06 | Give a positive radius in m, a positive plate temperature in K, and positive liquid and steam properties. The plate is above the highest Leidenfrost point allowed by the given bound and above boiling. The radius is from 1 to 3.95 capillary lengths, and the gap is under a tenth of the puddle thickness. |
| `shrinking_time` | `hovering_drops` | Boil a puddle from radius `first` to `last` in 40 steps of radius. | 0.0002 | Give a positive radius in m at both ends, in the range of film_gap, with the last smaller. |
| `prandtl_streamwise_pressure_gradient` | `boundary_layers` | Find the gradient needed to cancel the streamwise Navier-Stokes residual. | 0.06 | The layer is steady, two-dimensional, laminar and attached, with thickness at most a tenth of the streamwise scale, a Reynolds number of at least 100, and y >= 0. |
| `flow_between_plates` | `flowing_fluid` | Push still fluid between two plates, cell by cell, until its speed stops growing. | 0.01 | The flow stays smooth: a Reynolds number below 1000, from the mean speed and the gap. |
| `spread_of_mean` | `errors` | Draw 4000 sets of readings, average each set, and see how far the averages scatter. | 0.05 | Always. |
| `spread_after` | `errors` | Draw 4000 readings, put each into the formula, and see how far the results scatter. | 0.05 | The slope changes by less than a tenth anywhere within one spread of the value. |
| `visibility_left` | `decoherence` | Let 4000 waves meet, each with a phase of its own, and compare bright with dark stripes. | 0.05 | The phase trembles by at most 1 radian, beyond which chance swamps what is left. |
| `spread_of_counts` | `noise` | Let events happen at random times, and count them in 2000 stretches of time. | 0.07 | Always. |
| `flat_flicker` | `flicker_noise` | Add the Lorentzian of each of 41 traps, each twice as slow as the one before it. | 0.02 | The frequency is far from both corners: at least 100 over the slowest, at most 1/100 of the fastest. |
| `chance_of_quanta` | `statistical_mechanics` | Count how 500 particles can share their quanta when each trade is reversible. | 0.03 | Always. |
| `halves_at_rest` | `kinetics` | Compute the stationary half-concentration of a 1000-pair birth/death chain exactly. | 0.02 | Always. |
| `bond_length` | `moving_nuclei` | Solve the electrons for one length after another, until the nuclei are not pushed. | 0.06 | The bond joins C, N, or O to another of them or to H, and is single, double, or triple. |
| `swing_time` | `moving_nuclei` | Pull two nuclei apart, let go, and move them as their electrons push, until they turn back. | 0.01 | The atoms are H, He, Li, C, N, or O, and the molecule is not O2, so its electrons pair up. |
| `bond_angle` | `bond_angles` | Put the nuclei down unevenly, and let their electrons push them until they rest. | 0.1 | C, N, or O has two or more bonds, a charge of 0 or 1, and no lone pair near a double bond. |
| `turning_time` | `molecule_vibrations` | Pull one nucleus out, let go, and move all as their electrons push, until they turn back. | 0.02 | The molecule is water, of any isotopes, and the hydrogens turn back once or twice. |
| `warm_wave_frequency` | `charged_crowds` | Read the period from independently advanced sheets with k λ_D = 1/2, a 1% ripple, 128 sheets per beam and time step 1/64. | 0.01 | Always. |
| `warm_wave_damping` | `charged_crowds` | Read the slope decay from independently advanced sheets with k λ_D = 1/2, a 1% ripple, 128 sheets per beam and time step 1/64. | 0.05 | Always. |
| `field_of_shell` | `electrostatics` | Cut a charged shell into 1600 equal pieces, and add up the push of every one. | 0.001 | The place is further from the centre than twice the radius of the shell. |
| `lumped_lc_coefficient` | `guided_waves` | Evaluate a transfer coefficient of the distributed harmonic telegrapher solution. | 0.006 | Positive length, frequency, L, and C with electrical length at most 1/10 radian. The entry is a (row, column) pair of integers from 0 to 1. |
| `midpoint_by_action` | `fixed_energy_paths` | Read x at the symmetry crossing y = 0 on the exact Newton arc. | 0.01 | The stated dimensionless harmonic or Kepler arc between z = -1/7 and z = 1/7. |
| `two_body_period` | `orbits` | Let two bodies pull on each other, step by step, and time them from closest to furthest. | 0.0001 | The eccentricity is at most 0.9, and the orbit is over 1000 times larger than pull / c^2. |
| `potential_to_fourth_order` | `far_body_tides` | Find both distances from their squares, and add up Newton's potential of each member. | 0.0005 | The share is between 0 and 1, along is no longer than the pair is wide, and the far body is at least four times as far from the pair's centre as the pair is wide. |
| `averaged_energy` | `three_body_secular` | Put the inner body at 6 points of its orbit and the far body at 4 points of its circle, and average the quadrupole term of far_body_tides over all 24 pairs, each inner point weighted by the time spent there. | 1e-12 | The eccentricity is that of a closed orbit, from 0 below 1, and the tilt is a cosine, from -1 to 1. |
| `one_orbit_mean` | `three_body_secular` | Put the inner body at 6 points of its orbit, even in its eccentric anomaly and weighted by the time spent there, and average the quadrupole term of far_body_tides about the axis. | 1e-12 | The eccentricity is that of a closed orbit, from 0 below 1, and the tilt is a cosine, from -1 to 1. |
| `vibration_period` | `oscillations` | Join two bodies by a spring, stretch it by a tenth, let go, and time a quarter swing. | 1e-05 | Always. |
| `pendulum_period` | `oscillations` | Let go of the bob and follow it along its arc, step by step, until it hangs straight down. | 1e-05 | The pendulum swings to each side, by less than half a turn. |
| `spring_energy_at_turn` | `rubbing` | Let go of a mass on a spring, pulled out by `reach` and held back by drag, and follow it step by step until its speed has changed sign `turns` times, and give the energy of the spring. | 1e-06 | The damping is above zero and below the critical value, and the mass turns back between one and ten times. |
| `steady_amplitude` | `rubbing` | Push a mass on a spring from rest, step by step, and read how far it swings once the start has faded. | 1e-05 | The damping is from a tenth of sqrt(m k) up to the critical value, so that Q is from 1/2 to 10, and the push is from half to twice the natural frequency. |
| `area_left` | `hamiltonian_motion` | Follow 32 pendulums whose starts lie on a loop in phase space, step by step, and compare the area inside the loop at the end with that at the start. | 0.001 | The drag is from 0 to 1/2 of the momentum per unit of time, and the time is above 0 and up to 4, which is over half of a small swing. |
| `mass_of_trapped_energy` | `relativity` | Push a box with a pulse of light bouncing in it, and see how hard it resists. | 1e-06 | The box picks up less than a millionth of light speed while light crosses it. |
| `level_around_nucleus` | `schrodinger` | Find the energy at which a wave around a nucleus fades away instead of growing. | 0.002 | The numbers are whole, with protons from 1 up and n > l >= 0. |
| `chance_to_stay` | `time_evolution` | Follow one level that is linked to each of 81 others, by Schroedinger's equation. | 0.03 | At most two lifetimes, below pi / spacing, and over 20 / width; the width is 20 rates. |
| `chance_to_jump` | `time_evolution` | Start in the lower level, sweep the energies past each other in small steps, and look. | 0.01 | The link is not zero, the energies sweep, and the chance to jump is over a thousandth. |
| `phase_of_a_round_trip` | `geometric_phase` | Lead a spin by a slowly turning field, once each way, and compare the two phases. | 0.005 | The field leans from upright by more than nothing and less than a sixth of a turn. |
| `phase_left` | `open_systems` | Link a qubit to spins that are each up and down at once, and look at the qubit alone. | 0.01 | Many links of about the same strength: each turns by at most 0.3, and together by 1. |
| `lowest_energy` | `spin_chains` | Start with every spin along the field, and take away what has more energy, step by step. | 1e-06 | The ring has from 3 to 7 spins, and the field is not below zero. |
| `chance_flipped` | `physical_qubits` | Follow the spin in a field that shakes along one line, 40 steps for each of its rounds. | 0.02 | The wave turns the spin over 40 times more slowly than the spin itself, by 1/5 to 4/5. |
| `circuit_gap` | `physical_qubits` | Let pairs of electrons hop on and off the island, and find the lowest two levels. | 0.005 | The energy of the junction is from 50 to 1000 times that of one charge on the island. |
| `chance_to_arrive` | `path_integrals` | Cut the time into 400 slices, and integrate over every place at each moment between them. | 0.0001 | The time is above zero and at most 3, before half a round (pi) is over. |
| `lowest_swing` | `path_integrals` | Add up every path with the weight exp(-energy * slice), until one slice is like the next. | 0.002 | The strength is from 1/4 to 2: slices of 1/10 are short, and 61 places close enough. |
| `level_by_area` | `wells` | Guess an energy, follow the wave out from the middle, and count where it crosses zero. | 0.02 | The level is from 2 to 8, and the well grows as the 2nd, 4th, or 6th power. |
| `errors_in_the_key` | `quantum_information` | Send each bit in each kind, let somebody read it in either kind and send on what they saw. | 0 | The share of the qubits that somebody reads on the way is from 0 to 1. |
| `chance_to_find` | `quantum_algorithms` | Run the circuit: ask, then reverse everything but the even sum, and measure all qubits. | 0 | There are 1 to 6 qubits, and at most 12 steps. |
| `chance_of_each` | `stabilizers` | Run the circuit on the full state, and take the chance of its most likely outcome. | 0 | There are at most 12 qubits, so that every amplitude can be written down. |
| `three_fail` | `error_correction` | Flip the three qubits in each of the eight ways, look after them, and add up the failures. | 0 | The chance that a qubit flips is from 0 to 1. |
| `phenomenological_fail` | `faulty_mending` | List every one of the faults on the qubits and the readings, and add up the loss. | 0 | A line of 3, 5, or 7 qubits has at most 16 readings in all, and each chance is 0 to 1/2. |
| `circuit_fail` | `faulty_mending` | List every fault of every step of the circuit, run it through, and add up the loss. | 0 | A line of 3, 5, or 7 qubits has at most 16 readings in all, and each chance is 0 to 1/2. |
| `mended_each_round_fail` | `faulty_mending` | List every fault, and mend round by round with the lighter error, the way it is said. | 0 | A line of 3, 5, or 7 qubits is followed for 1 to 12 rounds, and each chance is 0 to 1/2. |
| `retained_success` | `fault_tolerant_surface_code` | Apply Pauli gates to stabilizer tables event by event, then count corrected eigenvalues. | 0 | A Code is read for at least one round across at most 256 fault locations and 200,000 retained histories. Use exact unitless chances from 0 to 1/2, with the Pauli chances summing to at most 1, decoder best or final_only, and basis Z or X. |
| `tunnelling_chance` | `wells` | Follow the wave of a particle through the barrier, one thin slice at a time. | 0.0001 | The energy is above zero and below the barrier, which is far below the rest energy. |
| `well_energy` | `wells` | Guess the energy of a level, follow the wave out, and count where it crosses zero. | 0.0001 | The well holds this level and 8 at most, and its depth is far below the rest energy. |
| `narrow_well_binding` | `wells` | Guess how far below the rim the lowest level lies, and follow the wave out of the well. | 0.015 | The phase to the edge, squared, is from 1e-6 to 0.01, and the depth is far below m c^2. |
| `shadow_edge` | `black_hole_paths` | Fire light past the hole, closer and closer, until one ray falls in. | 0.0001 | The turn is from 0 up to, but not including, 1, and the way is 1 or -1. |
| `last_orbit` | `black_hole_paths` | Put bodies on circles, nudge each inwards, and find the smallest circle that holds. | 0.005 | The turn is from 0 up to, but not including, 1, and the way is 1 or -1. |
| `binding_number` | `star_interiors` | Build the star shell by shell, and add up the pull on each from all that lies inside it. | 0.0001 | The index is from 0 up to, but not including, 5. |
| `slow_electron_push` | `small_stars` | The pressure that `compact_stars` finds for cold electrons that move at this speed. | 0.02 | The electrons move at under a fifth of m c. |
| `heaviest_white_dwarf` | `compact_stars` | Build a star of cold electrons that move at 0.9998 of the speed of light in its middle. | 0.003 | Always. |
| `tidal_stretch` | `tides` | Cut a round body into small blocks, add up the pull on each half, and compare the two. | 0.01 | The other body is at least 10 times as far away as the radius of this one. |
| `moon_distance` | `tidal_friction` | Move the Moon out in 200 small steps in time, forwards or back, at the rate of the lag. | 1e-06 | The Moon is at least 10 radii of the Earth out, at the start and at the end. |
| `balance_point` | `tides` | Put a third body on the line, and move it until it keeps its distance from both. | 0.03 | The lighter body has less than a thousandth of the mass of the other, and side is 1 or -1. |
| `wobble_speed` | `exoplanets` | Let a star and a planet circle each other, step by step, and watch how fast the star goes. | 0.001 | The eccentricity is at most 0.9, and the orbit is over 1000 times larger than pull / c^2. |
| `tunnelling_rate` | `star_fusion` | Let pairs of nuclei in a hot gas meet at every speed, and add up how often they fuse. | 0.005 | Most pairs fuse at 3.5 to 40 times kT, where the strength is within a tenth of that at rest. |
| `places` | `starlight` | Let an electron be any wave that fits in a box, and count how easily heat makes each. | 1e-06 | It is above zero, and so low that k T is under a hundredth of an electron's rest energy. |
| `way_nearby` | `distances` | Let light cross a universe that grows, step by step, and stretch what lies behind it. | 0.01 | The light is stretched by at most a tenth, and the share of matter is from 0 to 1. |
| `light_white_dwarf_radius` | `compact_stars` | Build cold stars of carbon, shell by shell, until one has this mass, and measure it. | 0.02 | The star weighs less than a tenth of the Sun, so its electrons are slow. |
| `moment_of_inertia` | `turning_bodies` | Cut the body into many equal pieces and add mass times distance squared for each. | 0.001 | Always. |
| `string_frequency` | `waves` | Hang `count` equal beads (24 unless said) on a thread, pull them into a wave, let go. | 0.01 | The mode is a whole number from 1 to 3, so each wave spans many of the 24 beads. |
| `sound_speed` | `waves` | Cut a 1 m tube of gas, closed at both ends, into 16 cells, and let it slosh once. | 0.005 | The heat ratio is above 1, and the molar mass and the temperature are above zero. |
| `shoaled_height` | `shoaling_waves` | Step the linear shallow water equations over a bed and channel that change in a line. | 0.01 | The waves are long, the change is slow, the change is small, the wave is small, and it steps. |
| `atwood_fall` | `guided_motion` | Let go, follow both masses on a stretchy string over a pulley: how far did the first fall? | 0.003 | Each mass is 50 g to 2 kg, they differ by a tenth of their sum to a factor of ten, and the fall lasts 0.2 to 0.5 s. |
| `free_ball_speed` | `uneven_flow` | The speed of a ball that nothing pushes: the flow averaged over its surface in pieces. | 5e-05 | The ball is at most a fifth as wide as the pipe, and lies wholly inside it. |
| `free_ball_spin` | `uneven_flow` | The spin of a ball that nothing turns, about the y axis, found from n x u on its surface. | 5e-05 | The ball is at most a fifth as wide as the pipe, lies inside it, and is off its axis. |
| `steps_to_part` | `chaos` | Follow two paths of the map at r = 4 that start `start` apart until they are `limit` apart. | 0.1 | The start is from 2^-160 up, and below 2^-30 of the limit, and the limit is below a tenth. |
| `rod_middle` | `heat_flow` | Cut a rod into 21 cells that pass heat to their neighbours, and follow them in small steps. | 0.01 | The rod is watched for at most a quarter of L^2 / D, so that the hump has not faded far. |
| `glowing_lump` | `heat_flow` | A lump loses heat only by glowing, at e * sigma * A * (T^4 - T_s^4), and gains none back. | 0.05 | The lump is within a sixtieth of its surroundings' absolute temperature of them, and the time is at most 20 time constants. The capacity and area are above zero, the emissivity is above zero and at most 1, and the time is not negative. |
| `lumped_cooling` | `convection` | Cut half of a slab into 6 cells, from its middle to a face that loses heat to a flow. | 0.0666667 | The Biot number, h times the half thickness over k, is at most 1/10: the inside of the body is nearly as warm as its face, and the time is from nothing up to 2 time constants. The half thickness, the conductivity, the heat per volume, and the coefficient are above zero. |
| `drop_excess_pressure` | `surfaces` | Blow up a drop a little and down a little, and find the pressure that balances the energy. | 1e-06 | The radius is at least 1 nm, as for Laplace's law, and the tension is above zero. |
| `jurin_height` | `surfaces` | Lift a liquid in a tube and find the height of least energy, by halving. | 0.01 | The tube is under two ninths of the capillary length wide, and the liquid wets it at an angle of at most 60 degrees. |
| `ripple_area_change` | `surfaces` | Ripple a jet with the same volume and add up its area, piece by piece along its length. | 0.05 | The ripple is at most a twentieth of the radius high, gentle, and not near the neutral one. |
| `drop_vapour_ratio` | `surfaces` | Take a thousandth of a drop's moles away and put as many back, and read off the vapour. | 0.0001 | The radius is at least 9 nm, as for Kelvin's law, and the rest are above zero. |
| `field_on_loop_axis` | `currents` | Cut a loop into 48 pieces, and add the field of each on the axis, at a height above it. | 1e-06 | The radius is above zero and the current is not zero. |
| `field_near_long_wire` | `currents` | Cut a straight wire into pieces an eighth of the distance long, and add them up. | 0.01 | The wire is at least twenty times as long as the place is far from it. |
| `field_in_long_coil` | `currents` | Stack one loop of 8 pieces for every turn of a coil, and add the field at its middle. | 0.01 | The coil is at least twenty times as long as its radius, and its turns are at most half a radius apart. |
| `turning_of_loop_about_y` | `currents` | Push on each of 24 pieces of a loop in the xy plane, and add up each push's turning. | 1e-06 | The radius is above zero, and neither the current nor the field along x is zero. |
| `field_of_small_loop` | `currents` | Cut a loop into 48 pieces, and add the field of each on the axis, at a height above it. | 0.02 | The place is at least ten times the radius of the loop from it, on its axis. |
| `cyclotron_period` | `charges_in_fields` | Follow a charge across a magnetic field, and time one turn. | 1e-06 | The speed is above zero and below a tenth of light's, and mass and field are above zero. |
| `drift_speed` | `charges_in_fields` | Start a charge in crossed fields, moving at `start` along x, and follow it one turn. | 1e-06 | Twice E / B, and the speed of the start, together are below a tenth of the speed of light. |
| `rising_current` | `coils` | Close the switch and follow the current in 400 steps. | 1e-05 | The time is from 0 to 400 times L / R, so each of the 400 steps is shorter than L / R. |
| `swinging_charge` | `coils` | Let a charged capacitor push current through a coil, and follow it in 2000 steps. | 5e-05 | The time is from 0 to 8 radians of the swing, and the charge is at least half its start. |
| `current_peak` | `coils` | Switch on a source of peak `voltage` and follow the loop, at least 400 steps to a cycle. | 0.001 | The resistance is between half and twice sqrt(L / C), and the frequency between half and four times that of the swing, all in their units and above zero. |
| `spin_moment` | `magnetic_materials` | Weigh each of the 2S + 1 levels of one spin by its Boltzmann chance and average m. | 0.001 | The magnetic energy g mu_B S B is at least 1e-5 of k T, so the level sum keeps its digits. |
| `curie_weiss_susceptibility` | `magnetic_materials` | 1600 spins of 1/2, each pulling on all others, counted state by state. | 0.01 | The temperature is at least 3/2 of the Curie temperature, and all are above zero. |
| `switching_field` | `remembering_magnets` | Bracket where the raw energy slope loses its positive interval before the hard axis, using exact Bernstein signs on the half-angle variable. | 0.01 | The anisotropy and the saturation are above zero, and the angle is from 0 to 88.2 degrees, not including either. |
| `antiferromagnet_susceptibility` | `opposite_spins` | Go through all 65,536 states of a 4 by 4 sheet that wraps around, unlike ones preferred. | 0.01 | The temperature is at least five times the Weiss temperature, and all are above zero. |
| `pauli_magnetization` | `opposite_spins` | Fill one sphere of waves for each spin, up to E_F + mu_B B and E_F - mu_B B, and count. | 0.001 | The magnetic energy mu_B B is from 1e-5 to 1e-3 of the Fermi energy. |
| `chain_pair` | `lined_up_spins` | Go through all 16,384 states of a ring of 14 spins and average s0 times s_distance. | 0.005 | The spacing is at most 3, and tanh(K) to the 8th is under 1/250. |
| `sheet_energy` | `lined_up_spins` | Go through all 65,536 states of a 4 by 4 sheet that wraps around, and average the energy. | 0.002 | The sheet is well below its critical temperature: u is in (0, 1/3], so kT is under 1.82 J. |
| `sheet_order` | `lined_up_spins` | Let an 8 by 8 sheet that wraps around flip one random spin at a time, and average its order. | 0.005 | The sheet is well below its critical temperature: u is in (0, 3/10], so kT < 1.66 J. |
| `dice_drift_speed` | `conduction` | Push electrons with a field, and throw a die a thousand times in `time` for a collision. | 0.01 | The mass and the time are above zero, and the field and the charge are not zero. |
| `mott_thermopower` | `heat_to_voltage` | Sum the conductivity-weighted carrier heat and divide by the weighted charge. | 0.0008 | Exact temperature is positive, filling energy exceeds 50 k T, and power is 1 or 3/2. |
| `generator_efficiency` | `heat_to_voltage` | Search the load at fixed material properties using electrical power and hot-side heat. | 2e-05 | Exact mean-temperature ZT is in (0, 10]. Exact temperatures satisfy 0 K < cold < hot. |
| `radiation_rate` | `first_minutes` | Add up the energy of every mode of light, electron pairs, and neutrinos. | 0.01 | The temperature is from 100 eV up to 10 MeV, there is at least one neutrino family, and electron pairs are all still there or all gone: above 1.533 MeV or below 51.1 keV. |
| `weak_rate` | `first_minutes` | Count every neutrino and positron a neutron can meet, with blocking and electron mass. | 0.09 | The temperature is from 1 MeV, twice the electron's mass, so electrons are light, up to 10 MeV, before muons. |
| `photon_density` | `oldest_light` | Add up the photons of every frequency, in 150 slices of equal width in the logarithm. | 1e-06 | The temperature is above zero. |
| `doubling_time` | `galaxies` | Follow a ripple in gas that pushes with pressure and pulls with gravity. | 0.003 | The sound speed, density, and wavelength are above zero, and the wave is at least 1.1 times the Jeans length. |
| `free_fall_time` | `galaxies` | Drop a shell from rest inside a uniform cloud and follow it to the centre. | 0.0003 | The density is above zero. |
| `growth_factor` | `galaxies` | Step the growth equation for Planck's share of matter. | 0.005 | The start is after the size passed a hundredth, the end is not before the start, and dark energy is under 2% of matter. |
| `alternating_gap` | `bands` | The gap above the fourth level of a ring of four cells, from the table of hops. | 1e-06 | Both hops are positive and differ by more than 2%, so that the gap is wider than the search for the levels can tell (1 in 1e6 is lost for a difference of 0.1%). |
| `band_states` | `bands` | Add up e^(-E/kT) over the waves that fit a periodic box 50 nm wide, with two spins. | 1e-08 | The thermal wavelength, h / sqrt(2 pi m k T), is less than a third of the box. |
| `junction_step` | `bands` | Find the filling level on each side of a junction by bisection, and take the difference. | 1e-06 | Both sides hold more than 500 n_i dopants. |
| `junction_peak_field` | `semiconductors` | Solve Poisson's equation with Boltzmann carriers, without emptying anything. | 0.05 | Both sides hold more than 500 n_i dopants, and the step across the layer leaves each side at least 2 kT/e: a layer at least twice as wide as the Debye length of that side, the length over which the carriers of a side screen a charge. Below it, carriers spill past the edge. |
| `saturation_current_density` | `semiconductors` | The saturation current density of a diode, found by marching the continuity equation of the minority carriers across each neutral region, with 50 steps per diffusion length. | 0.001 | Each neutral region is between a fifth of a diffusion length and eight of them wide, and both sides hold more than 500 n_i dopants. |
| `velocity_limited_current` | `semiconductors` | Follow a channel whose carriers level off in speed, v = mu E / (1 + E / E_c), and search for the current at which it is as long as the device. | 0.001 | The gate is above threshold and the drain is above zero and at or below pinch-off, so that the search for the current is bracketed. |
| `standing_wave_frequency` | `waves_of_atoms` | Put `atoms` equal masses on a ring, shift them as a standing wave, and follow them. | 0.0002 | The ring has 3 to 16 atoms, and the wave number is from 1 to half the number of atoms. |
| `band_edge` | `waves_of_atoms` | Make a ring of eight alternating atoms swing as one pure wave, and follow it. | 0.0001 | The atoms differ, and the heavy one is at most 30 times the light one. |
| `crystal_heat_capacity` | `waves_of_atoms` | Add up the quanta of every standing wave of a cubic crystal of 8 atoms a side. | 0.065 | The temperature is at least half the Debye temperature of the crystal. |
| `lopsided_stretch` | `waves_of_atoms` | Two atoms joined by a bond that pushes back harder than it pulls, followed for a half swing. | 0.015 | The lopsided part of the pull at the release point is between a ten-thousandth and a tenth of the spring's. |
| `plasma_period` | `plasma` | Six sheets of electrons among ions that stay still are pulled back, let go, and followed. | 0.0001 | The density is above zero. |
| `hard_ball_tan_shift` | `scattering` | Start at the surface of a hard ball, where the wave is zero, and step the radial equation. | 1e-05 | The orbital is from 0 to 6, the ball is not too small for the steps (k a is at least a third of the orbital number), and tan(delta) is not nearly 0 or infinite: past k a = orbital + 1 the free waves j and n must both be above 1/20 in size. |
| `well_depth` | `nuclear_force` | Step the radial equation through the well, and change the depth until the wave fits. | 1e-05 | The radius, binding energy and mass are above zero, and kappa R is at most 1. |
| `benchmark_pole_phase` | `resonance_poles` | March the benchmark p-wave from near the origin and project onto free real waves. | 0.05 | The incident energy is within one full width of the isolated benchmark p-wave pole. The shell-series tail bounds are trusted, and `certificates.check` does not replay the pole. |
| `square_well_tan_shift` | `scattering` | Step the radial equation of an s-wave through a square well, and then out of it. | 1e-05 | The steps can follow the well: k a is below 3 and K a is below 6, with K^2 = k^2 + k0^2. |
| `critical_temperature` | `cold_atoms` | Warm a trap until its excited levels hold all the atoms, and give that temperature. | 0.04 | There are from ten thousand to a hundred million atoms, so that levels lie close enough for a smooth sum, and the sum over levels is short enough to run. |
| `polarization_by_formula` | `self_polarizing_beams` | Change the polarization by the two flip rates, in 400 steps with a midpoint rule. | 1e-05 | The beam is in range, and the time is from 0 to 5 times the build-up time. |
| `polarization_of_a_bunch` | `self_polarizing_beams` | Give 20000 electrons a die each, and flip each with the chance of its rate in a step. | 0.04 | The beam is in range, and the time is from 1 to 2 times the build-up time. |
| `bogoliubov_energy` | `paired_excitations` | Subtract two lowest occupation-sector eigenvalues of the 15-state pair Hamiltonian. | 1e-06 | Both inputs are energies, the push is positive, and kinetic energy is from one quarter to 50 times the push. |
| `isotropic_thomas_fermi_energy` | `trapped_condensates` | Minimize the radial Gross-Pitaevskii energy on an oscillator-length grid. | 0.07 | An isotropic trap with N a / a_ho from 50 to 100. |
| `larmor_power` | `radiating_charges` | Fly 1 km out and add up the flow of energy through 128 patches of equal solid angle. | 0.005 | The charge moves at under a fortieth of the speed of light. |
| `fall_time` | `radiating_charges` | Follow a classical hydrogen electron as it radiates, until it is a hundredth as far out. | 0.02 | The orbit is over 100 classical electron radii wide, so the electron moves under 0.1 c. |
| `short_dipole_resistance` | `radiating_charges` | Add up a wire whose current falls in a straight line from the feed point to each tip. | 0.01 | The antenna is at most a tenth of a wavelength long. |
| `dipole_dipole` | `weak_attractions` | Place the four charges in space and add up the Coulomb energy of the four pairs across. | 0.005 | The dipoles are more than 20 lengths apart, and u1.u2 - 3 u1z u2z is at least a half. |
| `warm_atoms_hold_3r` | `heat_of_compounds` | Sum the quantized acoustic and optical modes of an alternating chain in three directions. | 0.025 | The temperature is at least twice the characteristic temperature of the fastest mode. |
| `keesom` | `weak_attractions` | Average the energy of two dipoles over all their directions, each weighted by its Boltzmann factor. Directions: 24 slices of equal area for each polar angle, and 24 turns. | 0.01 | The distance and the temperature are above zero, and the energy of two dipoles side by side is under a fifth of kT. |
| `debye_induction` | `weak_attractions` | Bend an atom by the field of a dipole, made of two charges 0.01 nm apart and found with `electrostatics`, with the dipole along each of the 3 axes in turn. The energy of the bent atom is -1/2 a E^2, where the polarizability a is a' over k. Average the 3 turns. | 0.001 | The atom is further than 0.25 nm from the dipole, 25 times the gap between its charges. |
| `london_of_oscillators` | `weak_attractions` | Two charges on springs, one in each atom, pull on each other as dipoles do. Find the normal modes exactly, 3 pairs, and take the drop of the zero-point energy, a half hbar w a mode. | 0.05 | The atoms are so far apart that 25 times the product of their polarizability volumes is less than r^6. |
| `pairs_and_triples` | `swaying_together` | The energy of all atoms swaying together, less that of each by itself, in hartrees. | 0.04 | At least two atoms, and no atom coupled by more than 1/4: sum of 2 sqrt(a a') / R^3 <= 1/4. |
| `axilrod_teller` | `weak_attractions` | A charge on a spring in each of three atoms, 9 swings in all, coupled as dipoles are. Find their speeds, and take the drop of the zero-point energy that no two atoms by themselves have. | 0.05 | The next term is at most 1/25 of the first: 3/2 of the sum over the atoms of a (1 + cos^2) (far / (near near'))^3, over the size of 1 + 3 cos cos cos. For each atom, a is its volume, the angle is its own, near and near' are its two sides, and far is the third. |
| `lattice_excess` | `alloys` | Go through all 65,536 ways to place A and B atoms on a 4 by 4 sheet that wraps around. | 0.1 | The share is a multiple of 1/16 above 0 and below 1, and u is from 61/100 to 99/100: kT is at least 1.01 times zw/2, the critical temperature that the formula itself gives. |
| `mean_field_speed_change` | `crowd_correlations` | Follow every member of a crowd that starts independent, in 8 steps, and average one speed. | 0.03 | The step is under a sixtieth of the time to cross the spread at the highest speed, its square under a fiftieth of mass / (others * stiffness * spread^2), the square of the time in which the pull swings a particle across the spread, and 25 times the largest change of the pull in the step is below the average pull (which must not nearly cancel). |
| `one_path_is_enough` | `least_time` | Add the waves of all paths off a mirror that reaches 30 wavelengths past both ends. | 0.05 | The ends of the mirror add under 4%, the zone of agreeing waves is small, and light is far. |
| `space_charge_limit` | `photocurrents` | Integrate relativistic Poisson flow between the cathode and the anode. | 0.003 | The voltage is above zero and at most 10 kV, so the electrons are slow enough for Newton. |
| `photocurrent_by_counting` | `photocurrents` | Send 40000 photons, one at a time. Each frees an electron with the chance of the yield. | 0.02 | The photons carry more than the work function, and the yield is a share of 1/2 to 1. |
| `freezing_drop` | `solutions` | Find where ice and a counted solution have the same chemical potential. | 0.03 | The solute is under 2% of the molecules. |
| `osmotic_pressure` | `solutions` | Push pure water until its chemical potential matches the counted solution's. | 0.012 | The solute is under 2% of the molecules: under 1.1 mol per litre of water. |
| `light_through` | `solutions` | Send light through a solution one layer of molecules after another. | 0.005 | The solute is under 2% of the molecules, a layer of molecules stops under a thousandth of the light, and at least a ten-thousandth gets through. |
| `steady_state_product` | `barriers` | Follow a reactant, an intermediate that it makes and unmakes, and the product. | 0.03 | The intermediate goes 50 times as fast as it comes, and the time is 200 times its life. |
| `slowest_step_product` | `barriers` | Follow a reactant through one intermediate to the product, each step going one way. | 0.01 | One step is 50 times slower than the other, and the time is 100 times what that takes. |
| `turnover_rate` | `catalysts` | Step the mass-action equations, then read the instantaneous product rate. | 0.005 | Positive substrate, enzyme, binding and turnover, and nonnegative unbinding. Enzyme is at most 1/1000 of Km + [S0], and 24 kcat [E0] / ((kon [S0] + 2 koff + 2 kcat) (Km + [S0])) is at most 1/250. |
| `share_covered` | `catalysts` | Let 200 sites catch and let go of gas molecules, one chance event at a time. | 0.03 | The first gas lands on at least half of the occasions on which any gas lands, which is a limit of the dice and not of Langmuir's law. |
| `strongest_line` | `molecular_spectra` | Give each J its Boltzmann weight with 2J + 1 states, up to J = 60, and find the peak. | 0.05 | The thermal energy is 10 to 2000 times the gap hcB, so many levels are filled. |
| `coulomb_energy` | `ionic_crystals` | Build a crystal of rock salt as a cube of ions, and add up the push on its centre ion. | 0.0003 | Always. |
| `field_splitting` | `metal_complexes` | The gap between the e-type and t-type d orbitals, by adding up the push of each point charge. | 1e-06 | The d electron stays inside the ligands: its mean r^4 is below distance^4, and the numbers are those of an electron, with a ligand charge above zero and mean r^2 squared under mean r^4. |
| `rotation_left` | `reaction_kinds` | Let iodide replace iodide in 400 steps, and count both hands after each. | 0.0002 | A rate above zero in 1/s, a time above zero in s, and at most 2 exchanges a molecule. |
| `inverted_share` | `carbon_cations` | Count the expected face reached by a random walk, to a bounded remainder. | 1.1e-08 | The box is two or three sites each way, the sizes that were run. |
| `chain_product` | `radical_chains` | Follow every amount in a chain, step by step, and say how much product was made. | 0.06 | Everything is above zero; chains are long and settled; little is used; pairs end them. |
| `kinetic_ratio` | `competing_products` | Follow a start A that turns to B and to C, each way able to go back, in steps of time. | 0.05 | Time is above zero, under a twenty-fifth of the life of the faster way back, at least a millionth of the start has gone to each product, and the raw run takes at most 20,000 steps. |
| `thermodynamic_ratio` | `competing_products` | Follow a start A that turns to B and to C, each way able to go back, in steps of time. | 0.0001 | Time is above zero, over twenty lives of the slowest of the four rates, and the raw run takes at most 20,000 steps. |
| `curtin_hammett_ratio` | `competing_products` | Follow forms F and G that swap, and each turn to its own product, until all has reacted. | 0.02 | The temperature is above zero, each form swaps out 100 times as fast as it reacts, and the raw run takes at most 20,000 steps. |
| `ideal_chain_squared` | `polymers` | Take every walk of N steps of length b on a cubic lattice, and average its squared length. | 0 | Always. |
| `entropic_pull` | `polymers` | Count the shapes of a chain on a line at two lengths, and read the pull from the loss. | 0.02 | The chain is stretched to less than a quarter of its full length, N b. |
| `lift_from_circulation` | `ideal_flow` | The lift on a body per length, from the sum of the pressure over its surface. | 1e-09 | The circle clears both foci by a fifth of its radius, and the circulation is not small. |
| `distance_sunk` | `settling` | Walk whole particles by drift and Brownian jumps in 320 closed radial cells. | 0.005 | Exact positive inputs, with the meniscus inside the bottom. A slice is narrower than D / (s omega^2 bottom). The front travels over 40 D / (s omega^2 meniscus) and leaves room for five diffusion spreads and the bottom pile-up. |
| `slope_at_rest` | `settling` | Walk whole particles in 40 closed radial cells and compare the final end densities. | 0.01 | Exact inputs with positive diffusivity, nonnegative spin, and outward ordered radii. All slices lie outside the axis and the density changes by less than a factor of exp(3). |
| `bundle_flux` | `seeping_flow` | Send water down straight pipes side by side, and add up what each one carries. | 0.03 | The widest pipe is at most a fifth wider than the narrowest, and they fit in the area. |
| `gapped_ring_flux` | `magnetic_circuits` | Flux in the leg beside the gap of a square ring, found from the magnetic potential on a grid. | 0.05 | The ring fits the grid: legs of 6 to 8 cells, sides of 3 to 4 legs, at most 24, a gap of at most a sixth of a leg, and a relative permeability from 300 up, all in whole numbers. |
| `share_sent_along` | `rough_surfaces` | Photons leave a hole in a box that is full of light going every way, equally. | 0.01 | The sideways travel is at most 6 times the downward one, which is within 80.6 degrees. |
| `exitance_over_straight_on` | `rough_surfaces` | Add up what leaves a hole in a box, over rings of equal solid angle. | 0.01 | There are at least 4 rings, a whole number of them. |
| `polarized_share` | `rough_surfaces` | The share of the light that comes out polarized, found by throwing photons at grains. | 0.05 | The chances are above 0 and below 1; at least 1/30 bounce off the top; each bounce inside ends the walk with a chance of at least 1/4; and the first touch polarizes by a share up to 1. |
| `yield_instead_of_following` | `glowing_molecules` | Follow 32000 molecules one event at a time and count exits of the chosen kind. | 0.03 | The chosen exit kind has yield at least 1/3, in a ladder of at most 100 rungs. |
| `far_slit_intensity` | `near_diffraction` | Sum spherical wavelets over 100 strips of a rectangle one tenth as high as it is wide. | 0.001 | The slit exceeds 100 wavelengths, its Fresnel number is at most 1/10000, and absolute offset times width is at most wavelength times distance. |

The raw physics is a model too, and starts from the laws of a deeper program. Hard balls obey Newton, and the wave in a well obeys Schrodinger. Most laws on the [map](world.md) have no raw physics behind them yet, and are taken as given or checked against another formula. Nothing is simulated for particles, nuclei, or the universe as a whole. Molecules with one atom in the middle find their lengths, angles, and swings, but larger ones do not yet. The next ones to add are those whose raw physics is already in the library. The trial inputs for `two_body_period` and `places` use the lunar orbit centers and the IAU nominal solar temperature from the library. `reaction_heats.heat` accepts balanced reactions of the eleven gases listed in the [world map](world/chemistry.md#chemistry) at absolute zero. Its bound covers rounding and the measured swings only.
## Ranges that are checked

These laws compute their own ranges and refuse cases outside them. Tests check the wording and exercise both sides of each range. See [non-equilibrium ranges](ranges/fluctuations.md) for stochastic motion, response, and work relations. See also [transport ranges](ranges/transport.md), [phase-transition ranges](ranges/phase-transitions.md), [fields, material response, and optics ranges](ranges/dielectrics.md), [rates in chemistry](ranges/chemical-rates.md), [atomic structure](ranges/atomic-structure.md), [chemistry and life ranges](ranges/chemistry-and-life.md), and [compressible flow](ranges/compressible-flow.md). In `cells_gene_reactions`, translation uses the `encodes` range. The Boolean rule applies to a balanced reaction with cited assignments for every gene in one organism. The [ADH1 walkthrough](cell-model-limits.md#gene-rules-and-their-evidence) gives the separate medium and steady-state assumptions for the network proof. See the [electrode kinetics ranges](ranges/chemical-rates.md#electrode-kinetics) for the Butler–Volmer and Marcus limits. See the [linear and nonlinear wave ranges](ranges/waves.md) for the wave equation, interfaces, and [d'Alembert's solution for arbitrary profiles](ranges/waves.md#dalemberts-solution).

See the [gravity ranges](ranges/gravity.md) for linearised curvature, [pure-gauge and Lorenz-gauge waves](ranges/gravity.md#linearised-gauge-and-waves), [vacuum plane waves and ring strain](ranges/gravity.md#vacuum-plane-waves), [source moments and quadrupole radiation](ranges/gravity.md#source-moments-and-quadrupole-radiation), metric pull-back, spherical trapping, null focusing, and the assumptions of the horizon area law. See the [plane-interface ranges](ranges/dielectrics.md) for evanescent waves, thin films, skin depth, and images.

See the [astronomy ranges](ranges/astronomy.md) for stars and compact stars. See the [information ranges](ranges/information.md) for entanglement, circuits, and stabilizer tables. See the [particle ranges](ranges/particles.md) for quarks, neutrino flight, and lepton decay.

See the [chemistry ranges](ranges/chemistry.md) for acids, equilibrium, rates, molecules, spectra, and orbitals.

See the [field law ranges](ranges/field-laws.md) for coils, optics, scattering, and the fields of Maxwell.

See the [bulk matter ranges](ranges/bulk.md) for fluids, heat, gases, solids, plasma, and thermodynamics.

See the [quantum law ranges](ranges/quantum-laws.md) for angular momentum, measurement, mixed states, and scattering.

| Law | Program | Holds when |
| --- | --- | --- |
| `leidenfrost_gap` | `hovering_drops` | Give a positive gap in m and a puddle in the range of film_gap. The steam temperature is within 0.01 K of the mean of the plate temperature and the boiling point. |
| `leidenfrost_lifetime` | `hovering_drops` | Give a positive time in s and two radii in the range of film_gap, with the last smaller. The steam temperature is within 0.01 K of the mean of the plate temperature and boiling point. |
| `leidenfrost_effect` | `hovering_drops` | Give a Boolean, a positive plate temperature in K, and a positive Leidenfrost point. The plate temperature lies entirely outside the uncertainty band of that point. |
| `crystallographic_restriction` | `crystals` | The integer transform has determinant one and preserves a matching 2D or 3D positive definite rational Gram matrix. The proposed order is a positive integer. |
| `line_satisfies_normal_equations` | `statistics` | At least two points have different x values, so the least-squares line is unique. |
| `binomial_test_is_a_chance` | `statistics` | The observed and total counts are whole numbers with 0 ≤ observed ≤ total, the exact null chance is from 0 to 1, and the alternative is `less`, `greater`, or `two-sided`. The two-sided p-value sums outcomes no more likely than the observation, including ties. |
| `charge_needs_helicity_up_to_half` | `massless_limits` | An exactly massless positive-energy finite-helicity state with a Lorentz-covariant conserved current whose spacelike forward normalization gives the charge. |
| `momentum_needs_helicity_up_to_one` | `massless_limits` | An exactly massless positive-energy finite-helicity state with a Lorentz-covariant conserved stress tensor whose spacelike forward normalization gives the momentum. |
| `quarks_come_in_three_colors` | `strong_force` | The energy is between 5 and 40 GeV, well below the Z boson, so that only photons matter. |
| `flips_travel` | `spin_chains` | The ring has at least three spins, so each has two neighbours. |
| `copies_only_what_can_be_told_apart` | `quantum_information` | The circuit copies both states. |
| `holevo_bound` | `limits` | A nonempty ensemble of exact qubit density matrices and a complete qubit measurement. |
| `strong_subadditivity` | `limits` | An exact density matrix of three qubits in A, B, C order. |
| `_pure_unitary_fisher_information` | `limits` | The generator variance is nonnegative. |
| `_normalized_phase_information_bound` | `limits` | The squared bias is nonnegative and at most the second moment about one half. That second moment is at most one quarter. |
| `standard_quantum_limit` | `limits` | A nonempty list of exact probabilities for the 1 state of independent pure qubits. |
| `heisenberg_limit` | `limits` | A positive integer probe count and exact probabilities on weights from zero to that count. |
| `lieb_robinson_bound` | `limits` | Nonnegative plain norms and coupling, a positive integer distance, and signed plain time. |
| `box_levels` | `wells` | The particle's energy is below a thousandth of its rest energy. |
| `cold_star_has_two_crust_layers` | `neutron_star_crust` | The exact central mass density is from 6e17 to 1.2e18 kg per cubic metre. |
| `displaced_levels` | `stripped_atoms` | A listed 3s through 4f configuration of a sodium-like spectrum with core charge 1 to 4. |
| `coulomb_charge_scaling` | `stripped_atoms` | The core charge and Rydberg energy are positive, and n is at least one. |
| `hydrogen_like_outside_the_core` | `stripped_atoms` | The core charge is 1 to 4, the level is 3d or 4f, and its binding wavenumber is positive. |
| `harder_to_ionize_to_the_right` | `periodic_trends` | The two atoms are in the same row of the table. |
| `smaller_to_the_right` | `periodic_trends` | The two atoms are in the same row of the table. |
| `larger_and_looser_below` | `periodic_trends` | The two atoms have the same number of outer electrons, in different rows. |
| `weak_acid` | `acids` | The acid makes at least a hundred times more H+ than water does. |
| `buffer` | `acids` | Both forms are at least a hundred times more common than H+ and OH-. |
| `dodging_is_found` | `coupled_clusters` | No two electrons leave their orbitals with an amount over 1/4, as in bonds at rest. |
| `gives_the_bond` | `density_functionals` | The rule is `sloped`, with rich orbitals, for a molecule of H, N, and O near its rest. That is where, for each spin, the lowest empty orbital is over 6 eV above the highest full one. |
| `pulls_as_measured` | `cloud_attraction` | The molecule has H, C, N, and O, and its empty orbitals are over 5 eV above the full ones. |
| `aromatic` | `conjugation` | The ring has an even number of atoms, so each electron can have a partner. |
| `one_high_level_takes_three_links` | `flat_molecules` | Every atom can be reached from every other along links. |
| `weak_levels_and_double_bonds_share_the_links` | `flat_molecules` | Every atom can be reached from every other along links. |
| `weak_levels_take_two_links` | `flat_molecules` | Every atom can be reached from every other along links, and has at most three. |
| `levels_at_zero_take_three_links` | `flat_molecules` | Every atom can be reached from every other along links, and has at most three. |
| `levels_at_zero_cost_double_bonds` | `flat_molecules` | Every atom can be reached from every other along links, and has at most three. |
| `outer_levels_need_double_bonds` | `flat_molecules` | No atom has more than three links, as for carbon in a flat molecule. |
| `heat_at_fixed_volume_or_pressure` | `thermodynamics` | The heat capacity is positive. |
| `ideal_gas_adiabatic_temperature` | `thermodynamics` | Temperatures and both volume factors are positive. |
| `otto_efficiency` | `thermodynamics` | The adiabatic compression temperature factor is greater than one. |
| `diesel_temperature_after_heat_input` | `thermodynamics` | Temperatures are positive, and the compression factor and cutoff ratio exceed one. |
| `diesel_temperature_after_expansion` | `thermodynamics` | Temperatures are positive, the cutoff ratio exceeds one, and the compression factor exceeds the cutoff factor, which exceeds one. |
| `diesel_heat_input` | `thermodynamics` | The thermal energy scale is positive, and compression, cutoff and gamma exceed one. |
| `diesel_heat_rejection` | `thermodynamics` | The thermal energy scale is positive, the cutoff ratio exceeds one, and the compression factor exceeds the cutoff factor, which exceeds one. |
| `diesel_efficiency` | `thermodynamics` | The cutoff ratio, cutoff volume factor and heat capacity ratio exceed one, and the compression volume factor exceeds the cutoff volume factor. |
| `reservoir_entropy` | `thermodynamics` | The reservoir temperature is positive. |
| `refrigerator_carnot_limit` | `thermodynamics` | COP is nonnegative, the hot reservoir is warmer than the cold one, and the cold reservoir is above 0 K. |
| `fundamental_differential` | `fundamental_thermodynamics` | Temperature, volume, and amount are positive. |
| `euler_energy` | `fundamental_thermodynamics` | Temperature, volume, and amount are positive. |
| `euler_differential` | `fundamental_thermodynamics` | Temperature, volume, and amount are positive. |
| `gibbs_duhem` | `fundamental_thermodynamics` | Temperature, volume, and amount are positive. |
| `phase_field_count` | `fundamental_thermodynamics` | At least one component and at least one phase coexist. |
| `one_constraint_per_phase` | `fundamental_thermodynamics` | At least one component and at least one phase coexist. |
| `freedom_after_constraints` | `fundamental_thermodynamics` | At least one component and at least one phase coexist. |
| `gibbs_phase_rule` | `fundamental_thermodynamics` | At least one component and at least one phase coexist. |
| `maxwell_internal_energy` | `fundamental_thermodynamics` | A twice continuously differentiable energy formula at positive amount. |
| `maxwell_enthalpy` | `fundamental_thermodynamics` | A smooth energy formula at positive amount with P_V nonzero at fixed S. |
| `maxwell_helmholtz` | `fundamental_thermodynamics` | A smooth energy formula at positive amount with T_S nonzero at fixed V. |
| `maxwell_gibbs` | `fundamental_thermodynamics` | A twice continuously differentiable energy formula at positive amount with a nonsingular (T, P) Jacobian. |
| `constant_volume_response` | `fundamental_thermodynamics` | Positive temperature. |
| `constant_pressure_response` | `fundamental_thermodynamics` | Positive temperature. |
| `heat_capacity_difference` | `fundamental_thermodynamics` | Positive temperature, nonzero U_SS, and a nonsingular fixed-amount energy Hessian. |
| `thermal_stability` | `fundamental_thermodynamics` | Positive temperature and positive entropy curvature at fixed volume and amount. |
| `mechanical_stability` | `fundamental_thermodynamics` | Positive volume and a positive definite fixed-amount energy Hessian. |
| `isothermal_enthalpy_response` | `fundamental_thermodynamics` | Positive volume, amount, and temperature. |
| `joule_thomson_coefficient` | `fundamental_thermodynamics` | Positive volume, amount, temperature, and isobaric heat capacity. |
| `ideal_gas_throttling` | `fundamental_thermodynamics` | Positive pressure, volume, amount, temperature, heat capacity, and isobaric volume slope. |
| `van_der_waals_inversion_numerator` | `fundamental_thermodynamics` | Positive T, a and b, and molar density from zero up to but below 1/b. |
| `dilute_van_der_waals_inversion` | `fundamental_thermodynamics` | Positive temperature and positive van der Waals constants a and b. |
| `van_t_hoff` | `heat_and_pressure` | The change in heat capacity times the temperature span is under a tenth of the heat. |
| `ideal_mixture_balance` | `heat_and_pressure` | The total pressure is at most 100 bar. |
| `neumann_kopp` | `heat_of_compounds` | The temperature is above the Debye temperature of every elemental solid reference state. |
| `dulong_petit` | `solids` | The solid is warmer than its Einstein temperature. |
| `matches_simulation` | `electron_gas` | The spacing is at most 100 Bohr radii. At about that, electrons settle into a crystal. |
| `canonical_mean_energy` | `canonical_ensemble` | Positive absolute temperature and a nonempty list or tuple of microstate energies. |
| `canonical_pressure` | `canonical_ensemble` | Positive absolute temperature and a nonempty list or tuple of differentiable levels. |
| `canonical_free_energy` | `canonical_ensemble` | The absolute temperature is positive. |
| `helmholtz_entropy` | `canonical_ensemble` | The absolute temperature is positive. |
| `canonical_entropy` | `canonical_ensemble` | The absolute temperature is positive. |
| `ising_low_temp_correlation` | `statistical_mechanics` | Square-lattice Ising spins with zero field, uniform nearest-neighbour coupling J > 0, and exterior spins fixed at +1, or the limit of growing boxes with that boundary. The absolute temperature T is positive and u = e^(-2J/kT) is at most 1/5. |
| `quadratic_equipartition` | `statistical_mechanics` | Positive stiffness in energy units and positive absolute temperature. |
| `monatomic_entropy` | `statistical_mechanics` | Positive amount, volume, particle mass and temperature, with fewer than one particle per 100 thermal cells. |
| `identical_gas_mixing` | `statistical_mechanics` | Both amounts are positive, at the same temperature and molar volume, and have fewer than one particle per 100 thermal cells. |
| `sommerfeld_heat_capacity` | `electron_gas` | Positive electron amount and Fermi energy, with positive kT at most one hundredth of the Fermi energy. |
| `lennard_jones_virial_bounds` | `virial_coefficients` | Absolute temperature, minimum separation, and well depth are positive. The well depth is at most 60000 k T for the bounded exponential. |
| `helmholtz_ideal_pressure` | `gases` | Pressure, volume, amount, and temperature are positive. |
| `ideal_gas` | `gases` | Pressure, volume, amount, and temperature are positive. |
| `boyle` | `gases` | The pressures and volumes of both states are positive. |
| `charles` | `gases` | The volumes and absolute temperatures of both states are positive. |
| `faxen_force` | `uneven_flow` | The ball creeps: the Reynolds number of its speed against the fluid is below 0.1. |
| `faxen_torque` | `uneven_flow` | The ball turns slowly against the fluid: the Reynolds number of its rim is below 0.1. |
| `euler_streamline_momentum` | `ideal_flow` | The density along the streamline is positive. |
| `isentropic_enthalpy_gradient` | `ideal_flow` | The density along the streamline is positive. |
| `bernoulli_streamline_differential` | `ideal_flow` | The density along the streamline is positive. |
| `lamm_equation` | `settling` | The density is a function, radius and diffusivity are positive, and time and spin are nonnegative. |
| `below_diffusion_limit` | `enzymes` | A neutral substrate and positive specificity, viscosity, and absolute temperature. |
| `blast_wave` | `blast_waves` | The pressure behind the front is over 10 times the pressure `outside`, ahead of it. |
| `currents_balance` | `circuits` | The circuit is at most a tenth as long as the waves its signals would make. |
| `voltages_balance` | `circuits` | The circuit is at most a tenth as long as the waves its signals would make. |
| `johnson_nyquist` | `noise` | The highest frequency is so low that h f is below a fiftieth of k T. |
| `hooge` | `flicker_noise` | The frequency is from 10 Hz to 30 kHz, and the sample has carriers (more than none). |
| `rayleigh` | `photon_scattering` | The particle is at most a tenth of a wavelength across. |
| `wave_speed` | `light` | A vacuum wave has positive wavelength and frequency. |
| `photoelectric` | `light` | One photon has enough energy to free an electron from a metal with positive work function. |
| `stoletov` | `photocurrents` | The current is below the Child and Langmuir limit of a flat gap, so no cloud forms. |
| `wkb_transmission` | `semiclassical` | The barrier action is in units of angular momentum and exceeds hbar. |
| `bohr_sommerfeld` | `semiclassical` | The level is a nonnegative integer and the one-way action is positive, in J s. |
| `quantum_virial` | `semiclassical` | Rational power and energy averages in J or exact atomic units, with T >= 0. |
| `hellmann_feynman` | `energy_slopes` | H and dH are real symmetric matrices of one size at x, `index` counts a level of H from 0 at the bottom, and no other level touches it at x or a thousandth to either side. |
| `mean_field_closure` | `crowd_correlations` | Every other particle is distributed as a product with the particles in `who`, so each distribution of `who` with one more is the product of the two. |
| `momentum_is_conserved` | `mechanics` | Every speed is below a tenth of the speed of light. |
| `boosted_light_frequency` | `relativity` | The boost is subluminal with its positive Lorentz factor, positive frequencies, and cosines in [-1, 1]. |
| `boosted_light_direction` | `relativity` | The boost is subluminal with its positive Lorentz factor, positive frequencies, and cosines in [-1, 1]. |
| `light_aberration` | `relativity` | The boost is subluminal with its positive Lorentz factor, positive frequencies, and cosines in [-1, 1]. |
| `transverse_doppler` | `relativity` | The ray is perpendicular to a subluminal boost in the observer frame. |
| `thomas_precession` | `relativity` | Both boosts are subluminal with their positive Lorentz factors, and the spatial trace is positive. |
| `energy_of_motion` | `mechanics` | The speed is below a tenth of the speed of light. |
| `rocket_equation` | `mechanics` | Mass remains positive, cannot increase, and exhaust speed and gain are Newtonian. |
| `normal_collision_impulse` | `mechanics` | Positive masses and approach speed, with restitution between zero and one. |
| `oblique_collision` | `mechanics` | Positive masses, a unit normal, approach, Newtonian speeds, and restitution in [0, 1]. |
| `euler_axis` | `rigid_bodies` | The principal moments are positive and obey the triangle inequalities. |
| `rotational_energy_is_constant` | `rigid_bodies` | The principal moments are positive and obey the triangle inequalities. |
| `spatial_angular_momentum_is_constant` | `rigid_bodies` | The principal moments are positive and obey the triangle inequalities. |
| `transverse_slope_product` | `rigid_bodies` | The principal moments are positive, strictly increasing, and k ≤ i + j. Spin is nonzero. |
| `intermediate_axis_is_unstable` | `rigid_bodies` | The principal moments are positive, strictly increasing, and k ≤ i + j. Spin is nonzero. |
| `kepler_orbit_closes` | `orbital_closure` | The pull is positive, the specific angular momentum is nonzero, and 0 ≤ e < 1. |
| `harmonic_orbit_closes` | `orbital_closure` | The angular frequency is positive and the initial state has two planar coordinates. |
| `small_pendulum` | `oscillations` | The pendulum swings less than 0.1 radians, about 6 degrees, to each side. |
| `lagging_tide_moves_a_moon_out` | `tidal_friction` | The friction is above zero and the moon is at least 10 radii of the planet away. |
| `dust_follows_the_gas` | `dust` | The column is above zero and at most 3e21 cm^-2, so E(B-V) is at most 0.5. |
| `dust_dims_by_the_mean_curve` | `dust` | The light is from 0.303 to 0.909 micrometres, and R_V is from 2.5 to 6. |
| `static_friction` | `rubbing` | The surfaces do not slide on each other. |
| `kinetic_friction` | `rubbing` | The surfaces slide on each other, at any speed above zero. |
| `resonance_peak` | `rubbing` | The damping is above zero and below sqrt(2 m k), so that the swing is widest at a frequency above zero. |
| `pressure_holds_the_weight` | `star_interiors` | Gravity is weak: the layer is over 1000 times further out than G M / c^2. |
| `a_boiling_star_is_lit_by_protons` | `small_stars` | The star has 0.35 suns or less, and the electrons in its middle are not far above ideal. |
| `a_planet_hides_its_share_of_the_star` | `exoplanets` | The planet is smaller than the star. |
| `birkhoff_static_vacuum` | `einstein_equations` | Exact rational static spherical profiles with positive radii and time and inverse radial factors, away from the polar axes, and zero Ricci curvature as an identity in radius. |
| `edges_never_shrink` | `rotating_black_holes` | The early and carried areas and the margin are positive. If the carried area fell, the margin is at most the loss. The late cut contains at least the carried area. |
| `orbits_shrink` | `gravitational_waves` | The masses move slowly: one orbit takes over 10,000 times G M / c^3. |
| `friedmann` | `expansion` | Distances were over a hundredth of what they are today. |
| `hubble_law` | `expansion` | The galaxy moves away at less than a tenth of the speed of light. |
| `rolling_acceleration` | `turning_bodies` | The friction needed to keep the body from slipping is no more than the ground can give. |
| `top_precession` | `turning_bodies` | The top spins over 100 times faster than it precesses, and its sideways inertia is small. |
| `foucault_turn` | `turning_bodies` | The pendulum swings less than 0.1 radians, and its own turn is under 1% of the Earth's. |
| `clairaut` | `turning_bodies` | The outward acceleration at the equator is above zero, under a two-hundredth of gravity. |
| `green` | `shoaling_waves` | The same range as for `shoaled_height`: the end height is only what is being checked. |
| `d_alembert` | `guided_motion` | The shift is not zero, and no constraint changes along it. |
| `feigenbaum_scaling` | `chaos` | The last gap, between the second and third values, is below a two-hundredth. |
| `full_map_exponent` | `chaos` | r is 4, and k is between 0 and 2^length - 1. |
| `grows_exponentially` | `chaos` | The first gap is above zero, the later one below a hundredth of a radian, and time is not negative. |
| `newton_cooling` | `heat_flow` | The body is within a sixtieth of its surroundings' absolute temperature of them, and the time constant is above zero and the time is not negative. |
| `linear_expansion` | `heat_flow` | The temperature changes by at most 30 K: a metal's coefficient then moves by under 5%. |
| `kirchhoff` | `heat_flow` | Both are for the same wavelength of light (and the same direction and polarization). |
| `convection_onset` | `heat_flow` | The layer is warmer below and at least ten times wider than deep, so sides hardly matter, and its Rayleigh number is not between 1707.7615 and 1707.7627, where the least number is not known to the digits that would settle it. |
| `counterflow_effectiveness` | `stream_exchange` | The exchanger has positive length and conductance, so its NTU is positive. |
| `laminar_plate` | `convection` | The flow stays smooth along the plate: a Reynolds number below 500,000 (from the length), and motion spreads in the fluid at least 0.6 times as fast as heat does: a Prandtl number of at least 0.6. |
| `zuber` | `convection` | The surface is at least ten times as wide as the capillary length, so the vapour leaves by waves and not by one bubble. The heat of boiling, the densities, and the tension are above zero, and the liquid is denser than its vapour. |
| `laplace` | `surfaces` | The smaller radius of the surface is at least 1 nm, and the tension is above zero. |
| `jurin` | `surfaces` | The tube is under two ninths of the capillary length wide, and the liquid wets it at an angle of at most 60 degrees. |
| `kelvin` | `surfaces` | The smallest radius of the surface is at least 9 nm, and the rest are above zero. |
| `film_pull` | `surfaces` | The tension and the length are above zero. |
| `rayleigh_plateau` | `surfaces` | The radius and the wavelength are above zero. |
| `sphere_minimizes_bending` | `membranes` | The caller attests to a connected smooth closed embedded genus-zero surface in R³. The genus is the integer zero and the energy ratio is a nonnegative exact rational. |
| `minimum_faces_in_lattice_foam` | `foams` | The caller attests to equal pressure and a dry lattice-periodic Plateau foam in R³ with ball cells and disk faces. The nonempty list or tuple of cells in one period has the same positive integer face count for every cell. |
| `induction` | `magnetism` | The number of turns and the elapsed time are positive. |
| `long_coil` | `coils` | The coil is at least ten times as long as it is wide. |
| `curie_law` | `magnetic_materials` | The magnetic energy g mu_B S B is below a tenth of k T. |
| `curie_weiss` | `magnetic_materials` | The Weiss temperature is above zero, and the sample is at 3/2 of it or warmer. |
| `langevin_diamagnetism` | `magnetic_materials` | The atom has no net angular momentum, so only the diamagnetic part is left. |
| `stoner_wohlfarth_switching` | `remembering_magnets` | The anisotropy and the saturation are above zero, and the angle is from 0 to a quarter turn. |
| `bloch_wall_width` | `remembering_magnets` | The exchange stiffness and the anisotropy are above zero. |
| `bloch_wall_energy` | `remembering_magnets` | The exchange stiffness and the anisotropy are above zero. |
| `mean_field_neel_point` | `opposite_spins` | The coupling is above zero, there is a neighbour, and the spin is 1/2, 1, 3/2, ... |
| `curie_weiss_antiferromagnet` | `opposite_spins` | The Weiss temperature is above zero, and the sample is at five times it or warmer. |
| `pauli_paramagnetism` | `opposite_spins` | The electrons are degenerate: kT is at most a hundredth of the Fermi energy. |
| `landau_diamagnetism_of_free_electrons` | `opposite_spins` | The electrons are degenerate: kT is at most a hundredth of the Fermi energy. |
| `lever_rule` | `alloys` | The overall composition lies strictly between those of the two phases, the first below. |
| `miscibility_gap` | `alloys` | The heat of mixing and the temperature are above zero. |
| `on_the_ideal_lens` | `alloys` | The metals are listed, the first melts lower, and T is between their melting points. |
| `hume_rothery_size` | `alloys` | Radii are listed for both metals. |
| `spontaneous_magnetization` | `lined_up_spins` | Yang's formula needs a temperature below the critical one: sinh(2J/kT) above 1. |
| `order_at_least_peierls_floor` | `peierls_order` | The sheet is cold: u = e^(-2J/kT) is at most 1/5, so kT is at most 1.24 J. |
| `mean_field_magnetization` | `lined_up_spins` | Mean field has a magnetic solution only when zJ is above kT. |
| `balance_of_neutrons_and_protons` | `first_minutes` | The weak reactions are at least 20 times faster than the expansion. |
| `photons_hold_deuterium_back` | `first_minutes` | The temperature and baryons per photon are above zero, the deuterons are not negative, and the temperature is under a tenth of the rest energy of a nucleon. |
| `neutrons_end_up_in_helium` | `first_minutes` | The temperature and baryons per photon are above zero, neutrons per proton are not negative, and fewer than one photon per baryon can split a deuteron. |
| `saha` | `oldest_light` | The share is between 0 and 1, the temperature and atoms are above zero, and helium is under a hundredth ionised, so hydrogen gives nearly all the electrons. |
| `acoustic_angle` | `oldest_light` | The angle, horizon, and distance are above zero, and the angle is under a tenth of a radian, where an angle and its sine agree. |
| `sersic_law` | `galaxy_shapes` | The index is an exact dimensionless number from 1 to 20, both radii are positive numbers in the same angular unit, and both magnitudes are dimensionless numbers. |
| `tully_fisher` | `galaxies` | The mass is above zero, the flat speed is 50 km/s or more, or its bounds reach it, and those bounds stay above zero. |
| `einstein_ring` | `galaxies` | The angle and the distances are above zero, and the ring is under a hundredth of a radian across from its centre. |
| `tight_binding` | `bands` | The wave number is within pi / a of zero, where each state is listed once. |
| `effective_mass` | `bands` | The wave number is less than a quarter of one over the spacing. |
| `counting` | `bands` | The cell holds 1 to 4 electrons, both hops are above zero, and the cell has an odd number of electrons or the two hops differ by more than 2%. |
| `mass_action` | `bands` | Electrons are fewer than a twentieth of the states of the conduction band, and holes fewer than a twentieth of those of the valence band. |
| `junction_voltage` | `bands` | Both sides hold more than 500 n_i dopants, and the donors are fewer than a twentieth of the states of the conduction band and the acceptors of the valence band. |
| `shockley` | `bands` | The forward voltage is below the built-in step, so a barrier is left. |
| `dispersion` | `waves_of_atoms` | The wave is longer than two spacings: the wavenumber is at most pi over the spacing. |
| `sound_speed` | `waves_of_atoms` | The wave is more than 60 spacings long: the wavenumber times the spacing is below 1/10. |
| `gap_between_branches` | `waves_of_atoms` | The two masses differ. |
| `cold_solid` | `waves_of_atoms` | The temperature is below a fortieth of the Debye temperature. |
| `debye` | `waves_of_atoms` | The temperature is at least a quarter of the Debye temperature. |
| `low_energy_area` | `scattering` | The wave is slow: k times the scattering length is below 1/20 and k times the reach is below 1/10, and the length is not far below the reach: at least 50 k^2 reach^3. |
| `born_shift` | `scattering` | The well is shallow: k0 a is below 1/2. |
| `rutherford` | `scattering` | The two particles differ, the screen is wide (q L above 20), and Born holds: C / (hbar v) is below 1/10. |
| `mott` | `scattering` | The spin is 0, 1/2, 1, ...; the speed is under a fifth of light; both screens are wide (q L above 20, for the angle and for pi - angle); and Born holds: C / (hbar v) is below 1/10. |
| `trap_condensate_fraction` | `cold_atoms` | The temperature is at or below the transition temperature that counting gives, which is `transition_temperature` and not the large-N `critical_temperature`, and there are at least 10,000 atoms. |
| `doppler_floor` | `cold_atoms` | The atom has two levels: one ground state, so that `ground_sublevels` is 1. |
| `quantized_whirls` | `cold_atoms` | The phase of the condensate turns a whole number of times around the loop. |
| `sokolov_ternov` | `self_polarizing_beams` | The Lorentz factor exceeds 100 and the critical photon energy is below 1% of beam energy. |
| `against_or_along` | `self_polarizing_beams` | The charge is -1 for an electron or +1 for a positron. |
| `bogoliubov_keeps_commutators` | `paired_excitations` | The matrix has even square size, exact rational entries, and preserves the symplectic form. |
| `bogoliubov_spectrum` | `paired_excitations` | The uniform condensate has positive mass, density and scattering length, n a^3 below 1/1000, at most a tenth of its atoms thermally depleted, and 0 <= p a < hbar/10. The comparison takes an energy. |
| `bogoliubov_sound` | `paired_excitations` | The uniform condensate has positive mass, density and scattering length, n a^3 below 1/1000, and at most a tenth of its atoms thermally depleted. The comparison takes a speed. |
| `thomas_fermi_condensate` | `trapped_condensates` | Positive whole atom count, mass, scattering length and three angular frequencies; zero temperature and repulsive contact interactions; N a / a_ho at least 50, chemical potential at least three level spacings along every axis, and peak n a^3 below 1/1000. |
| `larmor` | `radiating_charges` | The charge moves at under a fortieth of the speed of light. |
| `raoult` | `solutions` | The solvent is more than nine tenths of the molecules, and at most all of them. |
| `henry` | `solutions` | The dissolved gas is under 0.1 mol/L, which is under 0.2% of the molecules. |
| `solubility_product` | `solutions` | Concentrations stand in for activities to a fifth, by the law of Debye and Hueckel. |
| `common_ion_effect` | `solutions` | Concentrations stand in for activities to a tenth, by the law of Debye and Hueckel. |
| `debye_hueckel` | `solutions` | Charges multiply to at most 2, and that times the ionic strength is at most 0.006 mol/kg. |
| `extended_debye_hueckel` | `titrations` | The ions are single charges and the strength is at most 0.1 mol/kg. |
| `davies` | `titrations` | The ions are single charges and the strength is at most 0.2 mol/kg. |
| `ion_pairing` | `ion_pairs` | Ions of charge two, and a salt of 0.25 to 0.5 mol/kg, the span of the two measurements. |
| `klevens` | `ion_pairs` | An even chain of 8 to 14 carbon atoms, the lengths between the octyl and tetradecyl. |
| `oxidation_number_of` | `oxidation` | The species is drawn (or is one atom), and no bond in it is a close call. |
| `numbers_add_up_to_the_charge` | `oxidation` | There is one number for each atom of the species. |
| `electrons_lost_equal_electrons_gained` | `oxidation` | Every species in the reaction is drawn (or one atom), and no bond is a close call. |
| `half_reactions_add_up` | `oxidation` | The first half-reaction gives off electrons and the second takes them up. |
| `dissolves_in` | `oxidation` | The first couple is a metal and its ion, and the second takes up hydrogen ions. |
| `gibbs_energy_adds` | `oxidation` | The steps' half-reactions, added up, make the whole half-reaction, or several of it. |
| `disproportionates` | `oxidation` | The first half-reaction makes the species, and the second uses it up. |
| `formula_mass_ratio` | `matter` | The two atom counts and the reference mass scale are positive. |
| `multiple_proportions` | `matter` | Both elements occur in both formulas and the reference mass scale is positive. |
| `spin_follows_the_gap` | `metal_complexes` | The ion is octahedral with 4 to 7 d electrons, the only counts that can fill either way, and its gap is not within 10% of the pairing energy, which is no test. |
| `spin_only` | `metal_complexes` | The ion is octahedral and its t_2g set is empty, half full, or full. |
| `eighteen_electrons` | `metal_complexes` | Every ligand is a pi acid, carbon monoxide, cyclopentadienyl, or cyanide, around a d-block metal: the rule is a tendency, and V(CO)6, ferrocenium and flat [Ni(CN)4]2- break it. |
| `rotation_lines_are_two_b_apart` | `molecular_spectra` | J is a whole number from 0, and the next turning term is under a millionth of the line. |
| `zaitsev` | `reaction_kinds` | An open-chain bromide with one Br, no carbon joined to four others, and ethoxide. |
| `proton_transfer` | `carbon_acids` | Both acids were measured in one solvent, water or DMSO, where their pKa share a scale. |
| `lowest_pka_leaves` | `carbon_acids` | All were measured in one solvent, and one has a pKa at least two units below every other. |
| `hammett` | `carbon_acids` | A meta group, or para with sigma from -0.25 to 0.3, in water, with an anchor above 0.3. |
| `more_carbons_steady_the_cation` | `carbon_cations` | Both are plain alkyl cations (no double bond beside the charge); `more` has more carbons. |
| `markovnikov` | `carbon_cations` | The case is ionic HX addition without peroxides or other radical initiation, to a drawn hydrocarbon alkene with a sourced gas-phase energy for every candidate cation. |
| `the_roads_run_in_opposite_orders` | `carbon_cations` | Both alkyl groups have a rate on both roads, and `more` has more carbons by the carbon. |
| `a_hydride_shift_goes_to_the_steadier_cation` | `carbon_cations` | A measured energy is listed for both cations. |
| `huckel_and_mobius` | `closing_rings` | The ring has 3 or more atoms, and an even number of electrons, no more than the atoms. |
| `light_swaps_the_rule` | `closing_rings` | The ring has 3 or more atoms, and an even number of electrons, no more than the atoms. |
| `suprafacial_cycloaddition` | `closing_rings` | Two flat chains of pi electrons, each with a pair or more, in a ring of up to 16 atoms. |
| `electrocyclic_closing` | `closing_rings` | The chain has an even number of atoms, from 4 to 16. |
| `a_rate_carries_to_another_temperature` | `closing_rings` | The rates, the barrier and the temperatures are above zero, and the new temperature is within a fifth of the known one. |
| `share_follows_count_times_reactivity` | `radical_chains` | The share is at least 10%, and the temperature is above zero and within 20 K of the one the reactivities were set at. |
| `product_ratio` | `competing_products` | The temperature is above zero. |
| `a_beat_grows_as_the_sideways_push_says` | `invented_forces` | The sideways push has only parts with `w` and `uw`, and not exactly 2 of `uw`. |
| `a_mirror_leaves_no_rhythm` | `invented_forces` | The force is the same in a mirror, and its sideways push has not exactly 2 of `uw`. |
| `freely_rotating_chain` | `polymers` | The cosine of the angle between one bond and the next is above -1 and below 1. |
| `flory_size` | `polymers` | The dimension is a whole number from 1 to 4, and the chain is swollen beyond N^(1/2) b. |
| `rubber_stress` | `polymers` | The strands are not taut: 16 times the stretch squared is below their number of steps. |
| `carothers` | `polymers` | The extent of reaction is at least 0 and below 1, so every chain is still of a size. |
| `vogel_fulcher_tammann` | `glasses` | The temperature gives a viscosity between the least and the most that the fit was made on. |
| `arrhenius_flow` | `glasses` | The temperature gives a viscosity between the least and the most that the fit was made on. |
| `kutta_joukowski` | `ideal_flow` | The flow is below three tenths of the speed of sound, so air can be taken as not squeezed. |
| `d_alembert` | `ideal_flow` | The fluid has no friction (viscosity 0) and the flow is below 0.3 of the speed of sound. |
| `helmholtz_tube` | `ideal_flow` | Friction has spread the vorticity by under a tenth of the radius of the tube: 400 nu t < r^2. |
| `lambert_cosine` | `rough_surfaces` | The angle is less than a quarter turn from the normal, so the patch can be seen at all. |
| `umov` | `rough_surfaces` | The albedos are within a quarter, and all four numbers are above 0 and at most 1. |
| `slope_albedo` | `rough_surfaces` | The slope is from 0.04 to 0.31 per cent per degree, as for the asteroids it was fitted to. |
| `global_mean_energy_balance` | `energy_balance` | Global radiative balance has nonnegative fluxes and an albedo from 0 to 1. |
| `one_layer_greenhouse_bound` | `greenhouse` | Emission T^4 is nonnegative and grey absorptivity is a number from 0 to 1. |
| `opaque_layers_greenhouse_law` | `greenhouse` | Outgoing and ground fluxes are nonnegative, and layer count is a whole number from 0 up. |
| `length_contraction` | `spacetime` | The frame speed is below light speed. |
| `lorentz_boost_component` | `spacetime` | The boost is subluminal, with its positive Lorentz factor. |
| `time_dilation` | `spacetime` | The frame speed is below light speed. |

See [laws with no narrower range](language/laws.md#laws-with-no-narrower-range) for identities and definitions. See [mechanics ranges](ranges/mechanics.md) for fixed-energy paths, Hamiltonian area, Kepler orbits, and elasticity. See [mechanical wave ranges](ranges/mechanical-waves.md) for sound and water waves. The [radiation and plasma ranges](ranges/radiation-and-plasma.md) include the checked ranges for magnetic-dipole radiation and pulsar spin-down. See the [quantum ranges](ranges/quantum.md) for free waves, step transmission, isolated poles, driven systems, and density uniqueness. See [horizon mode mixing](ranges/horizon-mode-mixing.md) for the Hawking and Unruh ranges. See [Schwarzschild scalar waves and ringing](ranges/cosmology.md#schwarzschild-scalar-waves-and-ringing) for the potential and Schutz–Will ranges. See [Hawking transmission](ranges/cosmology.md#schwarzschild-hawking-transmission) for the stationary scalar spectrum and power band.

See [field symmetry ranges](ranges/field-symmetries.md) for the free-field and light-hadron laws. See [finite-size code crossings](ranges/information.md#finite-size-code-crossings) and [Kerr mode bounds](ranges/cosmology.md#kerr-mode-bounds). See the [earth ranges](ranges/earth.md) for geostrophic balance and the thermal wind. See the [chance ranges](ranges/chance.md) for the union and first-moment bounds. See the [relativity ranges](ranges/relativity.md) for pair-production opacity and the beaming of a moving source.
