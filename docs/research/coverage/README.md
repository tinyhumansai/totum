# Coverage: what the library says, against what is known

- **Status:** Audit, kept up to date. Each program that it proposes leaves this page for the
  [map of the world](../../specs/world.md) when it is built. Only the map says what the library covers.
- **Date:** 2026-12-19 (six-area audit; earlier named-law audit retained below)

## Conclusions

1. **No, it does not cover everything, and it is still uneven.** The library is strong on particles,
   quantum mechanics, nuclei, relativity, magnetism, and electrons in atoms and small molecules. It was
   weak on ordinary matter, and most of the programs that this audit proposed for that are built now.
   What remains thinnest is soft matter (liquid crystals, gels, foams, and glasses beyond their viscosity), the analysis of mixtures, and fluids with depth.
2. **Magnetism was half covered, and is now mostly covered.** Fields, the force on a moving charge,
   induction, and the magnetism of a spin were there. Magnetic materials, currents of any shape, the
   torque on a compass, coils in circuits, and charges that a field steers were not, and have been
   built since. Antiferromagnets in mean field and the magnetism of free electrons are there.
   Magnets that remember are covered for one grain and one wall, but not for real coercive fields.
   See [Magnetism](#magnetism).
3. **Of 101 named laws of physics and chemistry on an outside list, 96 are covered, 4 in part, and
   1 not at all.** See [Named laws](named-laws.md) and the [Sérsic profile holdout](sersic.md).
4. **"Every row is defined" must not be read as "everything is covered".** The map says so, but its
   list of what is missing left out most of the gaps found here. They are now on it.
5. **Almost every gap is ordinary work.** The gaps in [the list below](#what-to-build-in-order)
   are textbook laws with published measurements to check against. A few need units or a design
   decision first, and some physics cannot be computed at all.

## What each law rests on

Run `uv run pytest -s tests/test_law_inventory.py` to list the laws without a standing.
It also shows unclassified laws that call another law by name, in the same program or
through `use`. These are candidates for a derivation. A call can be part of a larger
calculation, and a formula can repeat another one without calling it. The report cannot
settle either question on its own.

The ideal gas law in `gases` now follows from the slope of the Helmholtz energy.
Boyle and Charles each apply it to two states with a common amount of gas. In
`electromagnetism`, the average loop voltage follows from the change of linked flux.
The same integral gives `magnetism.induction` for a coil of identical turns.
Use `uv run totum --laws src/lib/bulk/gases.totum.py` to see the named links.

Recording the source of a premise or the data of a fit says where the statement came
from. To use it in a derivation, the checker also needs its symbolic formula. See
[how to state a law](../../specs/language/laws.md).

## How this was done

Every law, formula, and theorem in `src/lib/` was listed from its code on that day: 90 programs, with 168
laws, 14 reductions, and 769 theorems. That list was compared with three others, made by people who
did not know of Totum:

- the disciplines and top subjects of PhySH, by which the American Physical Society files its papers
- the list of scientific laws named after people on Wikipedia
- the branches of chemistry in the outline of chemistry on Wikipedia

**Historical count on 2026-12-14.** The library then had 192 programs, with 395 laws, 120 reductions, and 1,911
theorems, counted by the decorator at the start of a line with this command from the repository root:

```sh
find src/lib -name '*.totum.py' | wc -l
for k in law theorem reduction; do
  echo $k $(cat $(find src/lib -name '*.totum.py') | grep -cE "^@$k\b")
done
```

The counts of 2026-12-10 above are kept as they were written. How they were made was not recorded, so
the two sets are not compared.

Each gap was then searched for in the text of the library, under its usual name and in plain words,
because the library calls Brewster's angle `glare_angle_tangent`. The whole library passed its checks
on that day.

**What this cannot show.** Whether a subject is covered is a judgement, made by reading. "Strong"
means that the main laws are there and not that the subject is finished: PhySH alone has over 3,800
entries. This audit asks what is missing. It did not check again that what is there is right.

## Six-area audit (2026-12-19)

Six read-only reviews checked about 559 physics laws and 97 laws beyond physics against
the source at `aef85a67`. The library then had 225 programs, 439 laws, 2,333 theorems,
and 149 reductions. Reviewers counted a law as covered when they found its statement or
derivation in code. A partial verdict records a restricted treatment or a material gap.
A missing verdict means the review found no treatment.

The reviews used the Wikipedia lists of equations and named laws and textbook coverage
from Landau and Lifshitz, Jackson, Sakurai, Ashcroft and Mermin, Peskin and Schroeder,
and Dodelson. The reviewers worked from their knowledge of these reference lists.
The [published audit notes](https://github.com/tinyhumansai/totum/issues/378#issuecomment-7866823776)
record the ten missing verdicts checked again by text search and the disputed finding
on Bertrand's theorem. Per-area totals are approximate where marked.

| Area | Checked | Covered | Part | Missing | Out of scope |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mechanics, waves, fluids, elasticity | 95 | 54 | 16 | 25 | — |
| Electromagnetism, optics, plasma | ~100 | 62 | 9 | ~29 | — |
| Thermodynamics, statistical mechanics, matter | 96 | 41 | 17 | 38 | — |
| Quantum, atoms, quantum information | 137 | 90 | 16 | 31 | — |
| Nuclei, particles, relativity, cosmology | 131 | 84 | 14 | 33 | — |
| Beyond physics | 97 | 49 | 14 | 14 | 20 |
| **Total** | **~656** | **380** | **86** | **~170** | **20** |

The physics subtotal is about 331 covered out of 559 checked, or 59%. Chemistry accounts
for 40 covered, 4 partial, and 12 missing out of the 56 chemistry items within scope.
The detailed gaps and likely core laws are in the [world map backlog](../../specs/world-audit-gaps.md).

## Subject by subject

**Strong:** the main laws are there, with measurements. **Part:** some are, with clear holes.
**Missing:** nothing, or a passing mention.

### Physics

| Subject | Now | What is there | What is missing |
| --- | --- | --- | --- |
| Motion and gravity | Part | `mechanics`, `turning_bodies`, `orbits`, `oscillations`, `chaos`, `least_action`, `fixed_energy_paths`, `hamiltonian_motion`, `moving_bodies`, `tides`, `tidal_friction`, `rubbing`, `guided_motion` | wet or rolling friction; drag by the square of the speed |
| Waves and sound | Part | `waves`: linear dispersion, phase and group velocity, string and pipe modes, acoustic intensity and level, and interface scattering. `shoaling_waves`: gravity waves over changing depth. `nonlinear_waves`: KdV, Burgers, Kelvin–Helmholtz and Rayleigh–Taylor. `elasticity`: P and S speeds and the Rayleigh cubic. `leaning_shocks` covers planar oblique shocks and steady wall reflection | Love waves, waves that spread in two or three dimensions, shock waves in front of a body, and generalized boundary-value certificates |
| Electricity | Part | `electrostatics`, `maxwell`, `circuits`, `coils`, `guided_waves`, `radiating_charges` | optical fibres, insulators in a field, what an antenna does to the circuit that feeds it |
| Magnetism | Strong | `magnetism`, `currents`, `charges_in_fields`, `coils`, `magnetic_materials`, `lined_up_spins`, `opposite_spins`, `remembering_magnets`, `magnetic_moments`, `superconductivity`, `magnetic_circuits` | see [below](#magnetism) |
| Light | Strong | `light`, `optics`, `near_diffraction`, `polarization`, `lasers`, `photon_scattering`, `least_time`, `photocurrents`, `rough_surfaces` | how a prism spreads color, fibers, light that changes its own color in a crystal |
| Relativity and gravity | Strong | `spacetime`, `relativity`, `curved_spacetime`, `einstein_equations`, `rotating_black_holes`, `gravitational_waves` | mergers, which need a supercomputer |
| Quantum mechanics | Strong | `schrodinger`, `dirac`, `perturbation`, `scattering`, `spin`, `angular_momentum`, `time_evolution`, `geometric_phase`, `path_integrals`, `many_particles`, `energy_slopes`, `self_polarizing_beams` | resonances of long life |
| Quantum information | Strong | `qubits`, `physical_qubits`, `entanglement`, `nonlocality`, `mixed_states`, `measurement`, `open_systems`, `quantum_information`, `quantum_algorithms`, `stabilizers`, `error_correction`, `faulty_mending`, `limits` | universal certificates for the entropy and locality bounds, the surface code under faults, thresholds, programs for real hardware |
| Cold atoms and quantum light | Part | `cold_atoms`, `identical_particles`, `quantum_light`, `driven_atoms`, `paired_excitations` | strongly interacting condensates and finite-temperature sound |
| Particles | Strong | `particles`, `hadrons`, `strong_force`, `weak_force`, `electroweak`, `neutrino_oscillation`, `massless_limits` | decays of the Higgs boson, quarks seen inside the proton, quantum fields in general |
| Nuclei | Strong | `nuclides`, `binding`, `shell_model`, `nuclear_force`, `decay`, `fission`, `nuclear_reactions` | the force between nucleons beyond a fitted well (tensor force, short-range repulsion, three-body forces), nuclei that turn and ring as a whole, how radiation slows in matter, and dose |
| Heat | Part | `thermodynamics`, `statistical_mechanics`, `gases`, `phases`, `heat_flow`, `heat_and_pressure`, `convection`, `hovering_drops` | heat carried through pipes, bubbling boiling, a Nusselt number that is worked out and compared with measurements, the third law checked against measured heat capacities at low temperature (it is only stated for a Debye solid), entropy as information |
| Heat out of balance | Part | `diffusion`, `settling` (sedimentation and diffusion in a closed sector), `colliding_molecules`, `crowd_correlations`, `transport`: relaxation-time Boltzmann transport, mean free path, finite entropy decay, and leading dilute hard-sphere viscosity and conductivity | continuum binary collision derivations, noise, flicker noise |
| Phase transitions | Part | `phases`, `lined_up_spins`, `spin_chains`, `landau_order`, `order_in_three_dimensions`, `superconductivity` | a three-dimensional renormalization flow, critical amplitudes, an independent estimate of the Ising heat capacity, a Ginzburg–Landau wall-minimization certificate, and other universality classes |
| Fluids | Part | `fluids`, `viscous_flow`, `flowing_fluid`, `surfaces`, `blast_waves`, `moving_gas`, `uneven_flow`, `ideal_flow`, `seeping_flow` | liquids that do not wet, the flow of rising warm fluid past its onset, lift of real wings, turbulence |
| Solids | Part | `solids`, `bands`, `semiconductors`, `waves_of_atoms`, `crystal_bands`, `electron_gas`, `conduction`, `superconductivity`, `elasticity`, `bent_metals` | bands from a calculated potential, other crystals, tight binding, the fractional Hall effect, weak inversion and bipolar transistors, and elastic boundary-value proofs |
| Soft matter | Part | `polymers`, `glasses` | liquid crystals, gels, foams, aged glasses, metallic and polymer glasses |
| Plasma | Part | `plasma`, `plasma_waves`, `charged_crowds`, `starlight`, `star_fusion` | measured warm-wave damping, nonlinear conducting-fluid motion and the balance of forces in a fusion machine |
| Stars and galaxies | Part | `stars`, `star_interiors`, `star_fusion`, `ageing_stars`, `small_stars`, `giants`, `starlight`, `compact_stars`, `neutron_stars`, `neutron_star_crust`, `accretion`, `galaxies`, `galaxy_shapes`, `distances`, `expansion` | the flash itself and the later shells of giants, how stars make elements past helium, how changes in core composition affect the heaviest neutron stars, the shape of the dark matter around a galaxy |
| The early universe | Part | `first_minutes`, `light_nuclei`, `first_atoms`, `oldest_light`, `expansion` with curvature and radiation, `inflation` with quadratic slow roll, and `cmb_perturbations` with the horizon test, ordinary Sachs-Wolfe, Silk diffusion and the DESI BAO ruler | the temperature and polarization power spectra, and the integrated Sachs-Wolfe effect |
| Complex systems | Part | `chaos` | a pendulum that is driven, the Lorenz system, patterns that form by themselves, networks, oscillators that fall into step |

PhySH also lists accelerators, energy technology, and the physics of living things, which the map
leaves out on purpose, and physics education, which is not about nature.

### Chemistry

| Subject | Now | What is there | What is missing |
| --- | --- | --- | --- |
| Atoms and the periodic table | Strong | `shells`, `periodic_trends`, `many_electrons`, `two_electrons`, `stripped_atoms` | most atoms heavier than calcium, where electrons are fast |
| Bonds and shapes | Strong | `molecules`, `covalent_bonds`, `molecular_orbitals`, `density_functionals`, `conjugation` | atoms beyond oxygen in computed molecules, metals; computed molecules past anthracene (66 outer electrons) |
| Weak attractions | Strong | `weak_attractions`, `far_atoms`, `cloud_attraction`, `swaying_together`, `ion_pairs` | the strength of a hydrogen bond worked out (two dipoles reach the water dimer to a fifth under; repulsion, induction, and dispersion are missing), many atoms that sway together in molecules and crystals (done for model atoms) |
| Amounts and balance | Strong | `matter` (including multiple proportions), `conservation`, the solver | - |
| Heat of reactions | Part | `thermodynamics`, bond energies in `molecules`, `heat_and_pressure` | heat at other temperatures for species other than N2, H2, and NH3 (the fits are typed in for those three), calorimeters |
| Balance of reactions | Part | `equilibrium`, `acids`, `titrations` | what heat does to a balance for reactions other than the Haber one, what pressure does where gases are not ideal (300 atm), a measured mixture of acids (the solver takes mixtures, none was held against a measurement) |
| Solutions | Part | `solutions`, `titrations`, `ion_pairs` | solutions stronger than 0.2 mol/kg other than MgSO4 (pairs, to 0.5 mol/kg), other salts of highly charged ions that pair, mixtures that are far from ideal |
| Rates | Strong | `kinetics` through third order and at fixed partner concentration, `barriers`, `catalysts` with Hill and two modes of inhibition, `effusion` | chain reactions, tunnelling through a barrier, general mixed inhibition mechanisms |
| Electrochemistry | Part | `electrochemistry`, `oxidation` | currents and what they cost, voltages in bases, corrosion |
| Surfaces | Part | `surfaces` for liquids, soaps in `ion_pairs` (sodium alkyl sulfates), and gas that sticks to a solid in `catalysts` | the shape of micelles, soaps with salt added or other heads, reactions on metals |
| Light and molecules | Part | `molecular_spectra`, fluorescence and triplet yields in `glowing_molecules`, swings of two-atom molecules in `moving_nuclei`, of those around one atom in `molecule_vibrations`, and of any shape in `normal_modes` (acetylene, ethylene, formaldehyde, HCN, with few orbitals) | swings of larger molecules with more orbitals, color of dissolved dyes, measured orbital-specific crossing pairs, light that starts reactions |
| Ionic and metal solids | Part | `crystal_shapes` for lattice planes and salt forms, `ionic_crystals`, density from the unit cell in `solids`, and alloys in `alloys` | salts that are not built like rock salt, phase diagrams with compounds or three metals, the heat of mixing worked out from atoms |
| Metal complexes | Part | `metal_complexes` | the size of the splitting from the electrons, flat and stretched shapes |
| Organic chemistry | Part | `reaction_kinds`, `carbon_acids`, `carbon_cations`, `competing_products`, `radical_chains`, `closing_rings` | which side a group adds from, sulfur and nitrogen compounds in general, metals that join carbon atoms, planning a synthesis |
| Polymers | Part | `polymers` | branched, ring, and copolymer chains, tangled melts, crystallising chains, viscoelasticity, measured spreads of chain length |
| Nuclear chemistry | Strong | `decay`, `nuclides`, `isotopes` | dose |
| Analysis | Part | `titrations` | separation, mass spectra, a titration curve measured and not worked out |

Kinds of organic reactions are in scope since [ADR 15](../../adr/0015-describe-kinds-of-reactions.md).
Saying what happens in any flask, or how much a reaction yields, is not.

## Magnetism

### What is covered

| What | Where |
| --- | --- |
| The field of a long wire, and inside a long coil | `field_of_wire` and `field_in_coil` in `magnetism` |
| The force on a moving charge (Lorentz), and the circle it follows | `lorentz_force` and `circle_radius` in `magnetism` |
| The pull between two wires | `force_between_wires` in `magnetism` |
| Voltage from a changing field (Faraday, Lenz) | `induction` in `magnetism` |
| No magnetic poles; all four equations at any event | `maxwell` and `electromagnetism` |
| Magnetism as electricity seen while moving; the far field of a small magnet | `maxwell` |
| The magnetism of electrons, protons, and nuclei; resonance, as in a hospital scanner | `magnetic_moments` |
| The force on a small magnet in an uneven field | `push` in `magnetic_moments` |
| The field of a current of any shape (Biot and Savart); the force on a wire; the torque on a loop or a compass | `currents` |
| Charges that fields steer: circles, drifts across crossed fields, magnetic bottles | `charges_in_fields` |
| Coils in circuits, energy in a field, transformers, alternating current, resonance | `coils` |
| Weak magnets (Curie), magnets above their Curie point (Curie and Weiss), and matter that pushes back | `magnetic_materials` |
| Why spins line up, and at which temperature they stop | `lined_up_spins` |
| Magnets that remember: the switching field of a small grain, the astroid, hysteresis in a world with a clock; the width and energy of a wall; the size at which a sphere splits into domains | `remembering_magnets` |
| Neighbours that point in opposite ways (Neel point, Curie-Weiss with a plus sign), in mean field | `opposite_spins` |
| The magnetism of free electrons: Pauli and Landau, against sodium and potassium | `opposite_spins` |
| The sideways voltage in a conductor (Hall), and its quantum steps | `conduction` |
| Light from charges that turn (Larmor, synchrotron), and antennas | `radiating_charges` |
| Fields frozen into a plasma, and how hard they press on it | `plasma` |
| Splitting of spectral lines in a field (Zeeman) | `fine_structure` |
| Why the electron has g = 2, and the small extra | `dirac` and `quantum_electrodynamics` |
| Fields kept out of superconductors, flux in steps | `superconductivity` |
| The phase that a hidden field gives a wave (Aharonov and Bohm) | `geometric_phase` |
| Which atoms have unpaired electrons, and that oxygen is magnetic | `shells` and `molecular_orbitals` |

### What is missing

| What | Why it matters |
| --- | --- |
| Many grains that talk to each other, heat that flips a small grain, and the real coercive field (Brown's paradox, shown but not explained), and walls in cubic iron | every permanent magnet and every hard disk |
| The order below the Neel point, and the field along the spins of an antiferromagnet | most magnetic crystals |
| Fluids that carry current and move, plasma held in balance by fields | the Sun, auroras, fusion machines |

### Magnetic forces in a world with a clock

A steady field steers charges in `charges_in_fields`, whose rule `pushed_by` needed no new words. It is
how `circle_radius` came to be held against a charge that is followed round.

Two moving charges cannot use `pushes` for their magnetic forces. It gives each pair equal and opposite
forces, as Newton's third law says. Let one charge move towards a second one that moves across its
path. The magnetic force on one is zero, and on the other it is not. The fields carry the missing
momentum, so a simulation needs the fields too, and not only the bodies. `charges_in_fields` therefore
lets charges push each other only by Coulomb's law, and only when they are slow.

## What to build, in order

The [planned-program map](../../specs/world/gaps.md#planned-programs) gives each proposal a layer,
scope, range, and deeper theory before work begins. The order below favors work that is asked for
most, rests on what exists, and can be checked against measurements or raw physics, as
[ADR 10](../../adr/0010-hold-formulas-against-raw-physics.md) asks.

Earlier proposals now in the library include alloys, stellar interiors, decoherence, and Mott
scattering. The `scattering` program compares Mott's formula for identical charges with the
exchange amplitudes for bosons and fermions, and compares it with Rutherford scattering.

| Program | What it would say | Check against |
| --- | --- | --- |
| `neutron_star_core_composition` | protons, muons, and strange particles in dense cores | the measured masses and radii of pulsars, and how different compositions change the heaviest mass |
| `nuclear_rotation_and_vibration` | nuclei that turn and ring: rotational bands with levels J(J+1), and the vibrations of a surface | measured 2+ and 4+ levels of even-even nuclei |
| `radiation_in_matter` | the stopping of a charged particle (Bethe) and the dose that a beam leaves in matter | tabulated stopping powers and ranges of protons in water |
| `driven_oscillators` | a driven pendulum, the Lorenz system, and oscillators that fall into step | `oscillations` and `chaos` for the small-swing limit and the period doubling |

## What needs a decision first

- **Units.** `rad`, `S`, `Sv`, `Gy`, `lm`, `lx`, and `kat` are unknown to `quantity`. Torque and
  energy would share one unit, as `Hz` and `Bq` do now, so a torque could be added to an energy. The
  [conclusions](../conclusions.md) proposed kinds of quantities for this.
- **Fields in space.** Two-way magnetic forces, plasma, and antennas need a field on a grid with a
  clock. `flowing_fluid` shows that a grid works for a flat sheet.

## What will stay missing

- **Open questions:** dark matter, dark energy, quantum gravity, and the others under "What nobody
  knows" on the map. How superconductors with a high critical temperature work belongs there too.
- **Known but out of reach:** hadron masses from quarks, merging black holes, turbulence, and large
  molecules solved exactly. The laws can be stated. The simulation that would test them cannot run in
  about a second.

## Sources

Read on 2026-12-10:

- American Physical Society, [PhySH](https://github.com/physh-org/PhySH), `physh.ttl`
- Wikipedia, [List of scientific laws named after people](https://en.wikipedia.org/wiki/List_of_scientific_laws_named_after_people)
- Wikipedia, [Outline of chemistry](https://en.wikipedia.org/wiki/Outline_of_chemistry)
