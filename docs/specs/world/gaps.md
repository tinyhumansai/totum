---
description: Planned library programs, open scientific questions, and limits outside the map.
---

# Gaps in the map

This page records proposed programs and describes questions the library cannot yet answer.

## Planned programs

Each heading names the intended folder in `src/lib/`. The **Deeper theory** column lists the
programs each proposal will need. Library tests do not require planned programs to exist.

### `foundations`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `random_worlds` | physical states subject to random kicks and correlated errors | stochastic motion and shared error sources | stated noise distribution and range | `errors` | planned |

### `quantum`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `quantum_field_corrections` | quantum fields and particles | higher corrections to magnetic moments and scattering | perturbation theory converges at stated energies | `quantum_electrodynamics` | planned |

### `information`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `fault_tolerant_surface_code` | surface-code qubits under phase and bit faults | logical failure rates and a threshold over growing codes | finite sizes that can be summed and checked | `faulty_mending` | planned |

### `nuclei`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `nuclear_forces` | two and three nucleons and their quarks | tensor force, short-range repulsion, and three-nucleon terms | nonrelativistic nucleons below pion-production energies | `nuclear_force` | planned |
| `nuclear_rotation_and_vibration` | deformed nuclei and their measured energy levels | rotational bands with levels proportional to J(J+1), and surface vibrations | low-lying collective levels in even-even nuclei | `angular_momentum`, `nuclear_matter` | planned |
| `radiation_in_matter` | charged particles passing through matter | Bethe stopping power, range, and deposited energy | stated projectile energies and material, with proton stopping powers and ranges checked in water | `scattering`, `particles` | planned |

### `chemistry`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `multipole_interactions` | distant electrons, atoms, and orbitals | add interactions by multipole moments with a checked remainder | separation exceeds orbital size | `molecular_orbitals` | planned |
| `unpaired_electron_chemistry` | molecules with unpaired electrons | open-shell coupled-cluster energies and reactions | stated orbital basis and excitation order | `coupled_clusters` | planned |
| `many_body_dispersion` | atoms in molecules, crystals, and close contact | many-body attraction including overlap and exchange | stated geometry and material | `cloud_attraction` | planned |
| `aqueous_chemistry` | salts, acids, soaps, and hydrogen bonds in water | ion pairing, micelles, and intermolecular forces | concentration, temperature, and solvent as measured | `ion_pairs` | planned |
| `surface_chemistry` | gases and adsorbed molecules on metal surfaces | rates of reactions between adsorbed molecules | named metal, surface structure, reactants, and temperature | `catalysts` | planned |
| `organic_synthesis` | reactants, conditions, products, and yields | selectivity and synthesis planning | named solvent, temperature, and catalysts | `reaction_kinds` | planned |

### `life`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `enzymes` | named enzymes, their reactions, and measured constants | rate equations and their stated limits | the measured organism, temperature, and pH and the range of the equation | `kinetics`, `bioenergetics` | planned |
| `life_physiology` | measurable flows and chemical processes in organisms | physiological balances and response laws | named species and measured conditions | `kinetics` | planned |
| `life_neurons` | neurons and measured electrical signals | membrane potentials and firing dynamics | stated cell model and measured parameters | `life_physiology` | planned |

### `bulk`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `magnetic_domains` | interacting magnetic grains at finite temperature | coercive fields and antiferromagnetic order beyond mean field | stated lattice and temperature range | `remembering_magnets` | planned |
| `alloy_phase_diagrams` | multicomponent solids and liquids | mixing energies and multicomponent phase rules | sourced phase boundaries and compositions | `alloys` | planned |
| `heat_transfer` | flow through pipes and boiling surfaces | heat transfer rates against measured data | stated geometry, flow, and heater size | `convection` | planned |
| `bulk_electronic_structure` | crystals, carriers, and spin-orbit-coupled bands | converged band structures and transistor behavior | material parameters and measured devices | `semiconductors` | planned |
| `polymer_rheology` | branched, ring, copolymer, and tangled chains | crystallization and viscoelastic flow | stated polymer and temperature | `polymers` | planned |
| `spin_lattices` | spins on noncubic lattices and with more than two states | critical points, amplitudes, and exponents | stated lattice, spin, and dimension | `order_in_three_dimensions` | planned |
| `glass_aging` | glasses away from equilibrium | aging viscosity and heat capacity | stated glass, history, and temperature | `glasses` | planned |

### `fields`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `field_mediated_forces` | moving charges and electromagnetic fields | momentum exchange between fields and charges | fields on a stated spatial grid | `electroweak` | planned |

### `motion`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `contact_mechanics` | wet, lubricated, and rolling contacts | measured friction and nonlinear drag | named materials and surface conditions | `mechanics` | planned |
| `turbulent_fluids` | three-dimensional flows and buoyant matter | turbulence and effects of floating bodies | bounded domains and stated fluid properties | `flowing_fluid` | planned |
| `driven_oscillators` | driven pendulums, the Lorenz system, and coupled oscillators | nonlinear response, period doubling, and synchronization | stated forces, damping, and coupling, with checks in the small-swing limit | `oscillations`, `chaos` | planned |

### `astronomy`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `late_stellar_evolution` | stars after helium burning and stars below 0.9 solar masses | shell flashes, mass loss, later burning, and remnants | stated mass and composition | `giants` | planned |
| `neutron_star_crust` | nuclei, electrons, muons, and strange quarks in neutron-star matter | crust structure and dense-matter phases | densities found in neutron stars | `nuclear_matter` | planned |
| `planet_formation` | dust, gas, and growing bodies in discs around young stars | growth from dust into larger bodies and changes to their orbits | stated disc and particle models | `dust`, `orbits` | planned |

### `cosmos`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `causal_structure` | families of light rays and round trapped spheres | Raychaudhuri's equation for radial light, a conditional affine focusing bound, trapped-sphere signs, and area growth on a supplied horizon | one regular chart, spherical symmetry for sphere claims, zero twist and null convergence for focusing, and explicit continuation and causal premises for horizon claims | `einstein_equations` | planned |
| `relativistic_collapse` | collapsing stars, merging black holes, and magnetized jets | strong-gravity motion coupled to fields and matter | stated numerical model and scale | `curved_spacetime` | planned |

### `earth`

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `planetary_climate` | air, oceans, and planetary energy balance | greenhouse layers, weather, and climate evolution | stated atmosphere and forcing | `energy_balance` | planned |
| `earth_oceans` | ocean heat, salinity, and circulation | heat transport and mixing | stated basins and observed boundary conditions | `energy_balance` | planned |
| `earth_rocks` | rocks, layers, and seismic waves | geological structure and wave propagation | stated material properties and scale | `waves` | planned |

See the longstanding [library gaps](../world-gaps.md) and the [December audit](../world-audit-gaps.md) for the surrounding coverage notes.

## Planned cell programs

These proposals cover model claims under stated conditions. The
[Cells layer](../world.md#cells) already has a program for conserved pools. A larger
organism model with feasibility and yield bounds is tracked in
[issue 338](https://github.com/tinyhumansai/totum/issues/338).
[ADR 89](../../adr/0089-state-what-a-cell-model-may-claim.md).

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `cells_growth` | growth and substrate use under specified conditions | consequences of stated growth equations, with fitted parameters identified | the named model and its stated range and conditions | `populations` | planned |
| `cells_populations` | hypothetical populations sharing a medium | bounds and long-term behaviour under stated population equations | stated division, loss, and medium assumptions | `populations`, `cells_growth` | planned |

## Older issue lists

- **Astronomy.** The library now covers dust extinction and reddening against a measured mean curve.
  The stellar models cover part of the low-mass and giant stages, and the tidal model covers Moon–Earth
  evolution with fixed dissipation. Surface convection and settling, additional neutron-star matter,
  later stages of element formation, other CMB peaks, and planet formation remain open.
  [Issue 90](https://github.com/tinyhumansai/totum/issues/90)
- **Named laws.** Beer–Lambert, Gay-Lussac, Gibbs–Helmholtz, Joule, Le Chatelier, Maxwell relations,
  and Pascal are covered. The named-law audit lists four partial laws and the missing measurements.
  [Named laws audit](../../research/coverage/named-laws.md) and
  [issue 91](https://github.com/tinyhumansai/totum/issues/91)
- **Reaction heats and mixtures.** Methane's formation heat now uses ATcT, and the mixtures example
  has an electronic method for a specified list of candidate products. The swing-lag correction,
  larger molecules, computed shapes, and the carbon-dioxide hydrogenation discrepancy remain open.
  [Issue 92](https://github.com/tinyhumansai/totum/issues/92)
- **Quantum laws.** Finite wells, delta wells, Schmidt form, and Mott scattering are in the library.
  The isolated elastic scattering line shape is covered, and the qubit library exports standard
  gates to OpenQASM 3. Predicting long-lived resonance poles from potentials and modeling
  interacting condensates remain open. The faulty-measurement and gate model covers repetition
  codes against bit flips.
  [Issue 93](https://github.com/tinyhumansai/totum/issues/93)
