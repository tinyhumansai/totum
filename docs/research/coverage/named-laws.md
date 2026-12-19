# Named laws

- **Status:** Audit, part of [Coverage](README.md).
- **Date:** 2026-12-19

Wikipedia lists scientific laws
[named after people](https://en.wikipedia.org/wiki/List_of_scientific_laws_named_after_people). Of
these, 101 entries are about physics or chemistry: **96 are covered, 4 in part, and 1 not at all**.

The list is a yardstick that nobody here chose, and not a fair one. It leaves out laws without a
name on them, and counts Bernoulli and Umov alike. Left out of the count are mathematics, computing,
geology, weather, biology, rules of thumb, and fits to groups of galaxies or planets. Laws that share
one entry count once, and six fits for how metals bend and break count as one.

## Covered

The program named holds the law or a theorem that shows it.

| Law | Program |
| --- | --- |
| Ampère's circuital law | `electromagnetism` |
| Archimedes' principle | `fluids` |
| Arrhenius equation | `kinetics` |
| Avogadro's law | `gases` |
| BBGKY hierarchy | `crowd_correlations` |
| Beer-Lambert law | `solutions` |
| Bell's theorem | `spin` |
| Bernoulli's principle | `fluids` and `compressible_flow`, from the steady Euler energy balance |
| Biot-Savart law | `currents` |
| Bogoliubov transformation | `paired_excitations` |
| Born's law | `superposition` |
| Boyle's law | `gases` |
| Bragg's law | `solids` |
| Carnot's theorem | `thermodynamics` |
| Chandrasekhar limit | `stars` |
| Charles's law | `gases` |
| Coulomb's law | `electrostatics` |
| Curie's law | `magnetic_materials` |
| Curie-Weiss law | `magnetic_materials` |
| D'Alembert's paradox and principle | `ideal_flow` and `guided_motion` |
| Dalton's law | `gases` |
| Darcy's law | `seeping_flow` |
| Dirac equation | `dirac` |
| Doppler effect | `waves` |
| Ehrenfest's theorem | `time_evolution` |
| El-Sayed rule | `glowing_molecules` |
| Einstein's relativity | `einstein_equations` |
| Faraday's laws | `electromagnetism` |
| Faxén's law | `uneven_flow` |
| Fermat's principle | `least_time` |
| Fermi's golden rule | `perturbation`, `time_evolution` |
| Fick's law | `diffusion` |
| Fourier's law | `heat_flow` |
| Gauss's law | `electromagnetism` |
| Gay-Lussac's law | `gases` |
| Gibbs-Helmholtz equation | `heat_and_pressure` |
| Graham's law | `effusion` |
| Green's law | `shoaling_waves` |
| Haüy's law | `crystal_shapes`, with a universal rational-intercept certificate and a separate optical calcite check |
| Heisenberg's uncertainty principle | `matter_waves` |
| Hellmann-Feynman theorem | `energy_slopes` |
| Helmholtz's theorems | `ideal_flow` |
| Henry's law | `solutions` |
| Hess's law | `thermodynamics` |
| Hooke's law | `elasticity` and `solids` |
| Hollomon, Ludwik, Swift, Voce, Zener-Hollomon, and Basquin (fits for bending and breaking of metals) | `bent_metals` |
| Hopkinson's law | `magnetic_circuits` |
| Hubble's law | `expansion` |
| Hund's rules | `atomic_terms` |
| Huygens-Fresnel principle | `near_diffraction` |
| Joule's laws | `circuits`, `heat_and_pressure` |
| Jurin's law | `surfaces` |
| Kasha's rule | `glowing_molecules` |
| Kepler's laws | `orbits` |
| Kirchhoff's laws | `circuits`, `heat_flow` |
| Lagrangian points | `tides` |
| Lambert's cosine law | `rough_surfaces` |
| Langmuir equation | `catalysts` |
| Lamm equation | `settling` |
| Larmor formula | `radiating_charges` |
| Le Chatelier's principle | `heat_and_pressure` |
| Leidenfrost effect | `hovering_drops` |
| Lenz's law | `electromagnetism` |
| Mach reflection | `leaning_shocks` |
| Maupertuis's principle | `fixed_energy_paths` |
| Maxwell's equations and relations | `electromagnetism`, `maxwell` (including monochromatic fields in matter), `fundamental_thermodynamics` |
| Mitscherlich's law | `crystal_shapes`, 12 of 13 same-anion pairs within 15% of the smaller cation radius share a form. RbCl/CsCl is the exception. The program also compares Vegard interpolation for cubic cells below 10% edge mismatch, within 0.5% of the mean. |
| MSW effect | `neutrino_oscillation` |
| Nernst equation | `electrochemistry` (thermodynamic voltage and kinetic proof), `electrode_kinetics` (zero-current balance) |
| Newton's laws | `mechanics`, `heat_flow` |
| Noether's theorem | `least_action` |
| Ohm's law | `circuits` |
| Ostwald dilution law | `acids` |
| Pascal's law | `fluids` |
| Pauli exclusion principle | `identical_particles` |
| Planck's law | `statistical_mechanics` |
| Poiseuille's law | `viscous_flow` |
| Raman scattering | `molecular_spectra` |
| Raoult's law | `solutions` |
| Saha equation | `statistical_mechanics`, `starlight`, `plasma`, `oldest_light` |
| Schrödinger equation | `schrodinger` |
| Sérsic's law | `galaxy_shapes` |
| Sommerfeld-Kossel law | `stripped_atoms` |
| Snell's law | `optics` |
| Sokolov-Ternov effect | `self_polarizing_beams` |
| Stefan-Boltzmann law | `statistical_mechanics` |
| Stokes' law | `viscous_flow` |
| Stoletov's law | `photocurrents` |
| Torricelli's law | `fluids` |
| Umov effect | `rough_surfaces` |
| Van der Waals equation | `gases` |
| Von Neumann entropy | `mixed_states` |
| Vlasov equation | `plasma_waves`, `charged_crowds` |
| Weinberg-Witten theorem | `massless_limits` |
| Wien's law | `statistical_mechanics` |
| Young-Laplace equation | `surfaces` |

## In part

| Law | What is there |
| --- | --- |
| Boltzmann equation | relaxation-time approximation in `transport` |
| Hohenberg-Kohn theorem | shown for one electron and used for molecules, not proved |
| Markovnikov's rule | propene and isobutene only, by the energies of cations and not by measured products |
| Seebeck effect | linear response in `transport` with supplied transport coefficients |

## Missing

- Kopp's law

## Matter in fields

The library also covers these relations. This table is outside the named-law count above.

| Law | Program |
| --- | --- |
| Lorentz permittivity, Clausius–Mossotti and Lorentz–Lorenz, Sellmeier dispersion, AC Drude, Debye relaxation | `dielectrics` |
| Prism minimum deviation | `optics` (bounded calculation, general certificate open) |
| Lorentz Kramers–Kronig | `dielectrics` (both relations with supplied principal values, general certificate open) |
