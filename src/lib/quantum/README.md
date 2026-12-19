# quantum

Quantum mechanics: amplitudes, matter waves, the Schrödinger, Klein–Gordon and Dirac equations, spin and angular momentum, identical particles, cold atoms, scattering, and photons. It builds on `foundations` (`calculus`, `constants`, `matrices`, `simulation`), `particles` (`particles`), `nuclei` (`isotopes`), `atoms` (`hydrogen`), `bulk` (`statistical_mechanics`, `superconductivity`), `fields` (`electromagnetism`, `electrostatics`, `lasers`), and `motion` (`oscillations`, `relativity`).

| Program | What it claims |
| --- | --- |
| [`angular_momentum`](angular_momentum.totum.py) | Angular momentum in steps: the turning algebra for spins of any size, and how two of them add. |
| [`cold_atoms`](cold_atoms.totum.py) | Cold bosons condense when counted levels run out, laser cooling has a Doppler and a recoil floor, and a fluid whose excitations cost more than speed times momentum flows without friction, with whirls in steps of h / m. |
| [`decoherence`](decoherence.totum.py) | Interference that fades: records in the surroundings, stripes against knowledge of the path, and a trembling phase. |
| [`dirac`](dirac.totum.py) | The electron at any speed: the Clifford rule, the Dirac equation, antiparticles, spin, its certified free Schrödinger limit, and Klein step transmission. |
| [`driven_atoms`](driven_atoms.totum.py) | Optical Bloch rates, steady scattering, power broadening, the light shift, and Ramsey fringes compared with a cesium fountain. |
| [`energy_slopes`](energy_slopes.totum.py) | The slope of a level with a setting of H is the average of the slope of H in its state (Hellmann and Feynman), shown for matrices, hydrogen, a swing, a box, and the force on a proton in H2+, with where it fails: a wrong state, crossing levels, and orbitals that move with the nuclei. |
| [`geometric_phase`](geometric_phase.totum.py) | Phases that depend on the way taken: a spin led around a loop (Berry), and a charge that passes a hidden field (Aharonov and Bohm). |
| [`identical_particles`](identical_particles.totum.py) | Fermions and bosons: exclusion, how many particles fill each state, and the area of two identical particles from their two waves. |
| [`klein_gordon`](klein_gordon.totum.py) | The free scalar equation and its certified free Schrödinger limit. |
| [`ladder_states`](ladder_states.totum.py) | Quanta added and taken away one at a time: why place and momentum do not commute, and steady and squeezed states. |
| [`magnetic_moments`](magnetic_moments.totum.py) | Spins as magnets: level splitting in a field, resonance, and the turning of a spin. |
| [`many_particles`](many_particles.totum.py) | Particles of one kind, counted state by state: why fermions exclude each other, and how electrons become qubits. |
| [`matter_waves`](matter_waves.totum.py) | Moving particles as waves: de Broglie wavelength and the uncertainty principle. |
| [`measurement`](measurement.totum.py) | What a measurement finds and leaves behind: sharp and unsharp ones, uncertainty for any two observables, and watched spins. |
| [`mixed_states`](mixed_states.totum.py) | Systems that are not fully known: mixtures, parts of something larger, and entropy in bits. |
| [`open_systems`](open_systems.totum.py) | Qubits touched by their surroundings: loss, blur, noise, how long energy and phase last, and the echo. |
| [`paired_excitations`](paired_excitations.totum.py) | Bogoliubov mixing of bosonic modes, independent excitations of a dilute condensate, and sound compared with sodium pulse measurements. |
| [`path_integrals`](path_integrals.totum.py) | Every way counts: sums over paths, why Newton's path stands out, and energies without a wave. |
| [`perturbation`](perturbation.totum.py) | Systems that cannot be solved exactly: small changes, and guaranteed bounds on the lowest level. |
| [`quantum_electrodynamics`](quantum_electrodynamics.totum.py) | Light and charges as photon exchange: the magnetism of the electron, Klein-Nishina scattering, and muon pairs. |
| [`quantum_light`](quantum_light.totum.py) | Photons counted one by one: pairs at a mirror, three kinds of light, and an atom alone with light. |
| [`scattering`](scattering.totum.py) | Waves that bounce off a force: phase shifts of a hard ball and a square well, the low-energy area 4 pi a^2, the optical theorem, Born, Rutherford, Mott for identical charges, the Breit–Wigner pole and Levinson's square-well relation. |
| [`schrodinger`](schrodinger.totum.py) | The equation for slow quantum particles, checked point by point: stationary states, motion, and the flow of probability. |
| [`semiclassical`](semiclassical.totum.py) | WKB transmission from a barrier action, Bohr-Sommerfeld quantization, Morse levels, and the quantum virial theorem. |
| [`self_polarizing_beams`](self_polarizing_beams.totum.py) | Sokolov–Ternov spin flips, the 92.4% limit and build-up time, and comparisons with storage-ring measurements. |
| [`spin_chains`](spin_chains.totum.py) | Small magnets solved: flips that travel, and the order that is lost in a strong field. |
| [`spin`](spin.totum.py) | Spin one half: measuring along any axis, the half-angle rule, and the local limit (CHSH) against the quantum limit. |
| [`superposition`](superposition.totum.py) | The central rule: amplitudes add unless something records the alternative, then chances add. |
| [`time_evolution`](time_evolution.totum.py) | States that change in time, with a proven error: constant Hamiltonians, ordered Dyson terms, the golden rule, and adiabatic sweeps. |
| [`wells`](wells.totum.py) | A particle in a box, a flat well, a harmonic well, or a spike, or at a barrier, in one dimension: energy levels, how many a well holds, tunnelling, and levels from the area that a swing goes around. |

## How to check

```sh
uv run totum src/lib/quantum
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
