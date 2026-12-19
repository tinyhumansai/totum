# bulk

Matter in bulk: gases, fluids, solids, phases, thermodynamics, statistical mechanics, flowing heat and convection, the surfaces of liquids, diffusion, the electron gas, magnets (including ones that remember), order in a cube of spins, the conduction of electricity, bands (also in three dimensions), waves of atoms, plasma, superconductivity, polymers, alloys, glasses, and two programs that follow gas shell by shell. It builds on `foundations` (`calculus`, `columns`, `constants`, `matrices`, `probability`, `simulation`), `particles` (`particles`), `quantum` (`angular_momentum`, `identical_particles`, `magnetic_moments`, `matter_waves`, `schrodinger`, `superposition`), `nuclei` (`isotopes`), `atoms` (`hydrogen`), `chemistry` (`conjugation`, `matter`), `fields` (`electromagnetism`, `light`, `magnetism`), `motion` (`interacting_bodies`, `mechanics`, `oscillations`), and `cosmos` (`expansion`). `chemistry`, `cosmos`, `fields`, and `quantum` in turn use `statistical_mechanics` or `thermodynamics` from here.

| Program | What it claims |
| --- | --- |
| [`alloys`](alloys.totum.py) | Two metals melted together: the regular solution splits below T_c = Omega / 2R (proved for every case, with spinodal, binodal, and the lever rule), the ideal copper-nickel lens, the bismuth-cadmium and lead-tin eutectics from the lowering of a freezing point, Hume-Rothery's 15% rule of size, and mean field held against a counted sheet and Onsager's critical point. |
| [`bands`](bands.totum.py) | Bloch waves on a ring give a cosine band whose bottom acts as an effective mass, counting electrons tells metals from insulators, and thermal filling of silicon's bands gives its carriers, the step across a p-n junction and the current of a diode. |
| [`bent_metals`](bent_metals.totum.py) | Six stress fits for tensile hardening, hot compression, and fatigue, with published residuals and tests on held-out Waterloo measurements. |
| [`blast_waves`](blast_waves.totum.py) | A great explosion in air from little matter (Taylor and Sedov): the flow is checked against the gas equations. |
| [`crystal_bands`](crystal_bands.totum.py) | The fcc reciprocal lattice and Brillouin zone, and the bands of silicon and germanium in three dimensions from three fitted form factors (Cohen and Bergstresser), with bounds on each level: indirect gaps, a valley near 0.85 of the way to X, and valley masses held against cyclotron resonance, where the long masses come out light. |
| [`colliding_molecules`](colliding_molecules.totum.py) | Molecules as hard balls in a box, followed from one collision to the next; energy is kept. |
| [`convection`](convection.totum.py) | Heat carried by a moving fluid: when a warmed layer churns (27 pi^4 / 4 between free surfaces, a bound between rigid plates), a body cooled by a flow, and the largest heat flux of boiling (Zuber). |
| [`conduction`](conduction.totum.py) | Electrons pushed by a field and stopped by collisions give certified Drude conductivity, the Hall coefficient (with the wrong sign for beryllium and zinc), the certified Wiedemann–Franz model, and Hall steps of h/(n e^2). |
| [`crowd_correlations`](crowd_correlations.totum.py) | Why a crowd cannot be followed one particle at a time: how fast an average over s particles changes needs the distribution of s + 1 (the BBGKY hierarchy), shown exactly in made-up crowds of 3 to 5. Dropping the correlations is exact without any and wrong with them. Nothing measured is in it. |
| [`diffusion`](diffusion.totum.py) | Brownian motion (Einstein, 1905) and the diffusion equation. |
| [`settling`](settling.totum.py) | Counted drift and diffusion with closed walls, Lamm transport, and molar mass from Svedberg's relation. |
| [`equilibrium_diffusion`](equilibrium_diffusion.totum.py) | Einstein's diffusion relation from zero flux and the equilibrium Boltzmann gradient. |
| [`elasticity`](elasticity.totum.py) | Symmetric stress, static equilibrium, and isotropic Hooke elasticity. The moduli give bending, buckling, torsion, elastic waves, and the Griffith crack criterion. |
| [`electron_gas`](electron_gas.totum.py) | Electrons with the same density everywhere: their energy against simulations, and the density and low-temperature electronic heat capacity of sodium. |
| [`flowing_fluid`](flowing_fluid.totum.py) | A flat sheet of fluid followed cell by cell from Navier and Stokes alone: whirls that fade, flow between plates, and a box under a sliding lid. An estimate, as the cells have a size. |
| [`glasses`](glasses.totum.py) | Supercooled liquids: the Arrhenius and Vogel-Fulcher-Tammann fits with their ranges (silica, glycerol, o-terphenyl), fragility, how the glass transition moves with cooling rate, the Kauzmann temperature of o-terphenyl under its glass transition, and the Maxwell time that shows cathedral glass does not flow. |
| [`compressible_flow`](compressible_flow.totum.py) | Euler conservation, finite Bernoulli, sound speed, stagnation ratios, nozzles and expansion fans. |
| [`leaning_shocks`](leaning_shocks.totum.py) | Oblique compression shocks, a certified maximum turn, and steady wall reflection compared with wind-tunnel angles. |
| [`normal_shocks`](normal_shocks.totum.py) | Planar gas jumps from the Euler fluxes, including the strong-shock limit. |
| [`fluids`](fluids.totum.py) | Liquids and gases at rest and in steady flow: hydrostatics, Pascal's law, buoyancy, continuity, and Bernoulli. |
| [`foams`](foams.totum.py) | At least fourteen faces per cell in a dry lattice foam with equal pressures and uniform face counts. |
| [`gases`](gases.totum.py) | Gas laws as approximations: ideal gas, Boyle, Charles, Dalton, Gay-Lussac's volumes, and van der Waals. |
| [`heat_flow`](heat_flow.totum.py) | Heat conduction (Fourier), the heat equation, cooling, expansion, Kirchhoff's law, and the onset of convection at a Rayleigh number of 1708. |
| [`hovering_drops`](hovering_drops.totum.py) | The vapor gap and shrinkage time of a puddle above the Leidenfrost point, compared with measured film thickness and evaporation time. |
| [`stream_exchange`](stream_exchange.totum.py) | The exact effectiveness of ideal equal-rate counterflow heat exchange. |
| [`ideal_flow`](ideal_flow.totum.py) | With no friction a body in steady flow feels no drag (d'Alembert) and a lift of density x speed x circulation (Kutta and Joukowski), and whirls keep their strength and move with the fluid (Helmholtz, Kelvin), held against pressure summed over panels and whirls followed in time, and against the drag that wind tunnels measure. |
| [`lined_up_spins`](lined_up_spins.totum.py) | The Ising model: a chain never orders, a square sheet orders below Onsager's critical point with Yang's magnetization, and mean field gets both wrong. |
| [`lattice_walls`](lattice_walls.totum.py) | Closed walls round a site of a square lattice, counted by going through them up to length 10: the count that a Peierls argument uses. |
| [`peierls_order`](peierls_order.totum.py) | A cold square Ising sheet is ordered: Peierls' count of the walls that undo the middle spin, with the sum proved for every length and held to a 3 by 3 sheet and to Yang. For a bound on the correlation of two spins, see `statistical_mechanics`. |
| [`magnetic_materials`](magnetic_materials.totum.py) | Curie's law, the Brillouin function, Curie-Weiss, and Langevin diamagnetism, checked against measured susceptibilities of oxygen, Mn and Gd salts, gadolinium, and helium. |
| [`moving_gas`](moving_gas.totum.py) | Gas pushing gas, followed shell by shell from Newton's laws alone, compared with the blast wave. |
| [`membranes`](membranes.totum.py) | Round spheres attain the least mean-curvature bending energy at fixed area and genus zero. |
| [`order_in_three_dimensions`](order_in_three_dimensions.totum.py) | The Ising model on a cube, which nobody has solved: two proved walls for the critical coupling, a series counted from small boxes and equal to the published one, its estimate of the coupling against Monte Carlo, and the exponents of the bootstrap against Monte Carlo, three fluids, and two lattices. Homogeneous scaling gives the Rushbrooke and Widom equalities. |
| [`opposite_spins`](opposite_spins.totum.py) | Antiferromagnets in mean field (Neel point, Curie-Weiss with a plus sign, theta above T_N in MnO and MnF2) and free-electron magnetism (Pauli, Landau), measured against sodium and potassium, where free electrons fall short. |
| [`phases`](phases.totum.py) | Solids, liquids, and gases, and the heat to change between them: Clausius-Clapeyron and latent heat. |
| [`landau_order`](landau_order.totum.py) | Quartic Landau exponents, sextic coexistence and tricritical order, and exact zero-field Ising-chain decimation. |
| [`charged_crowds`](charged_crowds.totum.py) | Follow charge sheets in a periodic box, prove their conservation laws, and compare the frequency and damping of a small Maxwellian ripple with the bounded linear response. |
| [`plasma_waves`](plasma_waves.totum.py) | Collisionless Vlasov transport and ideal MHD, with Alfvén and magnetosonic waves, Langmuir dispersion and damping, and cylindrical pinch balance. |
| [`plasma`](plasma.totum.py) | Free charges shield each other, swing at the plasma frequency, turn back radio waves, and ionize by Saha's equation, and a fusion plasma ignites by Lawson's condition. |
| [`polymers`](polymers.totum.py) | Long chains: a freely-jointed chain has ends a root of N bonds apart (held against every walk), real polyethylene is about 3 times as stiff, a chain that cannot cross itself swells as Flory said (exact in 1, 2, 4 dimensions, 2% high in 3), a stretched chain pulls by entropy, rubber has G = n k T (natural rubber is 6.7% stiffer), and chains that grow by joining reach 1 / (1 - p). |
| [`reaction_diffusion`](reaction_diffusion.totum.py) | A two-species equilibrium loses linear stability to a Fourier mode under the Turing condition. |
| [`remembering_magnets`](remembering_magnets.totum.py) | Magnets that remember: a single-domain grain flips at H_K / (cos^(2/3) + sin^(2/3))^(3/2) (Stoner and Wohlfarth), independently checked to 1% by bracketing the disappearance of a local minimum from the raw energy slope; swept up and down in a world with a clock; Bloch walls and the radius where a sphere splits into domains. Real coercive fields are far lower (Brown), and iron's wall is 5 times wider than the formula. |
| [`seeping_flow`](seeping_flow.totum.py) | Water through sand is proportional to the pressure gradient (Darcy) while the grain Reynolds number is below 1, and a bundle of pipes has the permeability that Kozeny's guess gives. |
| [`semiconductors`](semiconductors.totum.py) | Carriers in silicon, germanium, and gallium arsenide against the printed figures, the depletion layer and the saturation current of a diode held against their raw physics, a diode and resistor in a loop, and the MOSFET: threshold voltage, the square law, and where velocity saturation ends it. |
| [`solids`](solids.totum.py) | Crystals and how solids stretch, warm up, and diffract: Bragg, Hooke, and Dulong-Petit. |
| [`statistical_mechanics`](statistical_mechanics.totum.py) | Many particles in thermal equilibrium: Boltzmann weights, blackbody radiation, quadratic equipartition, and ideal-gas entropy with the Gibbs correction, and a Peierls lower bound on two-spin correlation in a cold square Ising sheet. |
| [`canonical_ensemble`](canonical_ensemble.totum.py) | Finite canonical and grand-canonical partition sums, with pressure from level slopes and a certified entropy relation. |
| [`superconductivity`](superconductivity.totum.py) | Metals that carry current without loss: the energy gap, flux quanta, and one ratio for all metals, to 5%, when the attraction is weak (lead and mercury are left out), and the Ginzburg–Landau lengths and fields near the transition. A niobium comparison checks the type boundary. |
| [`surfaces`](surfaces.totum.py) | A surface costs tension times area of energy, which sets the pressure in a drop, the climb in a thin tube, the break-up of a jet, and the vapour over a small drop. |
| [`thermodynamics`](thermodynamics.totum.py) | Energy, entropy, and direction: the first and second laws, spontaneity, Otto and Diesel efficiencies, and Carnot limits for engines and refrigerators. |
| [`fundamental_thermodynamics`](fundamental_thermodynamics.totum.py) | Gibbs–Duhem, the phase rule, four Maxwell relations, heat capacities, stability, and Joule–Thomson throttling. |
| [`transport`](transport.totum.py) | The Boltzmann relaxation model, paths and transport coefficients in dilute gases, entropy decay on discrete velocities, independent collision rates, and thermoelectric response. |
| [`uneven_flow`](uneven_flow.totum.py) | A small ball in slow, uneven flow feels the drag of the flow averaged over its surface (the speed at its centre plus a^2/6 of its curving) and a torque from half the curl (Faxén), shown from the Stokes flows around a moving and a turning ball, so a free ball in a pipe lags the water at its centre by 2/3 (a/R)^2. |
| [`virial_coefficients`](virial_coefficients.totum.py) | The second virial coefficient of a classical Lennard-Jones gas, bounded by integrating the pair weight and compared with argon measurements. |
| [`viscous_flow`](viscous_flow.totum.py) | Flow with friction: the Navier-Stokes equations checked at points, lubrication in a round gap fed through one wall, and Stokes drag. |
| [`waves_of_atoms`](waves_of_atoms.totum.py) | Waves along atoms on springs give the speed of sound, a gap between two kinds of atoms, the Debye heat capacity of a solid (T^3 when cold, 3R when warm), and thermal expansion from lopsided bonds. |

## How to check

```sh
uv run totum src/lib/bulk
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
