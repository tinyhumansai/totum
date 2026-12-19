# Roadmap

See the [gap audit](docs/research/gaps/README.md) for the dated capability audit and the [capability map](docs/specs/capabilities.md) for the current language surface.

## Works today

- [editor types for the names given to programs](docs/specs/command.md#let-your-editor-know-the-names)
- molecules, ions, and reactions built from variables; exact molar masses; atom and charge counts
- reactions checked for balance, and a solver that finds coefficients
- stoichiometric simulation
- theorems and assertions checked by exact computation
- [optional search for sums of squares](docs/specs/every-case.md#finding-a-sum-of-squares), with exact replay for polynomial inequalities
- [ranks and kernels of formula matrices](docs/specs/vectors.md#rank-and-kernels-of-formula-matrices) with replayable matrix identities
- [exact state formulas for linear motions](docs/specs/linear-motions.md) with supplied rational eigenvalues, including repeated roots, and Taylor bounds at rational times
- a [searchable graph of laws](https://tinyhumansai.github.io/totum/derivations/), including those still awaiting classification
- classified laws with named premises and [checked derivations](docs/specs/language/laws.md#core-derived-and-empirical-laws)
- finite canonical and grand-canonical ensembles, ideal-gas entropy, the Sommerfeld heat-capacity term,
  and a bounded Lennard-Jones second virial coefficient
- Boltzmann transport in relaxation time, dilute hard-sphere gas transport compared with argon,
  and certified steady Drude and Wiedemann–Franz model relations
- torque-free rigid-body rotation, the intermediate-axis instability, oblique collisions, the ideal
  rocket equation, the power-law virial theorem, and analytic closure in the two Bertrand potentials
- geometry laws for lattice rotations, genus-zero membrane bending, and uniform face counts in equal-pressure lattice foams
- quantities with checked dimensions and named kinds, and programs that build on other programs
- [a size limit](docs/specs/language/numbers.md#size-of-exact-results) on exact scalar division and powers,
  exact quantities, and their unit conversions
- measured numbers, roots, exponentials, and waves with guaranteed error bounds. Arctangent, the error
  function, Gamma, tangent, and hyperbolic functions have bounded numeric values and symbolic derivatives.
- [indexed sums and products](docs/specs/series.md#indexed-families-sums-and-products) with
  certificates for identities at every finite prefix length
- registered measurement sources and reported conditions that travel through arithmetic and appear in claim evidence
- [existential claims with exact polynomial witnesses and point refutations](docs/specs/language/claims.md#existential-claims-and-refutations)
- proofs with steps still missing, and a list of what is left to show
- proofs for every case, with unknown numbers, such as that three bodies keep their energy, that a ball is
  never above where it was dropped, through every flight and every bounce, that no reactant of a reaction
  runs out, nor does a cup of coffee cool past the room, that the speed of a sliding puck settles at some
  number, how far two nearby motions drift apart (Gronwall's inequality), definite integrals from an
  exhibited antiderivative (also with e to a power, and with a log, a division, or a root between ends where
  each has a value), [polynomial changes of variable and exponential tails to positive infinity](docs/specs/integrals.md), e to a power and the log of an unknown (the log only where it is above zero), a half-life with the exact log of 2 and checked rational bounds on that log, a power that is not a whole number, long proofs whose steps are checked to fit
  together, and proofs that [take cases](docs/specs/cases.md) at an `if`. The search for a proof [uses signs, what
  is given as equal or as not zero, and squares of sums](docs/specs/every-case.md#what-the-search-finds). Each
  proof can be written to a file that [a small checker](docs/specs/certificates.md) goes through without the prover, including [recorded arithmetic and angle expansions](docs/specs/certificates.md#arithmetic-construction-records)
- [certified roots](docs/specs/roots.md) of fixed polynomial systems, with exact symbolic coordinates
  that later proofs can use
- [convergence to a named equilibrium](docs/specs/every-case/in-the-end.md#approach-a-named-equilibrium)
  for bounded polynomial motions, including logistic growth and a finite-derivative case of LaSalle's principle
- [theorems reused as premises](docs/specs/every-case/joining.md#what-each-proof-contributes),
  including indexed claims, induction starts, and facts about a motion at certified moments
- roles and meanings for unknowns in theorem evidence, with literal library declarations in the [agent guide](docs/specs/command.md)
- a [search](docs/specs/discovery.md) for what a motion never changes, which finds the energy, the spin, and the
  momentum of three bodies from the law of gravity, Carter’s constant from Kerr geodesic rates, and
  the reason why something lasts for ever
- [every motion from a box](docs/specs/orbits.md) followed to a goal, with a bound on each error, such as three bodies
  through a whole period of the figure of eight. Both tubes and exact-start boxes support exponential, logarithmic, and reciprocal rates
- [one motion from an exact start](docs/specs/flows.md) shown to exist, to be the only one, and to stay in
  boxes for a whole time, with every box checked again by the small checker. A [theorem example](docs/specs/language.md#examples-of-motion)
  can check a `happens` goal at the endpoint or check a `settles` bound and direction over the run
- [a motion that goes round for ever](docs/specs/rounds.md), shown from one turn: a stiff spring that is back
  exactly where it began, as it keeps its energy
- [periodic orbits from a planar return map](docs/specs/rounds.md#a-return-map-on-a-section) and
  [nondegenerate Hopf bifurcations](docs/specs/hopf.md), checked for the Brusselator
- [one method for every start](docs/specs/methods.md) that says how a motion ends, always stops, and is never wrong: for
  a ball thrown up from a planet, and for two bodies that pull on each other
- `src/lib/`: the physical world from particles to the cosmos, as laid out in the
  [map of the world](docs/specs/world.md)
- [Sokolov–Ternov spin polarization](src/lib/quantum/self_polarizing_beams.totum.py) from certified two-state relaxation, with measured build-up times and their gaps
- [conserved pools in a glycolysis network](src/lib/cells/cells_metabolism.totum.py),
  proved for every reaction flux with explicit accounting for exchanges, plus certified steady-state ATP yield and blocked export
- [chemostat growth](src/lib/cells/README.md#growth-in-a-chemostat), with a certified dilution equality and uptake ceiling, a measured yield comparison, and marked Monod and Pirt fits
- certified statements about [hypothetical tumour cell populations](src/lib/cells/README.md),
  under stated assumptions about growth and losses
- [free fall in a metric](src/lib/cosmos/geodesics.totum.py), with affine rates and checked
  conservation of energy, angular momentum, and the mass shell in Schwarzschild spacetime
- equations checked by solving them: Schrodinger, Dirac, Maxwell, Navier-Stokes, and Einstein, with
  exact derivatives from the `calculus` program
- the Schwarzschild exterior in `curved_spacetime`, with a sourced metric, a certified still-clock
  derivation, and exact circular-orbit proofs for every positive mass
- Thomas–Wigner rotation certified for perpendicular Lorentz boosts, and the static Birkhoff converse checked on supplied rational profiles
- scalar waves in the Schwarzschild exterior, with exact separation, a single potential peak
  approaching the photon sphere, a local mode energy balance, and first-order Schutz–Will
  ringing compared with the GW150914 damped-sinusoid fit
- Kerr vacuum and Kerr–Newman Einstein–Maxwell proofs at every event in the subextremal exterior chart
- Maupertuis’s fixed-energy paths and Jacobi length for smooth conservative systems, with bounded
  searches against Newton’s harmonic and Kepler paths
- WKB transmission from a barrier action, Bohr–Sommerfeld levels, and the quantum virial theorem
- atoms up to calcium and molecules up to benzene solved from their electrons, which may dodge
  each other, and a proof that H2 is bound
- atomic term counts in LS and jj coupling, the one-electron magnetic crossover, linear Stark
  splitting of hydrogen n = 2, and measured comparisons for Kα and sodium Rydberg spectra
- molecules up to naphthalene from the density of their electrons (density functional theory), and
  the gas of electrons behind it; orbitals alone up to anthracene, with the small pushes left out
  and counted in the bound
- fluorescence and triplet arrival probabilities from fixed-rate excited-state ladders,
  with checked Kasha and El-Sayed bounds and the observed 1,2-benzazulene exception
- the weak attraction between molecules, from two hydrogen atoms with a proven bound, to three atoms
  at once, to pairs of molecules from the density of their electrons, and any number of atoms that sway
  together, each as one charge on a spring
- formulas held against simulations of what they replace: light in a box for E = m c^2, colliding
  molecules, orbits, pendulums, reacting molecules, electron levels, tunnelling, and the lengths and
  swings of bonds, to a few percent when electrons dodge each other, the angles between them, and
  how molecules such as water swing as a whole, and molecules of any shape, with the symmetry of each swing
- exact quantum amplitudes, so that facts such as "never found here" are equalities
- exact bosonic Bogoliubov commutators, the spectrum of a dilute condensate, and its sound speed
  compared with corrected sodium pulse measurements
- the free Klein–Gordon equation and certified free Schrödinger limits for it and Dirac; Klein step
  transmission, a certified isolated elastic resonance line shape, and the square-well Levinson relation
- liquid-drop quadrupole stiffness and the inverse-speed limit of a single absorption resonance,
  with certificates and a boron-10 shape check. Bethe–Bloch proton stopping is compared with
  time-of-flight measurements in liquid water. Its general derivation remains open.
- what moves a result: errors that shrink when repeated and errors that do not, interference that
  fades, and the noise of heat, of counting, and of traps that flip (1/f)
- qubits, gates, and circuits; mixtures, measurements, and entanglement; and the proofs that no plan
  made in advance explains it
- quantum information limits for qubit measurements, three-qubit entropy, noiseless phase estimation,
  and the spread of observables along an open spin chain. Universal entropy and locality certificates
  still need matrix entropy and operator norm rules.
- quantum states that change in time, with a proven error: leaks, lost phases, phases from loops, and ordered drive pulses
- sodium and its isoelectronic ions through Si IV, with NIST checks of term patterns and Coulomb
  binding-energy scaling
- near-field scalar diffraction from aperture grids, with bounded Fresnel integrals and laws for a
  straight edge, a circular opening and the Arago spot
- two-level driven atoms: scattering, power broadening, light shifts, and clock fringes
- many particles of one kind, rings of spins, light counted photon by photon, sums over every path,
  and the real things that can be qubits, from the spin, charge, mass, and g of a particle to the
  pulse for each gate
- teleportation, keys that show who listened, searching and factoring with qubits, and codes that
  mend them, also where gates and readings fail, for a line of up to 7 qubits against bit flips
- worlds that move through time, forwards and back, by rules that add up
- [finite Boolean transition graphs](docs/specs/finite-states.md), with independently checked
  proofs of reachability, non-reachability, invariants, and attractors
- flat sheets of fluid followed cell by cell, with walls or without, and bodies that they carry
- particles drifting and diffusing between closed walls, with certified Lamm and Svedberg relations
- Euler mass, momentum, and energy balances for ideal flow, with finite Bernoulli and normal-shock
  relations certified, oblique shocks with a certified maximum turn, steady wall reflection
  compared with wind-tunnel angles, and choked mass flow compared with a measured nozzle
- stars built shell by shell, white dwarfs and neutron stars up to the mass where they give in, the
  latter with the force between neutrons from experiments on nuclei, and light and bodies followed to
  the edge of a black hole, with a picture of one. SLy4 gives a cold neutron star's inner and
  outer crust, their thicknesses, and the mass of the crust
- the Sun and planets as they pull on each other, tides, and planets of other stars, with the first one
  found again in the speeds of 1995
- how stars burn and age, with the Sun from its birth on, red dwarfs that boil all through and the
  mass below which fusion fails, helium burning in a giant's core, what their light tells, and how far
  away things are, up to exploding stars half way across the universe
- one-dimensional wave dispersion, phase and group speeds, lossless interface scattering, and sound levels.
  KdV solitons and viscous Burgers fronts have exact substitution proofs. Kelvin–Helmholtz and
  Rayleigh–Taylor growth follow from the two-fluid interface dispersion relation.
- guided waves in uniform transmission lines, rectangular waveguides and cavities, and paraxial Gaussian beams
- Friedmann expansion with curvature and radiation, causal horizons, quadratic slow-roll
  inflation, the ordinary Sachs-Wolfe shift, Silk diffusion, and a BAO ruler checked against DESI
- magnetism: currents of any shape, coils, charges steered by fields, weak and strong magnets, why
  spins line up, neighbours that point opposite ways, and magnets that remember (one grain, one wall)
- [frequency-dependent permittivity](docs/specs/world.md#fields), bounded glass indices, and prism deviation
- turning bodies, dry and damped friction, strings and sound, flowing heat and convection, the
  largest heat flux of boiling, vapor gaps and lifetimes of hovering puddles, drops and bubbles, and chaos
- [isotropic elasticity](src/lib/bulk/elasticity.totum.py), with certified stress, strain, and wave relations, and comparisons with buckling loads and granite wave speeds
- [fits for metals](src/lib/bulk/bent_metals.totum.py), covering tensile hardening, hot compression, and fatigue within measured ranges
- phase transitions in Landau models, scaling identities, exact Ising-chain decimation, and
  Ginzburg–Landau lengths and critical fields. Cold square-lattice Ising boxes with a plus
  boundary have a distance-independent lower bound on two-spin correlation.
- long chains: polymers that swell, stretch, and form step by step, held against every walk
- thermodynamic response and stability, Joule–Thomson throttling and its dilute-gas inversion limit,
  ideal Otto and Diesel cycles, and the two-reservoir refrigerator bound
- what heat and pressure do to a balance and a heat, held against measured Haber constants
- the force between two nucleons: the reach of the pion and a flat well that binds the deuteron
- the first helium, deuterium, and lithium, one reaction at a time; the first atoms, and the oldest
  light that they set free, with the spectrum that COBE saw; how galaxies turn; and where
  Sérsic profiles follow and miss measured galaxy light
- Hawking and Unruh temperatures from bosonic horizon mode mixing, and the quarter in the
  black-hole entropy from the Kerr first law
- the crystallographic restriction for periodic lattices in two and three dimensions, with exact certificates
- rational crystal faces, interfacial angles checked against independent calcite goniometry, and measured salt forms and mixed cells
- bands and junctions, semiconductors and the square-law transistor, waves of atoms, plasma, cold atoms, light from charges that speed up, and waves
  that scatter
- certified vacuum magnetic-dipole spin-down and braking index, checked against Crab pulse timing
- retarded fields of point charges, electric multipoles, radiation pressure, and Cherenkov
  cones, with Vlasov and ideal MHD plasma laws and certified shear Alfvén dispersion
- warm plasma waves from a bounded Volterra response held against periodic charge sheets
- kinds of organic reactions, drawn with the arrows of chemists: every product that each can give
- solutions and titration curves (with ion pairs, mixtures of acids, and soaps), dipoles that pull, oxidation numbers, catalysts and barriers, salts, metal complexes, and
  the lines of turning molecules
- electrode kinetics, with a proof of zero-current Nernst from Butler–Volmer and of barrier trends from Marcus surfaces
- lift and no drag in a fluid without friction, water through sand, iron rings with gaps that carry a
  magnetic flux, and rough ground that scatters light and polarizes it
- the Weinberg–Witten helicity bounds for massless particles, with certificates for covariant currents and stress tensors
- every known nuclide and 305 particles made of quarks, from the published tables
- over thirty famous experiments as programs, from the double slit to the first teleportation
- molecules drawn with bonds, charges, isotopes, and handedness, and compared as graphs; SMILES
  read and written, and InChI read
- gas reaction heats at 0 K for eleven molecules, including acetylene, ethylene, formaldehyde,
  and hydrogen cyanide, with ten comparisons to measured heats
- molecular shapes and bond energies; states of matter; rates and equilibria
- the chemistry of life: the molecules of glycolysis drawn as the ions they are in a cell, its ten steps
  adding up to the textbook reaction, and the energy of ATP and of the pathway, from eQuilibrator
- measured glucokinase turnover and Michaelis constant, with assay conditions and a certified
  comparison to the diffusion limit
- DNA, RNA, and proteins from FASTA files and [local annotated gene tables](docs/specs/sequences.md#annotated-gene-sets),
  and a person's genotypes from the raw file of 23andMe or AncestryDNA, never showing a genotype
- genes and proteins: DNA, RNA, and proteins written as letters, the genetic code, what a change of
  one base does, amino acids and the mass of a protein, and when two strands of DNA melt
- gene-to-reaction rules with exact translation and Boolean alternatives over cited enzyme
  assignments, including a replayable proof for yeast ADH1 and ethanol oxidation
- a person's genome, from the raw file of 23andMe or AncestryDNA, read against five cited variants
  with a measured effect on a molecule each; never health

- certified model claims for integrated kinetics through third order, exact radioactive decay,
  and Gaussian diffusion, as well as Michaelis–Menten saturation, DNA melting concentration
  monotonicity, the Jukes–Cantor forward equation, Hodgkin–Huxley gate bounds, and Nernst and
  Goldman–Hodgkin–Katz voltage monotonicity

- [exact life models](src/lib/life/README.md) with universal proofs for the SIR threshold and
  conserved quantity, logistic approach to capacity, Lotka–Volterra conservation, and
  Hardy–Weinberg frequencies after one generation

- [steady-state production proofs](docs/specs/networks.md#production-at-steady-state) using
  conservation, exact production ceilings, and infeasibility witnesses

- molecular dispersion with Tkatchenko-Scheffler pairs, D3(BJ), or finite coupled oscillators
  in the [chemistry library](docs/specs/world.md#chemistry)
- Shortcuts with proved error bounds against exact motion models, starting with Michaelis–Menten turnover.

## Next

- [core cell models](docs/specs/world/gaps.md#planned-cell-programs) with claims about what
  the stated network constraints force
- positions of atoms in a molecule, with exact coordinates (Euclidean points and distances are available now)
- phases such as `(aq)` as part of a species, and hydrates
- simulations over time that use reaction rates
- more molecules whose heats of reaction are worked out from electrons, and shapes found instead of
  measured
- the rest of astronomy and the cosmos: the flash of helium itself and the later shells of giants, why
  0.35 suns is where stars stop boiling all through, what dust between the stars is made of (its dimming is in `dust`), the temperature and polarization power spectra of
  the oldest light, and how core composition changes the heaviest neutron-star mass
- the rest of matter and heat: a Nusselt number worked out and not quoted, heat carried through pipes,
  bubbling boiling, wet and rolling friction, branched and ring polymers, three-dimensional bands of crystals other than silicon and germanium, and
  magnets with many grains that talk to each other
- the rest of the small scale: the tensor force between nucleons, larger molecules, atoms of
  molecules and of crystals that sway together, and the surface code where gates fail, with its threshold
- more experiments, each named on the map first
- raw physics for more laws on the map, so that fewer are taken as given
- what the map lists as still missing, such as atoms heavier than oxygen in computed
  molecules. An [audit of coverage](docs/research/coverage/README.md) lists the largest gaps

Further out, and only proposed: let Totum search for things that nobody has found, with creativity first and
scale second. [The study of competitors](docs/research/competitors/README.md) says why a strict judge is what
such searches lack, and [ranks seven ideas](docs/research/competitors/directions.md). The first is done: a
[record](docs/specs/records.md) of every guess and its fate. The second was tried once: a
[search for laws about flat molecules](docs/research/flat-molecules/README.md) led to five open claims, and
to six laws with proofs by an AI that no mathematician has checked. Invented forces
were tried once too: a [search for rhythms](docs/research/invented-forces/README.md) between two bodies left five open
questions. Next would be three bodies.

Where these go next is argued from the literature in
[`docs/research/conclusions.md`](docs/research/conclusions.md), which proposes an order and
lists the decisions each step needs. Its recommendations are proposals, not commitments.

## Out of scope for now

- proving statements for all reactions at once.
  [Formal reaction networks](docs/specs/networks.md) now give exact stoichiometry,
  conservation, deficiency, and mass-action rates from a finite list of reactions.
  [Open networks](docs/specs/networks.md#a-network-with-a-boundary) check internal atom and
  charge balance and record exact, unit-bearing exchange bounds.
  [Conservation checks](docs/specs/networks.md#check-what-a-network-conserves) certify positive
  internal conservation weights and whether closed exchanges prevent sustained ATP hydrolysis.
- saying what will happen in any flask, and how much a reaction yields in a laboratory. A kind of reaction
  can be described, and a law can say which of its products wins where that was measured
  ([ADR 15](docs/adr/0015-describe-kinds-of-reactions.md)). Average bond energies get even the direction
  wrong at times, as [an example](examples/strange_mixtures.totum.py) shows about itself
