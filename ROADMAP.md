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
- quantities with checked dimensions and named kinds, and programs that build on other programs
- measured numbers, roots, exponentials, and waves, with guaranteed error bounds, to 48 digits or up
  to 3000
- [existential claims with exact polynomial witnesses and point refutations](docs/specs/language/claims.md#existential-claims-and-refutations)
- proofs with steps still missing, and a list of what is left to show
- proofs for every case, with unknown numbers, such as that three bodies keep their energy, that a ball is
  never above where it was dropped, through every flight and every bounce, that no reactant of a reaction
  runs out, nor does a cup of coffee cool past the room, that the speed of a sliding puck settles at some
  number, how far two nearby motions drift apart (Gronwall's inequality), definite integrals from an
  exhibited antiderivative (also with e to a power, and with a log, a division, or a root between ends where
  each has a value), [polynomial changes of variable and exponential tails to positive infinity](docs/specs/integrals.md), e to a power and the log of an unknown (the log only where it is above zero), a half-life with the exact log of 2, a power that is not a whole number, long proofs whose steps are checked to fit
  together, and proofs that [take cases](docs/specs/cases.md) at an `if`. The search for a proof [uses signs, what
  is given as equal or as not zero, and squares of sums](docs/specs/every-case.md#what-the-search-finds). Each
  proof can be written to a file that [a small checker](docs/specs/certificates.md) goes through without the prover
- [convergence to a named equilibrium](docs/specs/every-case/in-the-end.md#approach-a-named-equilibrium)
  for bounded polynomial motions, including logistic growth and a finite-derivative case of LaSalle's principle
- a [search](docs/specs/discovery.md) for what a motion never changes, which finds the energy, the spin, and the
  momentum of three bodies from the law of gravity, and for the reason why something lasts for ever
- [every motion from a box](docs/specs/orbits.md) followed to a goal, with a bound on each error, such as three bodies
  through a whole period of the figure of eight. Both tubes and exact-start boxes support exponential, logarithmic, and reciprocal rates
- [one motion from an exact start](docs/specs/flows.md) shown to exist, to be the only one, and to stay in
  boxes for a whole time, with every box checked again by the small checker. A [theorem example](docs/specs/language.md#examples-of-motion)
  can check a `happens` goal at the endpoint or check a `settles` bound and direction over the run
- [a motion that goes round for ever](docs/specs/rounds.md), shown from one turn: a stiff spring that is back
  exactly where it began, as it keeps its energy
- [one method for every start](docs/specs/methods.md) that says how a motion ends, always stops, and is never wrong: for
  a ball thrown up from a planet, and for two bodies that pull on each other
- `src/lib/`: the physical world from particles to the cosmos, as laid out in the
  [map of the world](docs/specs/world.md)
- certified statements about [hypothetical tumour cell populations](src/lib/cells/README.md),
  under stated assumptions about growth and losses
- equations checked by solving them: Schrodinger, Dirac, Maxwell, Navier-Stokes, and Einstein, with
  exact derivatives. Rational metrics also give curvature formulas in unknown coordinates, with
  certified vacuum and Einstein–Maxwell solutions over their stated domains.
- atoms up to calcium and molecules up to benzene solved from their electrons, which may dodge
  each other, and a proof that H2 is bound
- molecules up to naphthalene from the density of their electrons (density functional theory), and
  the gas of electrons behind it; orbitals alone up to anthracene, with the small pushes left out
  and counted in the bound
- the weak attraction between molecules, from two hydrogen atoms with a proven bound, to three atoms
  at once, to pairs of molecules from the density of their electrons, and any number of atoms that sway
  together, each as one charge on a spring
- formulas held against simulations of what they replace: light in a box for E = m c^2, colliding
  molecules, orbits, pendulums, reacting molecules, electron levels, tunnelling, and the lengths and
  swings of bonds, to a few percent when electrons dodge each other, the angles between them, and
  how molecules such as water swing as a whole, and molecules of any shape, with the symmetry of each swing
- exact quantum amplitudes, so that facts such as "never found here" are equalities
- what moves a result: errors that shrink when repeated and errors that do not, interference that
  fades, and the noise of heat, of counting, and of traps that flip (1/f)
- qubits, gates, and circuits; mixtures, measurements, and entanglement; and the proofs that no plan
  made in advance explains it
- quantum states that change in time, with a proven error: leaks, lost phases, and phases from loops
- many particles of one kind, rings of spins, light counted photon by photon, sums over every path,
  and the real things that can be qubits, from the spin, charge, mass, and g of a particle to the
  pulse for each gate
- teleportation, keys that show who listened, searching and factoring with qubits, and codes that
  mend them, also where gates and readings fail, for a line of up to 7 qubits against bit flips
- worlds that move through time, forwards and back, by rules that add up
- [finite Boolean transition graphs](docs/specs/finite-states.md), with independently checked
  proofs of reachability, non-reachability, invariants, and attractors
- flat sheets of fluid followed cell by cell, with walls or without, and bodies that they carry
- stars built shell by shell, white dwarfs and neutron stars up to the mass where they give in, the
  latter with the force between neutrons from experiments on nuclei, and light and bodies followed to
  the edge of a black hole, with a picture of one
- the Sun and planets as they pull on each other, tides, and planets of other stars, with the first one
  found again in the speeds of 1995
- how stars burn and age, with the Sun from its birth on, red dwarfs that boil all through and the
  mass below which fusion fails, helium burning in a giant's core, what their light tells, and how far
  away things are, up to exploding stars half way across the universe
- magnetism: currents of any shape, coils, charges steered by fields, weak and strong magnets, why
  spins line up, neighbours that point opposite ways, and magnets that remember (one grain, one wall)
- turning bodies, dry and damped friction, strings and sound, flowing heat and convection, the
  largest heat flux of boiling, drops and bubbles, and chaos
- long chains: polymers that swell, stretch, and form step by step, held against every walk
- what heat and pressure do to a balance and a heat, held against measured Haber constants
- the force between two nucleons: the reach of the pion and a flat well that binds the deuteron
- the first helium, deuterium, and lithium, one reaction at a time; the first atoms, and the oldest
  light that they set free, with the spectrum that COBE saw; and how galaxies turn
- the crystallographic restriction for periodic lattices in two and three dimensions, with exact certificates
- bands and junctions, semiconductors and the square-law transistor, waves of atoms, plasma, cold atoms, light from charges that speed up, and waves
  that scatter
- kinds of organic reactions, drawn with the arrows of chemists: every product that each can give
- solutions and titration curves (with ion pairs, mixtures of acids, and soaps), dipoles that pull, oxidation numbers, catalysts and barriers, salts, metal complexes, and
  the lines of turning molecules
- lift and no drag in a fluid without friction, water through sand, iron rings with gaps that carry a
  magnetic flux, and rough ground that scatters light and polarizes it
- every known nuclide and 305 particles made of quarks, from the published tables
- over thirty famous experiments as programs, from the double slit to the first teleportation
- molecules drawn with bonds, charges, isotopes, and handedness, and compared as graphs; SMILES
  read and written, and InChI read
- heats of a few reactions worked out from electrons, 4 to 14 kJ/mol off in five of them
- molecular shapes and bond energies; states of matter; rates and equilibria
- the chemistry of life: the molecules of glycolysis drawn as the ions they are in a cell, its ten steps
  adding up to the textbook reaction, and the energy of ATP and of the pathway, from eQuilibrator
- DNA, RNA, and proteins written as letters, read from FASTA files, and a person's genotypes read
  from the raw file of 23andMe or AncestryDNA, never showing a genotype
- genes and proteins: DNA, RNA, and proteins written as letters, the genetic code, what a change of
  one base does, amino acids and the mass of a protein, and when two strands of DNA melt
- a person's genome, from the raw file of 23andMe or AncestryDNA, read against five cited variants
  with a measured effect on a molecule each; never health

## Next

- positions of atoms in a molecule, with exact coordinates (Euclidean points and distances are available now)
- phases such as `(aq)` as part of a species, and hydrates
- simulations over time that use reaction rates
- more molecules whose heats of reaction are worked out from electrons, and shapes found instead of
  measured
- the rest of astronomy and the cosmos: the flash of helium itself and the later shells of giants, why
  0.35 suns is where stars stop boiling all through, what dust between the stars is made of (its dimming is in `dust`), inflation and the heights of
  the peaks in the oldest light, and the crust of a neutron star
- the library's rates, equilibria, and decay proved for every case. Diffusion's Gaussian equation
  and the exact first-order decay identity now have universal proofs. The measured decay function
  still computes `log(2)` with a bounded value. First- and second-order mass-action solutions also
  have universal proofs; general fitted orders, Michaelis–Menten, DNA melting, Jukes–Cantor,
  Hodgkin–Huxley, and Nernst/GHK still need universal proofs or rules the prover does not yet have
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
- saying what will happen in any flask, and how much a reaction yields in a laboratory. A kind of reaction
  can be described, and a law can say which of its products wins where that was measured
  ([ADR 15](docs/adr/0015-describe-kinds-of-reactions.md)). Average bond energies get even the direction
  wrong at times, as [an example](examples/strange_mixtures.totum.py) shows about itself
