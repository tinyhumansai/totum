---
description: What Totum's language gives a program, held to the names exported by the package.
---

# Capabilities

Totum programs can state claims about chemistry, physics, and other sciences with the names
listed in the language vocabulary. This page is a short map for projects that need to decide
whether their formalization can be expressed here. The vocabulary remains the complete reference.

The package exports every public language name through `totum.__all__`. Tests keep the names on
this page in that export list.

## What programs can express

Programs can describe molecules, reactions, sequences, and quantities with units. They can state
measured values with bounds, define laws and their ranges, compare formulas with simulations, and
build one program on another.

Programs can read typed CSV tables, carry registered citations and measurement conditions through
quantity calculations, and list them in claim evidence. Programs can define formal mass-action
networks and use Celsius points and pH or decibel readings.

The prover can show exact claims about unknown numbers. Its rules cover polynomial and rational
inequalities, cases, induction, integrals, exponentials and logarithms, waves, Taylor bounds, and
motions. Partial derivatives can be replayed in comparisons of closed-form expressions,
including the Gaussian heat equation. [Fields of unknown shape](language.md#fields-of-unknown-shape)
also let the prover check pointwise identities for arbitrary profiles, such as d'Alembert's
solutions of the one-dimensional wave equation. A field can be in the rates of a motion, with
[what holds at every point](language/claims.md#what-holds-at-every-point) taken for true, as the energy
kept in a potential of any shape. The library also checks the two-species Turing
condition.
Totum checks roots in rational polynomial boxes, explicit Boolean graphs, linear program
witnesses, and exact numerical models of linear stability, finite Markov chains, and linear motions.
Points and vectors can be used in scalar proofs of distance and angle relations. The independent
certificate checker rechecks written proofs using only the Python standard library. Theorems can
[use earlier proofs](every-case/joining.md#what-each-proof-contributes) about numbers, steps, and
motions under the premises of each rule.
The [optional sum-of-squares search](every-case.md#finding-a-sum-of-squares) finds candidates for
polynomial nonnegativity proofs. A theorem can say that there are [numbers the same for
all](language/claims.md#numbers-the-same-for-all), each made of its own list alone, with which a claim is so,
such as one bound for every start of a motion.

## What remains outside the language

The prover shows existence and uniqueness of a root between two ends for a one-variable function,
and rules out closed orbits in planar motions. The box root checker also handles square polynomial
systems under a strict interval contraction. Stability certificates use a rational quadratic
witness at a fixed equilibrium. These rules do not cover general roots in several variables,
symbolic rank, arbitrary probability distributions, validated PDE enclosures, or general
geometric constructions. Tables, offset and logarithmic units, reaction networks, life science,
Earth science, and statistics have only the specific forms described in their reference pages;
they do not make those topics general features of the language.

See [the language reference](language.md), [the values](values.md), and [the gaps audit](../research/gaps/README.md)
for the full vocabulary and detailed limits.

## Language names

These names are available to every program:

`abs_wave_integral`, `agrees`, `along_segment`, `amount`, `amplitude`, `angle`, `answers`, `anticlockwise`.

`arrival`, `arrow`, `asks`, `at_end`, `balance`, `balanced`, `bond`, `by_parts`, `change`.

`charge`, `claimed_everywhere`, `clockwise`, `comes_back`, `conserved`, `cos`, `count`, `counted_geometric_sum`, `cross`.

`describe`, `det`, `digits`, `dna`, `dot`, `double`, `electron`, `emerges`, `encloses`.

`enclosure`, `ending`, `ends`, `either`, `either_fixed`, `essential`, `event`, `eventually`, `everywhere`, `exact`, `exact_log`, `exchange`, `exp`, `fails`, `fails_at`, `field`, `first_order`, `follow`, `for_each_n`.

`formula`, `fresnel`, `geometric_sum`, `given`, `goes`, `goes_by`, `goes_on`, `greatest`, `gronwall`, `happens`.

`handed_over`, `hits`, `hopf_at`, `increases`, `integer`, `integral`, `integral_substitution`, `ion`, `joined`, `kept`, `lasts`, `lasts_for`.

`law`, `least`, `let`, `lift_angle`, `log`, `main`, `mass`, `matrix`, `mean_value`.

`measured`, `measured_unknown`, `mechanism`, `medium`, `molecule`, `moment`, `motion`, `moves_on`, `no_closed_orbit`, `norm_squared`, `other_side`, `partial`, `phase`, `pulled_back`.

`pi`, `pi_angle`, `power_series_tail`.

`periodic_orbit`, `protein`, `quantity`, `question`, `reaches`, `reaction`, `read_fasta`, `read_gene_set`, `read_genotypes`, `read_inchi`.

`read_smiles`, `reasons`, `record`, `reduction`, `repeats`, `returns`, `ring`, `rising`, `root_between`.

`rna`, `rule`, `same_bonds`, `same_for_all`, `sample`, `says`, `settles`, `settles_at`, `show`, `show_gene_reaction`, `simulate`.

`sin`, `single`, `site`, `sorry`, `sqrt`, `stated`, `tangent`, `taylor_bound`, `tells`.

`theorem`, `thing`, `transpose`, `triple`, `turn`, `two_state_relaxation`, `unknown`, `use`, `vector`.

`whole_turn`, `without`, `world`, `write_smiles`, `acetic_acid`, `acetone`, `acetylene`, `ammonia`, `aspirin`.

`benzene`, `bromine`, `butane`, `caffeine`, `carbon_dioxide`, `carbon_monoxide`, `carbonic_acid`, `chlorine`.

`ethane`, `ethanol`, `ethylene`, `fluorine`, `formaldehyde`, `glucose`, `hydrogen`, `hydrogen_chloride`.

`hydrogen_fluoride`, `hydrogen_peroxide`, `hydrogen_sulfide`, `iodine`, `isobutane`, `methane`, `methanol`, `nitric_acid`.

`nitric_oxide`, `nitrogen`, `nitrogen_dioxide`, `nitrous_oxide`, `oxygen`, `ozone`, `phosphoric_acid`, `propane`.

`sucrose`, `sulfur_dioxide`, `sulfur_trioxide`, `sulfuric_acid`, `urea`, `water`.

`char_poly`, `continuous_markov_chain`, `cosine`, `crystallographic_restriction`, `distance_squared`, `expectation`.

`expm`, `finite_state_projection_bound`, `finite_state_projection_certificate`, `finite_states`, `infeasible`, `inverse`, `left_kernel`, `linear_motion`.

`markov_chain`, `null_space`, `optimum`, `point`, `rank`, `rank_certificate`, `refutes`, `root_in`, `stable_at`,
`there_is`, `unstable_at`, `whether`.

`indexed`, `sum_prefix`, `product_prefix`, `atan`, `tan`, `sinh`, `cosh`, `tanh`, `erf`, `gamma`,
`lower_gamma`, `gamma_median`, `complex_gamma`, `gamma_axis_norm`, `gamma_integral`, `fresnel`.

`two_state_relaxation` gives exact two-state equilibrium and relaxation.

`check_crystallographic_certificate`, `check_exponential_certificate`, `check_krawczyk_certificate`.

`check_linear_motion_certificate`, `check_linear_program_certificate`, `check_markov_certificate`.

`check_instability_certificate`, `check_partial_derivative_certificate`, `check_rank_certificate`, `check_routh_hurwitz_certificate`, `check_stability_certificate`,
`check_state_certificate`.
`celsius`, `decibels`, `exchange`, `fit`, `medium`, `network`, `ph`, `read_csv_table`, `read_nist_levels`, `source`.
`check_balance`, `consistent`, and `no_atp_cycle` check reaction networks.
`cannot_make` and `weakly_producible` give checked production claims for
[reaction networks](networks.md#production-at-steady-state). `at_most`, `blocked`, and
`coupled` certify [steady-state flux bounds and relations](networks.md#flux-bounds-at-steady-state).

### Types and errors

`Exchange`, `Medium`.

`Algebraic`, `Amplitude`, `ChemError`, `Field`, `Follow`, `Gene`, `Genotype`, `Genotypes`, `Law`, `Main`, `Matrix`,
`Mechanism`, `Mixture`, `Motion`, `Quantity`, `Question`, `Reaction`, `Record`, `Reduction`, `Rule`,
`Exchange`, `Medium`, `Sequence`, `Species`, `Structure`, `Theorem`, `TheoremError`, `Thing`, `Unknown`, `Vector`,
`Verdict`, `World`.

`ContinuousMarkovChain`, `CrystallographicRotation`, `FarkasCertificate`, `FiniteStates`,
`LinearMotion`, `MarkovChain`, `MatrixExponential`, `MotionState`, `OptimumCertificate`,
`RootBox`, `RouthHurwitzEvidence`, `StableEquilibrium`, `UnstableEquilibrium`.
`Column`, `Exchange`, `LogReading`, `MeasurementContext`, `Medium`, `ReactionNetwork`, `Source`, `Table`, `TemperaturePoint`.

### Elements

`Ac`, `Ag`, `Al`, `Am`, `Ar`, `As`, `At`, `Au`, `B`, `Ba`, `Be`, `Bh`, `Bi`, `Bk`, `Br`, `C`,
`Ca`, `Cd`, `Ce`, `Cf`, `Cl`, `Cm`, `Cn`, `Co`, `Cr`, `Cs`, `Cu`, `Db`, `Ds`, `Dy`, `Er`, `Es`,
`Eu`, `F`, `Fe`, `Fl`, `Fm`, `Fr`, `Ga`, `Gd`, `Ge`, `H`, `He`, `Hf`, `Hg`, `Ho`, `Hs`, `I`, `In`,
`Ir`, `K`, `Kr`, `La`, `Li`, `Lr`, `Lu`, `Lv`, `Mc`, `Md`, `Mg`, `Mn`, `Mo`, `Mt`, `N`, `Na`,
`Nb`, `Nd`, `Ne`, `Nh`, `Ni`, `No`, `Np`, `O`, `Og`, `Os`, `P`, `Pa`, `Pb`, `Pd`, `Pm`, `Po`,
`Pr`, `Pt`, `Pu`, `Ra`, `Rb`, `Re`, `Rf`, `Rg`, `Rh`, `Rn`, `Ru`, `S`, `Sb`, `Sc`, `Se`, `Sg`,
`Si`, `Sm`, `Sn`, `Sr`, `Ta`, `Tb`, `Tc`, `Te`, `Th`, `Ti`, `Tl`, `Tm`, `Ts`, `U`, `V`, `W`, `Xe`,
`Y`, `Yb`, `Zn`, `Zr`.
