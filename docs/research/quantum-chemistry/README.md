# Languages for computing chemistry from electrons and atoms

The languages, compilers and input formats used to compute chemistry from first principles:
electronic structure (solving for the electrons) and molecular dynamics (moving the atoms).
Conclusions feed [`conclusions.md`](../conclusions.md). Companion files:
[methods and accuracy](methods-and-accuracy.md) (which method answers which question, at what
cost and accuracy, including learned potentials); [error bounds](error-bounds.md) (what
rigorous bounds exist, and how Totum could keep an honest account of error);
[other systems](other-systems.md) (the rest, in brief).

## Summary

- **The field already separates "what to compute" from "how".** Chemist (NWChemEx) states a
  problem as a Hamiltonian, a basis and a wave function and leaves the work to plugins.
  DFTK separates the model from its discretisation. QCSchema reduces a calculation to a
  molecule, a method, a basis and a driver, and QCEngine runs that record on any of several
  programs. This is the shape Totum should copy.
- **The most successful compilers in the field generate code from algebra.** The Tensor
  Contraction Engine (2003) turned second-quantised equations into parallel Fortran for
  NWChem. SeQuant (2026 paper) does the same with exact rational coefficients and can
  interpret the result directly. Libxc writes every density functional in Maple and generates
  the C. Libint and libcint generate integral code. Symbolic layers are exact; only the
  generated numerics use floats.
- **Almost nothing in the field carries a guaranteed error.** Energies come out as bare
  doubles. The exceptions are recent and narrow: DFTK can bound discretisation, solver and
  rounding error for some plane-wave problems, and fully guaranteed energy bounds exist for
  convex models such as reduced Hartree-Fock. A 2026 study ran a whole SCF with interval and
  affine arithmetic on water, at 10 to 300 times the cost, and its error model is still not
  rigorous.
- **Method error and numerical error are different things.** Numerical error (basis,
  convergence, rounding) can sometimes be bounded. Method error (DFT versus the exact answer)
  is known only statistically from benchmarks: about 0.1 kcal/mol for W4 theory, under 1
  kcal/mol for CCSD(T)/CBS on well-behaved molecules, about 1 to 5 kcal/mol for good
  functionals (Wiggle150 MAE), 15 kcal/mol for tight binding and 27 kcal/mol for a
  classical force field on strained conformers. Totum's bound type (ADR 4) fits the
  first kind and not the second.
- **Learned potentials are now as accurate as the DFT they were trained on, and no more.**
  The best 2025 to 2026 models (UMA, Orb-v3) stay under 1 kcal/mol against their
  training functional on independent tests, but their error against coupled cluster has a
  floor set by that functional, and overlap between training and test sets inflates published
  scores.
- **Recommendation in one line:** let a Totum program state the Hamiltonian, basis and
  method exactly, delegate the numbers to an engine through a QCSchema-like record, and bring
  the answer back with three separate error terms: a guaranteed numerical bound when one
  exists, a benchmarked method error with its source, and the physical model's stated range.

## Comparison

Maintenance evidence is the latest release or tag, or the last push, read from GitHub, GitLab
or PyPI on 2026-12-10 unless noted.

| System | Year | Describes | Runs or compiles how | Licence | Maintained (evidence) | Link |
| --- | --- | --- | --- | --- | --- | --- |
| Chemist (NWChemEx) | 2017 repo, [2025 paper](https://doi.org/10.1021/acs.jpca.5c02993) | atoms, molecules, AO bases, operators, wave functions, bra-kets | C++ classes with pybind11 bindings; plugins do the work | Apache-2.0 | yes, tag v1.3.66, push 2026-12-03 | [repo](https://github.com/NWChemEx/Chemist) |
| PluginPlay and SimDE | [2023](https://doi.org/10.1063/5.0147903) | modules, "property types" (typed APIs) | C++ inversion-of-control framework | Apache-2.0 | yes, SimDE tag v0.0.92, push 2026-12-04 | [SimDE](https://github.com/NWChemEx/SimDE) |
| Tensor Contraction Engine | [2003](https://doi.org/10.1021/jp034596z) | second-quantised CC, CI, MBPT equations | Python generator emitting Fortran 77 into NWChem | NWChem licence | generated code still ships in NWChem 7.3.1 (2025-11-06) | [NWChem src/tce](https://github.com/nwchemgit/nwchem/tree/master/src/tce) |
| SIAL / ACES III, aces4 | [2008](https://doi.org/10.1063/1.2920482) | block tensor algorithms | compiled to bytecode for the SIP virtual machine | see repo | no, aces4 last push 2017-08-31 | [aces4](https://github.com/UFParLab/aces4) |
| SeQuant 2 | [2026 paper](https://doi.org/10.1063/5.0311913) | tensor and operator algebra, Wick's theorem | C++ library; code generation or direct interpretation over TiledArray | LGPL-3.0 | yes, v2.2.0 2026-02-19 | [repo](https://github.com/ValeevGroup/SeQuant) |
| TiledArray | [2015](https://doi.org/10.1145/2833179.2833186) | block-sparse distributed tensors | C++ expression templates on MADNESS runtime | GPL-3.0 | yes, v1.1.0 2024-11-14, push 2026-12-03 | [repo](https://github.com/ValeevGroup/tiledarray) |
| TAMM | [2023](https://doi.org/10.1063/5.0142433) | tensor operations for many-body methods | C++ embedded DSL with a scheduler | Apache-2.0 | yes, v0.1.0 2026-04-12 | [repo](https://github.com/NWChemEx/TAMM) |
| Cyclops (CTF) | [2014](https://doi.org/10.1016/j.jpdc.2014.06.002) | distributed tensor contractions | C++ library, MPI | BSD-style | partly, last release 2019, push 2026-07-27 | [repo](https://github.com/cyclops-community/ctf) |
| Libint | 2004 | Gaussian integrals of many-body operators | C++ compiler generates a C++ library | compiler GPL-3, library LGPL-3 | yes, v2.14.1 2026-11-11 | [repo](https://github.com/evaleev/libint) |
| libcint | [2015](https://doi.org/10.1002/jcc.23981) | Gaussian integrals | Common Lisp script generates C | Apache-2.0 | yes, v6.2.1 2026-11-02 | [repo](https://github.com/sunqm/libcint) |
| Libxc | [2018](https://doi.org/10.1016/j.softx.2017.11.002) | exchange-correlation functionals | Maple sources generate C | MPL-2.0 | yes, 7.2.0 2026-12-08 | [GitLab](https://gitlab.com/libxc/libxc) |
| p†q (pdaggerq) | [2021](https://doi.org/10.1080/00268976.2021.1954709) | Wick contractions for CC and related methods | C++ with Python API; can emit einsum code | Apache-2.0 | yes, push 2026-11-15, no tags | [repo](https://github.com/edeprince3/pdaggerq) |
| wick&d | [2022](https://doi.org/10.1063/5.0097858) | many-body theories on general Fermi vacua | C++ with Python API | MIT | partly, v1.0.1 2023, push 2026-08-28 | [repo](https://github.com/fevangelista/wicked) |
| Psi4 | [2020](https://doi.org/10.1063/5.0006002) | molecular electronic structure | C++ core, Python driver | LGPL-3.0 | yes, v1.11 2026-06-30 | [repo](https://github.com/psi4/psi4) |
| Psi4NumPy | [2018](https://doi.org/10.1021/acs.jctc.8b00286) | reference implementations of methods | Python and NumPy over Psi4 integrals | BSD-3 | dormant, last push 2024-01-08 | [repo](https://github.com/psi4/psi4numpy) |
| PySCF | [2020](https://doi.org/10.1063/5.0006074) | molecular and periodic electronic structure | Python with C kernels | Apache-2.0 | yes, v2.15.1 2026-11-17 | [repo](https://github.com/pyscf/pyscf) |
| GPU4PySCF | [2025](https://doi.org/10.1021/acs.jpca.4c05876) | GPU HF, DFT, gradients, Hessians | CUDA kernels behind the PySCF API | Apache-2.0 | yes, v1.9.3 2026-11-26 | [repo](https://github.com/pyscf/gpu4pyscf) |
| DFTK.jl | [2021](https://doi.org/10.21105/jcon.00069) | plane-wave DFT, error analysis | Julia, generic over number type | MIT | yes, v0.8.2 2026-11-03 | [repo](https://github.com/JuliaMolSim/DFTK.jl) |
| DQC | [2022](https://doi.org/10.1063/5.0076202) | differentiable HF and DFT | PyTorch | Apache-2.0 | no, last push 2022-03-13 | [repo](https://github.com/diffqc/dqc) |
| PySCFAD | [2022](https://doi.org/10.1063/5.0118200) | differentiable PySCF | JAX | Apache-2.0 | yes, v0.3.4 2026-09-18 | [repo](https://github.com/fishjojo/pyscfad) |
| Q-Chem, Gaussian, ORCA | decades; current versions 2021 to 2026 | whole calculations | keyword input decks read by closed programs | proprietary | yes ([Q-Chem 7.0 manual](https://manual.q-chem.com/latest/Ch3.S4.SS1.html) dated 2026-07-04; [ORCA 6.1 docs](https://www.faccts.de/docs/orca/6.1/tutorials/first_steps/first_calc.html)) | see [other systems](other-systems.md) |
| CP2K, VASP | [2020](https://doi.org/10.1063/5.0007045), [1996](https://doi.org/10.1103/PhysRevB.54.11169) | periodic DFT and MD | nested section or tag input files | GPL-2.0; proprietary | CP2K v2026.2 2026-07-15 | [CP2K](https://github.com/cp2k/cp2k) |
| QCSchema, QCElemental, QCEngine | [2021](https://doi.org/10.1002/wcms.1491) | a calculation as a JSON record | Python models, runs many engines | BSD-3 | yes, QCEngine v0.52.0 2026-10-16 | [QCEngine](https://github.com/MolSSI/QCEngine) |
| AiiDA, ASE, atomate2 | 2017 to 2025 | workflows with provenance | Python | MIT; open; LBNL BSD-style | yes, AiiDA v2.9.4, ASE 3.30.0, atomate2 v0.1.8 (all late 2026) | [other systems](other-systems.md) |
| OpenMM custom forces | [2017](https://doi.org/10.1371/journal.pcbi.1005659) | energy as an algebraic expression | parsed, differentiated, JIT-compiled | MIT and LGPL parts | yes, 8.6.1 2026-09-11 | [repo](https://github.com/openmm/openmm) |
| LAMMPS, GROMACS, PLUMED, HOOMD | 1995 to 2020 | MD scripts, parameters, collective variables | C++ engines with input scripts or Python | GPL-2.0, LGPL-2.1, LGPL-3.0, BSD-3 | yes, all released in late 2026 | [other systems](other-systems.md) |
| JAX-MD, TorchMD | 2020, [2021](https://doi.org/10.1021/acs.jctc.0c01343) | differentiable MD | JAX, PyTorch | Apache-2.0, MIT | yes, 2026 releases | [other systems](other-systems.md) |
| SMIRNOFF (OpenFF) | [2018](https://doi.org/10.1021/acs.jctc.8b00640) | force-field parameters by SMARTS pattern | XML read by the OpenFF toolkit | MIT | yes, toolkit 0.19.1 2026-12-03 | [toolkit](https://github.com/openforcefield/openff-toolkit) |
| ANI, MACE, AIMNet2, UMA | 2017 to 2025 | learned potential energy surfaces | PyTorch models | MIT (code) | yes, all released in late 2026 | [methods file](methods-and-accuracy.md#learned-potentials) |

## The systems that matter most

### Chemist and NWChemEx: a problem stated as physics

The owner's notes describe Chemist as "the DSL of the NWChemEx project, C++ with Pybind11
bindings, modelling atoms, electrons, operators and wave functions". That is correct. The
2025 paper says so in nearly those words: "The implementation of Chemist is written in C++
with Python bindings generated by Pybind11", and its physics DSL "provides abstractions for
operators and wave functions"
([Waldrop et al. 2025](https://doi.org/10.1021/acs.jpca.5c02993)). Two refinements: it is an
embedded class library, not a language with its own grammar, and it computes nothing.

**Idea.** Chemist gives each domain concept its own type. An atom is a nucleus plus
electrons; a molecule is atoms; an AO basis set is shells of contracted Gaussians. Operators
are templated on the particles they act on: `Kinetic<Electron>`, `Coulomb<Electron, Nuclei>`.
A Hamiltonian is a linear combination of such operators. A `BraKet` of a bra, an operator and
a ket names a number (two wave functions), a slice, or a whole tensor (two vector spaces)
([paper](https://doi.org/10.1021/acs.jpca.5c02993)). Modules elsewhere in the NWChemEx stack
compute these through PluginPlay "property types", which are typed APIs such as
`TotalEnergy` ([PluginPlay paper](https://doi.org/10.1063/5.0147903)).

From Chemist's Python tests
([test_braket.py](https://github.com/NWChemEx/Chemist/blob/master/tests/python/unit_tests/quantum_mechanics/braket/test_braket.py)):

```python
from chemist import Electron, Nuclei
from chemist.braket import BraKet, TensorRepresentation
from chemist.qm_operator import Coulomb, Kinetic

self.t_e = Kinetic(Electron())
self.v_ee = Coulomb(Electron(), Electron())
self.t = BraKet(self.aos, self.t_e, self.aos)  # kinetic-energy matrix
eri4 = BraKet((self.aos, self.aos), self.v_ee, (self.aos, self.aos))
```

And from NWChemEx, the user-facing call
([compute_energy.py](https://github.com/NWChemEx/NWChemEx/blob/master/python/nwchemex/compute_energy.py),
[its test](https://github.com/NWChemEx/NWChemEx/blob/master/tests/python/unit_tests/test_compute_energy.py)):

```python
e = compute_energy("water", "NWChem : SCF", "sto-3g")
self.assertAlmostEqual(e, np.array(-74.942080058523), places=5)
```

**What it got right.**

- Intent is separate from data layout and from algorithm. The paper is blunt: "DSLs only
  express intent; implementation of the expressed operation is left to the backend." A Fock
  build module takes only the bra space, the ket space and the Fock operator; adding an XC
  term, an embedding density or point charges means composing one more operator, not adding a
  flag ([paper, section 4.2](https://doi.org/10.1021/acs.jpca.5c02993)).
- Fine-grained types mirror the domain. Ionising an atom is removing an electron.
- The physics is checkable before anything runs: a bra-ket of two vector spaces is a tensor,
  of two wave functions a number.
- The design made a big change cheap. Uncertainty propagation was added to the SCF "over
  about 2 weeks" by swapping the number type, because the code expressed intent rather than
  layout ([paper, section 4.3](https://doi.org/10.1021/acs.jpca.5c02993)). That work grew into
  QCUP ([error-bounds.md](error-bounds.md#qcup-2026-a-whole-scf-with-propagated-uncertainty)).

**Where it stopped.**

- Scope is SCF and DFT. Post-SCF abstractions are "future development"
  ([paper, conclusions](https://doi.org/10.1021/acs.jpca.5c02993)).
- Its tensor and runtime dependencies, TensorWrapper and ParallelZone, "require additional
  performance improvements to be production-ready", in the authors' words.
- The C++ machinery is heavy. Each abstraction is at least a value class and a view class,
  each with pointer-to-implementation back ends. A design note on the Hamiltonian weighed
  templating on terms and concluded "Verdict: Go with type-erased to avoid combinatorial
  interaction of terms"
  ([hamiltonian.rst](https://github.com/NWChemEx/Chemist/blob/master/docs/source/developer/design/quantum_mechanics/operator/hamiltonian.rst)).
  The DSL design page is still "notes"
  ([dsl.rst](https://github.com/NWChemEx/Chemist/blob/master/docs/source/developer/design/dsl.rst)).
- Coefficients and coordinates are doubles. Tests build a Hamiltonian with
  `emplace_back(2.0, ...)` and an atom with mass `1.0079`
  ([test_electronic_hamiltonian.py](https://github.com/NWChemEx/Chemist/blob/master/tests/python/unit_tests/quantum_mechanics/operators/test_electronic_hamiltonian.py)).
- Adoption is small: 6 GitHub stars, and contributors are almost all the NWChemEx team
  (`gh api`, 2026-12-10). The basis set is still named by a string, `"sto-3g"`.

### The Tensor Contraction Engine: algebra compiled to Fortran

**Idea.** Given a many-electron ansatz, TCE applies Wick's theorem, merges identical terms,
factors the result into binary tensor contractions with minimal operation and memory cost,
and writes parallel code for NWChem, exploiting spin, point-group and permutation symmetry
([Hirata 2003](https://doi.org/10.1021/jp034596z)). A separate optimising-compiler effort
tuned such contractions for target machines
([Baumgartner et al. 2005](https://doi.org/10.1109/jproc.2004.840311);
[Auer et al. 2006](https://www.tandfonline.com/doi/abs/10.1080/00268970500275780), abstract
only). The generated Fortran still carries its equations as comments
([ccsd_e.F](https://github.com/nwchemgit/nwchem/blob/master/src/tce/ccsd/ccsd_e.F)):

```fortran
C     This is a Fortran77 program generated by Tensor Contraction Engine v.1.0
C     i0 ( )_tf + = 1 * Sum ( p5 h6 ) * t ( p5 h6 )_t * i1 ( h6 p5 )_f
C         i1 ( h6 p5 )_f + = 1 * f ( h6 p5 )_f
C         i1 ( h6 p5 )_vt + = 1/2 * Sum ( h4 p3 ) * t ( p3 h4 )_t * v ( h4 h6 p3 p5 )_v
C     i0 ( )_vt + = 1/4 * Sum ( h3 h4 p1 p2 ) * t ( p1 p2 h3 h4 )_t * v ( h3 h4 p1 p2 )_v
```

**Got right.** It delivered CISD through CCSDTQ and MBPT(4) in parallel, "some for the first
time" ([Hirata 2003](https://doi.org/10.1021/jp034596z)). The equations are the source; the
code is derived. Coefficients such as 1/2 and 1/4 are exact in the symbolic stage.

**Stopped.** The output is a pile of generated Fortran 77 committed to the repository:
`src/tce` holds more than 11,000 `.F` files (GitHub tree count, 2026-12-10; a few may be
hand-written). Changing the generator means regenerating and recommitting. The generator
(`tce.py`) is in the NWChem tree but is not developed as a product. PNNL's later tensor
framework is TAMM ([other systems](other-systems.md#tamm)).

### SeQuant: exact symbolic algebra that can also run

**Idea.** SeQuant 2 is a C++ library for "symbolic algebra of tensors over commutative
(scalar) and non-commutative (operator) rings". Its core is a graph-theoretic canonicaliser
for tensor networks, which it uses to simplify expressions, to speed up Wick's theorem, and
to find common subexpressions. It then either generates code or interprets the expression
directly on TiledArray, using index extents known at run time to order contractions
([Gaudel et al. 2026](https://doi.org/10.1063/5.0311913),
[arXiv:2511.09943](https://arxiv.org/abs/2511.09943)).

The coupled-cluster doubles equations in a dozen lines
([ccd.cpp](https://github.com/ValeevGroup/SeQuant/blob/master/doc/examples/user/getting_started/ccd.cpp)):

```cpp
auto hbar =
    H(2) + commutator(H(2), t(2)) +
    ex<Constant>(rational(1, 2)) * commutator(commutator(H(2), t(2)), t(2));
auto ccd_eq = vac_av(P(2) * hbar);
std::wcout << "<" << to_latex(P(2) * hbar) << "> = " << to_latex(ccd_eq) << std::endl;
```

**Got right.** Coefficients are exact rationals. The same expression prints as LaTeX,
generates code, or runs. Interpretation removes the recompile cycle. It handles the nested
index spaces of local correlation methods, which, the authors say, no other tool supports.
It is used in production in MPQC (authors' claim; performance results are deferred to a
second paper).

**Stopped.** It is C++ with a steep entry. It replaced a "general (but slow)
Mathematica-based version 1". The numerical side depends on TiledArray, whose last release
is 2024-11-14.

### Libxc and the integral generators: physics written once, symbolically

**Libxc.** Libxc's authors found hand-written functional derivatives "tedious to derive and
implement, and rather prone to bugs", and that early Mathematica or Maple output was about ten
times slower than hand-written C. Maple 2015's optimised C output changed that, and Libxc was
"almost entirely rewritten with functionals expressed in maple source code"
([Lehtola et al. 2018](https://doi.org/10.1016/j.softx.2017.11.002)). From Libxc 5.0.0 "All
functionals are now handled by Maple", up to fourth derivatives
([changelog](https://libxc.gitlab.io/changes/changelog/)). The PBE exchange enhancement
factor, from
[`maple/gga_exc/gga_x_pbe.mpl`](https://gitlab.com/libxc/libxc/-/blob/devel/maple/gga_exc/gga_x_pbe.mpl):

```maple
params_a_kappa := 0.8040:
params_a_mu    := 0.2195149727645171:
pbe_f0_m1_p := s2 -> params_a_kappa*params_a_mu*s2/(params_a_kappa + params_a_mu*s2):
pbe_f0_p := s2 -> 1 + pbe_f0_m1_p(s2):
```

Two lessons sit in that file. The functional is a formula, so its derivatives are derived,
not typed. And the comments explain that the form was chosen to be "cancellation-free at
small s", because floating point loses digits computing 1 minus a number close to 1. Even
the generator has to be written with rounding in mind. Libxc 5.0.0 also "had other severe
bugs that led to incorrect results" (its own changelog), and 7.0.0 "fixes correctness issues
in 5 functionals". Generated code is not automatically correct code.

**Libint and libcint.** Libint is split into a "Libint compiler (code generator)" under
GPL-3 and the generated "Libint library" under LGPL-3
([LICENSE](https://github.com/evaleev/libint/blob/master/LICENSE)); most users take a
pre-generated library. PySCF's libcint generates new integral kernels from a Common Lisp
script (`clisp auto_intor.cl`, per its
[README](https://github.com/sunqm/libcint/blob/master/README.rst)). Gaussian integrals are
the one part of quantum chemistry where nearly every code shares a generated library.

### Psi4, Psi4NumPy and PySCF: Python as the input language

The field has moved its input from bespoke decks to embedded Python. The Chemist paper names
this shift explicitly ([section 2](https://doi.org/10.1021/acs.jpca.5c02993)). PySCF is 87%
Python and 12% C by GitHub's count; Psi4 is 66% C++ and 32% Python
([other systems](other-systems.md#the-de-facto-languages)).

PySCF ([examples/scf/00-simple_hf.py](https://github.com/pyscf/pyscf/blob/master/examples/scf/00-simple_hf.py)):

```python
import pyscf

mol = pyscf.M(
    atom="H 0 0 0; F 0 0 1.1",  # in Angstrom
    basis="ccpvdz",
    symmetry=True,
)
myhf = mol.HF()
myhf.kernel()
```

Psi4NumPy writes each method as readable NumPy over integrals from Psi4, for teaching and
prototyping ([Smith et al. 2018](https://doi.org/10.1021/acs.jctc.8b00286)). Its Hartree-Fock
loop builds the Fock matrix as `F = H + J * 2 - K` from `np.einsum` contractions
([`RHF.py`](https://github.com/psi4/psi4numpy/blob/master/Self-Consistent-Field/RHF.py)).

GPU4PySCF keeps the PySCF API and moves the work to CUDA with `.to_gpu()`. Its authors report
a speedup of "2 orders of magnitude" for Hartree-Fock against multithreaded CPU PySCF on one
A100 ([Li et al. 2025](https://doi.org/10.1021/acs.jpca.4c05876)) and "a 30 times speedup over
a 32-core CPU node" for density-fitted DFT
([Wu et al. 2025](https://doi.org/10.1002/wcms.70008)). These are author benchmarks; the
first paper also reports GAMESS beating GPU4PySCF on RNA systems.

**Got right.** One language for input, scripting, prototyping and analysis. Readable
reference code beside fast code.

**Stopped.** Molecules are strings (`'H 0 0 0; F 0 0 1.1'`), basis sets are strings, results
are bare floats. Psi4NumPy has been quiet since January 2024.

### DFTK: the model, the discretisation, and the error

**Idea.** DFTK is a plane-wave DFT code in Julia, written generically over the number type,
so the same code runs in double, higher precision or interval arithmetic. It is also the
vehicle for most of the recent mathematics on error bounds in DFT
([error-bounds.md](error-bounds.md#dftk-and-the-paris-group)). Its README
([DFTK.jl](https://github.com/JuliaMolSim/DFTK.jl)) shows the separation:

```julia
# First define the model (problem to be solved, without numerical parameters);
# here, a standard DFT with LDA exchange-correlation
model = model_DFT(lattice, atoms, positions; functionals=LDA())

# `basis` holds the discretization parameters (energy cutoff, kpoint sampling, etc)
# and everything needed to specify the solution numerically
basis = PlaneWaveBasis(model; Ecut=15, kgrid=[4, 4, 4])

scfres = self_consistent_field(basis, tol=1e-8)
```

**Got right.** The model is a mathematical object, and the discretisation is a parameter of
its solution. That is what makes error analysis possible: the error is the distance between
`scfres` and the exact solution of `model`. Generic numbers let the authors rerun a residual
in interval arithmetic and bound rounding error
([Herbst, Levitt, Cancès 2020](https://doi.org/10.1039/d0fd00048e)).

**Stopped.** Plane waves and pseudopotentials suit solids; molecules in Gaussian bases are a
different world. The guaranteed bounds cover only parts of the error, and only some models
([error-bounds.md](error-bounds.md)).

### QCSchema and QCEngine: delegation with provenance

**Idea.** A calculation is a record: a molecule, a driver (energy, gradient, Hessian), a
model (method and basis) and keywords. QCEngine runs the record on a named program and returns
a result record with provenance
([QCEngine README](https://github.com/MolSSI/QCEngine);
[QCArchive paper](https://doi.org/10.1002/wcms.1491)):

```python
inp = qcel.models.v2.AtomicInput(  # QCSchema v2
    molecule=mol,
    specification={
        "driver": "energy",
        "model": {"method": "SCF", "basis": "sto-3g"},
        "keywords": {"scf_type": "df"},
    },
)
ret = qcng.compute(inp, "psi4")
ret.return_result  # -74.45994963230625
ret.provenance.cpu  # Intel(R) Core(TM) i7-7820HQ CPU @ 2.90GHz
```

**Got right.** This is the cleanest existing answer to "state the problem, delegate to an
engine". The record is the same whichever program runs it, and it keeps where the number came
from. Chemist's authors call their work complementary to QCEngine, QCElemental and ASE.

**Stopped.** The method is a string, so nothing checks that "SCF" means the same thing in two
programs. Results carry no error estimate. QCSchema itself has no tagged release.

### OpenMM custom forces and SMIRNOFF: energy and parameters as data

OpenMM turns an energy expression into analytic forces and JIT-compiled code, and SMIRNOFF
keeps force-field parameters in a versioned file keyed by SMARTS patterns. Both are covered,
with code, in [other systems](other-systems.md#openmm-custom-forces-and-smirnoff).

## What Totum should take

Each item cites the evidence above or in the companion files. Syntax is a proposal, not an
existing feature.

1. **Separate the problem, its discretisation, the method and the engine.** DFTK (`model`
   then `basis`), Chemist (operators, then modules) and QCSchema (`model`, `driver`, then
   `compute(inp, "psi4")`) agree on this split. A Totum program should be able to state
   the Hamiltonian without naming an engine.

   ```python
   # Proposal. Needs geometry, which a species does not have today.
   H = (
       kinetic(electrons)
       + coulomb(electrons, nuclei)
       + coulomb(electrons, electrons)
       + coulomb(nuclei, nuclei)
   )
   problem = ground_state(H, system=water_at(geometry), basis=cc_pvdz)
   answer = computed(problem, method=ccsd_t, record=load("water-ccsdt.json"))
   ```

   The Hamiltonian line is Chemist's composition, written with Totum's variables. It
   conflicts with nothing in ADR 5, because operators and particles are variables. It does
   depend on geometry, which the [roadmap](../../../ROADMAP.md) and ADR 5 leave out.

2. **Keep the symbolic layer exact.** SeQuant uses `rational(1, 2)`; TCE's comments show 1/2
   and 1/4; Libxc writes the functional as a formula. Chemist's coefficients are doubles. A
   Totum Hamiltonian, Wick contraction or functional should hold `Fraction` coefficients
   and exact constants, as the rest of the language does. Do not copy Chemist here.

3. **Delegate through a record, outside the core package.** QCEngine shows the shape. The
   adapter that runs Psi4, PySCF or DFTK must live outside `src/totum/`, because the
   project has no runtime dependencies (ADR 4, `AGENTS.md`); it can be a separate program
   that writes a record Totum reads. A binary64 result is an exact dyadic rational, so
   importing it as a `Fraction` does not break the float ban. Its meaning still needs an
   error term (item 4). A new ADR should record this.

4. **Bring back three kinds of error and never merge them silently.** (a) Numerical error:
   basis, convergence and rounding, sometimes guaranteed (DFTK, convex models), usually only
   estimated (QCUP). (b) Method error: CCSD(T) or a functional against the exact answer,
   known only as a benchmark statistic such as an MAE or RMSD with a named test set. (c) Model
   error: Born-Oppenheimer, non-relativistic, pseudopotentials, which are statements of range
   like the ones `world.md` already asks of each law. Only (a), when guaranteed, fits ADR 4's
   bound. (b) is not a standard uncertainty and should not be treated as one with three
   sigma. See [error-bounds.md](error-bounds.md#a-proposal-for-totum).

5. **Make the engine's answer checkable, as the solver's is.** The project rule "do not
   trust the solver" already says `solve` must check its answer. The DFTK pattern is the same
   idea for electrons: compute in floats, then re-evaluate a residual in interval arithmetic
   and turn it into a bound with Bauer-Fike or Kato-Temple
   ([Herbst et al. 2020](https://doi.org/10.1039/d0fd00048e)). For small systems Totum
   could do the check itself with exact numbers; for large ones it can at least record which
   check was done.

6. **State what can be proved exactly as theorems.** The variational principle gives
   upper bounds that need no engine. For hydrogen with one Gaussian, the best energy is
   exactly −4/(3π) hartree, above the exact −1/2 (worked in
   [error-bounds.md](error-bounds.md#what-totum-can-prove-today)). Totum already has
   `pi`, `sqrt` and bounded comparisons, so this fits today's language.

7. **Treat methods and learned potentials as data with a domain.** A `method` object could
   carry its cost scaling and its benchmark record with the source, as in
   [methods-and-accuracy.md](methods-and-accuracy.md). A learned potential must also carry
   its elements, charge and spin range, and its training functional, because its error
   against coupled cluster cannot fall below that functional's
   ([Nayal, Cho, Isayev 2026](https://cloudflare.iopscience.iop.org/article/10.1088/2632-2153/aea39f)).

8. **For dynamics, compile expressions, not strings.** OpenMM proves that symbolic
   differentiation plus JIT gives hand-written speed. Totum expression trees built from
   variables could be printed to an OpenMM expression or to JAX. That keeps ADR 5's rule while
   reaching the engines.

**Do not copy:**

- Keyword input decks (Gaussian routes, ORCA `!` lines, VASP tags). VASP's own wiki says the
  INCAR "settings ... are the main source of errors and false results"
  ([VASP wiki](https://www.vasp.at/wiki/index.php/INCAR)).
- Committing generated code (TCE). Generate at build or run time, as SeQuant interprets.
- A custom virtual machine for one domain (SIAL's SIP). Its last public home, aces4, has not
  changed since 2017 ([other systems](other-systems.md#sial-and-aces-iii)).
- Silent single precision. JAX-MD and JAX default to 32-bit unless a flag is set
  ([JAX-MD README](https://github.com/jax-md/jax-md)).
- Reporting a learned potential's test score without checking training and test overlap.

**Conflicts with current rules.** Geometry is required for everything here and does not
exist (ADR 5, roadmap). Engine adapters need an ADR under the no-dependency rule (ADR 4,
`AGENTS.md`).
Method error does not fit ADR 4's "three standard uncertainties" and needs its own type.
Each electronic-structure program needs a row in the
[planned-program map](../../specs/world/gaps.md#planned-programs) before it is written.

## Open questions

- Can guaranteed bounds be extended to the cases chemists use: Gaussian bases, non-convex
  functionals, Hartree-Fock with several local minima? The DFTK authors call Gaussian-basis
  bounds "a major research challenge" ([2020](https://doi.org/10.1039/d0fd00048e)); a 2024
  paper gives bounds for linear problems in atomic-orbital bases only
  ([Dupuy, Dusson, Lygatsika](https://doi.org/10.1137/24m1700697)).
- How should benchmark statistics combine with guaranteed bounds in one comparison? No source
  found settles this.
- Which exchange format should Totum read: QCSchema v1, v2, or its own? QCSchema has no
  tagged release.
- How exact can a geometry be? Coordinates are measured or optimised, so they are bounded
  numbers, and energies depend on them non-linearly.
- What does "correct" mean for molecular dynamics, where trajectories are chaotic and only
  averages are meaningful? Anton 3 reports "mixed precision"
  ([Shaw et al. 2021](https://doi.org/10.1145/3458817.3487397)); none of the MD engines
  reviewed bound the error of an average.
- How can a learned potential detect that an input is outside its training domain?

## Sources

Primary sources opened for this review. Abstract-only or title-only reads are marked.

- Waldrop, de Jong, Valeev, Windus, Richard. Chemist: A domain-specific language by chemists
  for chemists. J. Phys. Chem. A 129, 7964 (2025). [10.1021/acs.jpca.5c02993](https://doi.org/10.1021/acs.jpca.5c02993)
- Richard et al. PluginPlay. J. Chem. Phys. 158, 184801 (2023). [10.1063/5.0147903](https://doi.org/10.1063/5.0147903)
- Repositories: [Chemist](https://github.com/NWChemEx/Chemist), [NWChemEx](https://github.com/NWChemEx/NWChemEx),
  [Libint](https://github.com/evaleev/libint), [QCEngine](https://github.com/MolSSI/QCEngine)
- Hirata. Tensor Contraction Engine. J. Phys. Chem. A 107, 9887 (2003).
  [10.1021/jp034596z](https://doi.org/10.1021/jp034596z) (abstract)
- Baumgartner et al. Synthesis of high-performance parallel programs for a class of ab initio
  quantum chemistry models. Proc. IEEE (2005). [10.1109/jproc.2004.840311](https://doi.org/10.1109/jproc.2004.840311) (abstract)
- Gaudel et al. SeQuant framework for symbolic and numerical tensor algebra. I. J. Chem. Phys.
  164, 142502 (2026). [10.1063/5.0311913](https://doi.org/10.1063/5.0311913)
- Calvin, Lewis, Valeev. TiledArray block-sparse multiplication. IA3 (2015).
  [10.1145/2833179.2833186](https://doi.org/10.1145/2833179.2833186) (title only)
- Lehtola et al. Recent developments in libxc. SoftwareX 7, 1 (2018).
  [10.1016/j.softx.2017.11.002](https://doi.org/10.1016/j.softx.2017.11.002); [changelog](https://libxc.gitlab.io/changes/changelog/)
- Sun. Libcint. J. Comput. Chem. (2015). [10.1002/jcc.23981](https://doi.org/10.1002/jcc.23981) (title only)
- Smith et al. Psi4 1.4. J. Chem. Phys. (2020). [10.1063/5.0006002](https://doi.org/10.1063/5.0006002)
  (title only); Smith et al. Psi4NumPy. JCTC (2018). [10.1021/acs.jctc.8b00286](https://doi.org/10.1021/acs.jctc.8b00286) (title only)
- Sun et al. Recent developments in the PySCF program package. J. Chem. Phys. (2020).
  [10.1063/5.0006074](https://doi.org/10.1063/5.0006074) (title only)
- Li, Sun, Zhang, Chan. GPU acceleration in PySCF. J. Phys. Chem. A 129, 1459 (2025).
  [10.1021/acs.jpca.4c05876](https://doi.org/10.1021/acs.jpca.4c05876); Wu et al. WIREs (2025).
  [10.1002/wcms.70008](https://doi.org/10.1002/wcms.70008) (abstract)
- Herbst, Levitt, Cancès. DFTK. JuliaCon Proc. (2021). [10.21105/jcon.00069](https://doi.org/10.21105/jcon.00069) (abstract)
- Smith et al. The MolSSI QCArchive project. WIREs (2021). [10.1002/wcms.1491](https://doi.org/10.1002/wcms.1491) (title only)
- Sources for the companion files are listed in each of them.
