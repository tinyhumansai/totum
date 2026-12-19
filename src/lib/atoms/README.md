# atoms

Atoms: hydrogen and one-electron ions, how electrons fill shells, the periodic trends, and atoms with two or more electrons. It builds on `foundations` (`constants`, `variation`), `particles` (`particles`), `quantum` (`angular_momentum`, `dirac`, `identical_particles`, `magnetic_moments`, `matter_waves`, `schrodinger`), and `nuclei` (`isotopes`).

| Program | What it claims |
| --- | --- |
| [`atomic_spectra`](atomic_spectra.totum.py) | Screened Kα energies and sodium Rydberg levels, checked against spectroscopy. |
| [`atomic_terms`](atomic_terms.totum.py) | LS levels and jj term multiplicities from occupied spin orbitals, Hund ordering, and the weak-field Landé factor. |
| [`far_atoms`](far_atoms.totum.py) | Why any two atoms pull on each other: the constant for hydrogen from the Schroedinger equation, between two exact fractions, and that of three atoms. |
| [`fine_structure`](fine_structure.totum.py) | The small splittings of hydrogen's levels: fine structure, the Lamb shift, hyperfine structure (the 21 cm line), Zeeman through Paschen–Back, and linear Stark splitting at n = 2. |
| [`hydrogen`](hydrogen.totum.py) | One electron around a nucleus: the Rydberg formula, allowed transitions, and the quantum numbers n, l, and m. |
| [`many_electrons`](many_electrons.totum.py) | Atoms with any number of electrons, from the Schroedinger equation, with a check on predicted ionization energies. |
| [`stripped_atoms`](stripped_atoms.totum.py) | The Sommerfeld–Kossel term pattern and Coulomb scaling, checked against NIST levels from Na I to Si IV. |
| [`periodic_trends`](periodic_trends.totum.py) | How ionization energy and atom size change across the first twenty elements. |
| [`shells`](shells.totum.py) | How electrons fill a neutral atom in its lowest state: exclusion, the filling rule, and its exceptions. |
| [`two_electrons`](two_electrons.totum.py) | Helium, its relatives, and the hydride ion, with an upper bound on the energy from a variational search. |

## Count atomic levels

In LS coupling one p electron gives two odd-parity doublet P levels. Each
record has the orbital momentum L, spin S, total J, parity and count.

```python totum
atom = use("atomic_terms")
half = exact("1/2")
assert atom.ls_levels([(1, 1)]) == [(1, half, half, -1, 1), (1, half, 3 * half, -1, 1)]
```


For an atomic spectrum, two equivalent electrons in a p subshell with j = 3/2 can give total J = 0 or J = 2, each once.

```python totum
atom = use("atomic_terms")
assert atom.jj_terms([(1, exact("3/2"), 2)]) == [(0, 1), (2, 1)]
```

## How to check

```sh
uv run totum src/lib/atoms
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
