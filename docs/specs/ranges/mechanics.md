---
description: Checked ranges for fixed-energy paths, Hamiltonian area, and Kepler orbits.
---

# Mechanics ranges

Maupertuis applies to smooth, time-independent potentials and positive definite
quadratic kinetic energy. The Jacobi metric requires E > V throughout the regular
path. The spatial path and energy give travel time through a separate integral.
See [the range catalog](../ranges.md) for the two bounded path searches.

| Law | Program | Holds when |
| --- | --- | --- |
| `maupertuis` | `fixed_energy_paths` | The potential is time independent, E is strictly above V, and T + V equals E. |
| `jacobi_metric` | `fixed_energy_paths` | The potential is time independent, E is strictly above V, and the tangent is nonzero. |
| `path_without_time` | `fixed_energy_paths` | The potential is time independent, E is strictly above V, the tangent is nonzero, and the parameter changes at a positive rate. |
| `patches_keep_their_area` | `hamiltonian_motion` | Nothing rubs: the share of its momentum that a body loses each second is zero. |
| `kepler_third` | `orbits` | Gravity is weak: the orbit is over 1000 times larger than pull / c^2. |
| `power_law_virial` | `mechanics` | Mean kinetic energy is nonnegative, all energies have matching units, and the degree is dimensionless. |
| `collinear_balance` | `collinear_orbits` | The three masses and the ratio are all above zero. |
