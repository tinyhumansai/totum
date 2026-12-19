---
description: Ranges checked by the Euler flow, Bernoulli, nozzle, and shock laws.
---

# Compressible flow ranges

These ranges are part of the [library range catalog](../ranges.md).

| Law | Program | Holds when |
| --- | --- | --- |
| `euler_mass_flux` | `compressible_flow` | Both densities are positive. |
| `euler_momentum_flux` | `compressible_flow` | Both densities are positive and both pressures are nonnegative. |
| `euler_energy_flux` | `compressible_flow` | The heat capacity ratio is above one, both densities are positive, and both pressures are nonnegative. |
| `euler_equations` | `compressible_flow` | The local gas density is positive. |
| `euler_streamtube_energy` | `compressible_flow` | The mass flow through the streamtube is positive. |
| `bernoulli_head` | `compressible_flow` | The mass flow through the streamtube is positive. |
| `gas_bernoulli` | `compressible_flow` | The heat capacity ratio exceeds one, pressures and specific volumes are positive, and squared speeds are nonnegative. |
| `gas_sound_speed` | `compressible_flow` | The heat capacity ratio exceeds one, pressure and density are positive, and speed is nonnegative. |
| `stagnation_temperature_ratio` | `compressible_flow` | The heat capacity ratio exceeds one, Mach number is nonnegative, and the temperature ratio is positive. |
| `stagnation_ratios` | `compressible_flow` | The heat capacity ratio exceeds one, Mach number is nonnegative, and the temperature ratio is positive. |
| `area_mach` | `compressible_flow` | The heat capacity ratio exceeds one and the Mach number is positive. |
| `choked_mass_flow` | `compressible_flow` | The heat capacity ratio exceeds one and stagnation pressure, stagnation temperature, specific gas constant, and throat area are positive. |
| `prandtl_meyer` | `compressible_flow` | The heat capacity ratio exceeds one and the Mach number is at least one. |
| `shock_momentum` | `normal_shocks` | The index exceeds one, densities and speeds are positive, and pressures are nonnegative. |
| `shock_energy` | `normal_shocks` | The index exceeds one, densities and speeds are positive, and pressures are nonnegative. |
| `normal_shock_velocity` | `normal_shocks` | The flux range with gamma times upstream pressure below one and a change in speed. |
| `normal_shock_pressure` | `normal_shocks` | The flux range with gamma times upstream pressure below one and a change in speed. |
| `normal_shock_density` | `normal_shocks` | The flux range with gamma times upstream pressure below one and a change in speed. |
| `normal_shock_temperature` | `normal_shocks` | The normal-shock range with positive pressures and temperature ratio. |
| `_downstream_mach_definition` | `normal_shocks` | The normal-shock range with positive downstream pressure and Mach number squared. |
| `normal_shock_mach` | `normal_shocks` | The normal-shock range with positive downstream pressure and Mach number squared. |
| `normal_shock_entropy_rises` | `normal_shocks` | The index exceeds one and the nontrivial jump has positive pressure on both sides. |
| `theta_beta_mach` | `leaning_shocks` | The heat-capacity ratio and Mach number exceed one, the lean is steeper than sound, and the turn is dimensionless. |
| `detachment_criterion` | `leaning_shocks` | The heat-capacity ratio and Mach number exceed one, and the lean is steeper than sound. |
| `regular_reflection` | `leaning_shocks` | A steady incident compression shock leaves supersonic gas that a second shock can turn back along the wall, and the supplied reflected lean is steeper than sound. |
| `mach_reflection` | `leaning_shocks` | A steady incident compression shock leaves gas that no second compression shock can turn back along the wall. |
| `von_neumann_criterion` | `leaning_shocks` | A steady incident compression shock leaves supersonic gas that a second shock can turn back along the wall. |
| `bernoulli_specific_volume` | `fluids` | The constant specific volume is positive. |
| `front_keeps_everything` | `blast_waves` | The heat capacity ratio exceeds one, density is positive, lab speed lies strictly between zero and the front speed, and pressure is nonnegative. |
