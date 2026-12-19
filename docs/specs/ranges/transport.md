---
description: Ranges of the Boltzmann relaxation model, dilute-gas transport, and electronic transport laws.
---

# Transport ranges

The [range catalog](../ranges.md) describes how Totum checks these ranges. The gas coefficients
use the first Sonine approximation for dilute classical hard spheres. The electronic model uses
the same relaxation time for charge and heat and the leading term of the Sommerfeld expansion.

| Law | Program | Holds when |
| --- | --- | --- |
| `drude_conductivity` | `conduction` | Carrier mass, number density, and relaxation time are positive. |
| `sommerfeld_heat_transport` | `conduction` | Mass, density, time, temperature, and pi squared are positive, and k T < E_Fermi / 10. |
| `wiedemann_franz_model` | `conduction` | Mass, density, time, temperature, and pi squared are positive, and k T < E_Fermi / 10. |
| `boltzmann_relaxation` | `transport` | The relaxation time is positive. |
| `matthiessen` | `transport` | The two independent channels and their combination have positive relaxation times. |
| `thermoelectric_reciprocity` | `transport` | In linear response at zero magnetic field, conductivity and temperature are positive. |
| `seebeck_effect` | `transport` | In linear response at zero magnetic field, conductivity and temperature are positive. |
| `peltier_effect` | `transport` | In linear response at zero magnetic field, conductivity and temperature are positive. |
| `kelvin_relation` | `transport` | In linear response at zero magnetic field, conductivity and temperature are positive. |
| `hard_sphere_encounters` | `transport` | Density, cross section and mean speeds are positive, with n^2 area^3 below 0.00028. |
| `distance_between_encounters` | `transport` | Density, cross section and mean speeds are positive, with n^2 area^3 below 0.00028. |
| `mean_free_path` | `transport` | Density, cross section and mean speeds are positive, with n^2 area^3 below 0.00028. |
| `hard_sphere_viscosity` | `transport` | Mass, thermal momentum, number density and diameter are positive, with n d^3 below 0.003. |
| `hard_sphere_thermal_conductivity` | `transport` | Mass, thermal momentum, number density and diameter are positive, with n d^3 below 0.003. |
| `eucken_factor` | `transport` | Mass, thermal momentum, number density and diameter are positive, with n d^3 below 0.003. |
| `finite_h_theorem` | `transport` | Equal-length normalized vectors have positive exact entries. Time is exact and positive. |
