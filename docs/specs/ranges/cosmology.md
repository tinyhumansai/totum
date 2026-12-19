---
description: Where the checked Friedmann, inflation, and recombination laws apply.
---

# Ranges in cosmology

The [range catalog](../ranges.md) describes how Totum checks these ranges. These laws cover the averaged universe, a quadratic single-field inflation model, and the oldest light.

| Law | Program | Holds when |
| --- | --- | --- |
| `friedmann_constraint` | `expansion` | The scale factor is positive, and matter and radiation shares are nonnegative. |
| `friedmann_acceleration` | `expansion` | The scale factor is positive, and matter and radiation shares are nonnegative. |
| `curvature_growth` | `expansion` | Expansion decelerates at a positive scale factor with nonnegative matter and radiation. |
| `radiation_bounds_expansion` | `expansion` | The scale factor and radiation share are positive, and matter and vacuum are nonnegative. |
| `flat_friedmann` | `expansion` | Distances exceed a hundredth of today's, and the matter share is nonnegative. |
| `quadratic_potential` | `inflation` | The squared inflaton mass is positive. |
| `potential_eta` | `inflation` | The potential energy density is positive. |
| `quadratic_slow_roll` | `inflation` | The field is nonzero and its squared mass is positive. |
| `slow_roll_friedmann` | `inflation` | The universe expands and the potential energy density is positive. |
| `slow_roll_friction` | `inflation` | The universe expands. |
| `quadratic_roll_rate` | `inflation` | The universe expands on the positive-field branch with positive squared mass. |
| `efolds` | `inflation` | The positive field rolls downhill and both diagnostics stay within the stated tolerance. |
| `superhorizon_matter` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `adiabatic_photons` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `emission_temperature` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `sachs_wolfe` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `causally_disconnected` | `cmb_perturbations` | The comoving separation and particle-horizon radius are positive lengths. |
| `silk_damping` | `cmb_perturbations` | The length is positive and redshift is between 1000 and 1500 inclusive. |
| `bao_ruler` | `cmb_perturbations` | The length is positive and the drag redshift is above zero and below ten million. |
| `schutz_will_peak_height` | `black_hole_fields` | The frequency, damping rate, peak height and barrier term are positive. |
| `schutz_will_damping_product` | `black_hole_fields` | The frequency, damping rate, peak height and barrier term are positive. |
| `schutz_will_frequency_quartic` | `black_hole_fields` | The frequency, damping rate, peak height and barrier term are positive. |

## Schwarzschild scalar waves and ringing

In [`black_hole_fields`](../world.md#the-cosmos), mass is positive, radius is strictly greater than twice the mass, and degree is nonnegative. The potential and peak bound also hold for real degrees. Separation uses one nonzero spherical harmonic of whole degree and a twice continuously differentiable radial profile, in the angular chart with the cosine of colatitude strictly between −1 and 1. The mode energy has a checked local flux balance. Conservation requires finite energy, passage of the time derivative through the integral, and flux tending to zero at both ends of the tortoise line. These conditions exclude exponential growth in energy for a nonzero mode. [The exponential-tail integral rule](../../adr/0093-check-exponential-tails-of-integrals.md) does not cover an arbitrary mode profile.

Schutz–Will ringing uses a smooth single barrier and large harmonic degree at fixed low overtone. The frequency calculator accepts positive mass, whole harmonic degree at least two, and overtone index zero or one. Zero is the least-damped fundamental and one is the first overtone. The low-degree GW150914 scalar benchmark uses degree two and has no finite-degree WKB error bound. Kerr gravitational modes require the Teukolsky equation.
