---
description: Checked ranges for electric and magnetic fields, material response, and optics.
---

# Fields, material response, and optics

These laws compute their own ranges. See the [other checked library ranges](../ranges.md).

| Law | Program | Holds when |
| --- | --- | --- |
| `lorentz_in_phase` | `dielectrics` | Nonnegative strength and loss, with detuning and loss not both zero. |
| `lorentz_in_quadrature` | `dielectrics` | Nonnegative strength and loss, with detuning and loss not both zero. |
| `lorentz_local_field` | `dielectrics` | Nonnegative N alpha/ε₀ below 3, on the finite, stable side of the local-field pole. |
| `nonmagnetic_wave_index` | `dielectrics` | Positive permittivity and index for a nonmagnetic propagating wave. |
| `clausius_mossotti` | `dielectrics` | Nonnegative N alpha/ε₀ below 3, on the finite, stable side of the local-field pole. |
| `lorentz_lorenz` | `dielectrics` | The stable Lorentz cavity and the positive-index transmission branch. |
| `sellmeier_band` | `dielectrics` | Wavelength and resonance are positive and distinct, and weight is nonnegative. |
| `sellmeier_normal_dispersion` | `dielectrics` | Positive increasing wavelengths on the same side of a positive pole, with B > 0. |
| `ac_drude_real` | `dielectrics` | Angular frequency, plasma angular frequency and collision time are positive. |
| `ac_drude_imaginary` | `dielectrics` | Angular frequency, plasma angular frequency and collision time are positive. |
| `debye_real` | `dielectrics` | Nonnegative angular frequency times relaxation time and nonnegative dielectric strength. |
| `debye_imaginary` | `dielectrics` | Nonnegative angular frequency times relaxation time and nonnegative dielectric strength. |
| `kramers_kronig` | `dielectrics` | A damped bound Lorentz oscillator at a nonnegative angular frequency. |
| `kramers_kronig_loss` | `dielectrics` | A damped bound Lorentz oscillator at a positive angular frequency. |
| `matter_maxwell` | `maxwell` | A single positive angular frequency in a homogeneous, isotropic, nonmagnetic medium. |
| `prism_minimum_deviation` | `optics` | The relative index is at least one, the apex is between zero and pi, and the symmetric ray must pass below grazing incidence. The deviation must give an external angle below grazing and at least zero. |
| `thin_lens` | `optics` | The opening is over 100 wavelengths wide, so light can be drawn as rays. |
| `coulomb_law` | `electrostatics` | Two point charges are at a positive separation. |
| `tangential_electric_is_continuous` | `polarization` | Both wave admittances are positive. |
| `tangential_magnetic_is_continuous` | `polarization` | Both wave admittances are positive. |
| `fresnel_reflection` | `polarization` | Both wave admittances are positive. |
| `fresnel_transmission` | `polarization` | Both wave admittances are positive. |
| `fresnel_preserves_power` | `polarization` | Both wave admittances are positive. |
| `fermat` | `least_time` | The nearest the light comes to a surface or an edge is over 100 wavelengths. |
| `equal_times` | `least_time` | The nearest the light comes to a surface or an edge is over 100 wavelengths. |
| `biot_savart` | `currents` | The piece is shorter than a tenth of the distance from it to the place. |
| `cyclotron_law` | `charges_in_fields` | The speed is above zero and below a tenth of light's, and mass and field are above zero. |
| `drift_law` | `charges_in_fields` | The electric field is across the magnetic one, and E / B is below a tenth of light's. |
| `velocity_filter` | `charges_in_fields` | The speed is below a tenth of the speed of light, and the magnetic field is not zero. |
| `magnetic_mirror` | `charges_in_fields` | The circle is under a twentieth of the bottle, and the pitch sine is 3/5 up to below 1. |
| `debye_shielding` | `plasma` | The shielding sphere holds at least ten electrons, and an electron in the potential has less energy than k T. |
| `saha_equation` | `plasma` | The Debye sphere of the freed electrons holds at least ten of them. |
| `frozen_in_field` | `plasma` | The field takes 100 times longer to seep through the matter than the matter to move. |
| `lawson_criterion` | `plasma` | Bremsstrahlung is under a fifth of the helium heat, and the temperature is at most 100 keV, where the table of reactivities ends. |
| `hopkinson` | `magnetic_circuits` | The flux density is below three quarters of the density where the material saturates. |
| `gapped_ring_floor` | `magnetic_circuits` | The gap is at most one sixteenth of the root of the area, and the iron is above one. |
| `gapped_ring` | `magnetic_circuits` | The gap is between one seventieth and one sixteenth of the square root of the area, the window is at least four gaps high, and the iron is above one. |
| `electromagnet_pull` | `magnetic_circuits` | The gap is at most one fiftieth of the square root of the area, so the field is even. |
| `straight_edge` | `near_diffraction` | The screen is over 100 wavelengths away, absolute offset ≤ distance/10, and offset⁴ ≤ wavelength times distance³/100. |
| `circular_opening` | `near_diffraction` | The diameter and screen distance exceed 100 wavelengths, radius ≤ distance/10, and radius⁴ ≤ wavelength times distance³/100. |
| `arago_spot` | `near_diffraction` | The diameter and screen distance exceed 100 wavelengths, radius ≤ distance/10, and radius⁴ ≤ wavelength times distance³/100. |
