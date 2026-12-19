# fields

Electric and magnetic fields and light: Maxwell's equations, static fields, the fields of currents, charges that fields steer, circuits, coils, optics, polarization, lasers, light from charges that speed up, light that a medium takes in, photon scattering, noise, and flicker noise. It builds on `foundations` (`calculus`, `constants`, `errors`, `matrices`, `probability`, `simulation`, `spacetime`), `particles` (`interactions`, `particles`), `quantum` (`angular_momentum`, `matter_waves`, `quantum_electrodynamics`, `spin`), `nuclei` (`isotopes`), `atoms` (`hydrogen`), `bulk` (`diffusion`, `statistical_mechanics`), and `motion` (`mechanics`, `relativity`). `bulk`, `nuclei`, and `quantum` in turn use `light` or `electromagnetism` from here.

| Program | What it claims |
| --- | --- |
| [`attenuation`](attenuation.totum.py) | Light through a medium that takes it in, slab by slab: the share left is e to the minus the optical depth, depths and magnitudes add, and each slab removes the same share, for every depth. |
| [`charges_in_fields`](charges_in_fields.totum.py) | Charges followed in time in electric and magnetic fields go round in 2 pi m / (q B) whatever their speed, drift at E / B across crossed fields, pass a filter only at E / B, and turn back in a magnetic bottle, as the formulas say. |
| [`circuits`](circuits.totum.py) | Voltage, current, resistance, and capacitance: Ohm's law, the balance of currents and voltages, and Joule's heat. |
| [`coils`](coils.totum.py) | A coil's inductance follows from its flux and its energy from its field, and in circuits it makes currents rise along an exponential, swing with a capacitor, resonate under alternating current, and (in pairs) step volts by the ratio of turns. |
| [`guided_waves`](guided_waves.totum.py) | Distributed transmission lines, rectangular waveguide cutoff and cavity resonances, and the spread and phase of Gaussian beams. |
| [`currents`](currents.totum.py) | The field of a steady current of any shape by adding short pieces (Biot and Savart), the push on a wire, and the torque and energy of a loop in a field. |
| [`dielectrics`](dielectrics.totum.py) | Electric response to an oscillating field: Lorentz oscillators, Clausius–Mossotti, Lorentz–Lorenz, Sellmeier dispersion, AC Drude, and Debye relaxation. |
| [`electromagnetism`](electromagnetism.totum.py) | Electric and magnetic fields as Maxwell's equations describe them: Gauss, Faraday, and Ampere-Maxwell laws, light as a wave, Maxwell stress, and its pressure on an absorber. |
| [`electrostatics`](electrostatics.totum.py) | Electric charges at rest: Coulomb's law, fields of charges and shells, and exterior electric multipoles. |
| [`lasers`](lasers.totum.py) | How atoms glow and how light makes more light: balance with heat, and why lasers need an upside-down gas. |
| [`flicker_noise`](flicker_noise.totum.py) | Why some noise grows towards low frequencies: traps that flip at random, 1/f from many of them, and Hooge's law. |
| [`least_time`](least_time.totum.py) | Light takes a path whose time does not change for small shifts (Fermat), which gives reflection, Snell's law, an ellipse mirror, a lens, and a mirage in assumed layers of air. It is what adding the waves of all paths off a mirror leaves. |
| [`light`](light.totum.py) | Light and its energy: wave speed, and the photoelectric effect. |
| [`magnetic_circuits`](magnetic_circuits.totum.py) | Hopkinson's law, magnetomotive force equals flux times reluctance, for rings of iron with gaps, with its range below saturation: a plain lower bound and a fringed law held to 12% against gapped ferrite pot-core data sheets, and the plain formula against a flat grid solution of the magnetic potential. |
| [`magnetism`](magnetism.totum.py) | Steady currents and their magnetic fields: the Lorentz force and induction. |
| [`maxwell`](maxwell.totum.py) | All of Maxwell's equations, checked in vacuum by differentiating potentials, and in matter for single-frequency fields. |
| [`near_diffraction`](near_diffraction.totum.py) | Scalar wavelets on planar and tilted cells with bounds for quadrature and boundary cells, straight-edge fringes, round apertures and the on-axis Arago spot. |
| [`noise`](noise.totum.py) | What makes readings tremble: thermal noise, shot noise, the luck of counting, and hum, which is not noise. |
| [`optics`](optics.totum.py) | Light at surfaces, lenses, slits, and gratings: reflection, Snell's law, the thin lens, and gratings. Bounded fused silica indices and prism minimum deviation. |
| [`photocurrents`](photocurrents.totum.py) | The current that light frees from a metal goes with its power and its wavelength (Stoletov), stops below the threshold, and leaves the stopping voltage alone. Held against a calibrated silicon detector and Millikan's slope, and its space-charge limit against Poisson's equation. |
| [`photon_scattering`](photon_scattering.totum.py) | A photon meets matter: Compton and Rayleigh scattering. |
| [`polarization`](polarization.totum.py) | Which way light shakes, and how filters and crystals change it: Malus's law, and filters only take away. |
| [`radiating_charges`](radiating_charges.totum.py) | A charge that accelerates radiates the power q^2 a^2 / (6 pi eps0 c^3) when slow and gamma^4 or gamma^6 times that when fast, which gives antennas, a classical atom that would collapse in 16 ps, synchrotron loss, and Thomson scattering. Also gives retarded fields, the Cherenkov angle and threshold, synchrotron critical frequency, and the Abraham–Lorentz self-force. |
| [`rough_surfaces`](rough_surfaces.totum.py) | A matte patch sends light as the cosine of the angle and so looks equally bright from every side (Lambert), and dark rough ground polarizes in inverse proportion to its albedo for ground of one kind (Umov); photons counted at a hole and thrown at grains test both, and the Moon, which is not matte and follows a steeper exponent, and asteroids are held against them. |

## Scalar diffraction

Use `near_diffraction.edge_intensity` with a signed screen offset to calculate the straight-edge
pattern. Positive offsets are on the lit side. The round-aperture and opaque-disk laws give the
intensity on the axis, relative to the incident plane wave. These formulas use the quadratic
path approximation. For a round opening the radius limit bounds the neglected path phase by
π/400 radians at the rim.

For other shapes, give `wavelet_amplitude` the centre and two full side vectors of each open
parallelogram. Supply cells cut by the aperture edge separately as `boundary`. Their entire
possible contribution goes into the error bound. The mesh may include tilted cells at different
heights. The enclosure covers the scalar kernel for that mesh, and the model requires dimensions
large compared with the wavelength for physical use.

## Bounded refraction

A [material model](../../../docs/specs/world.md#fields) can give an index
of refraction with a bound. In fused silica, green light bends more than red light.

```python totum
optics = use("optics")
green = optics.fused_silica_index(quantity("550 nm"))
red = optics.fused_silica_index(quantity("650 nm"))
assert optics.sine_after(1, pi / 6, green) < optics.sine_after(1, pi / 6, red)
```

## How to check

```sh
uv run totum src/lib/fields
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
