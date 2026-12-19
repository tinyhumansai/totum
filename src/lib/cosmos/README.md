# cosmos

Gravity and the universe: curved spacetime around a mass, Einstein's equations, expansion, the first minutes, the oldest light, galaxies, gravitational waves, and black holes. It builds on `foundations` (`calculus`, `constants`, `simulation`, `spacetime`), `particles` (`particles`), `quantum` (`identical_particles`, `quantum_electrodynamics`), `nuclei` (`beta_spectrum`, `binding`, `decay`, `isotopes`, `nuclear_reactions`), `atoms` (`hydrogen`, `periodic_trends`), `bulk` (`statistical_mechanics`), `motion` (`hamiltonian_motion`, `orbits`), and `astronomy` (`stars`).

| Program | What it claims |
| --- | --- |
| [`black_hole_fields`](black_hole_fields.totum.py) | A massless scalar wave in the Schwarzschild exterior separates into one spherical harmonic and a radial equation. Its potential is positive and peaks inside the photon sphere. The mode obeys a local energy balance. The first-order Schutz–Will frequency gives a scalar benchmark for the GW150914 ringdown. |
| [`black_hole_paths`](black_hole_paths.totum.py) | Light and bodies close to a black hole, followed step by step: its shadow, the last orbit, and falling in. |
| [`cmb_perturbations`](cmb_perturbations.totum.py) | Disjoint pasts at recombination, the ordinary Sachs-Wolfe temperature shift, Silk diffusion and the DESI baryon acoustic ruler. |
| [`curved_spacetime`](curved_spacetime.totum.py) | Space and time around one round, still mass (Schwarzschild): the exterior metric is core, and gives still-clock rates, the radial potential, the photon sphere, and the last stable circular orbit. Weak-field light bending and precession have separate formulas. |
| [`einstein_equations`](einstein_equations.totum.py) | Gravity as curvature, checked by computing the curvature itself, at one event or as formulas for every event. Kerr is empty and Kerr–Newman solves Einstein and Maxwell throughout the subextremal exterior chart, away from the axis. The static Birkhoff converse checks supplied spherical vacuum metrics. |
| [`expansion`](expansion.totum.py) | The Friedmann equations count matter, radiation, curvature and vacuum energy. Planck's measured matter and baryon shares accompany Hubble's law. |
| [`first_atoms`](first_atoms.totum.py) | Atoms form slower than the universe cools, because the light of one tears the next apart. So the oldest light got out at redshift 1089, as Planck says. |
| [`first_minutes`](first_minutes.totum.py) | Weak reactions sort neutrons and protons until the expansion outruns them, neutrons decay until photons are too few to split deuterium, and one simple rule for when helium starts gives 6% too much of it. |
| [`galaxy_shapes`](galaxy_shapes.totum.py) | Sérsic profiles with bounded enclosed and total light, and held-out photometry from M 87 and NGC 4478. |
| [`galaxies`](galaxies.totum.py) | Stars in the outskirts of galaxies move faster than visible matter holds, and gas clouds, lumps in the universe, and rings of lensed light follow from gravity, checked against SPARC, SLACS, and Coma. |
| [`geodesics`](geodesics.totum.py) | Turn a metric into affine rates and prove what stays constant along free fall. |
| [`gravitational_waves`](gravitational_waves.totum.py) | Ripples from masses circling each other: orbits shrink at the rate the waves carry off. |
| [`hawking_quanta`](hawking_quanta.totum.py) | Mode mixing gives Hawking and Unruh temperatures. Together with the Kerr first law it fixes the entropy per unit area. |
| [`inflation`](inflation.totum.py) | The hypothesized quadratic inflaton, slow-roll conditions and growth measured in e-folds. |
| [`light_nuclei`](light_nuclei.totum.py) | Eleven nuclear reactions, one by one: helium and deuterium come out as they are seen, and lithium three times too high. |
| [`oldest_light`](oldest_light.totum.py) | The glow of the sky: its photons and perfect blackbody, when atoms would have formed in balance (Saha, 18% too early; see `first_atoms`), three measurements of the dipole, and the sound horizon, spot angle, first peak and flatness. |
| [`rotating_black_holes`](rotating_black_holes.totum.py) | Black holes that turn and why they are warm: horizons never shrink, and the four laws of black holes, with Smarr's formula and the irreducible mass, hold for every mass and turn. |

## Free fall in a metric

Use `geodesics.rates` to turn a metric into rates for the four coordinates and their
covariant momenta. For example, time and azimuth are cyclic coordinates in Schwarzschild:
the metric has no dependence on them, so their conjugate momenta stay constant.

```python totum
metric = use("einstein_equations").kerr(1, 0)
geodesics = use("geodesics")


@theorem
def energy_and_angular_momentum_stay():
    t, r, u, phi = (unknown(name) for name in ("t", "r", "u", "phi"))
    p_t, p_r, p_u, p_phi = (unknown(name) for name in ("p_t", "p_r", "p_u", "p_phi"))
    with given(r > 2, u > -1, u < 1):
        motion = geodesics.rates(metric, (t, r, u, phi), (p_t, p_r, p_u, p_phi))
        return show(change(-p_t, motion) == 0) and show(change(p_phi, motion) == 0)
```

Here `u` is the cosine of the polar angle. The assumptions keep the chart away from
the horizon and polar axis. For other metrics, return a four by four table of exact
rational numbers and smooth formulas that Totum can differentiate. The assumptions
must establish symmetry and a nonzero determinant on the chart.
`geodesics.mass_shell(metric, coordinates, momenta)` gives the squared length of
the momentum for use in a claim. The Hamiltonian is half that squared length.
Each coordinate rate is the slope of the Hamiltonian in its momentum. Each momentum
rate is minus the slope in its coordinate.

The rates are per unit of one affine parameter, which measures proper time for a massive
body with momentum per unit mass. Coordinate time `t` moves at its own rate. Pass the
rates to `kept`, `rising`, or `lasts`, or use `show(change(value, motion) == 0)` to
prove conservation. If the claim mentions the affine parameter, append a pair
`(parameter, 1)` for that independent clock. Conservation holds while the path stays in the chart.

## Scalar ringing

Use the Schwarzschild potential peak to estimate the real angular frequency and
damping rate. At mass one and harmonic degree 30, the example chooses the
least-damped mode, indexed by zero, in units with G = c = 1.

```python totum
curved = use("curved_spacetime")
assert curved.photon_sphere_radius(2) == 6
assert curved.last_stable_orbit_radius(2) == 12
fields = use("black_hole_fields")
assert fields.regge_wheeler_potential(1, 4, 1) == exact("5/64")
frequency, damping = fields.schutz_will_frequency(1, 30, 0)  # fundamental, G = c = 1
```

## How to check

```sh
uv run totum src/lib/cosmos
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
