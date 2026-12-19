# cosmos

Gravity and the universe: curved spacetime around a mass, Einstein's equations, expansion, the first minutes, the oldest light, galaxies, gravitational waves, and black holes. It builds on `foundations` (`calculus`, `constants`, `simulation`, `spacetime`), `particles` (`particles`), `quantum` (`quantum_electrodynamics`), `nuclei` (`beta_spectrum`, `binding`, `decay`, `isotopes`, `nuclear_reactions`), `atoms` (`hydrogen`, `periodic_trends`), `bulk` (`statistical_mechanics`), `motion` (`orbits`), and `astronomy` (`stars`).

| Program | What it claims |
| --- | --- |
| [`black_hole_paths`](black_hole_paths.totum.py) | Light and bodies close to a black hole, followed step by step: its shadow, the last orbit, and falling in. |
| [`curved_spacetime`](curved_spacetime.totum.py) | Space and time around one round, still mass (Schwarzschild): gravity slows time, light bends, and orbits turn. |
| [`einstein_equations`](einstein_equations.totum.py) | Computes curvature at one event or as formulas in unknown coordinates, and checks vacuum and charged solutions of Einstein’s equation. |
| [`expansion`](expansion.totum.py) | The universe as a whole: the Friedmann equation and Hubble's law, with Planck's measured matter and baryon shares. |
| [`first_atoms`](first_atoms.totum.py) | Atoms form slower than the universe cools, because the light of one tears the next apart. So the oldest light got out at redshift 1089, as Planck says. |
| [`first_minutes`](first_minutes.totum.py) | Weak reactions sort neutrons and protons until the expansion outruns them, neutrons decay until photons are too few to split deuterium, and one simple rule for when helium starts gives 6% too much of it. |
| [`galaxies`](galaxies.totum.py) | Stars in the outskirts of galaxies move faster than visible matter holds, and gas clouds, lumps in the universe, and rings of lensed light follow from gravity, checked against SPARC, SLACS, and Coma. |
| [`gravitational_waves`](gravitational_waves.totum.py) | Ripples from masses circling each other: orbits shrink at the rate the waves carry off. |
| [`light_nuclei`](light_nuclei.totum.py) | Eleven nuclear reactions, one by one: helium and deuterium come out as they are seen, and lithium three times too high. |
| [`oldest_light`](oldest_light.totum.py) | The glow of the sky: its photons and perfect blackbody, when atoms would have formed in balance (Saha, 18% too early; see `first_atoms`), three measurements of the dipole, and the sound horizon, spot angle, first peak and flatness. |
| [`rotating_black_holes`](rotating_black_holes.totum.py) | Black holes that turn and why they are warm: horizons never shrink, and the laws of black holes match those of heat. |

## How to check

```sh
uv run totum src/lib/cosmos
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
