# astronomy

Planets and their moons, here and at other stars, and the fields that shield planets from the solar wind, and stars, what they leave behind, and gas that falls onto it. It also says what their light tells, and how far away they are. Each star is built shell by shell from the laws of gases, quantum mechanics, and gravity. It builds on `foundations` (`calculus`, `constants`, `errors`, `simulation`), `particles` (`neutrino_oscillation`, `particles`), `quantum` (`identical_particles`, `quantum_electrodynamics`), `nuclei` (`binding`, `isotopes`, `nuclear_matter`, `nuclear_reactions`), `atoms` (`hydrogen`), `bulk` (`gases`, `plasma`, `statistical_mechanics`), `fields` (`attenuation`, `photon_scattering`), `motion` (`interacting_bodies`, `moving_bodies`, `orbits`), and `cosmos` (`black_hole_paths`, `curved_spacetime`, `expansion`, `rotating_black_holes`).

| Program | What it claims |
| --- | --- |
| [`accretion`](accretion.totum.py) | Gas that falls onto a black hole: how bright it may shine, how hot its disc is, and how fast the hole grows. How a disc creeps in (alpha, the viscous time, Mdot = 3 pi nu Sigma), and where a star's field stops it. |
| [`ageing_stars`](ageing_stars.totum.py) | A star from its mass and its gas, and what time does to it. With one number set by the size of the Sun, the Sun shines at 94% of its real power, was 30% fainter when young, and gains 10% in the next billion years. |
| [`compact_stars`](compact_stars.totum.py) | Dead stars, built from cold fermions: white dwarfs and neutron stars, and the mass above which nothing holds. |
| [`distances`](distances.totum.py) | How far away things are: parallax, stars that pulse, exploding stars, and light in a universe that grows. |
| [`dust`](dust.totum.py) | Dust between the stars: how much starlight a line of sight loses from its hydrogen, how much redder it leaves it, and why a dimmed star looks too far. The curve is held to 2019 measurements in the optical and refused in the infrared, where it is 20% to 50% too high. |
| [`exoplanets`](exoplanets.totum.py) | Planets of other stars, from how their star comes and goes and how its light dips: mass, size, and warmth. |
| [`planet_air`](planet_air.totum.py) | How a planet's air thins with height, over one scale height k T / (m g), and how deep the ring of it around a transiting planet makes the transit. |
| [`giants`](giants.totum.py) | What a star does when its hydrogen is gone: three heliums make carbon at a rate that grows as the 41st power of the heat, a core that pushes with electrons cannot cool and so runs away, and the white dwarf that each star leaves. The tip and the horizontal branch are read from models. |
| [`magnetospheres`](magnetospheres.totum.py) | Where a planet's field holds off the solar wind: the nose sits at the exact balance of the two pushes, which puts the Earth's about ten Earth radii out, from 11% inside to 7% outside a fit to 553 crossings of the magnetopause. A storm's ring current lowers the ground field by mu0 U / (2 pi B0 R^3), and Sweet-Parker reconnection is far too slow for the magnetotail. |
| [`neutron_star_crust`](neutron_star_crust.totum.py) | A cold SLy4 star, with the radii of its core and neutron-drip boundary and the mass of its crust. |
| [`neutron_stars`](neutron_stars.totum.py) | Neutron stars with the force between neutrons, taken from nuclei: how heavy and how large they are, next to pulsars, and how much a star of 1.4 suns stretches, next to GW170817. |
| [`solar_system`](solar_system.totum.py) | The Sun, its eight planets, and the large moons: where they are, what they weigh, and how they pull on each other. At the first order of the Sun's averaged tide the Moon's perigee turns half as fast as it is seen to. |
| [`shock_acceleration`](shock_acceleration.totum.py) | How a shock front turns a few particles into a power law, with the index set by how much it compresses the gas. |
| [`small_stars`](small_stars.totum.py) | Red dwarfs that boil all through, held to eclipsing binaries; why burning by protons stops near 0.07 to 0.083 suns; and lifetimes that outlast the universe. |
| [`star_fusion`](star_fusion.totum.py) | How stars burn: nuclei that tunnel together, the power that frees, and the neutrinos that reach us. |
| [`star_interiors`](star_interiors.totum.py) | The inside of a star, built shell by shell: the squeeze and heat in its middle, and the energy that binds it. |
| [`star_opacity`](star_opacity.totum.py) | How much the hot gas inside a star stands in the way of its light, from published tables. |
| [`star_oscillations`](star_oscillations.totum.py) | How a Sun-like star rings: the spacing of its overtones from its mean density, and the frequency of its strongest ringing from its surface gravity, held to Alpha Centauri A; and the period of a delta Scuti star's fundamental radial mode from its mean density, held to AB Cassiopeiae. |
| [`starlight`](starlight.totum.py) | What light tells: brightness in magnitudes, colour, and which lines show at which heat. Also how the disc dims towards its edge, and how far into the gas around it a star's ionising photons reach. |
| [`stars`](stars.totum.py) | Stars: brightness, temperature, lifetime, and what they leave behind; white dwarfs stay below the limit; a fast rotator flattens onto one level surface and is hotter at its poles, as Altair is. |
| [`tidal_friction`](tidal_friction.totum.py) | Tidal friction: the Moon moves out and the day grows as a lagging tide swaps turning, held to laser ranging and eclipses; the Moon locked; and why today's friction cannot be that of all time. |
| [`solar_wind`](solar_wind.totum.py) | The solar wind: its field falls as 1 / R^2 and is wound into Parker's spiral, about 45 degrees at the Earth for a 400 km/s wind; the same wind holds back a coronal mass ejection, which reaches the Earth in about two and a half days, and sweeps galactic cosmic rays aside, hiding the slow ones. |
| [`three_body_secular`](three_body_secular.totum.py) | A wide third body, averaged over many orbits, trades a tilted inner orbit's tilt for its stretch: the Lidov-Kozai cycle, what it keeps, how far it stretches an orbit that starts round, and the 39.2 degrees of tilt it needs to run. The averaged quadrupole 1 - 6 e^2 - 3 j^2 + 15 e_N^2, a quarter of which is the mean of (r / a)^2 P_2 over one orbit about an axis, held against the pointwise tide over one orbit and two; its slopes and the motions they give for a far body held still and for one on a circle, with the published rates. |
| [`tides`](tides.totum.py) | Tides: the sea, comets and moons that break up, places of balance, and days that grow longer. |

Gravity itself, black holes, and the universe as a whole are in [`cosmos`](../cosmos/README.md).

## How to check

```sh
uv run totum src/lib/astronomy
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
