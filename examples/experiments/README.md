# Experiments

Each program here is a famous experiment. It compares a formula from `src/lib/` with a
measurement or with a step-by-step simulation, and says plainly where they agree and where
they do not. Numbers come from the published source, never from the formula worked backwards.

```sh
uv run totum examples/experiments/pendulum.totum.py   # one experiment
uv run totum examples/experiments                    # all of them
```

Each program starts from its `@main` function, which is called last, and only if every
claim in the file held. Look for the comment `# Prints:` just above `@main`: it shows exactly
what the program prints, so you can see the result without running anything. A test runs each
program and fails if that comment is out of date.

| Experiment | What it shows |
| --- | --- |
| [`bell_test.totum.py`](bell_test.totum.py) | A Bell test: entangled spins share more than any plan agreed in advance could explain. |
| [`blackbody_radiation.totum.py`](blackbody_radiation.totum.py) | The glow of hot things, and the puzzle that started quantum physics. |
| [`brownian_motion.totum.py`](brownian_motion.totum.py) | Counting molecules by watching specks of dust (Einstein, 1905, and Perrin, 1909). |
| [`burning_mercury.totum.py`](burning_mercury.totum.py) | Air is not an element, and nothing is lost when things burn (Lavoisier, 1789). |
| [`chicago_pile.totum.py`](chicago_pile.totum.py) | The first chain reaction that people started: 45 tons of uranium in a heap of graphite. |
| [`compton_scattering.totum.py`](compton_scattering.totum.py) | Light bounces off electrons like a ball (Compton, Phys. Rev. 21, 483, 1923). |
| [`double_slit.totum.py`](double_slit.totum.py) | The double slit, one electron at a time. |
| [`eclipse_of_1919.totum.py`](eclipse_of_1919.totum.py) | Starlight bends around the Sun: the eclipse that made Einstein famous. |
| [`electron_diffraction.totum.py`](electron_diffraction.totum.py) | Electrons bounce off a crystal like waves (Davisson and Germer, 1927). |
| [`falling_light.totum.py`](falling_light.totum.py) | Light that falls down a tower gains energy (Pound and Rebka, 1960). |
| [`first_exoplanet.totum.py`](first_exoplanet.totum.py) | The first planet found around a star like the Sun: 51 Pegasi b (Mayor and Queloz, 1995). |
| [`franck_hertz.totum.py`](franck_hertz.totum.py) | Atoms take energy in lumps, even from electrons (Franck and Hertz, 1914). |
| [`galaxies_that_flee.totum.py`](galaxies_that_flee.totum.py) | Galaxies that flee: the further away, the faster (Hubble, 1929). |
| [`glow_of_the_universe.totum.py`](glow_of_the_universe.totum.py) | The oldest light has the colours of a black body, as the COBE satellite found in 1990. |
| [`hidden_magnet.totum.py`](hidden_magnet.totum.py) | Electrons notice a magnet that they never touch (Tonomura and others, 1986). |
| [`hydrogen_spectrum.totum.py`](hydrogen_spectrum.totum.py) | The colours of glowing hydrogen, from the mass and charge of its electron. |
| [`mass_and_energy.totum.py`](mass_and_energy.totum.py) | E = mc^2, from the argument of Einstein and from three experiments. |
| [`michelson_morley.totum.py`](michelson_morley.totum.py) | The search for the wind of the ether, and the most famous nothing in physics. |
| [`muon_lifetime.totum.py`](muon_lifetime.totum.py) | Muons that should not reach the ground, but do, because moving clocks run slow. |
| [`oil_drop.totum.py`](oil_drop.totum.py) | The charge of the electron, from one drop of oil (Millikan, Phys. Rev. 2, 109, 1913). |
| [`orbit_of_mercury.totum.py`](orbit_of_mercury.totum.py) | The orbit of Mercury, whose last 43 arcseconds per century Newton could not explain. |
| [`pendulum.totum.py`](pendulum.totum.py) | A pendulum, moved step by step under gravity, against the formulas for its period. |
| [`photoelectric_effect.totum.py`](photoelectric_effect.totum.py) | The photoelectric effect: light frees electrons from metal, one photon at a time. |
| [`picture_of_a_black_hole.totum.py`](picture_of_a_black_hole.totum.py) | The first pictures of black holes: a ring of light around a shadow (2019 and 2022). |
| [`quantum_eraser.totum.py`](quantum_eraser.totum.py) | Stripes that a marked path removes, and that sorting the photons by their partners brings back. |
| [`radioactive_decay.totum.py`](radioactive_decay.totum.py) | Radioactive decay: every nucleus decides alone, and together they keep time. |
| [`rutherford_scattering.totum.py`](rutherford_scattering.totum.py) | Alpha particles fired at gold: how Rutherford found the nucleus. |
| [`star_around_our_black_hole.totum.py`](star_around_our_black_hole.totum.py) | A star that circles the black hole in the middle of our galaxy (2002 to 2020). |
| [`stern_gerlach.totum.py`](stern_gerlach.totum.py) | The Stern-Gerlach experiment: silver atoms in an uneven magnet take one of two paths. |
| [`teleportation.totum.py`](teleportation.totum.py) | The first teleportation: how light shakes, moved from one photon to another (Innsbruck, 1997). |
| [`three_photons.totum.py`](three_photons.totum.py) | Three photons that no plan can explain: surely if they are perfect, and in shares if real (2000). |
| [`trinity_test.totum.py`](trinity_test.totum.py) | The first atomic bomb, from one neutron to a ball of fire 260 metres wide. |
| [`tunnelling.totum.py`](tunnelling.totum.py) | Electrons crossing a gap that they do not have the energy to cross. |
| [`turning_nuclei.totum.py`](turning_nuclei.totum.py) | Nuclei turned over by a radio wave: the first magnetic resonance (Rabi and others, 1939). |
| [`two_photons_at_a_mirror.totum.py`](two_photons_at_a_mirror.totum.py) | Two photons meet at a half-silvered mirror, and leave together (Hong, Ou, and Mandel, 1987). |
| [`weighing_the_earth.totum.py`](weighing_the_earth.totum.py) | Weighing the Earth in a shed, with lead balls on a wire (Cavendish, 1798). |

An experiment only uses programs that the world map in
[`docs/specs/world.md`](../../docs/specs/world.md) lists as `defined`.

## The double slit

In the [double slit](double_slit.totum.py), electrons are fired one at a time at a wall with two slits. This is the heart of it:

```python totum
matter_waves = use("matter_waves")
superposition = use("superposition")
decoherence = use("decoherence")
electron = use("particles").electron

# Electrons are also waves. This is the length of theirs, at the energy of the real experiment.
wavelength = matter_waves.wavelength_at_energy(electron.mass, quantity("600 eV"))
slit_width, screen_distance = quantity("62.3 nm"), quantity("240 mm")


def through(slit_position, spot):
    """The amplitude to reach a spot through one slit. Squared, it is a chance."""
    return matter_waves.opening_amplitude(
        slit_position, slit_width, spot, screen_distance, wavelength, strips=24
    )


# Look at one spot, 20 micrometres from the middle of the screen. There are two ways to it.
spot = quantity("20 um")
ways = [through(quantity("-136.3 nm"), spot), through(quantity("136.3 nm"), spot)]

# If nothing records which slit the electron took, the two ways almost cancel: a dark stripe.
unseen = superposition.chance(ways)
# If something does record it, the chances add, and the stripe is gone.
seen = superposition.chance_if_recorded(ways)
assert unseen < seen / 4

# If half of the interference is left, the stripe is only faint.
faint = decoherence.chance(ways, exact("1/2"))
assert unseen < faint < seen
```

The full program fires 3000 of them and draws where they land:

```text
Both slits open, 3000 electrons
                                          ##
                               #         ###         #
                              ####      #####       ####
                   ###       ######    #######    ######        ##
                  ######    #######   ########    #######    ######
     ######### ###########################################  ########## ########
```
