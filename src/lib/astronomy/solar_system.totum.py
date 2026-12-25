"""The Sun, its eight planets, and the large moons: where they are, what they weigh, and how they
pull on each other.

Each planet goes around the Sun on an ellipse, and that is almost all. The rest is what planets do
to each other. They turn each other's ellipses, and the moons of Jupiter keep in step.

`place` gives where a planet is at any time, if only the Sun pulls on it. `sky` puts the Sun and
planets into a `world`, where everything pulls on everything, and lets time run. Times count from
noon on 1 January 2000.

Sunlight pushes too. On a grain of dust the push over the pull is `light_over_gravity`, the same at
every distance, since both fall as one over the distance squared. A grain that goes round takes the
light in a little from ahead, so the light also slows it, and it spirals into the Sun
(`poynting_robertson_drag`, from Burns, Lamy and Soter, 1979): from the Earth's distance in 400
years over that ratio. Grains for which the ratio is a half or more are blown out instead.
"""

from totum.numbers.units import middle

use("sources")

_constants = use("constants")
_bodies = use("interacting_bodies")
_curved = use("curved_spacetime")
_moving = use("moving_bodies")
_orbits = use("orbits")
_em = use("electromagnetism")
_secular = use("three_body_secular")

# The Sun, a day, and a century of 36525 days, and a degree and an arcsecond as
# angles.
_sun = _orbits.sun
_day, _century = quantity("1 day"), quantity("100 yr")
_degree = pi / 180
_arcsecond = _constants.arcsecond
_c = _constants.speed_of_light
_BURNS = (
    "Burns, Lamy and Soter, Icarus 40, 1 (1979), doi:10.1016/0019-1035(79)90050-2, equations 19,"
    " 21 to 23, 47, 48 and 50"
)


def _moon(pull, radius, half_length, month):
    """A moon. Its mass times the gravitational constant is known best, so that is kept."""
    return thing(
        "moon",
        pull=quantity(f"{pull}e9 m^3 s^-2"),
        radius=quantity(f"{radius} km"),
        half_length=half_length,
        month=quantity(f"{month} day"),
    )


# Pulls and mean radii are from https://ssd.jpl.nasa.gov/sats/phys_par/, sizes of orbits from
# https://ssd.jpl.nasa.gov/sats/elem/, and months around Jupiter from
# https://nssdc.gsfc.nasa.gov/planetary/factsheet/joviansatfact.html.
moon = _moon("4902.800118", "1737.4", _orbits.moon_half_length, "27.322")
io = _moon("5959.91547", "1821.49", quantity("421800 km"), "1.769138")
europa = _moon("3202.71210", "1560.80", quantity("671100 km"), "3.551181")
ganymede = _moon("9887.83275", "2631.20", quantity("1070400 km"), "7.154553")
callisto = _moon("7179.28340", "2410.30", quantity("1882700 km"), "16.689017")
titan = _moon("8978.13710", "2574.76", quantity("1221900 km"), "15.945448")

# The other moons stay in the pull of their planet, and make up less than a part in 4000 of it.
_moons = {"earth": (moon,), "jupiter": (io, europa, ganymede, callisto), "saturn": (titan,)}


def _planet(name, together, radius, year, tilt, longitude, closest, crossing):
    """A planet. `together` is its pull with that of its moons, and `pull` is without them."""
    angles = {"tilt": tilt, "longitude": longitude, "closest": closest, "crossing": crossing}

    # The pull of the planet and its moons together. Taking the moons off gives
    # the planet's own.
    whole = quantity(f"{together}e9 m^3 s^-2")
    return thing(
        "planet",
        together=whole,
        pull=whole - sum((one.pull for one in _moons.get(name, ())), start=0 * whole),
        radius=(radius if isinstance(radius, Quantity) else quantity(f"{radius} km")),
        path=getattr(_orbits, f"{name}_orbit"),
        year=quantity(f"{year} yr"),
        **{name: exact(angle) for name, angle in angles.items()},
    )


# Pulls are from the planetary ephemeris DE440, in km^3 s^-2, and take in the moons of each planet
# (https://ssd.jpl.nasa.gov/astro_par.html). Mean radii in km and years are from
# https://ssd.jpl.nasa.gov/planets/phys_par.html. Four angles in degrees, for the start of 2000,
# are from https://ssd.jpl.nasa.gov/planets/approx_pos.html: the tilt of the orbit against that of
# the Earth, and the directions of the planet, of its closest point, and of the place where it
# crosses that plane on the way up. "Earth" is there the middle of the Earth and Moon together.
_planet_data = {
    "mercury": "22031.868551 2439.4 0.2408467 7.00497902 252.25032350 77.45779628 48.33076593",
    "venus": "324858.592 6051.8 0.61519726 3.39467605 181.97909950 131.60246718 76.67984255",
    "earth": (
        "403503.235625",
        _constants.earth_mean_radius,
        "1.0000174",
        "-0.00001531",
        "100.46457166",
        "102.93768193",
        "0",
    ),
    "mars": "42828.375816 3389.5 1.8808476 1.84969142 -4.55343205 -23.94362959 49.55953891",
    "jupiter": "126712764.1 69911 11.862615 1.30439695 34.39644051 14.72847983 100.47390909",
    "saturn": "37940584.8418 58232 29.447498 2.48599187 49.95424423 92.59887831 113.66242448",
    "uranus": "5794556.4 25362 84.016846 0.77263783 313.23810451 170.95427630 74.01692503",
    "neptune": "6836527.10058 24622 164.79132 1.77004347 -55.12002969 44.96476227 131.78422574",
}
planets = {
    name: _planet(name, *(numbers.split() if isinstance(numbers, str) else numbers))
    for name, numbers in _planet_data.items()
}


def density(body):
    """The mass of a body over its volume. It tells rock from ice and gas."""
    return body.pull / _constants.gravitational / (4 * pi * body.radius**3 / 3)


def surface_gravity(body):
    """How fast things fall at the surface, if the body does not turn."""
    return body.pull / body.radius**2


def _ways(planet):
    """Two directions in the plane of the orbit: to the closest point, and a quarter turn on."""
    # Turn by the crossing, tip by the tilt, and turn along the orbit to its
    # closest point.
    tilt, crossing = planet.tilt * _degree, planet.crossing * _degree
    along = (planet.closest - planet.crossing) * _degree
    c, s = cos(along), sin(along)
    cc, sc = cos(crossing), sin(crossing)
    ct, st = cos(tilt), sin(tilt)
    near = (c * cc - s * sc * ct, c * sc + s * cc * ct, s * st)
    side = (-s * cc - c * sc * ct, -s * sc + c * cc * ct, c * st)
    return [[middle(x).value for x in way] for way in (near, side)]


def _on_ellipse(planet, angle):
    """Where a planet is, in sizes of its orbit, at an angle seen from the middle of the ellipse.

    Also how long it stays near there, next to the average (Kepler's equation).
    """
    e = planet.path.eccentricity
    c, s = cos(angle), sin(angle)
    return (c - e, sqrt(1 - e**2) * s), 1 - e * c


def _pull_on(planet):
    """The pull of the Sun and the planet with its moons: it sets the year."""
    return _sun.pull + planet.together


def place(planet, time):
    """Where a planet is, as seen from the Sun, and its velocity, if nothing else pulls on it.

    Both have three parts: towards the place of the Sun in the sky at the start of spring, a
    quarter turn on along the orbit of the Earth, and up from that orbit.

    Approximate: the pulls of the other planets add up. In a `sky` with five planets, after ten
    years the Earth is off by 0.2 parts in a thousand of its distance, Jupiter by 4, and Saturn
    by 14.
    """
    size, e = planet.path.half_length, planet.path.eccentricity

    # The mean pace around the orbit, by Kepler's third law, and how far round
    # it has gone.
    pace = sqrt(_pull_on(planet) / size**3)
    gone = middle((planet.longitude - planet.closest) * _degree + pace * time)
    angle = gone
    for _ in range(8):  # Newton's way to solve a = gone + e sin(a), which doubles the digits.
        angle = middle(angle - (angle - e * sin(angle) - gone) / (1 - e * cos(angle)))
    (x, y), stay = _on_ellipse(planet, angle)
    near, side = _ways(planet)

    # The velocity, from how fast the angle changes.
    u, v = -sin(angle) / stay, sqrt(1 - e**2) * cos(angle) / stay

    # Both into the three directions, scaled by the orbit.
    return tuple(
        tuple(middle(scale * (a * n + b * s)) for n, s in zip(near, side, strict=True))
        for scale, a, b in ((size, x, y), (size * pace, u, v))
    )


def sky(*names, tick=None):
    """A world with the Sun and the planets that are named, at noon on 1 January 2000.

    Each pulls on every other one. The clock ticks every four days unless told otherwise, which
    is enough for the Earth and what lies beyond it. Mercury needs half a day. The Sun starts at
    rest, and the planets then make it drift, so measure places from where it is.
    """
    # The Sun starts at rest, in the middle.
    still = (0 * quantity("1 m"),) * 3, (0 * quantity("1 m/s"),) * 3

    # Weighing each body by its own pull makes the gravitational constant 1.
    made = world(4 * _day if tick is None else tick).let(
        _moving.moves, _moving.pushes(_bodies.gravity(1))
    )
    made = made.add("sun", _moving.body(_sun.pull, *still))
    for name in names:
        if name not in planets:
            raise ChemError(f"there is no planet called {name!r}; use one of {', '.join(planets)}")
        one = planets[name]
        made = made.add(name, _moving.body(one.together, *place(one, 0 * _day)))
    return made


def apart(one, other):
    """The distance between two bodies of a world."""
    return sqrt(sum((a - b) ** 2 for a, b in zip(one.place, other.place, strict=True)))


def _spread(planet, count):
    """Places all along an orbit, in au, and the share of time that the planet is at each."""
    size = planet.path.half_length / quantity("1 au")
    near, side = _ways(planet)
    spread = []

    # Places at equal steps of the angle seen from the middle of the ellipse,
    # each weighed by how long the planet stays there.
    for k in range(count):
        (x, y), stay = _on_ellipse(planet, pi * (2 * k + 1) / count)
        x, y = middle(size * x).value, middle(size * y).value
        spot = [x * n + y * s for n, s in zip(near, side, strict=True)]
        spread.append((spot, middle(stay).value / count, x, y))
    return spread


def turned_by(planet, other, places=(16, 24)):
    """How fast the pull of another planet turns an orbit in its own plane, as an angle per time.

    Over centuries the other planet is everywhere along its orbit, so its mass is spread out there
    (Gauss). Newton's laws then say how its pull, at each place of the first planet, moves the
    closest point. `places` is how many are tried along each of the two orbits.

    Approximate: this is the steady part of the turning, to first order in the other mass. It is
    meant for planets that do not keep in step with each other.
    """
    if other == planet:
        raise ChemError("a planet does not turn its own orbit")
    if min(places) < 8:
        raise ChemError(f"it takes at least 8 places along each orbit, not {places}")
    size, e = planet.path.half_length, planet.path.eccentricity
    near, side = _ways(planet)

    # The other planet's mass, spread along its orbit as a ring.
    ring = _spread(other, places[1])
    total = exact(0)
    for spot, share, x, y in _spread(planet, places[0]):
        # The pull of the whole ring at this place, per pull of the planet.
        pull = [exact(0)] * 3
        for there, weight, _, _ in ring:
            away = [b - a for a, b in zip(spot, there, strict=True)]
            square = sum(d**2 for d in away)
            strength = weight / middle(square * sqrt(square)).value
            pull = [p + strength * d for p, d in zip(pull, away, strict=True)]

        # The pull along the two directions of the orbit, then outwards and
        # onwards.
        along_x, along_y = (
            sum(p * w for p, w in zip(pull, way, strict=True)) for way in (near, side)
        )
        distance = middle(sqrt(x**2 + y**2)).value
        c, s = x / distance, y / distance
        outwards, onwards = along_x * c + along_y * s, along_y * c - along_x * s

        # Gauss: how such a pull turns the closest point, averaged over time.
        width = size / quantity("1 au") * (1 - e**2)
        total += share * (onwards * (1 + distance / width) * s - outwards * c)

    # Then made into an angle per time.
    pace = sqrt(_pull_on(planet) / size**3)
    return middle(sqrt(1 - e**2) / (pace * size * e) * other.together * total / quantity("1 au^2"))


def _keplers_year(planet):
    """The year that Kepler's third law gives, from the size of the orbit."""
    return _orbits.two_body_period(
        planet.path.half_length, planet.path.eccentricity, _sun.pull, planet.together
    )


@theorem
def the_planets_keep_the_years_that_kepler_gives():
    """From the size of each orbit, to a part in a thousand. The other planets do the rest."""
    return all(abs(_keplers_year(one) / one.year - 1) < exact("0.001") for one in planets.values())


@theorem
def the_inner_planets_are_rock_and_the_outer_ones_are_not():
    """Rock weighs about 3 times as much as water, and more when it is squeezed or holds iron.

    So the rocky planets are heavier than that for their size, and the others lighter.
    """
    water = quantity("1 g/cm^3")
    inner = [density(planets[name]) for name in ("mercury", "venus", "earth", "mars")]
    outer = [density(planets[name]) for name in ("jupiter", "saturn", "uranus", "neptune")]
    return (
        all(one > 3 * water for one in inner)
        and all(one < 3 * water for one in outer)
        and density(planets["saturn"]) < water
    )


@theorem
def on_the_moon_a_hammer_falls_six_times_slower():
    """There, in 1971, David Scott of Apollo 15 dropped one together with a feather."""
    earth = surface_gravity(_orbits.earth)
    return exact("5.5") < earth / surface_gravity(moon) < exact("6.5")


@theorem
def four_moons_agree_on_what_jupiter_weighs():
    """Each gives it from the size of its orbit and its month. A spacecraft found the same."""
    # Kepler's third law gives the pull of Jupiter and the moon together. Taking
    # the moon off leaves Jupiter.
    found = [
        4 * pi**2 * one.half_length**3 / one.month**2 - one.pull
        for one in (io, europa, ganymede, callisto)
    ]
    return all(abs(one / _orbits.jupiter.pull - 1) < exact("0.002") for one in found)


@theorem
def the_sun_pulls_harder_on_the_moon_than_the_earth_does():
    """Twice as hard. The Moon circles the Sun, and the Earth only makes its path wave."""
    # The Sun's pull at 1 au, over the Earth's pull at the Moon's distance.
    by_sun = _sun.pull / quantity("1 au") ** 2
    return 2 < by_sun / (_orbits.earth.pull / moon.half_length**2) < exact("2.3")


# The Moon's anomalistic month, from one closest approach to the next, as Espenak (NASA GSFC) gives
# it, to its last digit.
moon_anomalistic_month = measured("27.55455(1) day", "espenak-moon-orbit")


@theorem
def at_first_order_the_moons_perigee_turns_half_as_fast_as_it_does():
    """The averaged tide of the Sun turns the Moon's perigee half as fast as it is seen to turn.

    For a round orbit in the outer plane, eta = h = 1, the closest point turns at omega' + Omega' =
    kappa (Phi_eta + Phi_h) = 6 kappa, with the slopes and the pace kappa of `three_body_secular`.
    With the Sun far heavier than the Earth and the Moon, 8 kappa / n is (n_sun / n)^2 to a part in
    300,000, so the turn per month is (3/4) m^2, with m the Moon's month over the sidereal year of
    `orbits` (NASA Earth Fact Sheet): 0.0042 of a turn. The perigee is seen to turn 1 - (month /
    anomalistic month) = 0.0084 of a turn each month, once in 8.85 years. The outer orbit is taken
    as round; the Earth's eccentricity would add 0.04 per cent. Nature disagrees with the first
    order by a factor of two, as Newton found and Clairaut explained in 1749: the Sun is not far
    enough for it. The next orders of m, which the library does not have, make up the rest.
    """
    month, year = moon.month, _orbits.earth_sidereal_year
    slopes = _secular.spin_slope(1, 1, 0) + _secular.node_slope(1, 1, 0)
    first_order = (month / year) ** 2 * slopes / 8
    seen = 1 - month / moon_anomalistic_month
    share = first_order / seen
    return slopes == 6 and exact("0.49") < share.least and share.most < exact("0.50")


@theorem
def three_moons_of_jupiter_keep_in_step():
    """Io goes around about four times while Europa goes twice and Ganymede once (Laplace).

    The pace of Io, less 3 times that of Europa, plus twice that of Ganymede, is nothing, to a part
    in a million. Callisto does not take part: put it in the place of any of the three, take any
    whole numbers up to 4 that add up to nothing, and at least 6% of the fastest pace is left.
    """

    def left(moons, numbers):
        """How much of the first pace is left when the paces times these numbers
        are added up.
        """
        paces = [n / one.month for n, one in zip(numbers, moons, strict=True)]
        return abs(sum(paces)) * moons[0].month

    # Every three whole numbers up to 4 that add up to nothing, but not 0, 0, 0.
    upto = range(-4, 5)
    numbers = [(a, b, -a - b) for a in upto for b in upto if a + b in upto and (a, b) != (0, 0)]
    with_callisto = [(io, europa, callisto), (io, ganymede, callisto), (europa, ganymede, callisto)]
    return left((io, europa, ganymede), (1, -3, 2)) < exact("1e-6") and all(
        left(moons, n) > exact("0.06") for moons in with_callisto for n in numbers
    )


@theorem
def those_three_moons_are_never_in_one_line():
    """The same sum, of their directions, always gives half a turn.

    If all three stood on one side of Jupiter, it would give nothing. The directions are those of
    noon on 1 January 2000, in degrees (https://ssd.jpl.nasa.gov/sats/elem/, JUP365): for each, how
    far the moon is past its closest point, that point past the crossing, and the crossing.
    """
    # The directions of Io, Europa, and Ganymede.
    first = exact("49.1") + exact("330.9") + 0
    second = exact("45.0") + exact("345.4") + exact("184.0")
    third = exact("198.3") + exact("324.8") + exact("58.5")
    return abs((first - 3 * second + 2 * third) % 360 - 180) < exact("0.5")


# The Sun, Earth, Mars, and Jupiter, followed once for the theorem below.
_followed = sky("earth", "mars", "jupiter")


@theorem
def mars_came_closest_in_august_2003():
    """Let the Sun, Earth, Mars, and Jupiter pull on each other for over three and a half years.

    Then Mars is 55.758 million km away at 9:46 on 27 August 2003, and further off both before and
    after (JPL Horizons). This comes out to a part in a thousand, and within three hours. Steps of
    a quarter as long change the time by 6 minutes and the distance by 110 km, so the steps are not
    what is left.
    """
    # The tick, and the time of the closest approach after the start of 2000.
    side, seen = 4 * _day, quantity("1333.907 day")

    # The step nearest to it, and one on each side.
    start = 333 * side
    before, at, after = (
        apart(now.earth, now.mars) ** 2
        for now in (_followed.after(start + k * side) for k in (-1, 0, 1))
    )

    # The square of the distance is nearly a parabola in time, and this is its lowest point.
    late = (before - after) / (before + after - 2 * at) / 2
    lowest = sqrt(at - (before - after) * late / 4)
    return (
        at < before
        and at < after
        and abs(lowest / quantity("55.758e6 km") - 1) < exact("0.001")
        and abs(start + late * side - seen) < quantity("3 h")
    )


@theorem
def alone_with_the_sun_a_planet_keeps_to_its_ellipse():
    """Followed for over a year, Mars is where `place` says, to a millionth of its distance."""
    # Mars with the Sun alone, against where `place` puts it.
    later = quantity("400 day")
    now = sky("mars").after(later)
    there, _ = place(planets["mars"], later)

    # Places are measured from the Sun, which drifts.
    off = [m - s - x for m, s, x in zip(now.mars.place, now.sun.place, there, strict=True)]
    return all(abs(x) < quantity("1e-6 au") for x in off)


@theorem
def jupiter_moves_the_sun_by_more_than_its_own_radius():
    """Both circle a point between them, and that point lies outside the Sun."""
    jupiter = planets["jupiter"]

    # The point that both circle lies this far from the Sun's middle.
    away = jupiter.path.half_length * jupiter.together / _pull_on(jupiter)
    return 1 < away / _sun.radius < exact("1.1")


@theorem
def newton_leaves_42_arcseconds_of_mercury_unexplained():
    """Two centuries of sightings gave 574.1(6) arcseconds per century, and planets give 532.

    The sightings are from Clemence (Rev. Mod. Phys. 19, 361, 1947): 5599.74(41) as seen from here,
    of which 5025.645(500) come from the slow turning of the Earth's axis. No relativity went into
    either number. Half of the 532 is from Venus. Curved spacetime gives 43 more, which is 1.7
    standard errors from what is left. Some later authors think that those errors are too small.

    Spacecraft know the total far better, as 575.3100(15) (Park et al., AJ 153, 121, 2017). But that
    is a sum which has Einstein's 42.98 in it already, so it cannot show that something is missing.
    """
    mercury = planets["mercury"]

    # How fast each other planet turns Mercury's orbit, in arcseconds per
    # century.
    by = {
        name: turned_by(mercury, other) * _century / _arcsecond
        for name, other in planets.items()
        if name != "mercury"
    }
    clemence = "clemence-1947"

    # What is seen, less the turning of the Earth's axis, less what the planets
    # do.
    turn = measured("5599.74(41)", clemence) - measured("5025.645(500)", clemence)
    left = turn - sum(by.values())

    # What curved spacetime adds, per century.
    einstein = _curved.turn_per_orbit(_sun.pull, mercury.path) * _century / mercury.year
    return (
        max(by, key=lambda name: by[name].value) == "venus"
        and left > 35
        and agrees(left, einstein / _arcsecond, within=3)
    )


@theorem
def there_is_no_planet_x():
    """A planet that does not exist, such as Vulcan, is refused."""
    try:
        sky("vulcan")
    except ChemError:
        return True
    return False


# --- Sunlight on grains of dust -------------------------------------------------------------


def light_over_gravity(size, density, star=_sun, efficiency=1):
    """The push of a star's light on a round grain over the pull of the star on it, beta.

    The light pressure on the grain's cross section pi s^2, times the share `efficiency` (Q_pr) of
    the momentum that it takes, over the pull on its mass 4/3 pi s^3 rho: 3 L Q_pr / (16 pi G M c
    rho s) (Burns, Lamy and Soter, equation 19). Both fall as one over the distance squared, so
    any distance gives the same ratio."""
    if not (size > 0 * size and density > 0 * density):
        raise ChemError("a grain has a size and a density above zero")
    distance = quantity("1 au")
    push = _em.light_pressure(star.brightness / (4 * pi * distance**2)) * efficiency * pi * size**2
    pull = star.pull * exact("4/3") * pi * size**3 * density / distance**2
    return push / pull


def _drift(slowing, half_length, eccentricity):
    """da/dt = -k (2 + 3 e^2) / (a (1 - e^2)^(3/2)), with k = beta G M / c (equation 47)."""
    return (
        -slowing
        * (2 + 3 * eccentricity**2)
        / (half_length * (1 - eccentricity**2) * sqrt(1 - eccentricity**2))
    )


def _rounding(slowing, half_length, eccentricity):
    """de/dt = -(5/2) k e / (a^2 (1 - e^2)^(1/2)), with k = beta G M / c (equation 48)."""
    return -exact("5/2") * slowing * eccentricity / (half_length**2 * sqrt(1 - eccentricity**2))


def drift_rate(beta, half_length, pull=_sun.pull, eccentricity=0):
    """How fast the half length of a grain's orbit shrinks under the drag of the light, averaged
    over an orbit. Burns, Lamy and Soter write the eta Q_pr of their equation 47 for beta G M / c;
    the two are the same, as both are 3 L Q_pr / (16 pi rho s c^2)."""
    return _drift(beta * pull / _c, half_length, eccentricity)


def rounding_rate(beta, half_length, eccentricity, pull=_sun.pull):
    """How fast the eccentricity of a grain's orbit falls under the drag, averaged over an orbit."""
    return _rounding(beta * pull / _c, half_length, eccentricity)


def spiral_time(beta, half_length, pull=_sun.pull):
    """How long a grain on a circle takes to fall into the star: c a^2 / (4 beta G M).

    On a circle a times da/dt is -2 beta G M / c, the same all the way in, so a^2 falls at a steady
    rate (equation 50)."""
    return _c * half_length**2 / (4 * beta * pull)


def _released_energy(beta, pull, half_length, eccentricity):
    """The energy per mass of a grain made at the closest point of an orbit of a body that only
    gravity holds, once the light pushes on it: v^2 / 2 - (1 - beta) G M / r (equations 21 and
    22)."""
    near = half_length * (1 - eccentricity)
    speed2 = pull / half_length * (1 + eccentricity) / (1 - eccentricity)
    return speed2 / 2 - (1 - beta) * pull / near


def _a_slow_bound_grain(rate, beta, half_length, pull):
    """Light pushes less than gravity pulls (beta from 0 below 1), and the orbit is slow: G M / a
    is below a ten thousandth of c^2, so the grain goes below a hundredth of the speed of light.

    The drag is the first term in v / c. At beta of 1 or more, light pushes at least as hard as
    gravity pulls, so there is no orbit to shrink: the grain moves off in a line or away."""
    return (
        beta >= 0
        and beta < 1
        and half_length > 0 * half_length
        and pull > 0 * pull
        and pull * 10**4 < half_length * _c**2
    )


@law(when=_a_slow_bound_grain, source=_BURNS)
def poynting_robertson_drag(rate, beta, half_length, pull):
    """A grain on a circle in a star's light drifts in at da/dt = -2 beta G M / (c a).

    In the grain's frame the light comes a little from ahead, by v / c, so its push has a part
    against the motion, beta G M v / (c r^2). That takes angular momentum and the orbit shrinks."""
    return agrees(rate, drift_rate(beta, half_length, pull))


@theorem
def sunlight_pushes_a_grain_by_5_7e_5_over_its_density_times_its_size():
    """For the Sun, beta rho s is 5.7e-5 g/cm^2 with all the light taken, as Burns, Lamy and Soter
    give (equation 19), to the 1% of its two digits, and their eta rho s is 2.53e11 g/s (equation
    49), to 1% too. So a grain of 1 g/cm^3 that leaves a body on a circle is blown out if it is
    smaller than between 1.1 and 1.2 micrometres, where beta is a half."""
    grain = quantity("1 g/cm^3")
    size = quantity("1 um")
    product = light_over_gravity(size, grain) * size * grain
    eta = light_over_gravity(size, grain) * _sun.pull / _c * size * grain
    blown = (
        light_over_gravity(quantity("1.1 um"), grain),
        light_over_gravity(quantity("1.2 um"), grain),
    )
    return (
        abs(product / quantity("5.7e-5 g/cm^2") - 1) < exact("0.01")
        and abs(eta / quantity("2.53e11 g/s") - 1) < exact("0.01")
        and blown[0] > exact("1/2") > blown[1]
    )


@theorem
def from_the_earth_a_grain_falls_into_the_sun_in_400_years_over_beta():
    """c a^2 / (4 beta G M) is 400 years over beta at 1 au (equation 50), to the 1% of 400; and
    7.0e6 rho s R^2 years, to the 1% of 7.0, which is the same with beta from the theorem above."""
    years = spiral_time(1, quantity("1 au"))
    grain = quantity("1 g/cm^3")
    size = quantity("1 um")
    small = spiral_time(light_over_gravity(size, grain), quantity("1 au"))
    return abs(years / quantity("400 yr") - 1) < exact("0.01") and abs(
        small / (quantity("7.0e6 yr") * middle(size * grain / quantity("1 g/cm^2"))) - 1
    ) < exact("0.01")


@theorem
def the_square_of_the_orbit_shrinks_at_a_steady_rate():
    """For every k = beta G M / c and every half length a, 2 a da/dt is -4 k on a circle, so a^2
    falls to zero in a^2 / (4 k), which is `spiral_time`."""
    slowing, half_length = unknown("k", "m^2/s", above=0), unknown("a", "m", above=0)
    with given(
        example=[slowing == quantity("1 m^2/s"), half_length == quantity("1 m")],
    ):
        return show(2 * half_length * _drift(slowing, half_length, 0) == -4 * slowing)


@theorem
def a_grain_made_at_the_closest_point_escapes_once_beta_is_half_of_one_less_e():
    """A grain shed by a comet at its closest point keeps the comet's speed. Its energy is zero
    when beta is (1 - e) / 2 (equation 23): a half for a body on a circle, and less the more
    stretched the orbit. Below that it stays bound."""
    e, half_length = unknown("e", above=0), unknown("a", "m", above=0)
    pull = unknown("GM", "m^3/s^2", above=0)
    with given(
        e < 1,
        example=[
            e == exact("1/2"),
            half_length == quantity("1 m"),
            pull == quantity("1 m^3/s^2"),
        ],
    ):
        at_edge = show(
            _released_energy((1 - e) / 2, pull, half_length, e) == 0 * pull / half_length
        )
    au = quantity("1 au")
    none = quantity("0 m^2/s^2")
    bound = _released_energy(exact("0.4"), _sun.pull, au, 0) < none
    free = _released_energy(exact("0.6"), _sun.pull, au, 0) > none
    return at_edge and bound and free


@theorem
def the_drag_rounds_an_orbit_while_it_shrinks_it():
    """On a nearly round orbit the eccentricity falls by 5/4 of the share by which the half length
    does, as Burns, Lamy and Soter say after equation 50: (de/dt / e) over (da/dt / a) is 5 (1 -
    e^2) / (2 (2 + 3 e^2)). At e of a half it is 15/22, and the drift is faster than on a circle."""
    slowing, half_length = quantity("1 m^2/s"), quantity("1 au")

    def share(e):
        return (_rounding(slowing, half_length, e) / e) / (
            _drift(slowing, half_length, e) / half_length
        )

    round_ = share(exact("1e-6"))
    stretched = share(exact("1/2"))
    return (
        abs(round_ - exact("5/4")) < exact("1e-9")
        and abs(stretched - exact("15/22")) < exact("1e-9")
        and drift_rate(exact("0.1"), half_length, eccentricity=exact("1/2"))
        < drift_rate(exact("0.1"), half_length)
    )


@theorem
def the_drag_holds_for_a_bound_grain_and_not_for_one_that_light_outpushes():
    """A grain with beta of a tenth at 1 au drifts in by the law. One with beta of 1 is refused:
    light then pushes as hard as gravity pulls, there is no orbit, and the grain coasts in a
    line."""
    au = quantity("1 au")
    rate = drift_rate(exact("0.1"), au)
    return (
        poynting_robertson_drag.applies(rate, exact("0.1"), au, _sun.pull)
        and poynting_robertson_drag(rate, exact("0.1"), au, _sun.pull)
        and not poynting_robertson_drag.applies(rate, 1, au, _sun.pull)
    )
