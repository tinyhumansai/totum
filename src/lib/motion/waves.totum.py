"""Waves that carry a disturbance and no matter: on a string, in a gas, and on water.

A wave moves at a speed that the medium fixes. For a string it is set by tension and weight, for
sound in a gas by how fast the molecules fly and how stiffly they spring back, and for water waves
by gravity and depth. The two formulas for strings and gas are held against a chain of beads and
a tube of gas cells that follow Newton's second law, and the speed of sound is held against
measurements. The wave equation gives the nondispersive relation. Surface gravity waves
use their own depth-dependent relation. Interface coefficients, sound intensity, and the
Doppler shift are here too.
"""

use("sources")

# Other programs of the library that this one builds on: the constants of
# nature, the density and surface tension of water, springs, and the speeds of
# molecules in a gas.
_constants = use("constants")
_counting = use("counting")
_fluids = use("fluids")
_euler = use("compressible_flow")
_oscillations = use("oscillations")
_surfaces = use("surfaces")
_statistical = use("statistical_mechanics")

# The gas constant, R: Avogadro's number times Boltzmann's constant.
_R = _constants.gas_constant

# One, give or take 1e-45. Exact fractions grow at every step, and a tiny error stops that.
_ROUND = Quantity.bounded(exact(1), pi.dimension, exact("1e-45"))


def _above_zero(name, value):
    """Refuse a number that is not above zero, and say which one it was."""
    if not value > 0 * value:
        raise ChemError(f"the {name} must be above zero: it is {value}")


_WAVE_SOURCE = (
    "MIT Hydrodynamics, Linear Wave Theory, "
    "https://web.mit.edu/fluids-modules/waves/www/material/chap-2.pdf"
)
_tt = unknown("wave_tt", "s^-2")
_xx = unknown("wave_xx", "m^-2")
_c = unknown("wave_speed", "m/s")
_k = unknown("wave_number", "m^-1")
_omega = unknown("angular_frequency", "Hz")


def _positive_wave_speed(tt, xx, speed):
    """The wave speed is positive."""
    return speed > 0


@law(when=_positive_wave_speed, over=(_tt, _xx, _c), source=_WAVE_SOURCE, agreement=True)
def wave_equation(tt, xx, speed):
    """The time curvature of a dimensionless field is c² times its space curvature.

    This is the homogeneous one-dimensional wave equation for a linear medium with constant
    speed. Divide a field with units by a constant reference amplitude before taking derivatives.
    """
    return tt, speed**2 * xx


def _forward_mode(omega, wavenumber, speed):
    """Angular frequency, wavenumber and wave speed are positive."""
    return omega > 0, wavenumber > 0, speed > 0


@law(
    when=_forward_mode,
    over=(_omega, _k, _c),
    from_=[(wave_equation, (-(_omega**2), -(_k**2), _c))],
    example=[_omega == quantity("6 Hz"), _k == quantity("2 m^-1"), _c == quantity("3 m/s")],
    agreement=True,
)
def linear_dispersion(omega, wavenumber, speed):
    """A right-moving harmonic mode of the wave equation has omega² = c² k².

    Substitute a plane wave of unit amplitude and evaluate at a crest, where its second
    derivatives are minus omega squared and minus k squared. The range selects omega = c k.
    """
    return omega**2, (speed * wavenumber) ** 2


@law(
    when=_forward_mode,
    over=(_omega, _k, _c),
    from_=[linear_dispersion],
    example=[_omega == quantity("6 Hz"), _k == quantity("2 m^-1"), _c == quantity("3 m/s")],
    agreement=True,
)
def linear_phase_velocity(omega, wavenumber, speed):
    """The positive branch of the dispersion relation has phase speed c."""
    return omega, speed * wavenumber


def d_alembert(right, left, speed, place, time):
    """Superpose two twice-differentiable profiles on the infinite line.

    Evaluate the right-going profile at x - c t and the left-going one at x + c t.
    Two applications of the chain rule multiply each profile's second derivative by c²
    for the time derivative and by 1 for the space derivative. Certifying this for
    arbitrary callable profiles and proving completeness await #321.
    """
    _above_zero("wave speed", speed)
    return right(place - speed * time) + left(place + speed * time)


def phase_velocity(omega, wavenumber):
    """Return omega/k for a positive angular wavenumber, from constant phase k x - omega t."""
    _above_zero("wavenumber", wavenumber)
    return omega / wavenumber


def group_velocity(omega, wavenumber):
    """Differentiate a symbolic dispersion branch with respect to its wavenumber unknown.

    The slope of a differentiable branch is the envelope speed in the narrow-band limit.
    A certificate of the wave-packet limit awaits #321. The derivative uses partial (#292).
    """
    return partial(omega, wavenumber)


@theorem
def a_plane_wave_has_the_wave_equation_residual():
    """The residual factors into the dispersion mismatch and the plane wave itself."""
    x, t = unknown("wave_place", "m"), unknown("wave_time", "s")
    field = cos(_k * x - _omega * t)
    return show(
        partial(partial(field, t), t) - _c**2 * partial(partial(field, x), x)
        == (_c**2 * _k**2 - _omega**2) * field
    )


def _standing_frequency(speed, wavelength):
    """Cycles per time from omega = c k and k = 2 pi / wavelength."""
    return speed / wavelength


def _harmonic_frequency(lowest, mode):
    """For constant phase speed, multiplying the wavenumber multiplies the frequency."""
    return mode * lowest


def _string_speed(tension, density):
    """The string's tension supplies the restoring term and its line density supplies inertia."""
    return sqrt(tension / density)


_INTERFACE_SOURCE = (
    "George, Ketcheson and LeVeque, Shoaling on Steep Continental Slopes, "
    "https://arxiv.org/abs/1901.04148, equations 1.5 and 1.6, and Demanet, Wave Equations, "
    "https://math.mit.edu/icg/resources/teaching/18.325-fall2012/notes325-oct1.pdf, section 1.4"
)
_y, _r, _transmitted = (unknown(name) for name in ("admittance_ratio", "reflected", "transmitted"))


def _positive_admittance_ratio(ratio, *amplitudes):
    """The ratio of transmitted-side to incident-side admittance is positive."""
    return ratio > 0


@law(when=_positive_admittance_ratio, over=(_y, _r, _transmitted), source=_INTERFACE_SOURCE)
def interface_field_continuity(ratio, reflected, transmitted):
    """At a lossless normal interface the incident and reflected fields add to the transmitted one.

    The amplitude ratios are relative to the incident amplitude. The field is string transverse
    velocity, sound pressure, or shallow-water elevation, according to the interface.
    """
    return 1 + reflected == transmitted


@law(when=_positive_admittance_ratio, over=(_y, _r, _transmitted), source=_INTERFACE_SOURCE)
def interface_flux_continuity(ratio, reflected, transmitted):
    """The conjugate field is continuous, with opposite sign for the reflected wave.

    The admittance is the positive multiplier from the primary field to its conjugate for a
    forward wave. These balances assume a stationary interface and propagating linear modes.
    """
    return 1 - reflected == ratio * transmitted


@law(
    when=_positive_admittance_ratio,
    over=(_y, _r),
    from_=[
        (interface_field_continuity, (_y, _r, _transmitted)),
        (interface_flux_continuity, (_y, _r, _transmitted)),
    ],
    context=(_transmitted,),
    example=[_y == 1, _r == 0, _transmitted == 1],
    agreement=True,
)
def interface_reflection(ratio, reflected):
    """The reflected amplitude is (1 - ratio)/(1 + ratio), from continuity of both fields."""
    return (1 + ratio) * reflected, 1 - ratio


@law(
    when=_positive_admittance_ratio,
    over=(_y, _transmitted),
    from_=[
        (interface_field_continuity, (_y, _r, _transmitted)),
        (interface_flux_continuity, (_y, _r, _transmitted)),
    ],
    context=(_r,),
    example=[_y == 1, _r == 0, _transmitted == 1],
    agreement=True,
)
def interface_transmission(ratio, transmitted):
    """The transmitted amplitude is 2/(1 + ratio), from continuity of both fields."""
    return (1 + ratio) * transmitted, 2


def interface_coefficients(incident, other):
    """Return reflected and transmitted amplitudes, then reflected and transmitted power shares.

    Use positive conjugate-field multipliers in the same units on both sides. Power is
    proportional to the multiplier times amplitude squared. For transverse string velocity use
    string impedance. For sound pressure use reciprocal acoustic impedance. For surface height at
    an equal-width shallow-water depth step use sqrt(g depth), since discharge per width on
    each side is wave speed times elevation.
    """
    _above_zero("incident admittance", incident)
    _above_zero("transmitted admittance", other)
    reflected = (incident - other) / (incident + other)
    transmitted = 2 * incident / (incident + other)
    return reflected, transmitted, reflected**2, (other / incident) * transmitted**2


@theorem
def lossless_interface_conserves_power():
    """Cross-multiply the power shares by the squared sum of the admittances."""
    return show((1 - _y) ** 2 + 4 * _y == (1 + _y) ** 2)


def string_impedance(tension, density):
    """For a taut string the transverse force per transverse velocity is mass per length times c."""
    _above_zero("tension", tension)
    _above_zero("line density", density)
    return density * _string_speed(tension, density)


def sound_impedance(density, speed):
    """For a progressive plane sound wave the pressure per particle velocity is rho c.

    Density and sound speed are positive. The acoustic linearization from Euler awaits #321,
    as does the sound-speed derivation in compressible_flow.
    """
    _above_zero("density", density)
    _above_zero("sound speed", speed)
    return density * speed


_intensity = unknown("sound_intensity", "W/m^2")
_rms_pressure = unknown("rms_pressure", "Pa")
_impedance = unknown("acoustic_impedance", "Pa s/m")
_particle_speed = unknown("rms_particle_speed", "m/s")
_SOUND_SOURCE = (
    "OpenStax University Physics, Sound Intensity, "
    "https://openstax.org/books/university-physics-volume-1/pages/17-3-sound-intensity"
)


def _positive_acoustic_impedance(pressure, impedance, particle_speed):
    """The characteristic impedance is positive."""
    return impedance > 0


@law(
    when=_positive_acoustic_impedance,
    over=(_rms_pressure, _impedance, _particle_speed),
    source=_SOUND_SOURCE,
    agreement=True,
)
def progressive_pressure(pressure, impedance, particle_speed):
    """RMS pressure and particle speed are proportional in a progressive plane sound wave.

    The proportionality is the real characteristic impedance rho c. The field derivation
    by linearizing Euler awaits #321.
    """
    return pressure, impedance * particle_speed


def _nonnegative_rms(intensity, pressure, particle_speed):
    """The RMS pressure and RMS particle speed are nonnegative."""
    return pressure >= 0, particle_speed >= 0


@law(
    when=_nonnegative_rms,
    over=(_intensity, _rms_pressure, _particle_speed),
    source=_SOUND_SOURCE,
    agreement=True,
)
def acoustic_power_flux(intensity, pressure, particle_speed):
    """Mean power per area is the product of the two RMS amplitudes for in-phase waves.

    The instantaneous flux is pressure times particle velocity. The two are proportional
    in a progressive wave, so their mean product is the product of their RMS amplitudes.
    A certificate for the averaging step awaits #321.
    """
    return intensity, pressure * particle_speed


def _positive_sound_impedance(intensity, rms_pressure, impedance):
    """The acoustic impedance is positive and the RMS pressure is nonnegative."""
    return impedance > 0, rms_pressure >= 0


@law(
    when=_positive_sound_impedance,
    over=(_intensity, _rms_pressure, _impedance),
    context=(_particle_speed,),
    assuming=lambda intensity, pressure, impedance, particle_speed: particle_speed >= 0,
    from_=[
        (progressive_pressure, (_rms_pressure, _impedance, _particle_speed)),
        (acoustic_power_flux, (_intensity, _rms_pressure, _particle_speed)),
    ],
    example=[
        _intensity == quantity("6 W/m^2"),
        _rms_pressure == quantity("6 Pa"),
        _impedance == quantity("6 Pa s/m"),
        _particle_speed == quantity("1 m/s"),
    ],
    agreement=True,
)
def sound_intensity(intensity, rms_pressure, impedance):
    """Mean intensity of a progressive plane wave is RMS pressure squared over impedance."""
    return intensity * impedance, rms_pressure**2


def sound_level(intensity):
    """Return the intensity level in dB relative to 10⁻¹² W/m² (OpenStax, Sound Intensity)."""
    _above_zero("sound intensity", intensity)
    return decibels(intensity / quantity("1e-12 W/m^2"))


def _quarter_swing(accelerations, shape, size, step):
    """Release a pattern of displacements from rest, and time its way to zero by leapfrog steps.

    `accelerations(y)` gives the acceleration of each point. The time is when the pattern, summed
    over the points, first passes zero, which is a quarter of its period.
    """
    # Start from rest on the given shape, each place carrying the tiny bound of
    # `_ROUND`.
    y = [size * s * _ROUND for s in shape]
    rate = accelerations(y)
    speed = [a * 0 * step for a in rate]

    # How far the pattern is along its own shape. It falls to zero after a
    # quarter swing.
    along = lambda values: sum(v * s for v, s in zip(values, shape, strict=True))  # noqa: E731
    passed = 0
    while True:
        # Leapfrog: half a step of speed, a whole step of place, then the other
        # half step of speed.
        speed = [v + a * step / 2 for v, a in zip(speed, rate, strict=True)]
        y = [x + v * step for x, v in zip(y, speed, strict=True)]
        rate = accelerations(y)
        speed = [v + a * step / 2 for v, a in zip(speed, rate, strict=True)]
        passed += 1

        # Once past zero, go back along the last step in a straight line, to
        # where it crossed.
        here = along(y)
        if here < 0 * here:
            return passed * step - here / along(speed)


def _let_a_string_of_beads_swing(tension, density, length, mode, count=24):
    """Hang `count` equal beads (24 unless said) on a thread, pull them into a wave, let go.

    Each bead is pulled by the tension toward the line through its two neighbours. The time for the
    pattern to pass through zero is a quarter of its period; the answer is its frequency.
    """
    # Each bead carries the mass of one gap of string, and starts on the wave of
    # this mode.
    gap = length / (count + 1)
    bead = density * gap
    shape = [sin(pi * i * mode / (count + 1)) for i in range(1, count + 1)]

    def pull(y):
        """The acceleration of each bead: tension over its mass times its gap,
        times how far its two neighbours pull it off their line. The ends of the
        thread are held still.
        """
        padded = [0 * y[0], *y, 0 * y[0]]
        return [
            tension / (bead * gap) * (padded[i - 1] - 2 * padded[i] + padded[i + 1])
            for i in range(1, count + 1)
        ]

    # A step much shorter than the swing of one bead, so that the leapfrog stays
    # accurate. The wave starts small, a hundredth of a gap; four quarter swings
    # make a period.
    step = sqrt(bead * gap / tension) / 10
    return 1 / (4 * _quarter_swing(pull, shape, gap / 100, step))


def _few_modes(tension, density, length, mode):
    """The mode is a whole number from 1 to 3, so each wave spans many of the 24 beads."""
    return (
        1 <= mode <= 3 and tension > 0 * tension and density > 0 * density and length > 0 * length
    )


# The formula stands in for the beads, and must match them to 1% on two strings.
@reduction(
    of=_let_a_string_of_beads_swing,
    when=_few_modes,
    tried=[
        (quantity("100 N"), quantity("5 g/m"), quantity("65 cm"), 1),
        (quantity("40 N"), quantity("2 g/m"), quantity("1 m"), 3),
    ],
    within=exact("0.01"),
)
def string_frequency(tension, density, length, mode):
    """A string held at both ends rings at whole-number multiples of its lowest note.

    The wave speed is the square root of tension over mass per length, and the mode fits half
    wavelengths on the string: f = mode * v / (2 length). Approximate: a real string is not
    beads, and a stiff string is a little sharp at high modes. Deriving the wave
    coefficient by passing from discrete bead dynamics to the continuum awaits #321.
    """
    _counting.no_truth_values(mode=mode)
    return _harmonic_frequency(
        _standing_frequency(_string_speed(tension, density), 2 * length), mode
    )


def _let_gas_cells_swing(ratio, molar_mass, temperature):
    """Cut a 1 m tube of gas, closed at both ends, into 16 cells, and let it slosh once.

    Each cell is squeezed as pV^ratio = constant, and the difference in pressure on the two sides
    of a wall between cells moves it. The returned speed is twice the length over the period.
    """
    # A tube of 1 m at one atmosphere, cut into 16 cells. The 15 walls between
    # them move.
    cells, tube, pressure = 16, quantity("1 m"), quantity("1 atm")
    width = tube / cells

    # The ideal gas gives the density, p M / (R T), and so the mass of the gas
    # in one cell.
    weight = pressure * molar_mass / (_R * temperature) * width  # per unit of area

    # The walls start on the lowest wave of a closed tube: half a wavelength
    # along it.
    shape = [sin(pi * i / cells) for i in range(1, cells)]

    def push(y):
        """The acceleration of each wall: the pressure behind it less the
        pressure ahead, over the mass of one cell. The ends of the tube stay
        put.
        """
        padded = [0 * y[0], *y, 0 * y[0]]

        # Each cell's width now over its width at rest. It is squeezed too fast
        # for heat to flow, so p V^ratio stays the same, and that gives its new
        # pressure.
        squeeze = [(width + padded[i + 1] - padded[i]) / width for i in range(cells)]
        force = [pressure * exp(-ratio * log(s)) for s in squeeze]
        return [(force[i - 1] - force[i]) / weight for i in range(1, cells)]

    # A step much shorter than the time sound takes to cross one cell. Sound
    # crosses the tube and back in one period, so its speed is twice the length
    # over the period.
    step = sqrt(weight * width / pressure) / 10
    return tube / (2 * _quarter_swing(push, shape, width / 1000, step))


def _a_gas(ratio, molar_mass, temperature):
    """The heat ratio is above 1, and the molar mass and the temperature are above zero."""
    return ratio > 1 and molar_mass > 0 * molar_mass and temperature > 0 * temperature


# The formula stands in for the gas cells, and must match them to 0.5%: for air
# at freezing, and for helium, a gas of single atoms, at 300 K.
@reduction(
    of=_let_gas_cells_swing,
    when=_a_gas,
    tried=[
        (exact("7/5"), quantity("28.96546 g/mol"), quantity("273.15 K")),
        (exact("5/3"), quantity("4.0026 g/mol"), quantity("300 K")),
    ],
    within=exact("0.005"),
)
def sound_speed(ratio, molar_mass, temperature):
    """Sound in an ideal gas goes at the square root of ratio * R * T / molar mass (Laplace).

    The ratio is the heat capacity at constant pressure over that at constant volume: 5/3 for
    atoms, 7/5 for two-atom molecules at room temperature, and never below 1, as a gas that is
    heated at constant pressure takes in more than one at constant volume. It holds for sound of
    small amplitude, whose squeezing is too quick for heat to flow out of it.

    It is exact for an ideal gas, which is what the raw cells are, and a real gas departs from it
    as it gets dense or close to condensing. With the ratio taken from NIST, nitrogen at 300 K is
    0.02% off at 0.1 MPa and 0.16% off at 1.1 MPa, and carbon dioxide is 0.5% off at 0.1 MPa and
    6% off at 1.1 MPa. The range keeps only what makes sense at all. How far the gas is dense
    enough to depart from the formula is not in it, because it depends on the gas, through its
    virial coefficients, which are not an argument here.
    """
    return _euler.ideal_gas_sound_speed(ratio, _R * temperature / molar_mass)


def liquid_sound_speed(bulk_modulus, density):
    """Sound in a liquid goes at the square root of its stiffness over its density.

    Use the adiabatic bulk modulus. The isothermal one is smaller by the heat capacity ratio.
    Linearized mass and momentum balance give the wave equation with c² = bulk modulus / density.
    A certificate of that linearization awaits #321.
    """
    _above_zero("bulk modulus", bulk_modulus)
    _above_zero("density", density)
    return sqrt(bulk_modulus / density)


def _lower_than_sound(heard, frequency, sound, source, listener):
    """The source is slower than sound, and the listener does not run away faster than sound."""
    return sound > 0 * sound and frequency > 0 * frequency and source < sound and listener > -sound


@law(when=_lower_than_sound)
def doppler(heard, frequency, sound, source, listener):
    """Sound is higher when a source comes toward us, or we go toward it, in still air.

    Speeds toward each other are above zero. The ratio is (sound + listener) / (sound - source).
    Unlike light, it depends on who moves relative to the air. It holds for a source slower than
    sound and a listener not running away faster than sound; at the speed of sound the formula has
    no answer, and above it the waves pile into a cone (see `mach_cone`).
    """
    return agrees(heard, frequency * (sound + listener) / (sound - source))


def _follow_the_crests(frequency, sound, source, listener):
    """Send a crest every 1/frequency from a source that moves, and time when each reaches us.

    Each crest leaves from where the source is then, and runs on at the speed of sound through
    still air. The listener moves toward the source. The frequency heard is crests counted
    over the time between the first and the hundredth to arrive. This is the crest times worked
    out by algebra, not a simulation, and it is a derivation of the law and not a test of nature.
    """
    # The listener starts a thousand wavelengths away.
    far = 1000 * sound / frequency
    arrivals = []
    for k in (0, 100):
        # Crest k leaves at time k / f from where the source then is, and runs
        # to meet the listener.
        left = k / frequency
        met = (far - source * left + sound * left) / (sound + listener)
        arrivals.append(met)

    # A hundred periods of the source arrive in this time.
    return 100 / (arrivals[1] - arrivals[0])


def _faster_than_sound(angle, source, sound):
    """The source moves faster than sound, which is above zero."""
    return sound > 0 * sound and source > sound


@law(when=_faster_than_sound)
def mach_cone(angle, source, sound):
    """A source faster than sound trails a cone of waves whose half angle has sine sound / speed."""
    return agrees(sin(angle), sound / source)


def _a_whole_mode(frequency, lowest, mode):
    """The mode is a whole number from 1 up, and the lowest note is above zero."""
    return mode >= 1 and mode % 1 == 0 and lowest > 0 * lowest


@law(when=_a_whole_mode)
def harmonic(frequency, lowest, mode):
    """The overtones of a string or an ideal open pipe are whole multiples of its lowest note.

    The boundary nodes fit an integer number of half wavelengths. With omega = c k the
    frequency scales by the same integer. Certifying the standing-mode boundary problem
    awaits #321."""
    _counting.no_truth_values(mode=mode)
    return agrees(frequency, _harmonic_frequency(lowest, mode))


@law(when=_a_whole_mode)
def closed_pipe_harmonic(frequency, lowest, mode):
    """An ideal pipe closed at one end has only odd multiples of its lowest note.

    A pressure node at the open end and antinode at the closed end fit odd quarter
    wavelengths. Certifying this boundary problem awaits #321."""
    _counting.no_truth_values(mode=mode)
    return mode % 2 == 1 and harmonic(frequency, lowest, mode)


@law(
    always=(
        "The envelope of two tones has a beat frequency equal to the absolute difference of "
        "their frequencies."
    )
)
def beats(beat, first, second):
    """Two close notes together swell and fade at the difference of their frequencies."""
    return beat == abs(first - second)


# The shortest wave for the gravity formulas: surface tension adds 0.23% to its
# speed, and more to shorter ones (see `water_wave_speed`).
_SHORTEST_WAVE = quantity("25 cm")


def _gravity_waves(wavelength, depth, gravity):
    """The wavelength is at least 25 cm, and the depth and gravity are above zero."""
    return wavelength >= _SHORTEST_WAVE and depth > 0 * depth and gravity > 0 * gravity


def _thin(speed, wavelength, depth, gravity):
    """The water is under a twentieth of a wavelength deep, and the waves are 25 cm or longer."""
    return _gravity_waves(wavelength, depth, gravity) and depth * 20 < wavelength


def _thick(speed, wavelength, depth, gravity):
    """The water is deeper than half a wavelength, and the waves are 25 cm or longer."""
    return _gravity_waves(wavelength, depth, gravity) and depth * 2 > wavelength


def _water_depth_factor(kh):
    """Evaluate tanh(k h) using a decaying exponential for positive k h."""
    decay = exp(-2 * kh)
    return (1 - decay) / (1 + decay)


def _positive_water_parameters(omega, wavenumber, depth, gravity):
    """Angular frequency, wavenumber, depth and gravity are positive."""
    return (
        omega > 0 * omega
        and wavenumber > 0 * wavenumber
        and depth > 0 * depth
        and gravity > 0 * gravity
    )


@law(when=_positive_water_parameters, source=_WAVE_SOURCE)
def water_dispersion_relation(omega, wavenumber, depth, gravity):
    """The positive frequency is sqrt(g k tanh(k h)) for small surface gravity waves.

    Assume uniform depth, still water, and negligible surface tension. Deriving the
    eigenmode from the free-surface and bed boundary conditions awaits #321.
    """
    return agrees(omega, water_dispersion(wavenumber, depth, gravity))


def water_dispersion(wavenumber, depth, gravity):
    """Angular frequency sqrt(g k tanh(k h)) for linear surface gravity waves.

    Positive wavenumber, depth and gravity, uniform depth, small amplitude, no current or
    surface tension. The finite-depth free-surface and bed derivation awaits #321.
    """
    _above_zero("wavenumber", wavenumber)
    _above_zero("depth", depth)
    _above_zero("gravity", gravity)
    return sqrt(gravity * wavenumber * _water_depth_factor(wavenumber * depth))


def water_wave_speed(wavelength, depth, gravity):
    """The phase speed of a linear surface gravity wave of wavelength L.

    Surface tension increases the model speed by 0.23% at a wavelength of 25 cm, 1.5% at
    10 cm, 5.7% at 5 cm and 98% at 1 cm. Use the model for waves of 25 cm or longer.
    """
    _above_zero("wavelength", wavelength)
    k = 2 * pi / wavelength
    return phase_velocity(water_dispersion(k, depth, gravity), k)


def shallow_water_speed(depth, gravity):
    """The long-wave speed from tanh(k h) approaching k h in water_dispersion."""
    _above_zero("depth", depth)
    _above_zero("gravity", gravity)
    return sqrt(gravity * depth)


def _speed_with_surface_tension(wavelength, depth, gravity, tension, density):
    """Speed of waves on water that pulls itself flat as well as falling: gravity and tension.

    The speed squared is (g / k + tension k / density) tanh(k depth), with k = 2 pi / wavelength.
    The second term is what makes ripples faster the shorter they are.
    """
    k = 2 * pi / wavelength
    return sqrt((gravity / k + tension * k / density) * _water_depth_factor(k * depth))


@law(when=_thin)
def shallow_water(speed, wavelength, depth, gravity):
    """Long waves in shallow water go at the square root of g times depth, whatever their length.

    This follows from tanh(k h) approaching k h in water_dispersion. A named certificate
    for the limiting approximation awaits #321.

    The approximation is within 2% of the full gravity-wave formula in this range and is
    1.6% high at the depth cutoff. At 25 cm, the shortest wavelength allowed, it is within
    1.4% of the model with surface tension for water at that cutoff. A tsunami in the ocean
    is a long wave. Surface tension speeds up ripples shorter than 25 cm.
    """
    return abs(speed - shallow_water_speed(depth, gravity)) < speed * exact("0.02")


@law(when=_thick)
def deep_water(speed, wavelength, depth, gravity):
    """In deep water, waves of 25 cm or more go at sqrt(g wavelength / 2 pi), whatever the depth.

    The deep-water limit of water_dispersion uses tanh(k h) approaching one. A named
    certificate for the limiting approximation awaits #321. Longer waves go faster. The
    approximation is within 0.3% of the full gravity-wave formula in this range and is 0.19%
    high at the depth cutoff. Surface tension adds 0.23% to the full formula for water at
    25 cm. Its effect grows for shorter waves, so the range stops at 25 cm.
    """
    return abs(speed - sqrt(gravity * wavelength / (2 * pi))) < speed * exact("0.003")


# Standard gravity, 9.80665 m/s^2, and the source of NIST's tables of fluids.
_g = _constants.standard_gravity

# The mean molar mass of dry air, and the freezing point of water, 0 C, in
# kelvin.
_air_mass = measured("28.96546(17) g/mol", "iso-tr-29922-2017")
_zero = quantity("273.15 K")


@theorem
def sound_in_dry_air_at_freezing_is_0_04_percent_below_a_measurement():
    """Smith and Harlow (1963), as cited in Wikipedia, Speed of sound: 331.45 +- 0.01 m/s.

    The formula with 7/5 gives 331.315, which is 0.135 m/s (0.04%) low. That is about 13 times the
    measurement's error. It is also 3.7 times the bounds of the measurement and of the molar mass
    of air added up (0.036 m/s). So `agrees` is false, and the test checks that: the formula is
    not exact for real air. The rounded ratio 7/5 and the ideal gas both play a part. The test
    allows 0.2 m/s, which is the gap and a little more."""
    # Smith and Harlow 1963, via Wikipedia
    measured_speed = measured("331.45(1) m/s", "smith-harlow-1963")
    formula = sound_speed(exact("7/5"), _air_mass, _zero)
    return abs(formula - measured_speed) < quantity("0.2 m/s") and not agrees(
        formula, measured_speed
    )


@theorem
def sound_in_helium_is_nearly_three_times_that_in_air():
    """NIST: helium at 273.15 K and 1 atm, 972.94 m/s. The atoms are light, so the speed is high.

    The formula gives 972.46, which is 0.48 m/s (0.05%) low: helium is a real gas, and the table
    is from an equation of state fitted to measurements, so this is not a separate measurement.
    """
    table = measured("972.94(1) m/s", "nist-webbook-fluids")

    # Helium is made of single atoms, so its heat ratio is 5/3.
    helium = sound_speed(exact("5/3"), mass(He) * quantity("1 g/mol"), _zero)
    return abs(helium - table) < quantity("0.6 m/s")


@theorem
def sound_in_water_comes_from_its_stiffness_and_density():
    """NIST at 25 C: density at 1.1 MPa 997.4977 and 0.1 and 2.1 MPa give the isothermal stiffness.

    Their heat capacities 74.47888 and 75.27556 J/mol/K give the heat ratio that turns it into the
    adiabatic one. The table's sound speed there is 1498.375 m/s. The table fits all three together,
    so this shows that they agree and not that they were found apart.
    """
    # Water's density at 25 C at three pressures. The middle one is where the
    # speed is taken.
    low = measured("997.0470(1) kg/m^3", "nist-webbook-fluids")
    high = measured("997.9474(1) kg/m^3", "nist-webbook-fluids")
    middle = measured("997.4977(1) kg/m^3", "nist-webbook-fluids")

    # Water's heat capacities at constant pressure and at constant volume: their
    # ratio is the heat ratio. The isothermal stiffness is the density times the
    # rise in pressure over the rise in density.
    heat_ratio = measured("75.27556(1) J/mol/K", "nist-webbook-fluids") / measured(
        "74.47888(1) J/mol/K", "nist-webbook-fluids"
    )
    isothermal = middle * quantity("2 MPa") / (high - low)
    table = measured("1498.375(1) m/s", "nist-webbook-fluids")

    # Only the adiabatic stiffness gives the table's speed to 3 m/s; the
    # isothermal one does not.
    adiabatic = liquid_sound_speed(isothermal * heat_ratio, middle)
    isothermal_only = liquid_sound_speed(isothermal, middle)
    return abs(adiabatic - table) < quantity("3 m/s") and not abs(
        isothermal_only - table
    ) < quantity("3 m/s")


@theorem
def a_dense_gas_departs_from_the_ideal_gas_formula():
    """NIST at 300 K: nitrogen (28.0134 g/mol) at 0.1 and 1.1 MPa and carbon dioxide (44.0095
    g/mol) at 1.1 MPa. The ratio is the table's Cp over Cv and the speed the table's. Each row is
    from one fitted equation of state. Nitrogen is within 1 m/s of the formula at both
    pressures, and dense carbon dioxide is 16 m/s (6%) away."""
    n2, co2 = quantity("28.0134 g/mol"), quantity("44.0095 g/mol")
    kelvin = quantity("300 K")
    link = "nist-webbook-fluids"

    # Each speed from the formula, with the table's heat ratio, Cp over Cv, at
    # that pressure.
    nitrogen_low = sound_speed(
        measured("29.171(1) J/mol/K", link) / measured("20.819(1) J/mol/K", link), n2, kelvin
    )
    nitrogen_high = sound_speed(
        measured("29.625(1) J/mol/K", link) / measured("20.888(1) J/mol/K", link), n2, kelvin
    )
    dioxide_high = sound_speed(
        measured("40.909(1) J/mol/K", link) / measured("30.141(1) J/mol/K", link), co2, kelvin
    )
    return (
        # Then each held against the table's own speed of sound.
        abs(nitrogen_low - measured("353.16(1) m/s", link)) < quantity("1 m/s")
        and abs(nitrogen_high - measured("354.80(1) m/s", link)) < quantity("1 m/s")
        and not abs(dioxide_high - measured("261.63(1) m/s", link)) < quantity("1 m/s")
    )


@theorem
def the_speed_of_sound_is_the_speed_of_molecules_times_a_ratio():
    """The mean square speed from `statistical_mechanics` gives c squared as ratio / 3 times it."""
    # The mass of one molecule of air: the molar mass over Avogadro's number,
    # the number of molecules in a mole (6.022e23).
    molecule = _air_mass / _constants.avogadro
    thermal = _statistical.mean_square_speed(molecule, quantity("293.15 K"))
    fast = sound_speed(exact("7/5"), _air_mass, quantity("293.15 K"))
    return agrees(fast**2, exact("7/5") / 3 * thermal)


@theorem
def one_bead_on_a_thread_is_a_spring():
    """One bead between two walls of thread is a mass on springs, which `oscillations` knows."""
    tension, length, density = quantity("10 N"), quantity("1 m"), quantity("4 g/m")

    # The bead takes half the string's mass, and each half of the thread pulls
    # it back like a spring of tension over its length. Its frequency times the
    # spring's period must be one.
    bead, stiffness = density * length / 2, 2 * tension / (length / 2)
    beaded = _let_a_string_of_beads_swing(tension, density, length, 1, 1)
    return abs(beaded * _oscillations.spring_period(bead, stiffness) - 1) < exact("0.005")


@theorem
def a_guitar_string_rings_in_whole_multiples():
    """The third mode of a string rings at three times its lowest note, not at
    twice it.
    """
    low = string_frequency(quantity("70 N"), quantity("3 g/m"), quantity("65 cm"), 1)
    third = string_frequency(quantity("70 N"), quantity("3 g/m"), quantity("65 cm"), 3)
    return harmonic(third, low, 3) and not harmonic(third, low, 2)


@theorem
def doubling_the_tension_raises_the_note_by_the_root_of_two():
    """Twice the tension raises the note by the square root of two.

    The wave speed is the square root of tension over mass per length, and the
    note goes with it.
    """
    one = string_frequency(quantity("50 N"), quantity("3 g/m"), quantity("1 m"), 1)
    two = string_frequency(quantity("100 N"), quantity("3 g/m"), quantity("1 m"), 1)
    return agrees(two**2, 2 * one**2)


@theorem
def the_string_formula_refuses_modes_that_the_beads_cannot_show():
    """The formula was held against the beads only for modes 1 to 3, so it does
    not answer for the ninth.
    """
    return not string_frequency.applies(quantity("70 N"), quantity("3 g/m"), quantity("1 m"), 9)


@theorem
def a_closed_pipe_has_only_odd_overtones():
    """A pipe closed at one end rings at three times its lowest note, but not at
    twice it.
    """
    return closed_pipe_harmonic(300 * quantity("1 Hz"), 100 * quantity("1 Hz"), 3) and not (
        closed_pipe_harmonic(200 * quantity("1 Hz"), 100 * quantity("1 Hz"), 2)
    )


@theorem
def beats_are_the_difference_and_silence_comes_between_them():
    """Notes of 440 and 444 Hz beat 4 times a second.

    Added up, the two waves cancel at an eighth of a second, and are back in
    step at a quarter.
    """
    low, high = quantity("440 Hz"), quantity("444 Hz")
    quiet, loud = 1 / (2 * (high - low)), 1 / (high - low)

    # A note as a cosine of height one, at time t.
    wave = lambda f, t: cos(2 * pi * (f * t).value)  # noqa: E731
    cancel = abs(wave(low, quiet) + wave(high, quiet)) < exact("1e-9")
    add = abs(wave(low, loud) + wave(high, loud) - 2) < exact("1e-9")
    return (
        beats(quantity("4 Hz"), low, high)
        and not beats(quantity("2 Hz"), low, high)
        and cancel
        and add
    )


@theorem
def a_passing_siren_drops_in_pitch():
    # 343 m/s is the speed of sound in air near room temperature.
    """A siren of 440 Hz at 30 m/s sounds higher as it comes and lower as it
    goes.

    Timing the crests one by one gives the Doppler law both ways.
    """
    siren, sound = quantity("440 Hz"), quantity("343 m/s")
    coming = _follow_the_crests(siren, sound, quantity("30 m/s"), quantity("0 m/s"))
    going = _follow_the_crests(siren, sound, quantity("-30 m/s"), quantity("0 m/s"))
    return (
        doppler(coming, siren, sound, quantity("30 m/s"), quantity("0 m/s"))
        and doppler(going, siren, sound, quantity("-30 m/s"), quantity("0 m/s"))
        and coming > siren > going
        and not doppler(going, siren, sound, quantity("30 m/s"), quantity("0 m/s"))
    )


@theorem
def moving_the_listener_differs_from_moving_the_source():
    """Unlike light, equal speeds toward each other give different notes in air."""
    f, c, v, zero = quantity("440 Hz"), quantity("343 m/s"), quantity("30 m/s"), quantity("0 m/s")
    moving_source = _follow_the_crests(f, c, v, zero)
    moving_listener = _follow_the_crests(f, c, zero, v)
    return (
        doppler(moving_source, f, c, v, zero)
        and doppler(moving_listener, f, c, zero, v)
        and not doppler(moving_listener, f, c, v, zero)
    )


@theorem
def a_source_at_the_speed_of_sound_has_no_doppler_formula():
    """The Doppler law does not answer for a source at or above the speed of
    sound, nor for a listener who runs away at it.
    """
    f, c = quantity("440 Hz"), quantity("343 m/s")
    zero = quantity("0 m/s")
    return (
        not doppler.applies(f, f, c, c, zero)
        and not doppler.applies(f, f, c, 2 * c, zero)
        and not doppler.applies(f, f, c, zero, -c)
    )


@theorem
def a_jet_at_mach_two_trails_a_cone_of_thirty_degrees():
    """At twice the speed of sound the cone's half angle has a sine of one half:
    thirty degrees.

    A source slower than sound has no cone.
    """
    c = quantity("343 m/s")
    thirty = mach_cone(pi / 6, 2 * c, c)
    return thirty and not mach_cone(pi / 4, 2 * c, c) and not mach_cone.applies(pi / 6, c / 2, c)


@theorem
def water_waves_are_shallow_or_deep_depending_on_depth():
    """Waves 100 m long are deep in an ocean of 1 km and shallow in water of 4
    m.

    Each limit holds in its own case and does not answer in the other's.
    """
    g, wavelength = _g, quantity("100 m")
    ocean, puddle = quantity("1000 m"), quantity("4 m")
    deep = water_wave_speed(wavelength, ocean, g)
    thin = water_wave_speed(wavelength, puddle, g)
    return (
        deep_water(deep, wavelength, ocean, g)
        and shallow_water(thin, wavelength, puddle, g)
        and not deep_water.applies(deep, wavelength, puddle, g)
        and not shallow_water.applies(thin, wavelength, ocean, g)
    )


@theorem
def the_limits_stop_where_the_full_formula_departs_from_them():
    """At 0.1 wavelength of depth the shallow rule is 6% off, at 0.4 the deep rule 0.7%."""
    g, wavelength = _g, quantity("100 m")
    middling, thick = quantity("10 m"), quantity("40 m")
    near, far = water_wave_speed(wavelength, middling, g), water_wave_speed(wavelength, thick, g)
    return not shallow_water.applies(near, wavelength, middling, g) and not deep_water.applies(
        far, wavelength, thick, g
    )


@theorem
def a_wrong_water_speed_fails_both_limits():
    """A speed 1% too fast in deep water, or 5% too fast in shallow water, fails
    its limit.
    """
    g, wavelength = _g, quantity("100 m")
    ocean, puddle = quantity("1000 m"), quantity("4 m")
    deep = water_wave_speed(wavelength, ocean, g)
    thin = water_wave_speed(wavelength, puddle, g)
    return not deep_water(deep * exact("1.01"), wavelength, ocean, g) and not shallow_water(
        thin * exact("1.05"), wavelength, puddle, g
    )


@theorem
def a_tsunami_crosses_a_four_kilometre_ocean_at_jet_speed():
    """The wave is shallow in this depth: about 198 m/s, which is about 710 km/h.

    Both come from formulas, and not from a measured tsunami: sqrt(g depth) is 198.1 m/s and the
    full formula 197.5 m/s (711 km/h). So this checks the arithmetic and the range, and not
    nature."""
    speed = water_wave_speed(quantity("200 km"), quantity("4 km"), _g)
    return abs(speed - quantity("198 m/s")) < quantity("1 m/s")


@theorem
def one_centimetre_ripples_are_beyond_the_gravity_formulas():
    """In 1 m of water, a 1 cm ripple goes at 0.248 m/s. The gravity formula gives 0.125 m/s.

    The speed of 0.248 is that of the capillary-gravity formula with the surface tension and
    density of water at 20 C. It is a formula and not a measurement. It is twice what gravity
    alone gives, so the deep law refuses to answer at 1 cm. At 25 cm, its shortest wavelength, the
    two differ by 0.23%, and the law holds for the speed with tension.
    """
    # Water's surface tension and density at 20 C, in a metre of water.
    tension, density, depth = _surfaces.water_tension_20, _fluids.water_density, quantity("1 m")
    ripple, wave = quantity("1 cm"), _SHORTEST_WAVE
    real = _speed_with_surface_tension(ripple, depth, _g, tension, density)
    gravity_only = water_wave_speed(ripple, depth, _g)
    real_wave = _speed_with_surface_tension(wave, depth, _g, tension, density)

    # A wave of 25 cm in water only 1 cm deep, which is shallow for it.
    shallow = _speed_with_surface_tension(wave, quantity("1 cm"), _g, tension, density)
    return (
        abs(real - quantity("0.248 m/s")) < quantity("0.01 m/s")
        and abs(gravity_only - quantity("0.125 m/s")) < quantity("0.001 m/s")
        and real > exact("1.9") * gravity_only
        and not deep_water.applies(gravity_only, ripple, depth, _g)
        and not deep_water.applies(real, ripple, depth, _g)
        and deep_water.applies(real_wave, wave, depth, _g)
        and deep_water(real_wave, wave, depth, _g)
        and shallow_water(shallow, wave, quantity("1 cm"), _g)
        and not shallow_water.applies(shallow, ripple, quantity("0.4 mm"), _g)
    )


@theorem
def the_water_formulas_refuse_what_makes_no_sense():
    """A zero or negative wavelength, depth or gravity has no wave, and no range covers it."""
    g, wave, deep = _g, quantity("100 m"), quantity("1000 m")
    speed = quantity("30 m/s")

    # Each of these has no wave, and must raise a ChemError.
    refused = 0
    for case in ((0 * wave, deep, g), (-wave, deep, g), (wave, 0 * deep, g), (wave, deep, 0 * g)):
        try:
            water_wave_speed(*case)
        except ChemError:
            refused += 1
    return (
        refused == 4
        and not deep_water.applies(speed, -wave, deep, g)
        and not deep_water.applies(speed, wave, -deep, g)
        and not shallow_water.applies(speed, wave, -quantity("1 m"), g)
        and not sound_speed.applies(exact("1/2"), quantity("29 g/mol"), quantity("300 K"))
        and not sound_speed.applies(exact("7/5"), 0 * quantity("29 g/mol"), quantity("300 K"))
        and not sound_speed.applies(exact("7/5"), quantity("29 g/mol"), 0 * quantity("1 K"))
        and sound_speed.applies(exact("7/5"), quantity("29 g/mol"), quantity("300 K"))
        and not string_frequency.applies(-quantity("70 N"), quantity("3 g/m"), quantity("1 m"), 1)
        and not harmonic.applies(quantity("300 Hz"), quantity("100 Hz"), 0)
        and not harmonic.applies(quantity("300 Hz"), quantity("100 Hz"), exact("1.5"))
        and harmonic.applies(quantity("300 Hz"), quantity("100 Hz"), 3)
        and not closed_pipe_harmonic.applies(quantity("300 Hz"), -quantity("100 Hz"), -3)
        and not doppler.applies(
            quantity("440 Hz"), quantity("440 Hz"), -quantity("343 m/s"), 0 * speed, 0 * speed
        )
    )


@theorem
def wave_and_interface_laws_have_finite_ranges():
    """Check inside and outside each new linear wave and interface law."""
    speed, k, omega = quantity("3 m/s"), quantity("2 m^-1"), quantity("6 Hz")
    tt, xx = quantity("-36 s^-2"), quantity("-4 m^-2")
    pressure, impedance = quantity("6 Pa"), quantity("6 Pa s/m")
    intensity = quantity("6 W/m^2")
    return (
        wave_equation(tt, xx, speed)
        and not wave_equation.applies(tt, xx, 0 * speed)
        and linear_dispersion(omega, k, speed)
        and not linear_dispersion.applies(omega, 0 * k, speed)
        and linear_phase_velocity(omega, k, speed)
        and not linear_phase_velocity.applies(omega, 0 * k, speed)
        and interface_field_continuity(3, exact("-1/2"), exact("1/2"))
        and not interface_field_continuity.applies(0, 0, 1)
        and interface_flux_continuity(3, exact("-1/2"), exact("1/2"))
        and not interface_flux_continuity.applies(0, 0, 1)
        and interface_reflection(3, exact("-1/2"))
        and not interface_reflection.applies(0, 0)
        and interface_transmission(3, exact("1/2"))
        and not interface_transmission.applies(0, 1)
        and progressive_pressure(pressure, impedance, quantity("1 m/s"))
        and not progressive_pressure.applies(pressure, 0 * impedance, speed)
        and acoustic_power_flux(intensity, pressure, quantity("1 m/s"))
        and not acoustic_power_flux.applies(intensity, -pressure, speed)
        and sound_intensity(intensity, pressure, impedance)
        and not sound_intensity.applies(intensity, pressure, 0 * impedance)
    )


@theorem
def a_linear_branch_has_slope_equal_to_its_phase_speed():
    """The nondispersive branch has constant group velocity."""
    return show(group_velocity(_c * _k, _k) == _c)


@theorem
def the_water_dispersion_relation_selects_the_positive_branch():
    """Check the finite-depth relation and its positive-frequency range."""
    k, depth, gravity = quantity("2 m^-1"), quantity("1 m"), quantity("10 m/s^2")
    omega = sqrt(quantity("20 s^-2") * tanh(2))
    return water_dispersion_relation(omega, k, depth, gravity) and not (
        water_dispersion_relation.applies(-omega, k, depth, gravity)
    )


@theorem
def two_traveling_profiles_solve_the_wave_equation():
    """Check a sum of two different traveling profiles with arbitrary coefficients."""
    speed = unknown("profile speed", "m/s", above=0)
    x, t = unknown("profile place", "m"), unknown("profile time", "s")
    a, b = unknown("right amplitude"), unknown("left amplitude")
    field = d_alembert(lambda q: a * cos(_k * q), lambda q: b * sin(2 * _k * q), speed, x, t)
    return show(partial(partial(field, t), t) == speed**2 * partial(partial(field, x), x))
