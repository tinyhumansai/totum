"""Solitary and shock profiles on a line, and growing waves at a fluid interface."""

_INTERFACE = "Imperial College, https://www.ma.imperial.ac.uk/~ajm8/Hydrostab/kelvin.pdf"


def _kdv_range(value, dispersion, inverse_width, centre, place, time):
    """The dispersion coefficient and inverse width are positive."""
    return dispersion > quantity("0 m^3/s") and inverse_width > quantity("0 m^-1")


def _phase_direction(phase, direction):
    """Choose the decaying exponential numerically and the requested branch symbolically."""
    if isinstance(phase, Unknown):
        return direction
    # The midpoint chooses an algebraic form. The exponential still uses the whole bound.
    midpoint = phase.value if isinstance(phase, Quantity) else phase
    return -1 if midpoint < 0 else 1


def _soliton(dispersion, inverse_width, centre, place, time, direction=1):
    speed = 4 * dispersion * inverse_width**2
    phase = inverse_width * (place - centre - speed * time)
    decay = exp(-2 * _phase_direction(phase, direction) * phase)
    return 2 * speed * decay / (1 + decay) ** 2


@law(when=_kdv_range)
def kdv_soliton(value, dispersion, inverse_width, centre, place, time):
    """A single pulse of the KdV equation u_t + 6 u u_x + beta u_xxx = 0.

    On the infinite line with positive dispersion beta and inverse width a, the
    pulse has speed c = 4 beta a² and height c/2 times sech² of its moving phase.
    The substitution theorem checks the equation at every place and time. Named
    derivations under #349 would need to accept the partials from #292. See #321. For the
    unit-dispersion case, see https://www.math.utoronto.ca/khesin/teaching/integrable/scattering.pdf.
    """
    return agrees(value, _soliton(dispersion, inverse_width, centre, place, time))


def _burgers_range(value, viscosity, left, right, centre, place, time):
    """Viscosity is positive and the velocity on the left exceeds that on the right."""
    return viscosity > quantity("0 m^2/s") and left > right


def _shock(viscosity, left, right, centre, place, time, direction=1):
    speed = (left + right) / 2
    jump = left - right
    phase = jump * (place - centre - speed * time) / (4 * viscosity)
    direction = _phase_direction(phase, direction)
    decay = exp(-2 * direction * phase)
    return speed - jump * direction * (1 - decay) / (2 * (1 + decay))


@law(when=_burgers_range)
def burgers_shock(value, viscosity, left, right, centre, place, time):
    """A smooth compressive front of viscous Burgers, u_t + u u_x = nu u_xx.

    On the infinite line with positive viscosity, the left velocity exceeds the
    right velocity and the front travels at their mean. The substitution theorem
    checks the equation at every place and time. Named derivations of function-valued
    PDE solutions under #349 would need to accept the partials from #292. See #321 and
    https://www.math.umd.edu/~mariakc/burgers.pdf, equation (2).
    """
    return agrees(value, _shock(viscosity, left, right, centre, place, time))


@theorem
def kdv_soliton_solves_kdv():
    """Substitute the entire traveling soliton into KdV with arbitrary parameters."""
    beta = unknown("dispersion", "m^3/s", above=0)
    width = unknown("inverse width", "m^-1", above=0)
    centre, x, t = unknown("centre", "m"), unknown("x", "m"), unknown("t", "s")
    for direction in (1, -1):
        u = _soliton(beta, width, centre, x, t, direction)
        ux = partial(u, x)
        uxxx = partial(partial(ux, x), x)
        assert show(partial(u, t) + 6 * u * ux + beta * uxxx == quantity("0 m/s^2"))
    return True


@theorem
def burgers_shock_solves_viscous_burgers():
    """Substitute the entire traveling shock into viscous Burgers with arbitrary parameters."""
    viscosity = unknown("viscosity", "m^2/s", above=0)
    left, right = unknown("left", "m/s"), unknown("right", "m/s")
    centre, x, t = unknown("centre", "m"), unknown("x", "m"), unknown("t", "s")
    with given(left > right):
        for direction in (1, -1):
            u = _shock(viscosity, left, right, centre, x, t, direction)
            ux = partial(u, x)
            assert show(partial(u, t) + u * ux == viscosity * partial(ux, x))
    return True


_growth = unknown("growth", "s^-1")
_upper, _lower = (unknown(name, "kg/m^3") for name in ("upper density", "lower density"))
_above, _below = (unknown(name, "m/s") for name in ("upper speed", "lower speed"))
_k = unknown("wave number", "m^-1")
_g = unknown("downward acceleration", "m/s^2")
_zero_speed = quantity("0 m/s")
_zero_gravity = quantity("0 m/s^2")


def _interface_range(growth, upper, lower, above, below, wave_number, gravity):
    """Both densities and the wave number are positive, and gravity and growth are nonnegative."""
    return growth >= 0, upper > 0, lower > 0, wave_number > 0, gravity >= 0


@law(
    when=_interface_range,
    over=(_growth, _upper, _lower, _above, _below, _k, _g),
    source=_INTERFACE,
    agreement=True,
)
def interface_dispersion(growth, upper, lower, above, below, wave_number, gravity):
    """A growing or neutral mode in the frame moving with the density-weighted mean flow.

    Two semi-infinite incompressible inviscid fluids meet at a flat horizontal
    interface. Background flow is uniform, and speeds are components along the
    perturbation wave vector. Infinitesimal perturbations are irrotational in each
    fluid, and surface tension is zero. Positive gravity points downward. The
    dispersion equation balances the square of the growth rate with terms from
    shear and buoyancy.
    The derivation from linearized Euler and its kinematic and dynamic interface
    conditions remains open after #358. The pointwise PDE proofs in #292 do not
    solve the matching problem for decaying modes on two half-spaces. See #321.
    """
    return (
        (upper + lower) ** 2 * growth**2,
        upper * lower * wave_number**2 * (above - below) ** 2
        + (upper**2 - lower**2) * gravity * wave_number,
    )


def _shear_range(growth, upper, lower, above, below, wave_number):
    """Both densities and the wave number are positive, growth is nonnegative, and speeds differ."""
    return growth >= 0, upper > 0, lower > 0, wave_number > 0, (above - below) ** 2 > 0


@law(
    when=_shear_range,
    over=(_growth, _upper, _lower, _above, _below, _k),
    from_=[(interface_dispersion, (_growth, _upper, _lower, _above, _below, _k, _zero_gravity))],
    example=[
        _growth == quantity("1 s^-1"),
        _upper == quantity("1 kg/m^3"),
        _lower == quantity("1 kg/m^3"),
        _above == quantity("1 m/s"),
        _below == quantity("-1 m/s"),
        _k == quantity("1 m^-1"),
    ],
    agreement=True,
)
def kelvin_helmholtz_growth(growth, upper, lower, above, below, wave_number):
    """Shear with zero gravity gives Kelvin-Helmholtz growth.

    The interface assumptions are those of interface_dispersion. The rate is
    k times the speed difference in absolute value times sqrt(rho_upper rho_lower)
    divided by the density sum.
    """
    return (
        (upper + lower) ** 2 * growth**2,
        upper * lower * wave_number**2 * (above - below) ** 2,
    )


def _heavy_over_light(growth, upper, lower, gravity, wave_number):
    """The upper density exceeds the positive lower density, gravity and wave number
    are positive, and growth is nonnegative.
    """
    return growth >= 0, upper > 0, lower > 0, upper > lower, gravity > 0, wave_number > 0


@law(
    when=_heavy_over_light,
    over=(_growth, _upper, _lower, _g, _k),
    from_=[(interface_dispersion, (_growth, _upper, _lower, _zero_speed, _zero_speed, _k, _g))],
    example=[
        _growth == quantity("1 s^-1"),
        _upper == quantity("3 kg/m^3"),
        _lower == quantity("1 kg/m^3"),
        _g == quantity("2 m/s^2"),
        _k == quantity("1 m^-1"),
    ],
    agreement=True,
)
def rayleigh_taylor_growth(growth, upper, lower, gravity, wave_number):
    """A heavier upper fluid with no shear gives Rayleigh-Taylor growth.

    The interface assumptions are those of interface_dispersion. The squared rate
    is g k times the density difference divided by the density sum.
    """
    return (upper + lower) * growth**2, (upper - lower) * gravity * wave_number


@theorem
def profiles_keep_their_height_at_the_moving_centre():
    """At the moving centre the soliton reaches half its speed and the shock its mean."""
    speed = quantity("1 m/s")
    dispersion = quantity("1 m^3/s")
    inverse_width = quantity("1 m^-1")
    viscosity = quantity("1 m^2/s")
    centre, time = quantity("1 m"), quantity("2 s")
    crest, front = quantity("9 m"), quantity("5 m")
    return (
        kdv_soliton(2 * speed, dispersion, inverse_width, centre, crest, time)
        and not kdv_soliton.applies(2 * speed, dispersion, 0 * inverse_width, centre, crest, time)
        and burgers_shock(2 * speed, viscosity, 3 * speed, speed, centre, front, time)
        and not burgers_shock.applies(2 * speed, viscosity, speed, 3 * speed, centre, front, time)
    )


@theorem
def interface_growth_requires_the_stated_density_and_flow():
    """Pure shear and a heavy-over-light arrangement both admit positive growth."""
    growth = quantity("1 s^-1")
    density = quantity("1 kg/m^3")
    speed = quantity("1 m/s")
    wave_number = quantity("1 m^-1")
    gravity = quantity("2 m/s^2")
    return (
        interface_dispersion(growth, density, density, speed, -speed, wave_number, 0 * gravity)
        and kelvin_helmholtz_growth(growth, density, density, speed, -speed, wave_number)
        and not kelvin_helmholtz_growth.applies(growth, density, density, speed, speed, wave_number)
        and rayleigh_taylor_growth(growth, 3 * density, density, gravity, wave_number)
        and not rayleigh_taylor_growth.applies(growth, density, 3 * density, gravity, wave_number)
        and not interface_dispersion.applies(
            growth, density, density, speed, -speed, -wave_number, gravity
        )
    )
