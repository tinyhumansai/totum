"""One real massless scalar wave outside a Schwarzschild black hole.

Use G = c = 1 and the regular chart (t, r, u, azimuth), where u is the cosine of
colatitude, -1 < u < 1. The mass M is positive and r > 2M. An angular harmonic of
degree l has spherical Laplacian eigenvalue -l(l+1). Removing a factor of 1/r
leaves a wave in time and tortoise radius with the spin-zero Regge-Wheeler potential.
See Khavkine, https://users.math.cas.cz/~khavkine/talk-ium-schw.pdf, slides 6 to 9.
Schutz-Will ringing uses the height and tortoise curvature at the peak. Kerr's
own gravitational modes require the Teukolsky equation, which this program does
not implement.
"""

_constants = use("constants")
_counting = use("counting")
_curved = use("curved_spacetime")
_einstein = use("einstein_equations")
_orbits = use("orbits")


def _wave_coefficients(metric, event):
    """The inverse metric and the drift of the scalar wave operator."""
    geometry = _einstein.Curvature(metric, event)
    inverse = geometry.inverse
    drift = [
        -sum(inverse[a][b] * geometry.paths[c][a][b] for a in range(4) for b in range(4))
        for c in range(4)
    ]
    return inverse, drift


def wave_operator(metric, event, field):
    """Apply the metric wave operator to an exact smooth scalar formula.

    Give four independent coordinate unknowns and the domain where the metric is smooth
    and invertible. Contract the scalar Hessian with the inverse metric. The connection
    term is the metric's path turning, obtained from its first slopes.
    """
    if len(event) != 4 or not all(isinstance(x, Unknown) for x in event):
        raise ChemError("give four independent coordinate unknowns to the wave operator")
    inverse, drift = _wave_coefficients(metric, event)
    first = [partial(field, axis) for axis in event]
    return sum(
        inverse[a][b] * partial(first[a], event[b]) for a in range(4) for b in range(4)
    ) + sum(drift[c] * first[c] for c in range(4))


def _lapse(mass_, radius):
    """The Schwarzschild factor f = 1 - 2M/r."""
    return 1 - 2 * mass_ / radius


def regge_wheeler_potential(mass_, radius, degree):
    """The spin-zero Regge-Wheeler potential, in units with G = c = 1.

    Mass is positive, radius is strictly greater than twice the mass, and degree is
    nonnegative. The spherical harmonic degree is a whole number in the wave equation.
    The potential and its bounds also hold for real degrees greater than or equal to zero.
    """
    _counting.no_truth_values(mass=mass_, radius=radius, degree=degree)
    if not isinstance(mass_, Unknown) and not mass_ > 0:
        raise ChemError("the mass must be positive")
    if (
        not isinstance(radius, Unknown)
        and not isinstance(mass_, Unknown)
        and not radius > 2 * mass_
    ):
        raise ChemError("the radius must be strictly greater than twice the mass")
    if not isinstance(degree, Unknown) and not degree >= 0:
        raise ChemError("the degree must be nonnegative")

    factor = _lapse(mass_, radius)
    return factor * (degree * (degree + 1) / radius**2 + 2 * mass_ / radius**3)


def tortoise_radius(mass_, radius):
    """The radial coordinate r* = r + 2M log(r/(2M) - 1) for M > 0 and r > 2M."""
    if not (mass_ > 0 and radius > 2 * mass_):
        raise ChemError("give a positive mass and a radius beyond twice the mass")
    return radius + 2 * mass_ * log((radius - 2 * mass_) / (2 * mass_))


def tortoise_derivative(mass_, radius, mode):
    """Differentiate a smooth formula in the tortoise radius, holding time fixed."""
    return _lapse(mass_, radius) * partial(mode, radius)


def radial_wave_residual(mass_, radius, degree, t, mode):
    """Return -R_tt + R_r*r* - V_l R for an exterior mode R(t,r).

    Supply independent time and radius unknowns, positive mass, radius beyond twice
    the mass, and a nonnegative degree. The result vanishes for a radial solution.
    """
    outward = tortoise_derivative(mass_, radius, mode)
    return (
        -partial(partial(mode, t), t)
        + tortoise_derivative(mass_, radius, outward)
        - regge_wheeler_potential(mass_, radius, degree) * mode
    )


@theorem
def the_tortoise_derivative_is_the_radial_derivative_times_the_lapse():
    """For every exterior radius, dr*/dr = 1/f, so d/dr* = f d/dr."""
    mass_, radius = unknown("M", above=0), unknown("r")
    with given(radius > 2 * mass_, example=[mass_ == 1, radius == 4]):
        return show(_lapse(mass_, radius) * partial(tortoise_radius(mass_, radius), radius) == 1)


@theorem
def separation_gives_the_regge_wheeler_equation_at_every_event():
    """For each nonzero spherical harmonic Y, □(RY/r)=0 iff the radial residual vanishes.

    The proof includes the angular residual Δ_S²Y + l(l+1)Y before setting it to zero.
    The quadratic polynomials used here span every value, first derivative, and pure
    second derivative of R and Y at each event: choose the quadratic coefficients for
    the second derivatives, then the linear ones for the first derivatives, then the
    constants. Mixed derivatives drop out because the Schwarzschild inverse is diagonal.
    Thus the identity applies to any twice differentiable R(t,r) and Y(u,azimuth).
    For a harmonic, the only factor on the radial residual is Y/(r-2M). At its nodes
    the wave equation holds automatically. A nonzero harmonic has a direction off
    its nodes, which gives the converse for each (t,r) when □(RY/r)=0 at every angle.
    """
    mass_, degree = unknown("M", above=0), unknown("l")
    t, r, u, angle = unknown("t"), unknown("r"), unknown("u"), unknown("azimuth")
    a, b, c, d, e = [unknown(name) for name in ("R0", "Rt0", "Rr0", "Rtt", "Rrr")]
    p, q, s, v, w = [unknown(name) for name in ("Y0", "Yu0", "Ya0", "Yuu", "Yaa")]
    with given(
        r > 2 * mass_,
        u > -1,
        u < 1,
        degree >= 0,
        example=[mass_ == 1, r == 4, u == 0, degree == 1],
    ):
        radial = a + b * t + c * r + (d * t**2 + e * r**2) / 2
        harmonic = p + q * u + s * angle + (v * u**2 + w * angle**2) / 2
        side = 1 - u**2
        angular_residual = (
            partial(side * partial(harmonic, u), u)
            + partial(partial(harmonic, angle), angle) / side
            + degree * (degree + 1) * harmonic
        )
        metric = _einstein.kerr(mass_, 0)
        wave = wave_operator(metric, (t, r, u, angle), radial * harmonic / r)
        residual = radial_wave_residual(mass_, r, degree, t, radial)
        return show(
            (r - 2 * mass_) * wave
            == harmonic * residual + _lapse(mass_, r) * radial * angular_residual / r**2
        )


@theorem
def regge_wheeler_potential_is_positive_outside_the_horizon():
    """For every positive mass, exterior radius and nonnegative degree, V is positive."""
    mass_, radius, degree = unknown("M", above=0), unknown("r", above=0), unknown("l")
    with given(radius > 2 * mass_, degree >= 0, example=[mass_ == 1, radius == 4, degree == 0]):
        return show(regge_wheeler_potential(mass_, radius, degree) > 0)


def _peak_polynomial(angular, ratio):
    """The negative potential slope with the positive radial factor removed."""
    light_ring = _curved.photon_sphere_radius(1)
    return angular * ratio * (ratio - light_ring) + 3 * ratio - 8


@theorem
def the_scalar_potential_has_one_stationary_radius():
    """The slope polynomial has a root between 8/3 and 3, in radius divided by mass.

    Its slope is at least 3 throughout this interval. The slope sign on the entire
    exterior, including outside this interval, is established by the next theorem.
    """
    angular, ratio, peak = (
        unknown("angular eigenvalue"),
        unknown("radius ratio"),
        unknown("peak ratio"),
    )
    with given(angular >= 0, example=[angular == 0]):
        return root_between(
            _peak_polynomial(angular, ratio),
            by=ratio,
            start=8 / 3,
            end=_curved.photon_sphere_radius(1),
            rising_by=3,
            at=peak,
        )


@theorem
def the_scalar_potential_rises_then_falls():
    """The potential rises strictly to its stationary radius and falls strictly after it.

    Use x = r/M. The derivative in x has the same sign as the derivative in r.
    Factoring the slope polynomial about its root p gives
    Q(x) = (x-p)(l(l+1)(x+p-3) + 3). The second factor is positive for x > 2.
    """
    mass_, ratio = unknown("M", above=0), unknown("radius ratio", above=0)
    degree, peak = unknown("l"), unknown("peak ratio")
    ring = _curved.photon_sphere_radius(1)
    angular = degree * (degree + 1)
    example = [mass_ == 1, ratio == 4, degree == 0, peak == 8 / 3]
    with given(ratio > 2, degree >= 0, peak >= 8 / 3, example=example):
        slope = partial(regge_wheeler_potential(mass_, mass_ * ratio, degree), ratio)
        scale = mass_**2 * ratio**5 / 2
        factor = angular * (ratio + peak - ring) + 3
        with given(_peak_polynomial(angular, peak) == 0, example=example):
            return (
                show(slope * scale == (peak - ratio) * factor)
                and show(scale > 0)
                and show(factor > 0)
            )


@theorem
def the_peak_of_the_potential_approaches_the_light_ring():
    """The gap from the photon sphere is positive and at most 3M/(9 + 8l(l+1)).

    The bound tends to zero as the harmonic degree grows, at any fixed positive mass.
    For degree zero the peak is at 8M/3 and the bound is attained.
    """
    degree, peak = unknown("l"), unknown("peak ratio")
    angular = degree * (degree + 1)
    ring = _curved.photon_sphere_radius(1)
    gap = ring - peak
    example = [degree == 0, peak == 8 / 3]
    balance = _peak_polynomial(angular, peak) == 0
    with given(degree >= 0, peak >= 8 / 3, peak <= ring, balance, example=example):
        gap_identity = (3 + angular * peak) * gap == 1
        return (
            show(gap_identity)
            and show(gap > 0, using=[gap_identity])
            and show((9 + 8 * angular) * gap <= 3, using=[gap_identity])
        )


def _negative_unit_peak_curvature(angular, peak):
    """Minus the tortoise curvature at a stationary radius for M = 1."""
    ring = _curved.photon_sphere_radius(1)
    return 2 * _lapse(1, peak) ** 2 * (angular * (2 * peak - ring) + 3) / peak**5


@theorem
def the_peak_curvature_comes_from_the_tortoise_derivative():
    """At the stationary radius, V'' in tortoise radius is f² times the radial curvature.

    At unit mass the radial slope is -2 Q(r)/r⁵. At Q(r) = 0 only the
    derivative of Q contributes. With M restored, V'' scales as M⁻⁴.
    """
    radius, degree = unknown("r", above=0), unknown("l")
    angular = degree * (degree + 1)
    with given(
        radius >= 8 / 3,
        degree >= 0,
        _peak_polynomial(angular, radius) == 0,
        example=[radius == 8 / 3, degree == 0],
    ):
        potential = regge_wheeler_potential(1, radius, degree)
        slope = tortoise_derivative(1, radius, potential)
        curvature = tortoise_derivative(1, radius, slope)
        return show(curvature == -_negative_unit_peak_curvature(angular, radius))


_SCHUTZ_WILL = "Schutz and Will, ApJL 291, L33 (1985), doi:10.1086/184453"
_frequency, _damping, _height, _barrier = [
    unknown(name) for name in ("angular frequency", "damping rate", "peak height", "barrier term")
]
_peak_example = [_frequency == 2, _damping == 1, _height == 3, _barrier == 4]


def _positive_peak_terms(frequency, damping, height, barrier):
    """The frequency, damping rate, peak height and barrier term are positive."""
    return frequency > 0, damping > 0, height > 0, barrier > 0


@law(
    when=_positive_peak_terms,
    over=(_frequency, _damping, _height, _barrier),
    source=_SCHUTZ_WILL,
    example=_peak_example,
)
def schutz_will_peak_height(frequency, damping, height, barrier):
    """The real part of the first-order WKB squared frequency is the peak height V₀.

    Write the mode as exp(-i ω t) with ω = frequency - i damping.
    Use a smooth single barrier and large harmonic degree at fixed low overtone.
    The computed range checks positivity of the four input terms.
    """
    return frequency**2 - damping**2 == height


@law(
    when=_positive_peak_terms,
    over=(_frequency, _damping, _height, _barrier),
    source=_SCHUTZ_WILL,
    example=_peak_example,
)
def schutz_will_damping_product(frequency, damping, height, barrier):
    """Minus the imaginary part of ω² is (n + 1/2) sqrt(-2 V₀''), the barrier term.

    V₀'' uses tortoise radius. Use a smooth single barrier and large harmonic degree
    at fixed low overtone. The computed range checks positivity of the four input terms.
    """
    return 2 * frequency * damping == barrier


@law(
    when=_positive_peak_terms,
    over=(_frequency, _damping, _height, _barrier),
    from_=[schutz_will_peak_height, schutz_will_damping_product],
    example=_peak_example,
)
def schutz_will_frequency_quartic(frequency, damping, height, barrier):
    """Eliminating the damping rate leaves a quadratic in the squared real frequency.

    Use the positive root of that quadratic, then divide the barrier term by twice
    the real frequency to recover the damping rate. The derivation is exact within
    the first-order WKB approximation.
    """
    return 4 * frequency**4 - 4 * height * frequency**2 == barrier**2


def schutz_will_frequency(mass_, degree, overtone):
    """Return (real angular frequency, positive damping rate), in units G = c = 1.

    Use a positive mass, whole harmonic degree l ≥ 2 and n = 0 or 1.
    The approximation is for large l at fixed n. There is no finite-degree error
    bound here. Index n = 0 is the fundamental, the least-damped mode. Index n = 1
    is the first overtone. The l = 2 evaluation serves as a low-degree benchmark.
    Kerr's own gravitational modes require the Teukolsky equation.
    """
    _counting.no_truth_values(mass=mass_, degree=degree, overtone=overtone)
    if not mass_ > 0:
        raise ChemError("the mass must be positive")
    if not isinstance(degree, int) or degree < 2:
        raise ChemError("the degree must be a whole number at least two")
    if not isinstance(overtone, int) or overtone not in (0, 1):
        raise ChemError("the overtone must be zero or one")

    angular = degree * (degree + 1)
    # Solve Q(p) = 0 at unit mass, taking the positive root.
    linear = 3 - angular * _curved.photon_sphere_radius(1)
    peak = (sqrt(linear**2 + 32 * angular) - linear) / (2 * angular)
    height = regge_wheeler_potential(1, peak, degree)
    barrier = (overtone + 1 / 2) * sqrt(2 * _negative_unit_peak_curvature(angular, peak))
    frequency = sqrt((sqrt(height**2 + barrier**2) + height) / 2)
    damping = barrier / (2 * frequency)
    return frequency / mass_, damping / mass_


@theorem
def schutz_will_scalar_benchmark_for_gw150914():
    """The scalar benchmark lies inside the plotted 90% ringdown contour at t₀ = tM + 3 ms.

    Fig. 5 of Abbott et al., PRL 116, 221101 (2016, abbott-2016-ringdown), shows the joint posterior
    from fitting a damped sinusoid to the data. The start is 3 ms after the
    waveform-inferred merger time. The purple contour contains
    the rectangle 238 to 243 Hz by 3.3 to 3.7 ms, read from the axes. The midpoints
    of the contour's projections onto the axes are about 245 Hz and 6.1 ms.
    Relative to those midpoints the residuals are -4.4 Hz and -2.6 ms.
    See https://eprints.whiterose.ac.uk/id/eprint/116805/1/PhysRevLett.116.221101.pdf#page=7.

    At the paper's central detector-frame mass of 68 solar masses (inferred
    using a GR waveform and numerical-relativity fits), the l = 2, n = 0
    Schwarzschild scalar benchmark gives 240.6 Hz and 3.48 ms. The calculation
    is conditional on that mass. The comparison concerns the observed
    quadrupolar ringdown. Kerr's modes require the Teukolsky equation.
    """
    mass_time = 68 * _orbits.sun.pull / _constants.speed_of_light**3
    angular, damping = schutz_will_frequency(1, 2, 0)
    frequency = angular / (2 * pi * mass_time)
    decay = mass_time / damping
    frequency_residual = frequency - quantity("245 Hz")
    decay_residual = decay - quantity("0.0061 s")
    return (
        quantity("238 Hz") < frequency < quantity("243 Hz")
        and quantity("0.0033 s") < decay < quantity("0.0037 s")
        and quantity("-4.5 Hz") < frequency_residual < quantity("-4.3 Hz")
        and quantity("-0.0027 s") < decay_residual < quantity("-0.0025 s")
    )


def _rejects_flat_peak(law_):
    """Try the peak equation with no curvature term."""
    try:
        law_(2, 1, 3, 0)
    except ChemError:
        return True
    return False


@theorem
def the_schutz_will_equations_require_positive_peak_terms():
    """For a positive peak example the three equations hold, and a flat peak is refused."""
    return all(
        equation(2, 1, 3, 4) and _rejects_flat_peak(equation)
        for equation in (
            schutz_will_peak_height,
            schutz_will_damping_product,
            schutz_will_frequency_quartic,
        )
    )


def _mode_density(potential, mode, time_rate, outward_rate):
    """Energy per unit tortoise radius for a real mode."""
    return (time_rate**2 + outward_rate**2 + potential * mode**2) / 2


def mode_energy_density(mass_, radius, degree, mode, time_rate, outward_rate):
    """The energy density of one real scalar mode, with outward_rate taken in tortoise radius.

    Mass is positive, radius is strictly greater than twice the mass, and degree is
    nonnegative. For a complex mode, add the densities of its real and imaginary parts.
    """
    return _mode_density(
        regge_wheeler_potential(mass_, radius, degree), mode, time_rate, outward_rate
    )


def mode_energy_flux(time_rate, outward_rate):
    """The outward flux in tortoise radius for one real scalar mode."""
    return -time_rate * outward_rate


@theorem
def mode_energy_changes_by_boundary_flux():
    """The local balance is ∂t e + ∂r* j = R_t (R_tt - R_r*r* + V R).

    Here e is the density and j the outward flux for one real mode. The potential is
    independent of time. The quadratic below represents arbitrary second derivatives
    at any event: at the center its six coefficients give the value and all derivatives
    up to order two of a twice continuously differentiable mode. Thus the identity
    applies at each event, including for smooth profiles beyond quadratic ones.

    For a solution, integrating the balance gives conservation when the energy is finite,
    its time derivative may pass through the integral, and the flux tends to zero at both
    the horizon and spatial infinity. The program checks the local identity. Integrating
    arbitrary profiles over the full tortoise line is beyond the exponential-tail
    integral fragment of #285.
    """
    time, tortoise = unknown("t offset"), unknown("tortoise offset")
    value, velocity, slope = unknown("R"), unknown("R_t"), unknown("R_x")
    acceleration, mixed, curvature = unknown("R_tt"), unknown("R_tx"), unknown("R_xx")
    potential = unknown("fixed V")
    mode = (
        value
        + velocity * time
        + slope * tortoise
        + (acceleration * time**2 + 2 * mixed * time * tortoise + curvature * tortoise**2) / 2
    )
    time_rate, outward_rate = partial(mode, time), partial(mode, tortoise)
    density = _mode_density(potential, mode, time_rate, outward_rate)
    flux = mode_energy_flux(time_rate, outward_rate)
    residual = partial(time_rate, time) - partial(outward_rate, tortoise) + potential * mode
    return show(partial(density, time) + partial(flux, tortoise) == time_rate * residual)


@theorem
def a_nonzero_mode_has_positive_energy_density():
    """One exterior mode has nonnegative energy density, positive wherever its value is nonzero.

    With the finite-energy, zero-flux hypotheses of the balance law, conservation excludes a
    nonzero mode with an exponentially growing time factor: its positive integrated energy
    would grow as exp(2 s t) for growth rate s > 0. For complex modes use the sum of the
    real and imaginary energies. This is an energy argument for one mode; it gives neither
    pointwise decay nor a nonlinear stability theorem.
    """
    mass_, radius, degree = unknown("M", above=0), unknown("r", above=0), unknown("l")
    mode, time_rate, outward_rate = unknown("R"), unknown("R_t"), unknown("R_x")
    example = [mass_ == 1, radius == 4, degree == 0, mode == 1]
    with given(radius > 2 * mass_, degree >= 0, example=example):
        density = mode_energy_density(mass_, radius, degree, mode, time_rate, outward_rate)
        if not show(density >= 0):
            return False
        with given(mode**2 > 0, example=example):
            return show(density > 0)
