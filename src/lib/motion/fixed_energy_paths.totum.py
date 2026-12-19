"""Maupertuis's principle: at fixed energy, Newton's paths are stationary paths of ∫ p · dq.

For one body or a conservative system, write L = T - V. T is a smooth positive definite
quadratic form in the velocities, and V is a smooth, time-independent function of position.
Use any finite number of coordinates. The result holds on regular paths with E > V throughout.
At E = V the Jacobi metric degenerates, and at E < V there is no real velocity at that energy.

Jacobi's metric is 2(E - V) times the mass metric. Its length is the abbreviated action.
The fixed-endpoint first variation gives the Euler-Lagrange equation for this length.
The principle gives the shape of the path without choosing a time parametrization.
Physical elapsed time can be recovered separately from the path and energy by integrating
dt/ds = sqrt(T(q, dq/ds) / (E - V)). The time origin is free.

See Arnold, Mathematical Methods of Classical Mechanics, §46, Maupertuis' principle.
"""

from totum.units import middle as _middle

_calculus = use("calculus")
_least_action = use("least_action")


def _length_squared(kinetic, gap):
    """The square of the Jacobi length density, with T = half the mass norm squared."""
    return kinetic * (4 * gap)


def _value(term):
    return term.value if isinstance(term, _calculus.Series) else term


def _positive(number):
    if isinstance(number, Quantity):
        return number.least > 0
    return number > 0


def _require_regular(kinetic, gap):
    if not _positive(_value(gap)):
        raise ChemError("the abbreviated action requires that E is strictly above V along the path")
    if not _positive(_value(kinetic)):
        raise ChemError("the Jacobi path must have a nonzero tangent along the entire interval")


def jacobi_line_element_squared(kinetic, potential, energy, places, tangent):
    """Evaluate the Jacobi metric on a nonzero tangent twice, with E strictly above V."""
    moving = kinetic(places, tangent)
    gap = -potential(*places) + energy
    _require_regular(moving, gap)
    return _length_squared(moving, gap)


def abbreviated_action(kinetic, potential, energy, path, start, end):
    """Bound ∫ p · dq between increasing parameter limits, using Taylor quadrature.

    Supply T(q, w), V(*q), and path(s) returning (q, dq/ds), with matching coordinate counts.
    Each callable must accept the Taylor series and interval inputs used by calculus.
    Each interval piece must establish E > V and a nonzero tangent throughout.
    """

    def density(s):
        places, tangent = path(s)
        if not places or len(places) != len(tangent):
            raise ChemError("the path needs one tangent component for each position coordinate")
        return _calculus.root(
            jacobi_line_element_squared(kinetic, potential, energy, places, tangent)
        )

    if not start < end:
        raise ChemError("the path parameter must increase from start to end")
    return _calculus.integral(density, start, end, pieces=8, order=6)


def _regular(kinetic, potential, energy, places, tangent):
    """The potential is time independent, E is strictly above V, and the tangent is nonzero."""
    return _positive(energy - potential(*places)) and _positive(kinetic(places, tangent))


def _on_energy_shell(kinetic, potential, energy, places, speeds):
    """The potential is time independent, E is strictly above V, and T + V equals E."""
    return _regular(kinetic, potential, energy, places, speeds) and (
        kinetic(places, speeds) == energy - potential(*places)
    )


def _lagrangian(kinetic, potential, count):
    def lagrangian(*q_and_w):
        return kinetic(q_and_w[:count], q_and_w[count:]) - potential(*q_and_w[:count])

    return lagrangian


@law(when=_on_energy_shell)
def maupertuis(kinetic, potential, energy, places, speeds):
    """At physical speed, Jacobi and ordinary Lagrangian momenta and spatial slopes coincide.

    The identity holds everywhere on the regular energy shell. Both functions of time have
    the same momenta along a curve on that shell, so their time derivatives agree as well.
    Thus the two Euler-Lagrange residuals vanish together in every coordinate.
    """
    count = len(places)
    lagrangian = _lagrangian(kinetic, potential, count)
    variables = _calculus.variables(*places, *speeds, order=1)
    q, v = variables[:count], variables[count:]
    length2 = jacobi_line_element_squared(kinetic, potential, energy, q, v)
    # At physical speed the length density is 2T. Differentiate its square before
    # restricting to the energy shell, then divide by twice the density.
    twice_length = 4 * kinetic(places, speeds)
    slopes = [_calculus.derivative(length2, i).value / twice_length for i in range(2 * count)]
    lagrange_series = lagrangian(*variables)
    spatial = [_calculus.derivative(lagrange_series, i).value for i in range(count)]
    physical = [*spatial, *_least_action.momenta(lagrangian, places, speeds)]
    return all(agrees(jacobi, ordinary) for jacobi, ordinary in zip(slopes, physical, strict=True))


@law(when=_regular)
def jacobi_metric(kinetic, potential, energy, places, tangent):
    """Jacobi length is p · dq/ds with p evaluated at the fixed-energy physical speed."""
    gap, moving = energy - potential(*places), kinetic(places, tangent)
    lapse = sqrt(moving / gap)
    speed = tuple(w / lapse for w in tangent)
    p = _least_action.momenta(_lagrangian(kinetic, potential, len(places)), places, speed)
    return agrees(
        sqrt(jacobi_line_element_squared(kinetic, potential, energy, places, tangent)),
        sum(pi * wi for pi, wi in zip(p, tangent, strict=True)),
    )


def _forward(kinetic, potential, energy, places, tangent, scale):
    """The potential is time independent, E is strictly above V, the tangent is nonzero,
    and the parameter changes at a positive rate.
    """
    return _regular(kinetic, potential, energy, places, tangent) and scale > 0


@law(when=_forward)
def path_without_time(kinetic, potential, energy, places, tangent, scale):
    """Rescaling the tangent by a positive rate rescales the length density by that rate.

    The parameter differential scales inversely, leaving the action and stationary paths
    unchanged. The stationary-path equation supplies no preferred clock.
    """
    faster = tuple(scale * w for w in tangent)
    before = jacobi_line_element_squared(kinetic, potential, energy, places, tangent)
    after = jacobi_line_element_squared(kinetic, potential, energy, places, faster)
    return agrees(after, scale**2 * before)


@theorem
def jacobi_and_lagrange_have_the_same_equations_at_fixed_energy():
    """Certify the derivative identity in any coordinate, for arbitrary local T and V.

    Kinetic energy and potential slopes are independent unknowns. At a point only
    their first derivatives enter the two gradients. For a velocity coordinate the
    potential slope is zero. The same equality holds in each coordinate, without a
    bound on their number. On a fixed-energy curve the equality of the momentum
    functions gives equality of their derivatives, hence both directions of the
    stationary-path equivalence.
    """
    s = unknown("coordinate_displacement")
    k = unknown("kinetic_energy", above=0)
    dk, dv = unknown("kinetic_slope"), unknown("potential_slope")
    # Only the first-order jet matters. The constant gap equals k at s = 0.
    moving = k + dk * s
    gap = k - dv * s
    squared_slope = partial(_length_squared(moving, gap), s)
    lagrange_slope = partial(moving + gap, s)
    with given(s == 0):
        return show(squared_slope == 4 * k * lagrange_slope)


@theorem
def length_is_momentum_and_does_not_choose_a_clock():
    """Certify the length and clock identities for arbitrary positive kinetic energy and lapse.

    Quadratic T has T(q, dq/ds) = lapse² (E - V) and p · dq/ds = 2 lapse (E - V).
    A positive square root is unique. A forward parameter change with rate c
    multiplies the density by c and divides ds by c, even if c varies along the path.
    Physical time is recovered with the separate energy relation for lapse.
    """
    gap = unknown("energy_above_potential", above=0)
    lapse = unknown("time_per_parameter", above=0)
    scale = unknown("parameter_rate", above=0)
    ds = unknown("parameter_element")
    k = unknown("kinetic_energy_at_physical_speed", above=0)
    factor = unknown("velocity_scale")
    # Differentiating T(q, factor * v) gives p(q, factor * v) · v by the chain rule.
    assert show(partial(factor**2 * k, factor) == 2 * factor * k)
    moving = lapse**2 * gap
    momentum = 2 * lapse * gap
    assert show(_length_squared(moving, gap) == momentum**2)
    assert show(_length_squared(scale**2 * moving, gap) == (scale * momentum) ** 2)
    return show(scale * momentum * (ds / scale) == momentum * ds)


def _unit_kinetic(q, w):
    return sum(v**2 for v in w) / 2


def _spring_well(x, y):
    return (x**2 + y**2) / 2


def _kepler_well(x, y):
    return -1 / _calculus.root(x**2 + y**2)


def _newton_arc(z, kind):
    """Exact Newton solutions in a rational parameter and their parameter rates dz/dt."""
    cosine, sine = (1 - z**2) / (1 + z**2), 2 * z / (1 + z**2)
    if kind == "harmonic":
        return (2 * cosine, sine), (1 + z**2) / 2
    e = exact("3/5")
    radius = 1 - e * cosine
    return (cosine - e, exact("4/5") * sine), (1 + z**2) / (2 * radius)


@theorem
def the_reference_arcs_solve_newtons_force_equations():
    """The spring ellipse and eccentric Kepler ellipse satisfy their force laws identically."""
    z = unknown("half_angle_tangent")
    for kind in ("harmonic", "kepler"):
        (x, y), pace = _newton_arc(z, kind)
        u, v = partial(x, z) * pace, partial(y, z) * pace
        if kind == "harmonic":
            assert show(partial(u, z) * pace == -x)
            assert show(partial(v, z) * pace == -y)
            assert show((u**2 + v**2 + x**2 + y**2) / 2 == exact("5/2"))
        else:
            # Since x = cos(anomaly) - e, r = 1 - e cos(anomaly).
            e = exact("3/5")
            r = 1 - e * (x + e)
            assert show(x**2 + y**2 == r**2)
            assert show(r > 0, using=[z**2 >= 0])
            assert show(partial(u, z) * pace == -x / r**3)
            assert show(partial(v, z) * pace == -y / r**3)
            assert show((u**2 + v**2) / 2 - 1 / r == -exact("1/2"))
    return True


# The endpoints are z = ±1/7 for each Newton solution. Only the endpoints and
# energy go to the action search. It never sees the Newton midpoint or timing.
_cases = {
    "harmonic": (exact("48/25"), exact("7/25"), exact("5/2"), _spring_well),
    "kepler": (exact("9/25"), exact("28/125"), -exact("1/2"), _kepler_well),
}


def _two_arcs(kind):
    """The stated dimensionless harmonic or Kepler arc between z = -1/7 and z = 1/7."""
    return kind in ("harmonic", "kepler")


def _newton_midpoint(kind):
    """Read x at the symmetry crossing y = 0 on the exact Newton arc."""
    return _newton_arc(exact(0), kind)[0][0]


@reduction(
    of=_newton_midpoint,
    when=_two_arcs,
    tried=[("harmonic",), ("kepler",)],
    within=exact("0.01"),
)
def midpoint_by_action(kind):
    """Compare the x coordinate at y = 0 with the exact solution of Newton's force equation.

    Search 17 parabolic paths with common endpoints and fixed energy. The bends run
    from 0 to 0.12 in increments of 0.0075. Check the action bounds separate the winner
    from every other candidate. The comparison is for these two short arcs.
    """
    x, y, energy, potential = _cases[kind]
    trials = []
    for n in range(17):
        bend = n * exact("0.0075")

        def path(s, bend=bend):
            return (bend * (1 - s**2) + x, s * y), (-2 * bend * s, y)

        action = abbreviated_action(_unit_kinetic, potential, energy, path, -1, 1)
        trials.append((action, x + bend))
    winner = min(trials, key=lambda trial: _middle(trial[0]))
    if any(winner[0].most >= trial[0].least for trial in trials if trial is not winner):
        raise ChemError("the action bounds must separate the best bend from every other bend")
    return winner[1]


@theorem
def mercury_apsides_match_the_elliptic_shape():
    """The Kepler ellipse agrees with the reported apsides of Mercury to four significant figures.

    The JPL 1800 to 2050 fit supplies the J2000 semimajor axis and eccentricity. The
    NASA Mercury Fact Sheet tabulates the two apsides separately, to 1000 km.
    The ±500 km bounds account for rounding only. Both references describe a fitted
    orbit. This is a shape consistency check, since Newton's law fits it too.
    """
    use("sources")
    orbits = use("orbits")
    near = measured("46000000(500) km", "nasa-mercury-fact-sheet")
    far = measured("69818000(500) km", "nasa-mercury-fact-sheet")
    allowance = exact("0.0001")
    return (
        abs(orbits.distance_at(orbits.mercury_orbit, 0) - near) < allowance * near
        and abs(orbits.distance_at(orbits.mercury_orbit, pi) - far) < allowance * far
    )


@theorem
def the_laws_require_a_regular_path_at_fixed_energy():
    """Check a free particle with speed 2 and refuse a wrong energy and a stopped clock."""
    q, w, energy = (exact(0),), (exact(2),), exact(2)

    def free(x):
        return 0 * x

    return (
        maupertuis(_unit_kinetic, free, energy, q, w)
        and not maupertuis.applies(_unit_kinetic, free, energy + 1, q, w)
        and jacobi_metric(_unit_kinetic, free, energy, q, w)
        and not jacobi_metric.applies(_unit_kinetic, free, exact(0), q, w)
        and path_without_time(_unit_kinetic, free, energy, q, w, exact(3))
        and not path_without_time.applies(_unit_kinetic, free, energy, q, w, exact(0))
        and midpoint_by_action.applies("harmonic")
        and not midpoint_by_action.applies("pendulum")
    )
