"""A wide third body, averaged over many orbits, trades an inner orbit's tilt for its stretch.

A planet or a star that circles one member of a wide pair on a tilted orbit does not keep its
shape. Averaged over both orbits, the outer body's pull feeds the inner orbit's tilt into its
eccentricity and back: the orbit stretches as it settles towards the outer plane, and rounds again
as it tilts away. Kozai (1962) found this for asteroids pushed by Jupiter and Lidov (1962) for
satellites, and it is why a planet on a tilted wide orbit can end up skimming its star. The cycle
only runs if the orbit starts tilted by more than about 39 degrees from the outer plane.

The cycle here is the quadrupole order of the averaged pull, with the inner body too light to
count (the test-particle limit) and the outer orbit circular. Outside that limit the inner orbit's
own share of the angular momentum matters, the part of it along the outer orbit stops being
conserved, and the eccentric Kozai-Lidov effect can turn the orbit right over; none of that is
here. The tilt is given throughout as its cosine, which is what the averaged motion is rational
in, and the claims are made about squares, because the conserved quantity itself carries a square
root and would not be exact.

The averaged quadrupole is here too, in a form that holds for two settings. Its shape is
Phi = 1 - 6 e^2 - 3 j^2 + 15 e_N^2, for an inner orbit of eccentricity e, with
j = sqrt(1 - e^2) cos i and e_N = e sin i sin omega, where the tilt i and the turn omega are
measured from an axis N. A quarter of it is the mean, over one inner orbit, of (r / a)^2 P_2 of the
angle between the inner separation and N. So a far body held still along N, at distance R, gives
the pair an averaged energy of -G m3 a^2 Phi / (4 R^3) per unit of its reduced mass; and a far body
on a circle of radius a3 about the axis N, averaged over its orbit too, gives
+G m3 a^2 Phi / (8 a3^3), because the mean of P_2 over a circle is -1/2 of P_2 about its axis
(Tremaine and Yavetz 2014, eqs. 17 and 18; the second is Kozai's and Lidov's of 1962). The shape is
written in Kozai's elements too: eta = sqrt(1 - e^2), the inner orbit's spin over that of a round
orbit of the same size; h = eta cos i; and sin omega. Near a round orbit, where omega has no
meaning, it is written in k = e cos omega and l = e sin omega. Its slopes are written out, and so
are the motions they give by Hamilton's equations in Delaunay's elements, with signs that differ
between the two settings: eta' = eps Phi_omega and omega' = -eps Phi_eta for the body held still,
with the pace eps; eta' = -kappa Phi_omega and omega' = kappa Phi_eta for the body on a circle,
with the pace kappa.

What this does not do: it is checked against the closed forms of its sources and against the mean
of the pointwise quadrupole of `far_body_tides` over one orbit and over two (a test shows the -1/2
of the circle for every separation, with an exact integral), and not against an
observed triple or against the unaveraged three bodies of `interacting_bodies`. One cycle runs over
thousands of inner orbits, which is far too long to follow step by step here, so no `@reduction`
holds an averaged motion against the motion it replaces. The outer orbit is a circle: an
eccentric one would change the unit by (1 - e3^2)^(-3/2) at this order (Naoz 2016), which is not
checked here. What the first order does for the Moon, whose perigee it turns half as fast as it is
seen to turn, is in `solar_system`, beside the Moon.
"""

_tides = use("far_body_tides")

# cos^2 of the tilt that the cycle needs, from Naoz (2016) eq. (21). The angles themselves,
# 39.2 and 140.77 degrees, are the Kozai angles.
kozai_tilt_squared = exact("3/5")


def _a_cosine(**named):
    """Refuse a tilt that is not the cosine of an angle."""
    for name, value in named.items():
        if not -1 <= value <= 1:
            raise ChemError(f"the {name.replace('_', ' ')} is a cosine, from -1 to 1, not {value}")


def _an_eccentricity(**named):
    """Refuse an eccentricity that is not that of a closed orbit."""
    for name, value in named.items():
        if not 0 <= value < 1:
            raise ChemError(
                f"the {name.replace('_', ' ')} is that of a closed orbit, from 0 below 1,"
                f" not {value}"
            )


def tilt_constant(eccentricity, tilt):
    """The square of what the cycle keeps: (1 - e^2) cos^2 i.

    Naoz (2016) eq. (17) keeps sqrt(1 - e^2) cos i, the part of the inner orbit's angular momentum
    along the outer orbit. That root is not exact, so claims are made about this square of it.
    """
    _an_eccentricity(eccentricity=eccentricity)
    _a_cosine(tilt=tilt)
    return (1 - eccentricity**2) * tilt**2


def greatest_eccentricity_squared(start_tilt):
    """The square of the furthest an orbit that starts round is stretched: 1 - (5/3) cos^2 i_0.

    Naoz (2016) eq. (20), for an orbit that starts round with its closest point along the line of
    nodes. The eccentricity itself is a square root, which is not exact, so claims are made about
    this. It is negative, and the cycle does not run, for a tilt whose cosine squared is above 3/5.
    """
    _a_cosine(start_tilt=start_tilt)
    return 1 - 5 * start_tilt**2 / 3


def _two_moments_of_one_cycle(eccentricity, tilt, start_eccentricity, start_tilt):
    """Both eccentricities are those of a closed orbit, from 0 below 1, and both tilts are
    cosines, from -1 to 1.
    """
    return (
        0 <= eccentricity < 1
        and 0 <= start_eccentricity < 1
        and -1 <= tilt <= 1
        and -1 <= start_tilt <= 1
    )


@law(
    when=_two_moments_of_one_cycle,
    source=(
        "Naoz, The Eccentric Kozai-Lidov Effect and Its Applications (2016), "
        "doi:10.1146/annurev-astro-081915-023315, eq. (17)"
    ),
)
def a_cycle_trades_tilt_for_stretch(eccentricity, tilt, start_eccentricity, start_tilt):
    """Through the cycle (1 - e^2) cos^2 i does not change: an orbit buys stretch with tilt.

    So the orbit is at its most stretched just as it is at its least tilted. For the test-particle
    limit at quadrupole order, with the outer orbit circular; outside it this is not conserved.
    """
    return agrees(tilt_constant(eccentricity, tilt), tilt_constant(start_eccentricity, start_tilt))


def _tilted_enough_to_run(greatest, start_tilt):
    """The orbit is tilted far enough for the cycle to run, so the cosine of the starting tilt
    squared is under 3/5, and the greatest eccentricity is that of a closed orbit, from 0 below 1.
    """
    return -1 <= start_tilt <= 1 and start_tilt**2 < kozai_tilt_squared and 0 <= greatest < 1


@law(
    when=_tilted_enough_to_run,
    source=(
        "Naoz, The Eccentric Kozai-Lidov Effect and Its Applications (2016), "
        "doi:10.1146/annurev-astro-081915-023315, eq. (20)"
    ),
)
def a_round_start_fixes_the_greatest_stretch(greatest, start_tilt):
    """An orbit that starts round stretches to e^2 = 1 - (5/3) cos^2 i_0 and no further.

    For an orbit that starts round with its closest point along the line of nodes; starting with
    some stretch already, or at another angle, the cycle reaches somewhere else.
    """
    return agrees(greatest**2, greatest_eccentricity_squared(start_tilt))


@theorem
def the_cycle_needs_a_tilt_of_39_2_degrees():
    """The Kozai angles: cos^2 i = 3/5 is 39.2 and 140.77 degrees, as Naoz (2016) eq. (21) says.

    Totum has no inverse cosine, so each quoted angle is bracketed instead: the cosine squared is
    taken at both ends of the rounding of the figure in the paper, 39.2 give or take half of the
    last digit and 140.77 give or take half of its last, and 3/5 is shown to lie between them.
    Right at the critical tilt an orbit that starts round stays round, and beyond it the cycle has
    no greatest stretch to reach, so the law refuses the case.
    """
    half_circle = 180

    # 39.2 degrees, at the half-digit each side of the figure as the paper quotes it. The cosine
    # squared falls as the angle grows, so the wider angle gives the smaller value.
    near_small = cos(exact("39.25") * pi / half_circle) ** 2
    near_large = cos(exact("39.15") * pi / half_circle) ** 2

    # 140.77 degrees, the same way. Past the critical angle the cosine grows in size again, so
    # here it is the wider angle that gives the larger value.
    far_small = cos(exact("140.765") * pi / half_circle) ** 2
    far_large = cos(exact("140.775") * pi / half_circle) ** 2

    brackets = (
        near_small.most < kozai_tilt_squared < near_large.least
        and far_small.most < kozai_tilt_squared < far_large.least
    )

    # At the critical tilt an orbit that starts round stays round. Its cosine is the root of 3/5,
    # which is not exact, so the greatest stretch there is only shown to be consistent with zero.
    stays_round = agrees(greatest_eccentricity_squared(sqrt(kozai_tilt_squared)), 0)

    # Tilted further than that, at a cosine of 1/2, the orbit does stretch, to 7/12.
    inside = a_round_start_fixes_the_greatest_stretch(sqrt(exact("7/12")), exact("1/2"))

    return (
        brackets
        and stays_round
        and inside
        and not a_round_start_fixes_the_greatest_stretch(0, exact("1/2"))
        and not a_round_start_fixes_the_greatest_stretch.applies(0, exact("4/5"))
    )


@theorem
def an_orbit_that_starts_round_is_most_stretched_at_the_kozai_angle():
    """Whatever tilt it starts from, a round orbit reaches its greatest stretch at cos^2 i = 3/5.

    This holds the two laws against each other. Keeping (1 - e^2) cos^2 i from a round start gives
    cos^2 i_0, and eq. (20) gives 1 - e_max^2 = (5/3) cos^2 i_0, so the tilt at the greatest
    stretch is 3/5 exactly and does not depend on where the cycle began. Checked at three starting
    tilts, with the perpendicular case, where the orbit stretches all the way to a fall straight
    in, shown to be refused as an orbit that is no longer closed.
    """
    for start_tilt in (exact("1/2"), exact("3/5"), exact("1/5")):
        greatest_squared = greatest_eccentricity_squared(start_tilt)

        # The tilt at the greatest stretch, from what the cycle keeps.
        kept = tilt_constant(0, start_tilt)
        tilt_there_squared = kept / (1 - greatest_squared)
        if tilt_there_squared != kozai_tilt_squared:
            return False

        # The two laws agree about that moment.
        greatest = sqrt(greatest_squared)
        if not a_round_start_fixes_the_greatest_stretch(greatest, start_tilt):
            return False
        if not a_cycle_trades_tilt_for_stretch(greatest, sqrt(tilt_there_squared), 0, start_tilt):
            return False

    # Straight up from the outer plane the orbit stretches to a fall straight in, which is no
    # longer a closed orbit, so neither law will take that moment.
    return (
        greatest_eccentricity_squared(0) == 1
        and not a_round_start_fixes_the_greatest_stretch.applies(1, 0)
        and not a_cycle_trades_tilt_for_stretch.applies(1, 0, 0, 0)
    )


# ---- The averaged quadrupole: its shape, its slopes, and the two motions it drives ----


def _a_number(value):
    """Whether a value is a number to check, and not an unknown of a claim."""
    return not isinstance(value, Unknown)


def _least(value):
    """The least a number may be: its lower bound if it carries one, or itself."""
    return value.least if hasattr(value, "least") else value


def _most(value):
    """The most a number may be: its upper bound if it carries one, or itself."""
    return value.most if hasattr(value, "most") else value


def _surely_above(value, high):
    """Whether all of a number is above a bound, each with its rounding, if it has one."""
    return _least(value) > _most(high)


def _surely_below(value, low):
    """Whether all of a number is below a bound, each with its rounding, if it has one."""
    return _most(value) < _least(low)


def _outside(value, low, high, name, *, open_high=False):
    """Refuse a number that is surely below `low` or above `high` (or at it, for an open end).

    A number with an error bound, or a bound with one, is refused only when all of the number is
    outside all of the bound, as a rounded sine of an angle at the edge may be.
    """
    if not _a_number(value):
        return
    beyond = _least(value) >= _most(high) if open_high else _surely_above(value, high)
    if _surely_below(value, low) or beyond:
        end = "below" if open_high else "to"
        raise ChemError(f"{name} is from {low} {end} {high}, not {value}")


def _a_kepler_shape(stretch_squared, axis_spin_squared, axis_stretch_squared):
    """Refuse squares, given as numbers, that no closed Kepler orbit has.

    Each square has its range, and the three together must be an orbit's: with j^2 =
    (1 - e^2) cos^2 i and e_N^2 = e^2 sin^2 i sin^2 omega, an orbit has
    (1 - e^2) e_N^2 <= e^2 (1 - e^2 - j^2).
    """
    _outside(stretch_squared, 0, 1, "e^2", open_high=True)
    numbers = _a_number(stretch_squared)
    _outside(axis_spin_squared, 0, 1 - stretch_squared if numbers else 1, "j^2")
    _outside(axis_stretch_squared, 0, stretch_squared if numbers else 1, "e_N^2")
    squares = (stretch_squared, axis_spin_squared, axis_stretch_squared)
    if all(_a_number(square) for square in squares):
        room = stretch_squared * (1 - stretch_squared - axis_spin_squared)
        if _surely_above((1 - stretch_squared) * axis_stretch_squared, room):
            raise ChemError(
                f"no orbit has e^2 = {stretch_squared}, j^2 = {axis_spin_squared} and"
                f" e_N^2 = {axis_stretch_squared}: it needs (1 - e^2) e_N^2 <= e^2 (1 - e^2 - j^2)"
            )


def _kozai_elements(spin, axis_spin_squared, turn_sine, turn_cosine=None):
    """Refuse elements, given as numbers, that no closed tilted orbit has.

    A sine and a cosine of omega given together, both as numbers, must be an angle's: a pair whose
    squares surely do not add up to 1 is refused.
    """
    if _a_number(spin) and not _most(spin) > 0:
        raise ChemError(f"eta = sqrt(1 - e^2) is above 0 and at most 1, not {spin}")
    _outside(spin, 0, 1, "eta")
    _outside(axis_spin_squared, 0, spin**2 if _a_number(spin) else 1, "h^2")
    _outside(turn_sine, -1, 1, "sin omega")
    if turn_cosine is not None:
        _outside(turn_cosine, -1, 1, "cos omega")
        # Each may be in its range and the two still be no angle's: sin^2 + cos^2 must be 1.
        if _a_number(turn_sine) and _a_number(turn_cosine):
            circle = turn_sine**2 + turn_cosine**2
            if _surely_above(circle, 1) or _surely_below(circle, 1):
                raise ChemError(
                    f"no angle has sin omega = {turn_sine} and cos omega = {turn_cosine}:"
                    " their squares add up to 1"
                )


def _near_round(round_k, round_l, axis_spin_squared):
    """Refuse k, l and h^2, given as numbers, that no closed tilted orbit near round has.

    x = 1 - k^2 - l^2 is eta^2, above 0 and at most 1, and h^2 is at most it. No root is taken.
    """
    x = 1 - round_k**2 - round_l**2
    if _a_number(x) and not _most(x) > 0:
        raise ChemError(f"1 - k^2 - l^2 = eta^2 is above zero, not {x}")
    _outside(axis_spin_squared, 0, x if _a_number(x) else 1, "h^2")


def _a_pace(pace):
    """Refuse a pace, given as a number, that is not above zero. It may carry a unit."""
    if _a_number(pace) and not _most(pace) > 0:
        raise ChemError(f"the pace of an averaged motion is above zero, not {pace}")


def quadrupole_shape(stretch_squared, axis_spin_squared, axis_stretch_squared):
    """The shape of the averaged quadrupole: Phi = 1 - 6 e^2 - 3 j^2 + 15 e_N^2.

    For a Kepler ellipse of eccentricity e and an axis N: `stretch_squared` is e^2;
    `axis_spin_squared` is j^2, with j = sqrt(1 - e^2) cos i; and `axis_stretch_squared` is
    e_N^2 = e^2 sin^2 i sin^2 omega, where the tilt i and the turn omega of the closest point from
    the line of nodes are measured from N. Phi / 4 is the mean over one orbit, weighted by time, of
    (r / a)^2 P_2 of the angle between the separation and N (Tremaine and Yavetz 2014, eqs. 16 and
    17): `one_orbit_mean` holds
    it against the pointwise term of `far_body_tides`. It is -8 times phi_Quad of Katz, Dong and
    Malhotra (2011), eq. 2. Only squares enter, so no root is needed. Exact for every closed orbit
    and every axis; numbers outside those squares are refused.
    """
    _a_kepler_shape(stretch_squared, axis_spin_squared, axis_stretch_squared)
    return 1 - 6 * stretch_squared - 3 * axis_spin_squared + 15 * axis_stretch_squared


def quadrupole_shape_in_elements(spin, axis_spin_squared, turn_sine):
    """The shape in Kozai's elements: -5 + 6 eta^2 - 3 h^2 + 15 (1 - eta^2)(1 - h^2 / eta^2) S^2.

    `spin` is eta = sqrt(1 - e^2), above 0 and at most 1; `axis_spin_squared` is h^2, with
    h = eta cos i, at most eta^2; `turn_sine` is S = sin omega. It is `quadrupole_shape` with
    e^2 = 1 - eta^2 and e_N^2 = e^2 sin^2 i S^2, where sin^2 i = 1 - h^2 / eta^2.
    """
    _kozai_elements(spin, axis_spin_squared, turn_sine)
    stretch_squared = 1 - spin**2
    tilt_sine_squared = 1 - axis_spin_squared / spin**2
    return quadrupole_shape(
        stretch_squared, axis_spin_squared, stretch_squared * tilt_sine_squared * turn_sine**2
    )


def spin_slope(spin, axis_spin_squared, turn_sine):
    """How the shape changes with eta while h and omega stay: Phi_eta.

    It is 12 eta + 30 S^2 (h^2 / eta^3 - eta), with the arguments of
    `quadrupole_shape_in_elements`. Written out; `the_slopes_are_the_shapes_own` shows that it is
    the derivative for every case.
    """
    _kozai_elements(spin, axis_spin_squared, turn_sine)
    return 12 * spin + 30 * turn_sine**2 * (axis_spin_squared / spin**3 - spin)


def turn_slope(spin, axis_spin_squared, turn_sine, turn_cosine):
    """How the shape changes with omega: Phi_omega = 30 (1 - eta^2)(1 - h^2 / eta^2) S C.

    `turn_cosine` is C = cos omega. Written out, as `spin_slope` is.
    """
    _kozai_elements(spin, axis_spin_squared, turn_sine, turn_cosine)
    return 30 * (1 - spin**2) * (1 - axis_spin_squared / spin**2) * turn_sine * turn_cosine


def node_slope(spin, axis_spin, turn_sine):
    """How the shape changes with h while eta and omega stay: Phi_h.

    It is -6 h - 30 h S^2 (1 - eta^2) / eta^2. Here `axis_spin` is h itself, not its square.
    Written out, as `spin_slope` is. It turns the line of nodes.
    """
    _kozai_elements(spin, axis_spin**2, turn_sine)
    return -6 * axis_spin - 30 * axis_spin * turn_sine**2 * (1 - spin**2) / spin**2


def quadrupole_shape_near_round(round_k, round_l, axis_spin_squared):
    """The shape near a round orbit, in k = e cos omega and l = e sin omega.

    1 - 6 (k^2 + l^2) - 3 h^2 + 15 l^2 (1 - h^2 / x), with x = 1 - k^2 - l^2 = eta^2 above zero and
    h^2 at most x: `quadrupole_shape` with e_N^2 = l^2 sin^2 i. Omega has no meaning at e = 0, so a
    round orbit is a point inside this chart.
    """
    _near_round(round_k, round_l, axis_spin_squared)
    x = 1 - round_k**2 - round_l**2
    return quadrupole_shape(
        round_k**2 + round_l**2, axis_spin_squared, round_l**2 * (1 - axis_spin_squared / x)
    )


def round_slopes(round_k, round_l, axis_spin_squared):
    """How the shape changes with k and with l: (Phi_k, Phi_l), written out.

    Phi_k = -12 k - 30 k l^2 h^2 / x^2 and Phi_l = -12 l + 30 l (1 - h^2 / x) - 30 l^3 h^2 / x^2,
    with x = 1 - k^2 - l^2. `the_slopes_are_the_shapes_own` shows them to be the derivatives of
    `quadrupole_shape_near_round`.
    """
    _near_round(round_k, round_l, axis_spin_squared)
    x = 1 - round_k**2 - round_l**2
    inverse = 1 / x
    across = -12 * round_k - 30 * round_k * round_l**2 * axis_spin_squared * inverse**2
    along = -12 * round_l + 30 * round_l * (1 - axis_spin_squared * inverse)
    return across, along - 30 * round_l**3 * axis_spin_squared * inverse**2


def fixed_far_body_motion(spin, axis_spin_squared, turn_sine, turn_cosine, pace):
    """How eta, sin omega and cos omega change in the tide of a far body held still along N.

    Averaged over the inner orbit, the energy is H = -G m3 a^2 Phi / (4 R^3) per unit of the pair's
    reduced mass, so Hamilton's equations in Delaunay's elements give eta' = eps Phi_omega and
    omega' = -eps Phi_eta, with omega carried by its sine and cosine (S' = C omega', C' =
    -S omega'). `pace` is eps = G m3 a^2 / (4 R^3 sqrt(G (m1 + m2) a)), above zero. h does not
    change. It holds at quadrupole order, while the far body is far (R much more than a) and the
    orbit changes slowly against one turn of it. Rates for `lasts` or `goes`: pass unknowns.
    """
    _a_pace(pace)
    turn_rate = -pace * spin_slope(spin, axis_spin_squared, turn_sine)
    return [
        (spin, pace * turn_slope(spin, axis_spin_squared, turn_sine, turn_cosine)),
        (turn_sine, turn_cosine * turn_rate),
        (turn_cosine, -turn_sine * turn_rate),
    ]


def fixed_far_body_motion_near_round(round_k, round_l, axis_spin_squared, pace):
    """The same motion near a round orbit: k' = -eps eta Phi_l and l' = eps eta Phi_k.

    With eta = sqrt(1 - k^2 - l^2), from the elements by the chain rule: Phi_omega = k Phi_l -
    l Phi_k and Phi_eta = -(eta / e^2)(k Phi_k + l Phi_l). `pace` is eps, as for
    `fixed_far_body_motion`. Rates for `lasts` or `goes`: pass unknowns.
    """
    _a_pace(pace)
    spin = sqrt(1 - round_k**2 - round_l**2)
    across, along = round_slopes(round_k, round_l, axis_spin_squared)
    return [(round_k, -pace * spin * along), (round_l, pace * spin * across)]


def orbiting_far_body_motion(spin, axis_spin_squared, turn_sine, turn_cosine, pace):
    """How eta, sin omega and cos omega change when the far body goes round a circle about N.

    Averaged over both orbits the energy is H = +G m3 a^2 Phi / (8 a3^3), so eta' = -kappa Phi_omega
    and omega' = kappa Phi_eta (Holman, Touma and Tremaine 1997), carried as in
    `fixed_far_body_motion`. `pace` is kappa = G m3 a^2 / (8 a3^3 sqrt(G (m1 + m2) a)), above zero.
    The node turns at Omega' = kappa Phi_h, which no rate here needs. It holds at quadrupole order,
    for an inner body too light to count, an outer orbit that is a circle, and an inner orbit that
    changes slowly against one outer orbit. Rates for `lasts` or `goes`: pass unknowns.
    """
    _a_pace(pace)
    turn_rate = pace * spin_slope(spin, axis_spin_squared, turn_sine)
    return [
        (spin, -pace * turn_slope(spin, axis_spin_squared, turn_sine, turn_cosine)),
        (turn_sine, turn_cosine * turn_rate),
        (turn_cosine, -turn_sine * turn_rate),
    ]


def _orbit_frame(eccentricity, tilt, turn):
    """The places of an inner orbit at 6 even steps of its eccentric anomaly, with their weights."""
    tilt_sine, spin = sqrt(1 - tilt**2), sqrt(1 - eccentricity**2)
    closest = (cos(turn), sin(turn) * tilt, sin(turn) * tilt_sine)
    across = (-sin(turn), cos(turn) * tilt, cos(turn) * tilt_sine)
    for j in range(6):
        angle = 2 * pi * j / 6
        place = [
            (cos(angle) - eccentricity) * closest[i] + spin * sin(angle) * across[i]
            for i in range(3)
        ]
        yield place, 1 - eccentricity * cos(angle)


def _term(place, towards):
    """The quadrupole term (r / a)^2 P_2 of far_body_tides, for a place and a unit direction."""
    along = sum(place[i] * towards[i] for i in range(3))
    return _tides.multipole(2, along, sum(x**2 for x in place), 1)


def _one_orbit_by_sampling(eccentricity, tilt, turn):
    """Put the inner body at 6 points of its orbit, even in its eccentric anomaly and weighted by
    the time spent there, and average the quadrupole term of far_body_tides about the axis.
    """
    total = 0
    for place, weight in _orbit_frame(eccentricity, tilt, turn):
        total = total + weight * _term(place, (0, 0, 1))
    return total / 6


def _a_closed_tilted_orbit(eccentricity, tilt, turn):
    """The eccentricity is that of a closed orbit, from 0 below 1, and the tilt is a cosine, from -1
    to 1.
    """
    return (
        not _surely_below(eccentricity, 0)
        and _least(eccentricity) < 1
        and not _surely_below(tilt, -1)
        and not _surely_above(tilt, 1)
    )


_TRIED = [
    # A round orbit at right angles to the axis; a tilted stretched one; one along the axis and
    # nearly a line; one tilted backwards; and one at the critical tilt of the cycle.
    (exact(0), exact(1), 0 * pi),
    (exact("1/2"), exact("1/2"), pi / 3),
    (exact("9/10"), exact(0), pi / 2),
    (exact("3/10"), exact("-4/5"), exact(1)),
    (exact("3/5"), exact("4/5"), pi / 4),
]


def _shape_of(eccentricity, tilt, turn):
    """The shape of an orbit of eccentricity e, tilt cosine cos i and turn omega."""
    stretch_squared = eccentricity**2
    return quadrupole_shape(
        stretch_squared,
        (1 - stretch_squared) * tilt**2,
        stretch_squared * (1 - tilt**2) * sin(turn) ** 2,
    )


@reduction(
    of=_one_orbit_by_sampling, when=_a_closed_tilted_orbit, tried=_TRIED, within=exact("1e-12")
)
def one_orbit_mean(eccentricity, tilt, turn):
    """The mean of (r / a)^2 P_2 about an axis N over one orbit: a quarter of its shape.

    e is the eccentricity, cos i the cosine of the tilt from N, and omega the turn of the closest
    point from the line of nodes. The term is a sum of sines and cosines of the eccentric anomaly of
    degree 3 with the weight, so 6 even points give its mean exactly, and the two differ by the
    rounding of sines and cosines alone. A far body held still along N at distance R gives the pair
    -G m3 a^2 / R^3 times this, per unit of its reduced mass.
    """
    return _shape_of(eccentricity, tilt, turn) / 4


def _two_orbits_by_sampling(eccentricity, tilt, turn):
    """Put the inner body at 6 points of its orbit and the far body at 4 points of its circle,
    and average the quadrupole term of far_body_tides over all 24 pairs, each inner point weighted
    by the time spent there.
    """
    total = 0
    for place, weight in _orbit_frame(eccentricity, tilt, turn):
        for k in range(4):
            far_angle = 2 * pi * k / 4
            total = total + weight * _term(place, (cos(far_angle), sin(far_angle), 0))
    # The tide is -G m3 r^2 P_2 / a3^3 at each point; in the unit G m3 a^2 / (8 a3^3), -8 times.
    return -8 * total / 24


@reduction(
    of=_two_orbits_by_sampling, when=_a_closed_tilted_orbit, tried=_TRIED, within=exact("1e-12")
)
def averaged_energy(eccentricity, tilt, turn):
    """The averaged energy of an inner orbit when the far body goes round a circle: its shape.

    In the unit G m3 a^2 / (8 a3^3), with e, cos i and omega measured from the outer orbit's axis.
    The mean over both orbits is a sum of sines and cosines of low degree, so the 24 points give it
    exactly, and the two differ by the rounding of sines and cosines alone.
    """
    return _shape_of(eccentricity, tilt, turn)


_eta, _h = unknown("eta", above=0), unknown("h")
_s, _c = unknown("S"), unknown("C")
_k, _l = unknown("k"), unknown("l")


@theorem
def the_slopes_are_the_shapes_own():
    """The slopes are the shape's own derivatives, for every case with eta and x above zero.

    `change` takes them from the shape: in eta and in h with the others held, in omega with S' = C
    and C' = -S, and in k and in l near a round orbit.
    """
    shape = quadrupole_shape_in_elements(_eta, _h**2, _s)
    with given(1 - _k**2 - _l**2 > 0):
        near = quadrupole_shape_near_round(_k, _l, _h**2)
        across, along = round_slopes(_k, _l, _h**2)
        assert show(change(near, [(_k, 1)]) == across)
        assert show(change(near, [(_l, 1)]) == along)
    return (
        show(change(shape, [(_eta, 1)]) == spin_slope(_eta, _h**2, _s))
        and show(change(shape, [(_h, 1)]) == node_slope(_eta, _h, _s))
        and show(change(shape, [(_s, _c), (_c, -_s)]) == turn_slope(_eta, _h**2, _s, _c))
    )


@theorem
def near_a_round_orbit_the_motion_is_the_one_in_elements():
    """With k = e cos omega and l = e sin omega, the near-round motion is the motion in elements.

    The chain rule sends the elements' rates to k' = e' C + e C' and l' = e' S + e S', with
    e e' = -eta eta'; `fixed_far_body_motion_near_round` must give the same. Checked exactly at
    points where e, eta, sin omega and cos omega are all fractions, from Pythagorean triples, in
    each quarter of omega, for several h^2 below eta^2 and several paces. A sign slipped in either
    motion, or a slope written wrong, fails there.
    """
    points = [
        (exact("4/5"), exact("3/5"), exact("3/5"), exact("4/5"), exact("1/4"), exact(1)),
        (exact("12/13"), exact("5/13"), exact("-12/13"), exact("5/13"), exact("1/9"), exact("1/2")),
        (exact("3/5"), exact("4/5"), exact("8/17"), exact("-15/17"), exact("1/3"), exact(3)),
        (exact("15/17"), exact("8/17"), exact("-3/5"), exact("-4/5"), exact("1/2"), exact("2/7")),
    ]
    for spin, stretch, sine, cosine, axis_spin_squared, pace in points:
        rates = fixed_far_body_motion(spin, axis_spin_squared, sine, cosine, pace)
        [spin_rate, sine_rate, cosine_rate] = [rate for _, rate in rates]
        stretch_rate = -spin * spin_rate / stretch
        near = fixed_far_body_motion_near_round(
            stretch * cosine, stretch * sine, axis_spin_squared, pace
        )
        [across_rate, along_rate] = [rate for _, rate in near]
        if not (
            agrees(across_rate, stretch_rate * cosine + stretch * cosine_rate)
            and agrees(along_rate, stretch_rate * sine + stretch * sine_rate)
        ):
            return False
    return True


@theorem
def the_orbiting_motion_has_the_published_rates():
    """For a far body on a circle, the rates of omega and e are Holman, Touma and Tremaine's (1997).

    In the unit 8 kappa, omega' = 6 [2 (1 - e^2) + 5 sin^2 omega (e^2 - sin^2 i)] / sqrt(1 - e^2);
    e e' = -eta eta' = 30 e^2 eta sin^2 i sin omega cos omega, which is e times their
    (15/8) e sqrt(1 - e^2) sin 2 omega sin^2 i. Here e^2 = 1 - eta^2 and sin^2 i = 1 - h^2 / eta^2.
    S and C change as the sine and cosine of omega do. A far body held still at the distance a3 of
    the circle has the pace eps = 2 kappa, and with it each rate of the held-still motion is -2
    times the orbiting one: the opposite sign, and twice the size.
    """
    pace = unknown("kappa", above=0)
    stretch_squared, tilt_sine_squared = 1 - _eta**2, 1 - _h**2 / _eta**2
    [(_, spin_rate), (_, sine_rate), (_, cosine_rate)] = orbiting_far_body_motion(
        _eta, _h**2, _s, _c, pace
    )
    turn_rate = pace * spin_slope(_eta, _h**2, _s)
    published = 6 * (2 * (1 - stretch_squared) + 5 * _s**2 * (stretch_squared - tilt_sine_squared))
    held = [rate for _, rate in fixed_far_body_motion(_eta, _h**2, _s, _c, 2 * pace)]
    return (
        show(turn_rate == pace * published / _eta)
        and show(sine_rate == _c * turn_rate)
        and show(cosine_rate == -_s * turn_rate)
        and show(
            -_eta * spin_rate == 30 * pace * stretch_squared * _eta * tilt_sine_squared * _s * _c
        )
        and show(held[0] == -2 * spin_rate)
        and show(held[1] == -2 * sine_rate)
        and show(held[2] == -2 * cosine_rate)
    )


@theorem
def the_shape_above_a_round_orbits_is_linear_in_the_squares():
    """Phi less the shape of a round orbit with the same j is -6 e^2 + 15 e_N^2: linear in both.

    So for every number m, the shape at m e^2 and m e_N^2, less that of the round orbit, is m times
    the shape at e^2 and e_N^2 less the same. A claim may use it to clear a denominator.
    """
    a, b, c, m = unknown("a"), unknown("b"), unknown("c"), unknown("m")
    above = quadrupole_shape(a, b, c) - quadrupole_shape(0, b, 0)
    return show(quadrupole_shape(m * a, b, m * c) - quadrupole_shape(0, b, 0) == m * above)


@theorem
def a_round_start_and_its_greatest_stretch_lie_on_one_level():
    """The most stretched orbit of Naoz (2016) eq. (20) lies on the level of the round start.

    An orbit that starts round with spin along the axis h has the shape 1 - 3 h^2. At e^2 =
    1 - (5/3) h^2 and omega = 90 degrees, where sin^2 i = 1 - h^2 / eta^2 = 2/5, the shape is the
    same, for every h with h^2 below 3/5. So the motion, which keeps the shape, can reach eq. (20)'s
    stretch from a round start. That the greatest stretch comes at omega = 90 degrees is not shown.
    """
    with given(3 - 5 * _h**2 > 0):
        greatest = 1 - 5 * _h**2 / 3
        round_start = quadrupole_shape(0, _h**2, 0)
        stretched = quadrupole_shape(greatest, _h**2, greatest * exact("2/5"))
        return show(round_start == stretched)


@theorem
def an_orbit_that_is_no_longer_closed_has_no_averaged_quadrupole():
    """An eccentricity of 1 is a fall straight in, not an orbit, and the means refuse it.

    So does a tilt whose cosine is above 1, and so do squares that no orbit has. A round orbit at
    right angles to the axis is inside the range: there P_2 is -1/2 all the way round, and its
    energy on a circle is -2, as the mean of P_2 over two circles in one plane is 1/4.
    """
    refused = True
    for wrong in ((2, 0, 0), (0, 2, 0), (exact("1/2"), 0, exact("3/4"))):
        try:
            quadrupole_shape(*wrong)
            refused = False
        except ChemError:
            pass
    return (
        refused
        and not averaged_energy.applies(exact(1), exact(0), 0 * pi)
        and not one_orbit_mean.applies(exact(0), exact("5/4"), 0 * pi)
        and averaged_energy(exact(0), exact(1), 0 * pi) == -2
        and one_orbit_mean(exact(0), exact(1), 0 * pi) == exact("-1/2")
    )
