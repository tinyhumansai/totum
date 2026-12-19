"""Steady oblique compression shocks and wall reflection in a calorically perfect gas.

A shock leans at the tangent of its angle to the incoming flow. The heat-capacity ratio
is constant and greater than one. The normal flow obeys the Euler jump balances and the
tangential velocity is continuous. This gives exact rational jump relations and a unique
maximum turn. A second shock can undo the first turn up to the detachment limit.

Between the von Neumann and detachment angles the model leaves the pattern open. The
Mach stem is idealized as a normal shock. The model omits viscosity, heat transfer,
curved stems, and unsteady reflection. Its wind-tunnel comparison uses one experiment.
"""

from totum import *

use("sources")

air = exact("7/5")


def _plain(value):
    return (isinstance(value, Quantity) and value.dimension == pi.dimension) or (
        isinstance(value, int | type(exact(1))) and not isinstance(value, bool)
    )


def _require(**values):
    for name, value in values.items():
        if not _plain(value):
            raise ChemError(f"`{name}` must be a plain number without a unit, not {value!r}")


def _supersonic(ratio, mach):
    _require(ratio=ratio, mach=mach)
    if not ratio > 1:
        raise ChemError(f"the ratio of heat capacities must be above 1, not {ratio}")
    if not mach > 1:
        raise ChemError(f"a shock needs a Mach number above 1, not {mach}")


def _steep(ratio, mach, slope):
    """The heat-capacity ratio and Mach number exceed one, and the lean is steeper than sound."""
    return (
        all(_plain(value) for value in (ratio, mach, slope))
        and ratio > 1
        and mach > 1
        and slope > 0
        and (mach**2 - 1) * slope**2 > 1
    )


def _coefficients(ratio, square):
    return square - 1, (ratio + 1) * square + 2, (ratio - 1) * square + 2


def _turn(h, a, b, slope):
    return 2 * (h * slope**2 - 1) / (slope * (a + b * slope**2))


def _pressure_ratio(ratio, normal_mach_squared):
    return (2 * ratio * normal_mach_squared - ratio + 1) / (ratio + 1)


def _normal_speed_ratio(ratio, normal_mach_squared):
    return (ratio - 1 + 2 / normal_mach_squared) / (ratio + 1)


def _jump(ratio, square, slope):
    """Return turn tangent, pressure and density ratios, and downstream Mach squared."""
    normal = square * slope**2 / (1 + slope**2)
    speed = _normal_speed_ratio(ratio, normal)
    pressure = _pressure_ratio(ratio, normal)
    return (
        _turn(*_coefficients(ratio, square), slope),
        pressure,
        1 / speed,
        normal * (speed**2 + 1 / slope**2) / (speed * pressure),
    )


def oblique_jump(ratio, mach, slope):
    """Return turn tangent, pressure ratio, density ratio, and downstream Mach squared.

    Both Mach number and heat-capacity ratio must exceed one. The positive tangent of the
    front angle must exceed the tangent of the Mach angle, 1 / sqrt(Mach squared - 1).
    """
    _supersonic(ratio, mach)
    _require(slope=slope)
    if not _steep(ratio, mach, slope):
        raise ChemError(f"a shock at Mach {mach} must lean steeper than 1 / sqrt(M^2 - 1)")
    return _jump(ratio, mach**2, slope)


def turn_slope(ratio, mach, slope):
    """Return the tangent of the turn across the shock."""
    return oblique_jump(ratio, mach, slope)[0]


def _turn_range(ratio, mach, slope, turn):
    """The heat-capacity ratio and Mach number exceed one, the lean is steeper than sound, and the
    turn is dimensionless."""
    return _plain(turn) and _steep(ratio, mach, slope)


@law(when=_turn_range)
def theta_beta_mach(ratio, mach, slope, turn):
    """A planar oblique compression shock turns the flow by the theta-beta-Mach relation.

    The heat-capacity ratio and Mach number exceed one, the lean is steeper than sound, and
    the turn is dimensionless. Both angles are given by their tangents.
    """
    return agrees(turn, turn_slope(ratio, mach, slope))


def _turn_slope_numerator(h, a, b, squared_lean):
    """Half the numerator of the derivative of the turn tangent."""
    return a + (h * a + 3 * b) * squared_lean - h * b * squared_lean**2


def _peak(h, a, b):
    c = 1 + h * a / b
    k = (c + sqrt(c**2 + 8 * c)) / 2
    return sqrt((k + 1) / h)


def largest_turn(ratio, mach):
    """Return the tangent of the unique largest turn for Mach and heat-capacity ratio above one."""
    _supersonic(ratio, mach)
    coefficients = _coefficients(ratio, mach**2)
    return _turn(*coefficients, _peak(*coefficients))


def _can_turn(turn, square, ratio):
    if not square > 1:
        return False
    h, a, b = _coefficients(ratio, square)
    # A positive turn gives a cubic in the reflected lean. There is a negative root.
    # If all roots are real, the positive sum and negative product force two positive roots.
    # Any positive root gives a compression shock, since h*s^2 - 1 must then be positive.
    x, y, z, w = turn * b, -2 * h, turn * a, 2
    return y**2 * z**2 - 4 * x * z**3 - 4 * y**3 * w - 27 * x**2 * w**2 + 18 * x * y * z * w >= 0


def _regular(ratio, mach, slope):
    """A steady incident compression shock leaves supersonic gas that a second shock can turn back
    along the wall."""
    if not _steep(ratio, mach, slope):
        return False
    turn, _, _, square = _jump(ratio, mach**2, slope)
    return _can_turn(turn, square, ratio)


def _detached(ratio, mach, slope):
    """A steady incident compression shock leaves gas that no second compression shock can turn
    back along the wall."""
    return _steep(ratio, mach, slope) and not _regular(ratio, mach, slope)


@law(when=_steep)
def detachment_criterion(ratio, mach, slope):
    """An attached reflected shock exists precisely when it can cancel the incident turn.

    The heat-capacity ratio and Mach number exceed one, and the lean is steeper than sound.
    Existence follows from the second shock's continuous turn curve and its maximum.
    Between the von Neumann and detachment angles both patterns are possible. The criterion
    gives no pattern selection there.
    """
    return _regular(ratio, mach, slope)


def _returns_to_wall(ratio, mach, slope, reflected):
    """A steady incident compression shock leaves supersonic gas that a second shock can turn back
    along the wall, and the supplied reflected lean is steeper than sound."""
    if not _plain(reflected) or not _regular(ratio, mach, slope):
        return False
    square = _jump(ratio, mach**2, slope)[3]
    return reflected > 0 and (square - 1) * reflected**2 > 1


@law(when=_returns_to_wall)
def regular_reflection(ratio, mach, slope, reflected):
    """Two straight shocks give regular reflection if their opposite turns cancel.

    A steady incident compression shock leaves supersonic gas that a second shock can turn
    back along the wall, and the supplied reflected lean is steeper than sound. The reflected
    lean is relative to the flow after the first shock. Where both patterns are possible,
    this checks a construction of a regular reflection without choosing what forms.
    """
    turn, _, _, square = _jump(ratio, mach**2, slope)
    return agrees(turn, _turn(*_coefficients(ratio, square), reflected))


@law(when=_detached)
def mach_reflection(ratio, mach, slope):
    """In the steady reflection model a Mach stem is required beyond regular detachment.

    A steady incident compression shock leaves gas that no second compression shock can turn
    back along the wall. The stem is treated as normal. The model leaves the pattern open
    between the von Neumann and detachment angles.
    """
    return not detachment_criterion(ratio, mach, slope)


@law(when=_regular)
def von_neumann_criterion(ratio, mach, slope):
    """The weak regular reflection can reach the pressure of a normal Mach stem.

    A steady incident compression shock leaves supersonic gas that a second shock can turn
    back along the wall. The pressure match at the triple point is the mechanical-equilibrium
    criterion. The model idealizes the stem as normal and leaves pattern selection open.
    """
    turn, pressure, _, square = _jump(ratio, mach**2, slope)
    stem_pressure = _pressure_ratio(ratio, mach**2)
    normal = ((ratio + 1) * stem_pressure / pressure + ratio - 1) / (2 * ratio)
    if normal <= 1:
        return True
    if normal >= square:
        return False

    # Pressure rises with the second shock's lean. Locate the pressure-matching lean
    # on the increasing part of the turn curve, then compare its turn with the first.
    z = normal / (square - normal)
    h, a, b = _coefficients(ratio, square)
    if _turn_slope_numerator(h, a, b, z) < 0:
        return False
    return turn**2 * z * (a + b * z) ** 2 >= 4 * (h * z - 1) ** 2


_g, _n, _s = unknown("ratio"), unknown("normal_mach_squared"), unknown("lean")
_h, _a, _b = unknown("mach_squared_minus_one"), unknown("a"), unknown("b")
_r, _k, _d = unknown("maximum_lean"), unknown("k"), unknown("discriminant_root")


@theorem
def the_oblique_jump_keeps_the_euler_fluxes():
    """Certify mass, normal momentum, tangential velocity, and energy for every oblique shock."""
    with given(_g > 1, _n > 1, _s > 0, example=[_g == air, _n == 2, _s == 1]):
        v = _normal_speed_ratio(_g, _n)
        p = _pressure_ratio(_g, _n)
        assert v > 0
        assert p > 0
        q = 1 / (_g * _n)
        # Normalize the incident normal velocity and density to one. The tangential velocity
        # is 1/s on both sides, so its momentum and kinetic energy cancel from the balances.
        return (
            show((1 / v) * v == 1)
            and show((1 / v) * v / _s == 1 / _s)
            and show(v < 1)
            and show(p > 1)
            and show(q + 1 == p * q + (1 / v) * v**2)
            and show(
                _g * q / (_g - 1) + (1 + 1 / _s**2) / 2
                == _g * p * q * v / (_g - 1) + (v**2 + 1 / _s**2) / 2
            )
            and show(_n * (v**2 + 1 / _s**2) / (v * p) == (v**2 + 1 / _s**2) / (_g * q * v * p))
        )


@theorem
def the_turn_is_the_cross_product_over_the_dot_product():
    """Certify the tangent from upstream and downstream velocity in the shock frame."""
    with given(_g > 1, _s > 0, _n > 0, example=[_g == air, _n == 4, _s == 1]):
        normal = _n * _s**2 / (1 + _s**2)
        v = _normal_speed_ratio(_g, normal)
        assert v > 0
        return show((1 - v) / _s / (v + 1 / _s**2) == _turn(*_coefficients(_g, _n), _s))


@theorem
def the_maximum_lean_is_in_the_compression_range():
    """The positive radical gives a positive k and a stationary lean with h*r^2 = k + 1."""
    total = _b + _h * _a
    with given(
        _h > 0,
        _a > 0,
        _b > 0,
        _d > 0,
        (_b * _d) ** 2 == total**2 + 8 * total * _b,
        example=[_h == 1, _a == 4, _b == 5, _d == exact("21/5")],
    ):
        c = 1 + _h * _a / _b
        k = (c + _d) / 2
        return show(k > 0) and show(k**2 == c * (k + 2))


@theorem
def the_stationary_lean_gives_the_unique_largest_turn():
    """Certify the maximum by factoring the turn difference for every other positive lean.

    The positive square root r of (k+1)/h exists for h > 0 and k > 0. The factorization
    has positive coefficient on either side of the maximum, so it also covers the strong
    branch of the shock curve. At the Mach angle and at infinite lean the turn tends to zero.
    """
    h, a, b, r, s, k = _h, _a, _b, _r, _s, _k
    total = b + h * a
    with given(
        h > 0,
        a > 0,
        b > 0,
        r > 0,
        k > 0,
        h * r**2 == k + 1,
        b * k**2 == total * (k + 2),
        s > 0,
        example=[h == 1, a == 4, b == 5, r == 2, k == 3, s == 3],
    ):
        stationary = _turn_slope_numerator(h, a, b, r**2)
        assert h * stationary == total * (k + 2) - b * k**2
        assert h * stationary == 0
        coefficient = r * b * (h * r**2 - 1) * s + a + b * r**2
        difference = r * ((h * r**2 - 1) * s * (a + b * s**2) - (h * s**2 - 1) * r * (a + b * r**2))
        assert difference == (s - r) ** 2 * coefficient + s * (r - s) * stationary
        return show(h * difference == h * (s - r) ** 2 * coefficient) and show(
            coefficient > 0, using=[h * r**2 - 1 > 0, r, b, h * r**2 - 1, s, a]
        )


@theorem
def the_turn_rises_on_the_weak_branch_and_falls_on_the_strong_branch():
    """Certify the derivative and its sign factorization around the maximum lean.

    The second factor is positive, so the sign is that of r squared minus s squared.
    The stationary lean r is the positive root established by the maximum theorems.
    """
    h, a, b, r, s = _h, _a, _b, _r, _s
    stationary = _turn_slope_numerator(h, a, b, r**2)
    with given(
        h > 0,
        a > 0,
        b > 0,
        r > 0,
        s > 0,
        stationary == 0,
        example=[h == 1, a == 4, b == 5, r == 2, s == 3],
    ):
        numerator = _turn_slope_numerator(h, a, b, s**2)
        denominator = s * (a + b * s**2)
        slope = change(_turn(h, a, b, s), [(s, 1)])
        return (
            show(slope == 2 * numerator / denominator**2)
            and show(r**2 * numerator == (r**2 - s**2) * (a + h * b * r**2 * s**2))
            and show(a + h * b * r**2 * s**2 > 0)
        )


def _grid_range(ratio, mach, slope):
    """Exact rational inputs, a heat-capacity ratio from 11/10 to 5/3, and normal Mach squared from
    3/2 to 16."""
    return (
        _steep(ratio, mach, slope)
        and not any(isinstance(value, Quantity) for value in (ratio, mach, slope))
        and exact("11/10") <= ratio <= exact("5/3")
        and exact("3/2") <= mach**2 * slope**2 / (1 + slope**2) <= 16
    )


def _follow_steady_gas(ratio, mach, slope):
    """March the steady Euler fluxes through 256 cells normal to a planar front, with energy
    diffusion."""
    # In units of the incoming normal speed and density, the mass flux is one and
    # momentum flux is 1 + p. Thus at each face density is 1/v and pressure is 1+p-v.
    p = (1 + 1 / slope**2) / (ratio * mach**2)
    momentum = 1 + p

    def energy(v):
        # The constant tangential kinetic energy subtracts out of the energy flux.
        return ratio / (ratio - 1) * (momentum - v) * v + v**2 / 2

    # Start at the sonic point of this flux curve. Positive artificial energy diffusion
    # has v decreasing on the subsonic half of the front. The chosen spatial step,
    # divided by diffusivity, cancels the large heat-capacity factor from the update.
    sonic = ratio * momentum / (ratio + 1)
    incoming = energy(1)
    step = (ratio - 1) / (ratio + 1)
    scale = 10**16
    v = sonic
    for _ in range(256):
        v = exact(round(scale * (v - step * (energy(v) - incoming)))) / scale

    # Bound the downstream equilibrium independently of accumulated grid rounding.
    # Energy flux is strictly increasing below the sonic point.
    delta = exact("1e-12")
    low, high = v - delta, v + delta
    if not (0 < low < high < sonic and energy(low) < incoming < energy(high)):
        raise ChemError("the steady grid did not bracket its downstream energy equilibrium")
    speed = Quantity.bounded(v, pi.dimension, delta)
    return (1 - speed) / slope / (speed + 1 / slope**2)


_GRID_CASES = [
    (air, 2, exact("4/5")),
    (air, 2, 3),
    (exact("5/3"), 3, 2),
    (exact("11/10"), 2, exact("4/5")),
]


@reduction(of=_follow_steady_gas, when=_grid_range, tried=_GRID_CASES, within=exact("1e-9"))
def oblique_turn(ratio, mach, slope):
    """Replace the plane shock grid with the inviscid end-state turn.

    Exact rational inputs, a heat-capacity ratio from 11/10 to 5/3, and normal Mach squared
    from 3/2 to 16. The grid resolves a plane front and does not simulate the reflection
    geometry or predict the observed transition.
    """
    return turn_slope(ratio, mach, slope)


def _angle_tangent(degrees):
    angle = degrees * pi / 180
    return sin(angle) / cos(angle)


_MACH = exact("4.96")


@theorem
def regular_reflection_broke_early_in_the_wind_tunnel():
    """At Mach 4.96 regular reflection broke at about 37.2°, 2.1° before detachment.

    These are incident shock angles. Chpoun et al.'s transition is reported by Ben-Dor et al.
    on p. 351 and in Fig. 3. The limit from the model rounds to the review's theoretical 39.3°.
    Original experiment: https://doi.org/10.1017/S0022112095003776.
    The 0.1° standard uncertainty on the reported 37.2° is a reading allowance. Totum uses
    three times that allowance as a bound. The review gives no experimental uncertainty.
    This single experiment shows a miss of 2.1° if the detachment angle is used as the
    transition angle. The model gives no cause for the miss.
    The review's Fig. 4 shows both patterns at 34.5°, depending on the preceding pattern.
    """
    observed = measured("37.2(1)", "ben-dor-2002-shock-reflection")
    gap = exact("39.3") - observed
    below, above = (_angle_tangent(exact(angle)) for angle in ("39.25", "39.35"))
    return (
        observed < exact("39.25")
        and gap.least < exact("2.1") < gap.most
        and von_neumann_criterion(air, _MACH, _angle_tangent(exact("34.5")))
        and detachment_criterion(air, _MACH, below)
        and not detachment_criterion(air, _MACH, above)
    )


@theorem
def the_turn_range_checks_both_sides():
    """The law accepts the grid cases, rejects a wrong turn, and excludes a flat front."""
    for ratio, mach, slope in _GRID_CASES:
        turn = turn_slope(ratio, mach, slope)
        if not (
            theta_beta_mach(ratio, mach, slope, turn)
            and not theta_beta_mach(ratio, mach, slope, 2 * turn)
        ):
            return False
    return not theta_beta_mach.applies(air, 2, exact("1/2"), 0) and not oblique_turn.applies(
        air, 2, exact("3/5")
    )


@theorem
def the_wall_needs_a_stem_only_after_the_return_turn_fails():
    """Two shocks can return the flow to the wall, until the incident shock is too steep."""
    shallow, steep = exact("7/10"), _angle_tangent(42)
    # Bisect the positive root near 1.0856087016078, then check both ends of its bracket
    # against the turn relation. The bound is on the lean, as the turns straddle each other.
    low, high = exact("1.0856087016077"), exact("1.0856087016079")
    reflected = Quantity.bounded((low + high) / 2, pi.dimension, (high - low) / 2)
    incident, _, _, square = oblique_jump(air, _MACH, shallow)
    coefficients = _coefficients(air, square)
    return (
        detachment_criterion(air, _MACH, shallow)
        and _turn(*coefficients, low) < incident < _turn(*coefficients, high)
        and regular_reflection(air, _MACH, shallow, reflected)
        and not regular_reflection(air, _MACH, shallow, 1)
        and von_neumann_criterion(air, _MACH, shallow)
        and not von_neumann_criterion(air, _MACH, exact("1/2"))
        and not von_neumann_criterion.applies(air, _MACH, steep)
        and mach_reflection(air, _MACH, steep)
        and not mach_reflection.applies(air, _MACH, shallow)
        and not regular_reflection.applies(air, _MACH, steep, 1)
        and not detachment_criterion.applies(air, 2, exact("1/2"))
    )
