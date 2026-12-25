"""Motion, force, and gravity, for things much slower than light."""

from totum.numbers.units import as_quantity

_constants = use("constants")
_force = unknown("force", unit="N")
_opposite_force = unknown("opposite_force", unit="N")
_mass = unknown("mass", unit="kg")
_acceleration = unknown("acceleration", unit="m s^-2")


def _slow(speed):
    """Whether a speed is below a tenth of light's, where Newton's laws are
    close enough.
    """
    return abs(speed) * 10 < _constants.speed_of_light


@law(
    source="Newton, Principia (1687), Axioms or Laws of Motion, Law II",
    always="In Newtonian mechanics, net force is defined as mass times acceleration.",
    over=(_force, _mass, _acceleration),
    agreement=True,
)
def newton_second(force, mass_, acceleration):
    """Force equals mass times acceleration."""
    return force, mass_ * acceleration


@law(
    source="Newton, Principia (1687), Axioms or Laws of Motion, Law III",
    always="For a pairwise Newtonian interaction, the two forces are equal and opposite.",
    over=(_force, _opposite_force),
    agreement=True,
)
def newton_third(force_on_a, force_on_b):
    """When two things push on each other, the forces are equal and opposite."""
    return force_on_a, -force_on_b


def momentum(mass_, speed):
    """The momentum of a slow body."""
    return mass_ * speed


def _all_slow(before, after):
    """Every speed is below a tenth of the speed of light."""
    return all(_slow(speed) for _, speed in (*before, *after))


@law(
    when=_all_slow,
    source=("OpenStax University Physics Volume 1, §9.3, Conservation of Linear Momentum"),
)
def momentum_is_conserved(before, after):
    """Bodies that only push on each other keep their total momentum.

    Each side is a list of pairs: the mass and the speed of one body along a line.
    """
    return agrees(sum(momentum(*body) for body in before), sum(momentum(*body) for body in after))


def _slow_body(energy, mass_, speed):
    """The speed is below a tenth of the speed of light."""
    return _slow(speed)


@law(when=_slow_body, source="OpenStax University Physics Volume 1, §7.2, Kinetic Energy")
def energy_of_motion(energy, mass_, speed):
    """The energy of motion is half the mass times the speed squared.

    Approximate: at a tenth of the speed of light it is already 0.8% too low.
    """
    return agrees(energy, kinetic_energy(mass_, speed))


def kinetic_energy(mass_, speed):
    """The energy of motion of a slow body. For fast ones, see the `relativity` program."""
    if not _slow(speed):
        raise ChemError(f"{speed} is too fast for Newton; use relativity.kinetic_energy")
    return mass_ * speed**2 / 2


def gravity(mass_a, mass_b, distance):
    """The attraction between two masses (Newton). `distance` is between their centres."""
    return _constants.gravitational * mass_a * mass_b / distance**2


def _not_a_number(value):
    """Whether a value is an unknown of a claim, which is not checked here."""
    return isinstance(value, Unknown)


def _most(value):
    """The most a number may be: its upper bound if it carries one, or itself. It may carry a
    unit: the bound is then a plain number in that unit's base."""
    return value.most if hasattr(value, "most") else value


def surely_negative(value):
    """Whether a number is surely below zero: all of its bounds, if it has them, are.

    An unknown is not: it is taken as it is. The energies here and in `interacting_bodies` refuse
    a mass for which this holds, and take one of zero.
    """
    return not _not_a_number(value) and _most(value) < 0


def pair_energy(strength, mass_a, mass_b, inverse_distance):
    """The energy that gravity stores between two bodies: -G m m' / d, for G of `strength`.

    It is given the inverse distance 1 / d between their centres, so that nothing is divided. The
    energy is zero when they are infinitely far apart and falls as they come together, so a pair
    whose energy of motion is below minus this cannot part. It is linear in the strength, in each
    mass and in the inverse distance, as `energies_scale_with_mass_speed_and_nearness` shows.
    Newton's, for bodies much slower than light and far from a black hole. Given as numbers, the
    strength and the inverse distance must be above zero and a mass must not be below zero: a
    body without mass stores nothing.
    """
    for name, value in (("strength", strength), ("inverse distance", inverse_distance)):
        if not _not_a_number(value) and not _most(value) > 0:
            raise ChemError(f"the {name} of a pair is above zero, not {value}")
    for value in (mass_a, mass_b):
        if surely_negative(value):
            raise ChemError(f"the mass of a body is not below zero, not {value}")
    return -strength * mass_a * mass_b * inverse_distance


def motion_energy(mass_, velocity):
    """The energy of motion of a slow body from its velocity's components: m (v_1^2 + ...) / 2.

    Newton's, for a body much slower than light. It is here beside `kinetic_energy` because that
    one takes a speed with its unit and refuses one above a tenth of light's, while the
    components here may be of any unit, or unknown, so the speed is not checked: a caller with a
    fast body uses `relativity`. `energy_of_motion` is the law that holds a given energy to
    `kinetic_energy`, and `interacting_bodies.energy_of_motion` adds this up for a group. It grows
    as the mass and as the square of the velocity, as `energies_scale_with_mass_speed_and_nearness`
    shows. A mass given as a number must not be below zero: a body without mass has none.
    """
    if surely_negative(mass_):
        raise ChemError(f"the mass of a body is not below zero, not {mass_}")
    return mass_ * sum(v**2 for v in velocity) / 2


def work(force, distance):
    """The energy a force gives to what it moves by this distance along itself."""
    return force * distance


def fall_time(height, acceleration):
    """How long something dropped from rest takes to fall, without air."""
    return sqrt(2 * height / acceleration)


def rest_energy(mass_):
    """The energy equivalent of a mass at rest (Einstein)."""
    return mass_ * _constants.speed_of_light**2


_time = quantity("1 s")
_speed = quantity("1 m/s")
_kg = quantity("1 kg")
_energy = quantity("1 J")
_momentum = quantity("1 kg m/s")


def _rocket_range(gain, initial, final, exhaust):
    """Mass remains positive, cannot increase, and exhaust speed and gain are Newtonian."""
    return (
        initial >= final > 0 * _kg
        and exhaust > 0 * _speed
        and _slow(exhaust)
        and gain >= 0 * _speed
        and _slow(gain)
    )


def rocket_velocity_gain(initial, final, exhaust):
    """Speed gained in an ideal Newtonian burn at fixed backward relative exhaust speed."""
    if not initial >= final > 0 * _kg:
        raise ChemError("give an initial mass at least as large as the positive final mass")
    if not exhaust > 0 * _speed or not _slow(exhaust):
        raise ChemError("give a positive exhaust speed below a tenth of the speed of light")
    gain = exhaust * log(initial / final)
    if not _slow(gain):
        raise ChemError("the velocity gain must be below a tenth of the speed of light")
    return gain


@law(when=_rocket_range, source="OpenStax University Physics Volume 1, §9.7, Rocket Propulsion")
def rocket_equation(gain, initial, final, exhaust):
    """An ideal rocket gains u log(m_initial/m_final) at fixed relative exhaust speed u.

    The rocket starts at rest in the chosen frame and thrust stays on one line. No external
    force acts. Mass is positive and cannot increase. Exhaust speed and gain are below a tenth
    of the speed of light. An unchanged mass gives zero gain.

    Conservation of momentum in infinitesimal ejection gives m dv = -u dm. Integrating from
    the initial to the final mass gives the logarithm. A named-premise proof of the integrated
    relation awaits nonpolynomial law declarations beyond #349 (prover epic #321).
    """
    return agrees(gain, rocket_velocity_gain(initial, final, exhaust))


_impulse = unknown("impulse", unit="kg m/s")
_first_mass = unknown("first_mass", unit="kg")
_second_mass = unknown("second_mass", unit="kg")
_approach = unknown("approach", unit="m/s")
_restitution = unknown("restitution")
_change_a = unknown("change_a", unit="m/s")


def _impulse_times_total_mass(a, b, approach, restitution):
    """Return the normal impulse multiplied by the sum of the masses."""
    return (1 + restitution) * approach * a * b


def _normal_collision_range(impulse, a, b, approach, restitution):
    """Positive masses and approach speed, with restitution between zero and one."""
    return (
        a > 0,
        b > 0,
        approach > 0,
        restitution >= 0,
        restitution <= 1,
    )


@law(
    when=_normal_collision_range,
    over=(_impulse, _first_mass, _second_mass, _approach, _restitution),
    from_=[
        (newton_second, (-_impulse / _time, _first_mass, _change_a / _time)),
        (
            newton_second,
            (_force, _second_mass, (_change_a + (1 + _restitution) * _approach) / _time),
        ),
        (newton_third, (-_impulse / _time, _force)),
    ],
    context=(_force, _change_a),
    agreement=True,
    example=[
        _impulse == 6 * _momentum,
        _first_mass == 2 * _kg,
        _second_mass == 3 * _kg,
        _approach == 5 * _speed,
        _restitution == 0,
        _change_a == -3 * _speed,
        _force == 6 * quantity("1 N"),
    ],
)
def normal_collision_impulse(impulse, a, b, approach, restitution):
    """The contact impulse is (1 + e) times the approach speed times the reduced mass.

    The masses are positive and the bodies approach along the contact normal before impact.
    The relative separation speed after impact is e times the approach speed, with e from
    zero through one. The impulses are Newton's force laws integrated over the contact.
    Dividing each impulse and velocity change by a common reference time puts the
    momentum equations in the units of Newton's laws.
    """
    return impulse * (a + b), _impulse_times_total_mass(a, b, approach, restitution)


def _dot(a, b):
    """The dot product of two planar vectors."""
    return a[0] * b[0] + a[1] * b[1]


def _planar_slow(v):
    """A planar velocity has magnitude below a tenth of the speed of light."""
    return _dot(v, v) * 100 < _constants.speed_of_light**2


def _collision_inputs(a, b, first, second, normal, restitution):
    """Both masses are positive, the normal has unit length, and the bodies approach."""
    return (
        all(len(v) == 2 for v in (first, second, normal))
        and a > 0 * _kg
        and b > 0 * _kg
        and 0 <= restitution <= 1
        and agrees(_dot(normal, normal), 1)
        and _planar_slow(first)
        and _planar_slow(second)
        and _dot(first, normal) > _dot(second, normal)
    )


def collision_velocities(a, b, first, second, normal, restitution):
    """Return the two velocities after a frictionless planar collision.

    The unit normal points from the first body to the second at contact.
    """
    if not _collision_inputs(a, b, first, second, normal, restitution):
        raise ChemError(
            "give slow planar velocities, positive masses, a unit normal in the direction "
            "of approach, and restitution between zero and one"
        )
    approach = _dot(first, normal) - _dot(second, normal)
    impulse = _impulse_times_total_mass(a, b, approach, restitution) / (a + b)
    first_out = tuple(v - impulse / a * n for v, n in zip(first, normal, strict=True))
    second_out = tuple(v + impulse / b * n for v, n in zip(second, normal, strict=True))
    if not (_planar_slow(first_out) and _planar_slow(second_out)):
        raise ChemError("the outgoing velocities must be below a tenth of the speed of light")
    return first_out, second_out


def _oblique_range(first_out, second_out, a, b, first, second, normal, restitution):
    """Positive masses, a unit normal, approach, Newtonian speeds, and restitution in [0, 1]."""
    return _collision_inputs(a, b, first, second, normal, restitution) and all(
        len(v) == 2 and _planar_slow(v) for v in (first_out, second_out)
    )


@law(when=_oblique_range)
def oblique_collision(first_out, second_out, a, b, first, second, normal, restitution):
    """Two smooth bodies exchange the certified normal impulse; tangential speeds stay fixed.

    The masses are positive, the contact normal is a unit vector from first to second, the
    bodies approach and restitution is in [0, 1]. All speeds lie below a tenth of light speed.
    The scalar impulse is determined by normal_collision_impulse. With no tangential
    contact force, its vector is the scalar times the contact normal. A named-premise proof
    with vector arguments awaits support beyond the scalar declarations of #349 (prover epic #321).
    """
    approach = _dot(first, normal) - _dot(second, normal)
    change_a = _dot(first_out, normal) - _dot(first, normal)
    change_b = _dot(second_out, normal) - _dot(second, normal)
    impulse = -a * change_a
    tangent = -normal[1], normal[0]
    return (
        agrees(_dot(first_out, tangent), _dot(first, tangent))
        and agrees(_dot(second_out, tangent), _dot(second, tangent))
        and agrees(impulse, b * change_b)
        and agrees(change_b - change_a, (1 + restitution) * approach)
        and normal_collision_impulse(impulse, a, b, approach, restitution)
    )


def virial_balance(kinetic, surface, boundary):
    """Return 2T less the surface term and the finite-time change of the virial per unit time."""
    return 2 * kinetic - surface - boundary


def _virial_range(kinetic, potential, exponent, surface, boundary):
    """Mean kinetic energy is nonnegative, all energies have matching units, and the degree
    is dimensionless.
    """
    degree = as_quantity(exponent)
    return (
        degree is not None
        and degree.dimension == as_quantity(1).dimension
        and isinstance(kinetic, Quantity)
        and kinetic.dimension == _energy.dimension
        and kinetic >= 0 * _energy
        and all(
            isinstance(value, Quantity) and value.dimension == _energy.dimension
            for value in (potential, surface, boundary)
        )
    )


@law(
    when=_virial_range,
    source=(
        "Clausius, On a mechanical theorem applicable to heat (1870), doi:10.1080/14786447008640370"
    ),
)
def power_law_virial(kinetic, potential, exponent, surface, boundary):
    """For a homogeneous potential of degree n, 2⟨T⟩ = n⟨U⟩ + surface + boundary.

    The inputs are energy averages over a nonzero time interval for Newtonian motion
    where the potential is differentiable and homogeneous. Kinetic energy is nonnegative.
    The signed surface term is minus the mean virial of external surface forces. The
    boundary term is the change of Σ r · p over the interval divided by its duration.
    In an isolated bound system with bounded Σ r · p both terms vanish in the long-time
    average. For a confined sphere under steady surface pressure P, the surface term is 3PV.

    Newton's second law gives d(Σ r · p)/dt = 2T + Σ r · F. Euler's homogeneous function
    identity gives Σ r · F_internal = -nU. Taking the time average and keeping the
    endpoints gives the claim. A named-premise proof over time averages and homogeneous
    functions awaits indexed sums (#286) and integral premises beyond the exact polynomial
    declarations of #349.
    """
    return agrees(virial_balance(kinetic, surface, boundary), exponent * potential)


_m, _n, _u, _strength = (unknown(name, above=0) for name in ("m", "n", "u", "G"))
_scale, _speed_scale = unknown("a", above=0), unknown("b")
_velocity = [unknown(f"v{i}") for i in "123"]


@theorem
def energies_scale_with_mass_speed_and_nearness():
    """The energy of motion grows as the mass and the square of the speed; the stored energy as
    each mass and the inverse distance.

    For every factor a above zero and b: m v^2 / 2 at a m and b v is a b^2 times it, and -G m n u
    at a m, a n or a u is a times it. A claim may use this to carry a positive factor into a law.
    """
    moving = motion_energy(_m, _velocity)
    stored = pair_energy(_strength, _m, _n, _u)
    faster = [_speed_scale * v for v in _velocity]
    return (
        show(motion_energy(_scale * _m, faster) == _scale * _speed_scale**2 * moving)
        and show(pair_energy(_strength, _scale * _m, _n, _u) == _scale * stored)
        and show(pair_energy(_strength, _m, _scale * _n, _u) == _scale * stored)
        and show(pair_energy(_strength, _m, _n, _scale * _u) == _scale * stored)
    )


@theorem
def a_newton_moves_a_kilogram():
    """One newton is the force that speeds up one kilogram by one metre per
    second, each second.

    It is how the newton is defined, so Newton's second law must hold for it.
    """
    return newton_second(quantity("1 N"), quantity("1 kg"), quantity("1 m s^-2"))


@theorem
def pushes_come_in_pairs():
    """A push of 3 newtons one way comes with a push of 3 newtons
    the other way.
    """
    return newton_third(quantity("3 N"), quantity("-3 N"))


@theorem
def equal_balls_swap_speeds_when_they_bounce():
    """When a moving ball hits an equal one at rest head on, the first stops and
    the second moves.

    Momentum, mass times speed, is the same before and after.
    """
    ball, fast, still = quantity("1 kg"), quantity("2 m/s"), quantity("0 m/s")
    return momentum_is_conserved([(ball, fast), (ball, still)], [(ball, still), (ball, fast)])


@theorem
def one_fast_body_is_enough_to_need_relativity():
    """Momentum conservation, as written here, refuses a body at a tenth of
    light speed or more.
    """
    # 3e7 m/s is just over a tenth of light speed, 2.998e8 m/s.
    ball, fast, still = quantity("1 kg"), quantity("3e7 m/s"), quantity("0 m/s")
    return not momentum_is_conserved.applies([(ball, fast), (ball, still)], [(ball, still)])


@theorem
def earth_pulls_with_about_9_8_newtons_per_kilogram():
    """Newton's gravity, with Earth's mass and radius, gives the pull we feel on
    a kilogram.
    """
    # Earth's mass, and its mean radius: a kilogram on the ground is that far
    # from the centre.
    pull = gravity(quantity("5.972e24 kg"), quantity("1 kg"), _constants.earth_mean_radius)
    return abs(pull - quantity("9.82 N")) < quantity("0.01 N")


@theorem
def falling_turns_work_into_motion():
    """A falling body gains as much energy of motion as gravity does
    work on it.
    """
    mass_, height, g = quantity("2 kg"), quantity("5 m"), _constants.standard_gravity

    # Without air, the speed at the ground is g times the time of the fall.
    speed = g * fall_time(height, g)
    return energy_of_motion(work(mass_ * g, height), mass_, speed)


@theorem
def kinetic_energy_is_an_energy():
    """Two kilograms at three metres per second carry nine joules: half of 2
    times 3 squared.
    """
    return kinetic_energy(quantity("2 kg"), quantity("3 m/s")) == quantity("9 J")


@theorem
def newton_does_not_cover_fast_bodies():
    """At a third of light speed, the energy of motion is out of
    Newton's range.
    """
    return not energy_of_motion.applies(quantity("1 J"), quantity("1 kg"), quantity("1e8 m/s"))


@theorem
def a_gram_holds_about_90_terajoules():
    """A gram of anything at rest holds about 90 terajoules: its mass times c
    squared.
    """
    return abs(rest_energy(quantity("1 g")) - quantity("89876 GJ")) < quantity("1 GJ")


@theorem
def an_oblique_bounce_changes_only_normal_velocity():
    """A frictionless synthetic collision has both normal and tangential incoming motion."""
    first, second = (5 * _speed, 5 * _speed), (0 * _speed, 0 * _speed)
    normal = exact("3/5"), exact("4/5")
    tangent = -normal[1], normal[0]
    a, b, restitution = _kg, 3 * _kg, exact("1/2")
    first_out, second_out = collision_velocities(a, b, first, second, normal, restitution)
    approach = _dot(first, normal) - _dot(second, normal)
    change_a = _dot(first_out, normal) - _dot(first, normal)
    change_b = _dot(second_out, normal) - _dot(second, normal)
    return (
        normal_collision_impulse(-a * change_a, a, b, approach, restitution)
        and not normal_collision_impulse.applies(0 * _momentum, a, b, approach, 2)
        and oblique_collision(first_out, second_out, a, b, first, second, normal, restitution)
        and not oblique_collision.applies(
            first_out, second_out, a, b, second, first, normal, restitution
        )
        and change_b - change_a == (1 + restitution) * approach
        and _dot(first_out, tangent) == _dot(first, tangent)
        and _dot(second_out, tangent) == _dot(second, tangent)
    )


@theorem
def an_ideal_burn_to_half_mass_gains_exhaust_speed_times_log_two():
    """This model check uses the known logarithm of two, with no flight measurement."""
    gain = rocket_velocity_gain(2 * _kg, _kg, _speed)
    return (
        abs(gain - exact("0.6931471805599453") * _speed) < quantity("1e-16 m/s")
        and rocket_equation(gain, 2 * _kg, _kg, _speed)
        and not rocket_equation.applies(gain, _kg, 2 * _kg, _speed)
    )


@theorem
def an_isolated_periodic_harmonic_motion_keeps_equal_average_energies():
    """A quadratic potential has degree two, with no surface or endpoint term over a period."""
    return power_law_virial(
        _energy, _energy, 2, 0 * _energy, 0 * _energy
    ) and not power_law_virial.applies(-_energy, _energy, 2, 0 * _energy, 0 * _energy)
