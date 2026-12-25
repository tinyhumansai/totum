"""Bodies that push and pull on each other, followed step by step.

Nothing here knows about orbits, springs, or any other pattern. Each body feels a force from
every other one, and Newton's second law says how its speed changes. Patterns come out of that,
and the formulas of other programs are held against them. The energy gravity stores in a group,
pair by pair, is added up here from `mechanics.pair_energy`.

Time is cut into steps, so a path is an estimate. Its bounds cover only the arithmetic, and not
the size of the steps. Halving the steps makes the path about four times better.
"""

_mechanics = use("mechanics")


def body(mass_, place, velocity):
    """Something with a mass, a place, and a velocity, the last two as a number per direction.

    It keeps the numbers it is given, so a body made from exact ones is exact until it is followed.
    """
    if len(place) != len(velocity):
        raise ChemError("a place and a velocity need the same number of directions")
    return thing(
        "body",
        mass=mass_,
        place=tuple(place),
        velocity=tuple(velocity),
    )


def _rounded(bodies):
    """The same bodies, with a tiny error. Exact fractions would grow at every step."""
    one = pi / pi  # As near to one as the digits that are kept, however many those are.
    return [
        thing(
            "body",
            mass=each.mass * one,
            place=tuple(x * one for x in each.place),
            velocity=tuple(v * one for v in each.velocity),
        )
        for each in bodies
    ]


def gravity(strength):
    """The pull between two bodies, for a gravitational constant of `strength`."""

    def pull(one, other):
        """The force on `one` from `other`: towards it, and weaker as the
        distance squared.
        """
        away = [b - a for a, b in zip(one.place, other.place, strict=True)]
        distance = sqrt(sum(x**2 for x in away))

        # Over the distance cubed, since `away` is itself as long as the
        # distance.
        size = strength * one.mass * other.mass / distance**3
        return [size * x for x in away]

    return pull


def spring(stiffness, length):
    """A spring between two bodies that pulls when it is stretched beyond `length`."""

    def pull(one, other):
        """The force on `one` from `other`: stiffness times how far the spring
        is stretched.
        """
        away = [b - a for a, b in zip(one.place, other.place, strict=True)]
        distance = sqrt(sum(x**2 for x in away))

        # Stretched, it pulls the two together; squeezed, it pushes them apart.
        size = stiffness * (distance - length) / distance
        return [size * x for x in away]

    return pull


def _accelerations(bodies, push):
    """Add up the pushes on each body. Each pair is worked out once (Newton's third law)."""
    # The first of each pair gets the force, and the second the force turned
    # around.
    totals = [[None] * len(one.place) for one in bodies]
    for i, one in enumerate(bodies):
        for j in range(i + 1, len(bodies)):
            for k, force in enumerate(push(one, bodies[j])):
                totals[i][k] = force if totals[i][k] is None else totals[i][k] + force
                totals[j][k] = -force if totals[j][k] is None else totals[j][k] - force

    # Newton's second law: each speeds up by its force over its mass.
    return [
        [force / one.mass for force in total] for one, total in zip(bodies, totals, strict=True)
    ]


def _one_step(bodies, rates, push, step):
    """Change the speeds for half a step, then the places, then the speeds again."""
    # Half a step of speeding up, at the accelerations of the old places.
    halfway = [
        [v + a * step / 2 for v, a in zip(one.velocity, rate, strict=True)]
        for one, rate in zip(bodies, rates, strict=True)
    ]

    # A whole step of moving, at those halfway velocities.
    moved = [
        [x + v * step for x, v in zip(one.place, half, strict=True)]
        for one, half in zip(bodies, halfway, strict=True)
    ]
    bodies = [
        thing("body", mass=one.mass, place=tuple(place), velocity=tuple(half))
        for one, place, half in zip(bodies, moved, halfway, strict=True)
    ]

    # The pushes at the new places, then the other half step of speeding up.
    rates = _accelerations(bodies, push)
    bodies = [
        thing(
            "body",
            mass=one.mass,
            place=one.place,
            velocity=tuple(v + a * step / 2 for v, a in zip(one.velocity, rate, strict=True)),
        )
        for one, rate in zip(bodies, rates, strict=True)
    ]
    return bodies, rates


def follow(bodies, push, step):
    """Every later state of the bodies, `step` apart in time, for as long as they are asked for.

    `push(one, other)` gives the force on the first body from the second. Each step changes the
    speeds for half a step, then the places, then the speeds again, so that running it backwards
    leads back to the start (the leapfrog method).
    """
    if len(bodies) < 2:
        raise ChemError("it takes two bodies to interact")
    bodies = _rounded(bodies)
    rates = _accelerations(bodies, push)

    # The accelerations at the end of one step serve as those at the start of
    # the next.
    while True:
        bodies, rates = _one_step(bodies, rates, push, step)
        yield bodies


def follow_closely(bodies, push, pace):
    """The same, but `pace(bodies)` says how long each next step is. Gives each step and its state.

    Bodies that rush past each other need short steps there, and long ones will do elsewhere. With
    steps that change, running it backwards no longer leads back to the very start.
    """
    if len(bodies) < 2:
        raise ChemError("it takes two bodies to interact")
    bodies = _rounded(bodies)
    rates = _accelerations(bodies, push)
    while True:
        step = pace(bodies)

        # A step of no time, or less, would never get anywhere.
        if not step > 0 * step:
            raise ChemError(f"a step has to take some time, not {step}")
        bodies, rates = _one_step(bodies, rates, push, step)
        yield step, bodies


def energy_of_motion(bodies):
    """The energy of motion of all the bodies together: `mechanics.motion_energy` of each."""
    return sum(_mechanics.motion_energy(one.mass, one.velocity) for one in bodies)


def energy_of_gravity(bodies, strength):
    """The energy that gravity stores among all the bodies: `mechanics.pair_energy` of each pair.

    The distance of each pair is the root of the sum of the squares of the differences of their
    places, so no two bodies may be at the same place. A mass that is surely below zero is refused,
    even for a body with no other to pair with, as `mechanics.motion_energy` refuses it.
    """
    for one in bodies:
        if _mechanics.surely_negative(one.mass):
            raise ChemError(f"the mass of a body is not below zero, not {one.mass}")
    return sum(
        _mechanics.pair_energy(
            strength,
            a.mass,
            b.mass,
            1 / sqrt(sum((x - y) ** 2 for x, y in zip(a.place, b.place, strict=True))),
        )
        for i, a in enumerate(bodies)
        for b in bodies[i + 1 :]
    )


def _state(bodies, push, step, steps):
    """The bodies after a number of steps."""
    path = follow(bodies, push, step)
    for _ in range(steps - 1):
        next(path)
    return next(path)


# A metre, and no speed.
_metre, _still = quantity("1 m"), quantity("0 m/s")
_G = quantity("1 m^3 kg^-1 s^-2")  # Strong enough for small things to circle in seconds.

# Three bodies in a plane, each with a mass, a place (x, y), and a velocity.
_three = [
    body(quantity(m), [quantity(x), quantity(y)], [quantity(u), quantity(v)])
    for m, x, y, u, v in (
        ("3 kg", "0 m", "0 m", "0 m/s", "0.1 m/s"),
        ("2 kg", "2 m", "0 m", "0 m/s", "1 m/s"),
        ("1 kg", "0 m", "3 m", "-1 m/s", "0 m/s"),
    )
]


@theorem
def three_bodies_keep_their_momentum():
    """Nobody has a formula for their paths, so there is nothing to do but follow them."""
    after = _state(_three, gravity(_G), quantity("10 ms"), 200)

    def along(bodies, way):
        """The mass and the speed of each body along one direction."""
        return [(one.mass, one.velocity[way]) for one in bodies]

    return all(
        _mechanics.momentum_is_conserved(along(_three, way), along(after, way)) for way in (0, 1)
    )


@theorem
def the_way_back_leads_to_the_start():
    """Turn every velocity around, and the bodies retrace their steps."""
    push, step = gravity(_G), quantity("10 ms")
    after = _state(_three, push, step, 100)
    turned = [body(b.mass, b.place, [-v for v in b.velocity]) for b in after]
    back = _state(turned, push, step, 100)

    # The steps undo each other, so the bodies end where they began, but for
    # rounding.
    return all(
        abs(x - y) < quantity("1e-25 m")
        for a, b in zip(_three, back, strict=True)
        for x, y in zip(a.place, b.place, strict=True)
    )


@theorem
def smaller_steps_are_four_times_better_when_halved():
    """Energy of motion plus the stored energy should not change, and its drift shows the error."""
    push = gravity(_G)

    def energy(bodies):
        """All the energy: of motion, and what gravity stores, -G m m / r for each pair."""
        return energy_of_motion(bodies) + energy_of_gravity(bodies, _G)

    start = energy(_three)

    # Follow them for one second, in 50 steps and in 100, and see how far the
    # energy drifts.
    coarse, fine = (
        abs(energy(_state(_three, push, quantity("1 s") / n, n)) - start) for n in (50, 100)
    )
    return 3 < coarse / fine < 5


@theorem
def two_bodies_on_a_circle_store_minus_twice_their_energy_of_motion():
    """Two equal bodies that circle their centre store -2 times their energy of motion (the virial).

    For a pull that falls as the distance squared, a circular orbit has 2 K + U = 0. Here two bodies
    of 1 kg, 1 m apart, each go round at the speed that their pull alone keeps on the circle, with
    G of 1 m^3 kg^-1 s^-2: each needs m v^2 / (d / 2) = G m^2 / d^2, so v^2 = G m / (2 d).
    """
    mass_, speed = quantity("1 kg"), sqrt(_G * quantity("1 kg") / (2 * _metre))
    pair = [
        body(mass_, [0 * _metre, -_metre / 2], [speed, 0 * speed]),
        body(mass_, [0 * _metre, _metre / 2], [-speed, 0 * speed]),
    ]
    motion_, stored = energy_of_motion(pair), energy_of_gravity(pair, _G)
    return agrees(2 * motion_ + stored, 0 * stored) and agrees(
        stored, _mechanics.pair_energy(_G, mass_, mass_, 1 / _metre)
    )


@theorem
def it_takes_two():
    """One body alone has nothing to push on it, so following it is refused."""
    try:
        next(follow(_three[:1], gravity(_G), quantity("1 s")))
    except ChemError:
        return True
    return False
