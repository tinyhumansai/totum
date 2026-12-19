"""Gravity as curved spacetime, checked by working out the curvature itself (Einstein, 1915).

A spacetime is a table of 4 by 4 numbers at each event, the metric, which says how far apart
two neighbours are. Its slopes give the paths of falling things, and the slopes of those give
the curvature. Here the curvature is computed exactly, with fractions and no rounding. A solution
found by someone else can then be tested against the equation itself.

An event may be four numbers, and then the curvature is a table of numbers there. It may also be
four unknowns, made by `unknown`, and then it is a table of formulas in the coordinates, and a
claim about it holds at every event that the unknowns may be. `given` says which events: a metric
may break down at some, such as the horizon, and a claim is refused where it does. The same code
works the tensors out in both cases, and only the slopes differ: `change` takes them of formulas,
and `calculus` of numbers.

Lengths, times, and masses are all plain numbers, in units where G = c = 1, so that a proof for
every event needs no measured constant. The second coordinate angle is replaced by its cosine,
which turns every metric here into fractions.
"""

_calculus = use("calculus")

# The four directions: time and three of space.
_ALL = range(4)


def flat(t, x, y, z):
    """Spacetime without gravity."""
    return [[-1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]


def kerr(mass_, turn, stretch=0):
    """Outside a mass that turns: `turn` is its angular momentum divided by its mass (Kerr, 1963).

    Without turning it is the metric of Schwarzschild. `stretch` is a cosmological constant, and
    may be used only when nothing turns.
    """
    if turn and stretch:
        raise ChemError("give either a turn or a cosmological constant, not both")

    def metric(t, r, u, angle):
        """The metric at an event: time, distance, cosine u, and angle."""
        around = r**2 + turn**2 * u**2

        # `around` and `edge` are the Sigma and Delta of Kerr's metric.
        edge = r**2 - 2 * mass_ * r + turn**2 - stretch * r**4 / exact(3)
        side = 1 - u**2

        # How the turning drags time along the angle round.
        drag = -2 * mass_ * turn * r * side / around
        return [
            [-1 + 2 * mass_ * r / around + stretch * r**2 / exact(3), 0, 0, drag],
            [0, around / edge, 0, 0],
            [0, 0, around / side, 0],
            [drag, 0, 0, side * (r**2 + turn**2 - turn * drag)],
        ]

    return metric


def charged(mass_, charge_):
    """Outside a mass with electric charge (Reissner and Nordstrom)."""

    def metric(t, r, u, angle):
        """The metric at an event: time, distance, cosine u, and angle."""
        f = 1 - 2 * mass_ / r + charge_**2 / r**2
        return [
            [-f, 0, 0, 0],
            [0, 1 / f, 0, 0],
            [0, 0, r**2 / (1 - u**2), 0],
            [0, 0, 0, r**2 * (1 - u**2)],
        ]

    return metric


def coulomb(charge_):
    """The electric field of a charge, as the table of its field (Faraday's): E = charge / r^2.

    As a function of the event, it gives F_tr = -Q / r^2 and F_rt = Q / r^2. All other entries
    are zero.
    """

    def field(t, r, u, angle):
        """The field at an event: time, distance, cosine u, and angle."""
        push = -charge_ / r**2
        return [[0, push, 0, 0], [-push, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

    return field


def expanding(size):
    """Flat space that grows. `size` is a function of time, counted in steps of `size` itself."""

    def metric(t, x, y, z):
        """The metric at an event: every entry grows with the size squared."""
        s = size(t) ** 2
        return [[-s, 0, 0, 0], [0, s, 0, 0], [0, 0, s, 0], [0, 0, 0, s]]

    return metric


def wave(shape):
    """A gravitational wave of any shape and any strength that moves along z (Brinkmann)."""

    def metric(t, x, y, z):
        """The metric at an event: the wave stretches x and squeezes y."""
        h = shape(t - z) * (x**2 - y**2)
        return [[-1 + h, 0, 0, -h], [0, 1, 0, 0], [0, 0, 1, 0], [-h, 0, 0, 1 + h]]

    return metric


def _is_zero(x):
    """Whether an entry is the number 0, written out or left over when a formula cancelled.

    A formula that may be zero somewhere is not: only an entry that is zero at every event allows
    a shortcut, and treating any other as zero would give a wrong inverse.
    """
    return not x.top if isinstance(x, Unknown) else x == 0


def _determinant(rows):
    """The determinant of a table of fractions or formulas, along its first row.

    No division is made, so a table of formulas gives a formula that is one product and sum of
    its entries. Entries that are zero are left out.
    """
    if not rows:
        return exact(1)
    total = exact(0)
    for j, x in enumerate(rows[0]):
        if not _is_zero(x):
            rest = [row[:j] + row[j + 1 :] for row in rows[1:]]
            total = total + (-1) ** j * x * _determinant(rest)
    return total


def _blocks(table):
    """The sets of directions that the entries of the table tie together.

    A diagonal metric falls into four blocks of one, and Kerr's into three: one for time and
    the angle round, and one each for the other directions.
    """
    blocks = []
    for i in range(len(table)):
        tied = [
            b
            for b in blocks
            if any(not _is_zero(table[i][j]) or not _is_zero(table[j][i]) for j in b)
        ]
        merged = sorted([i, *(j for b in tied for j in b)])
        blocks = [b for b in blocks if b not in tied] + [merged]
    return blocks


def _inverse(table):
    """The inverse of a table of fractions or formulas, block by block, from its cofactors.

    One division is made for each block, by its determinant. Where that may be zero the table is
    refused, and the message names it. Elimination on formulas would divide by a pivot of its
    choice, such as the time entry of Kerr, which is zero on the stationary-limit surface even
    where the metric is invertible.
    """
    size = len(table)
    inverse = [[exact(0)] * size for _ in range(size)]
    for block in _blocks(table):
        rows = [[table[i][j] for j in block] for i in block]
        reciprocal = _reciprocal(_determinant(rows), block)
        for a, i in enumerate(block):
            for b, j in enumerate(block):
                # The entry (i, j) of the inverse is the cofactor of (j, i) over the determinant.
                cut = [r[:a] + r[a + 1 :] for k, r in enumerate(rows) if k != b]
                cofactor = (-1) ** (a + b) * _determinant(cut)
                inverse[i][j] = cofactor * reciprocal
    return inverse


def _reciprocal(det, block):
    """Invert the determinant of a block after checking its domain."""
    if _is_zero(det):
        raise ChemError(
            f"the metric has no inverse here: the block of directions {block} has determinant 0"
        )
    try:
        return exact(1) / det
    except ChemError as error:
        raise ChemError(
            f"the metric has no inverse where its determinant may be zero: directions {block} "
            f"have determinant {det}. {error}"
        ) from error


def _by(x, coordinate):
    """The slope of a formula along a coordinate that is an unknown."""
    return change(x, [(coordinate, 1)]) if isinstance(x, Unknown) else exact(0)


def _slope(x, *by):
    """A slope of one entry of the metric. Plain numbers in it are the same everywhere."""
    if hasattr(x, "order"):
        return _calculus.derivative(x, *by).value
    return exact(0) if by else exact(1) * x


def _slopes(table_of, event, twice):
    """A table of the event, its slopes along each direction, and if asked the slopes of those.

    `table_of` takes the four coordinates, as the metric does. For unknowns the slopes are
    taken of formulas, and for numbers of a series that carries them, and nothing after this
    depends on which. The slope along `e` of the entry `(m, c)` is `first[e][m][c]`, and along
    `e` and then `f` it is `second[e][f][m][c]`.
    """
    if all(isinstance(x, Unknown) for x in event):
        table = table_of(*event)
        at = [list(row) for row in table]
        first = [[[_by(x, event[e]) for x in row] for row in table] for e in _ALL]
        second = None
        if twice:
            second = [
                [[[_by(x, event[f]) for x in row] for row in first[e]] for f in _ALL] for e in _ALL
            ]
        return at, first, second
    table = table_of(*_calculus.variables(*event, order=2 if twice else 1))
    at = [[_slope(x) for x in row] for row in table]
    first = [[[_slope(x, e) for x in row] for row in table] for e in _ALL]
    second = None
    if twice:
        second = [[[[_slope(x, e, f) for x in row] for row in table] for f in _ALL] for e in _ALL]
    return at, first, second


class Curvature:
    """Everything about the curvature of a metric at one event, or at every event.

    The event is four numbers, and then each entry is a number. Or it is four unknowns, and then
    each is a formula in them. Use a distinct unknown for every direction, including directions
    the metric does not depend on, such as time for a metric that stays the same.
    """

    def __init__(self, metric, event):
        """Work out the slopes of the metric, and from them the curvature."""
        event = [exact(x) if isinstance(x, (int, str)) else x for x in event]
        if len(event) != len(_ALL):
            raise ChemError("give all four coordinates of the event")
        unknowns = [isinstance(x, Unknown) for x in event]
        if any(unknowns) and not all(unknowns):
            raise ChemError(
                "an event is four numbers or four unknowns, not a mix: make an unknown also for "
                "each direction that the metric does not depend on"
            )
        if all(unknowns):
            # The rate list checks that the coordinates are distinct, single unknowns.
            change(exact(0), [(x, 1) for x in event])
        self.event = event

        # The metric, and its slopes along each direction, once and twice.
        at, first, second = _slopes(metric, event, True)
        self.metric, self.inverse = at, _inverse(at)

        # How falling things turn, with every index down (Christoffel).
        self.turning = [
            [[(first[b][m][c] + first[c][m][b] - first[m][b][c]) / 2 for c in _ALL] for b in _ALL]
            for m in _ALL
        ]

        # The same with one index up, which says how a path turns.
        raised = [
            [
                [sum(self.inverse[n][m] * self.turning[m][b][c] for m in _ALL) for c in _ALL]
                for b in _ALL
            ]
            for n in _ALL
        ]
        self.paths = raised

        def riemann(a, b, c, d):
            """One entry of the Riemann curvature, with every index down."""
            bent = second[b][c][a][d] + second[a][d][b][c]
            bent = bent - second[a][c][b][d] - second[b][d][a][c]
            turned = sum(
                raised[n][b][c] * self.turning[n][a][d] - raised[n][b][d] * self.turning[n][a][c]
                for n in _ALL
            )
            return bent / 2 + turned

        self.riemann = [
            [[[riemann(a, b, c, d) for d in _ALL] for c in _ALL] for b in _ALL] for a in _ALL
        ]

        # The Ricci curvature, its average over directions, and its trace.
        self.ricci = [
            [
                sum(self.inverse[a][c] * self.riemann[a][b][c][d] for a in _ALL for c in _ALL)
                for d in _ALL
            ]
            for b in _ALL
        ]
        self.scalar = sum(self.inverse[a][b] * self.ricci[a][b] for a in _ALL for b in _ALL)

        # What matter sets (Einstein).
        self.einstein = [
            [self.ricci[a][b] - self.scalar * at[a][b] / 2 for b in _ALL] for a in _ALL
        ]

    @property
    def strength(self):
        """The full contraction R_abcd R^abcd, independent of the choice of coordinates."""
        g = self.inverse

        # Only the entries of the inverse metric that are not zero.
        links = [(a, b, g[a][b]) for a in _ALL for b in _ALL if not _is_zero(g[a][b])]
        return sum(
            self.riemann[a][b][c][d] * self.riemann[e][f][h][k] * p * q * r * s
            for a, e, p in links
            for b, f, q in links
            for c, h, r in links
            for d, k, s in links
        )


def _nothing(table):
    """Whether every entry of a table is zero."""
    return all(x == 0 for row in table for x in row)


@law
def empty_space(curvature):
    """Without matter the averaged curvature vanishes: R_ab = 0. Tides remain."""
    return _nothing(curvature.ricci)


@law
def has_no_curvature(curvature):
    """Without curvature every entry of the Riemann tensor is zero, in any coordinates."""
    return all(x == 0 for a in curvature.riemann for b in a for c in b for x in c)


@law
def dark_energy_curves_space(curvature, stretch):
    """With a cosmological constant L and no matter, R_ab = L g_ab, and R = 4 L."""
    return all(
        curvature.ricci[a][b] == stretch * curvature.metric[a][b] for a in _ALL for b in _ALL
    ) and bool(curvature.scalar == 4 * stretch)


@law
def field_obeys_maxwell(curvature, field):
    """Maxwell's equations on the curved background: dF = 0 and the divergence of F is zero.

    `field` takes the event as a metric does, and gives the table F_ab of the field with both
    indices down. The first holds if the three slopes F_bc, F_ca, F_ab, turned round, cancel. For
    the second, the slopes are corrected for the turning of the paths, which is `paths`.
    """
    at, slope, _ = _slopes(field, curvature.event, False)
    closed = all(
        slope[e][b][c] + slope[b][c][e] + slope[c][e][b] == 0
        for e in _ALL
        for b in _ALL
        for c in _ALL
    )
    return closed and all(
        sum(
            curvature.inverse[e][b]
            * (
                slope[e][b][c]
                - sum(curvature.paths[p][e][b] * at[p][c] for p in _ALL)
                - sum(curvature.paths[p][e][c] * at[b][p] for p in _ALL)
            )
            for e in _ALL
            for b in _ALL
        )
        == 0
        for c in _ALL
    )


@law
def field_curves_space(curvature, field):
    """An electromagnetic field curves space: G_ab = 8 pi T_ab, with T_ab the stress of the field.

    The stress is (F_ac F_b^c - g_ab F_cd F^cd / 4) / 4 pi, in units with G = c = 1 and the charge
    in Gaussian ones. To stay with fractions, the 8 pi goes to the other side: this compares G_ab
    with 2 (F_ac F_b^c - g_ab F_cd F^cd / 4). A field with no energy curves nothing, and then this
    is the empty space of `empty_space`.
    """
    at, _, _ = _slopes(field, curvature.event, False)
    g, inverse = curvature.metric, curvature.inverse

    # F with its second index up, and then both, for the size F_ac F^ac of the field.
    mixed = [[sum(inverse[c][d] * at[b][d] for d in _ALL) for c in _ALL] for b in _ALL]
    both = [[sum(inverse[a][e] * mixed[e][c] for e in _ALL) for c in _ALL] for a in _ALL]
    size = sum(at[a][c] * both[a][c] for a in _ALL for c in _ALL)
    return all(
        curvature.einstein[a][b]
        == 2 * (sum(at[a][c] * mixed[b][c] for c in _ALL) - g[a][b] * size / 4)
        for a in _ALL
        for b in _ALL
    )


@law
def matter_tells_space_how_to_curve(curvature, density, pressure, motion):
    """G_ab = 8 pi T_ab, for a fluid with this density and pressure.

    `motion` is the velocity of the fluid with its index down. To stay with fractions, the
    density and the pressure are given already multiplied by 8 pi.
    """
    return all(
        curvature.einstein[a][b]
        == (density + pressure) * motion[a] * motion[b] + pressure * curvature.metric[a][b]
        for a in _ALL
        for b in _ALL
    )


# An event outside the masses: t = 0, r = 7, u = 3/5, and an angle of 1.
_event = (0, 7, exact("3/5"), 1)


def _everywhere():
    """The four coordinates of an event that nobody has chosen: time, distance, cosine u, and angle.

    The distance is above zero. Time and the angle are unknowns too, though no metric here depends
    on them, so that a slope along each is taken and found to be zero.
    """
    return unknown("t"), unknown("r", above=0), unknown("u"), unknown("angle")


@theorem
def flat_space_has_no_curvature():
    """In any coordinates: around a center without a mass, only the coordinates are curved."""
    # Flat space, and the space around no mass in round coordinates.
    plain, round_ = Curvature(flat, (0, 1, 2, 3)), Curvature(kerr(0, 0), _event)
    return all(
        x == 0 for c in (plain, round_) for a in c.riemann for b in a for d in b for x in d
    ) and not _nothing(round_.turning[2])


@theorem
def round_coordinates_alone_do_not_curve_space_anywhere():
    """For every event, not one: with no mass, the curvature is zero in round coordinates too."""
    t, r, u, angle = _everywhere()
    with given(u < 1, u > -1, example=[r == 7, u == exact("3/5")]):
        return has_no_curvature(Curvature(kerr(0, 0), (t, r, u, angle)))


@theorem
def schwarzschild_is_empty_at_every_event():
    """Outside the horizon of any mass: R_ab = 0 at every distance and every cosine u.

    Not at one chosen event, as `schwarzschild_solved_the_equation` is. The proof is of the
    formulas, for every mass above zero, every r above 2 M, and every u between -1 and 1, and
    `certificates` checks it again.
    """
    mass = unknown("M", above=0)
    t, r, u, angle = _everywhere()
    with given(r > 2 * mass, u < 1, u > -1, example=[mass == 1, r == 7, u == exact("3/5")]):
        return empty_space(Curvature(kerr(mass, 0), (t, r, u, angle)))


@theorem
def dark_energy_curves_every_event_of_a_mass_alike():
    """Schwarzschild and de Sitter (Kottler, 1918): R_ab = L g_ab at every event, for any L.

    For M > 0 and any L, use the static region where r - 2 M - L r^3 / 3 is above zero.
    """
    mass, stretch = unknown("M", above=0), unknown("L")
    t, r, u, angle = _everywhere()
    with given(
        r - 2 * mass - stretch * r**3 / 3 > 0,
        u < 1,
        u > -1,
        example=[mass == 1, stretch == exact("1/1000"), r == 7, u == exact("3/5")],
    ):
        found = Curvature(kerr(mass, 0, stretch), (t, r, u, angle))
        return dark_energy_curves_space(found, stretch)


@theorem
def a_charged_mass_solves_einstein_and_maxwell_at_every_event():
    """Reissner and Nordstrom (1916, 1918): the field of a charge, and the curvature that it sets.

    The field obeys Maxwell's equations on the curved background, and 8 pi times its stress is
    the Einstein tensor for M > 0 and any real charge Q. The outer static range has r > M
    and r^2 - 2 M r + Q^2 > 0. This is outside the outer horizon when there is one.
    """
    mass, charge_ = unknown("M", above=0), unknown("Q")
    t, r, u, angle = _everywhere()
    outside = r**2 - 2 * mass * r + charge_**2
    with given(
        outside > 0,
        r > mass,
        u < 1,
        u > -1,
        example=[mass == 2, charge_ == 1, r == 7, u == exact("3/5")],
    ):
        found = Curvature(charged(mass, charge_), (t, r, u, angle))
        field = coulomb(charge_)
        return field_obeys_maxwell(found, field) and field_curves_space(found, field)


@theorem
def schwarzschild_solved_the_equation():
    """He found it within weeks, in 1915. The tides do not vanish: they are 48 M^2 / r^6."""
    found = Curvature(kerr(2, 0), _event)
    return empty_space(found) and found.strength == 48 * exact(2) ** 2 / exact(7) ** 6


@theorem
def a_slightly_wrong_metric_is_caught():
    """Leaving radial lengths unstretched gives a counterexample to vacuum."""
    mass = unknown("M", above=0)
    t, r, u, angle = _everywhere()

    def wrong(t, r, u, angle):
        """Schwarzschild's metric, with radial lengths left unstretched."""
        table = kerr(mass, 0)(t, r, u, angle)
        table[1][1] = 1
        return table

    with given(r > 2 * mass, u < 1, u > -1, example=[mass == 1, r == 7, u == exact("3/5")]):
        found = Curvature(wrong, (t, r, u, angle))
        try:
            empty_space(found)
        except ChemError as refused:
            return "does not hold in every case: it fails for" in str(refused) and "r = " in str(
                refused
            )
    return False


@theorem
def a_turning_mass_also_solves_it():
    """It took until 1963 to find this metric, and here it takes a moment to check."""
    found = Curvature(kerr(2, exact("3/2")), _event)
    return empty_space(found) and found.metric[0][3] != 0 and found.strength > 0


@theorem
def nothing_special_happens_at_the_edge():
    """The curvature at the horizon is finite. It grows without limit only at the center."""
    # Just outside and just inside the edge at 2 M, and close to the middle.
    strengths = [
        Curvature(kerr(1, 0), (0, r, exact("3/5"), 1)).strength for r in ("2001/1000", "1999/1000")
    ]
    deep = Curvature(kerr(1, 0), (0, exact("1/100"), exact("3/5"), 1)).strength
    return all(exact("0.74") < x < exact("0.76") for x in strengths) and deep > 10**13


@theorem
def electric_fields_bend_space_as_well():
    """There the averaged curvature is not zero, but its trace is, as light has no mass."""
    found = Curvature(charged(2, 1), _event)
    return not empty_space(found) and found.scalar == 0 and found.ricci[2][2] != 0


@theorem
def a_charge_and_its_field_solve_einstein_and_maxwell_at_one_event():
    """The same at a chosen event, with numbers: only its own charge sets this curvature."""
    found = Curvature(charged(2, 1), _event)
    return (
        field_obeys_maxwell(found, coulomb(1))
        and field_curves_space(found, coulomb(1))
        and not field_curves_space(found, coulomb(2))
        and not field_obeys_maxwell(
            found, lambda t, r, u, angle: [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, -1, 0, 0]]
        )
    )


@theorem
def dark_energy_is_curvature_without_matter():
    """With a cosmological constant L, R_ab = L g_ab around a mass (Kottler)."""
    amount = exact("1/1000")
    found = Curvature(kerr(2, 0, amount), _event)
    return dark_energy_curves_space(found, amount)


@theorem
def a_universe_of_dust_grows_as_the_square():
    """Matter without pressure needs s = t^2, with s as the step of the clock."""
    t = exact(3)
    size = t**2
    found = Curvature(expanding(lambda x: x**2), (t, 1, 2, 3))

    # The density, times 8 pi, that this growth asks for. The dust is at rest,
    # so its motion points along time.
    density = 3 * (2 / t) ** 2 / size**2
    return matter_tells_space_how_to_curve(found, density, 0, (-size, 0, 0, 0))


@theorem
def a_universe_of_light_grows_in_step():
    """Light pushes with a third of its energy, and then s = t."""
    t = exact(3)
    found = Curvature(expanding(lambda x: x), (t, 1, 2, 3))

    # The density, times 8 pi. Light presses with a third of it; dust would not.
    density = 3 / t**4
    return matter_tells_space_how_to_curve(found, density, density / 3, (-t, 0, 0, 0)) and (
        not matter_tells_space_how_to_curve(found, density, 0, (-t, 0, 0, 0))
    )


@theorem
def waves_of_any_shape_pass_through_empty_space():
    """Einstein doubted it in 1936. This is exact, and not only for weak waves."""
    # Two shapes for the wave, and the curvature of each.
    shapes = (lambda u: u**3 - 2 * u, lambda u: 1 / (1 + u**2))
    waves = [Curvature(wave(s), (2, 1, 3, exact("1/2"))) for s in shapes]
    return all(empty_space(w) and w.riemann[0][1][0][1] != 0 for w in waves)


@theorem
def a_wave_has_no_strength_of_its_own():
    """Its squared curvature is zero, yet it stretches one way and squeezes the other."""
    w = Curvature(wave(lambda u: u**2 + 1), (2, 1, 3, 0))
    return w.strength == 0 and w.riemann[1][0][1][0] == -w.riemann[2][0][2][0] != 0


@theorem
def far_away_the_equation_is_newtons():
    """A thing at rest far from a mass falls with M / r^2, up to one part in r / (2 M)."""
    # A million times M away, at rest.
    r = exact(10**6)
    fall = -Curvature(kerr(1, 0), (0, r, exact("3/5"), 1)).paths[1][0][0]
    return abs(fall / (-1 / r**2) - 1) < exact("3e-6")
