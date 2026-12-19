"""Bosonic modes mixed with their adjoints, and sound in a dilute Bose condensate.

A real symplectic matrix on the position and momentum quadratures is a paraunitary
Bogoliubov transformation in creation and annihilation coordinates. This works for any
finite number of modes. In a uniform condensate the opposite-momentum pairs have
excitation energy sqrt(e (e + 2 g n)), whose long-wave slope is sqrt(g n / m).
"""

from fractions import Fraction as _Fraction

from totum import *

_many = use("many_particles")
_ladder = use("ladder_states")
_constants = use("constants")
_I = turn(1 / 4)
_ONE = turn(0)
_HBAR = _constants.reduced_planck


def _rational(x):
    return type(x) in (int, _Fraction)


def _canonical_coordinates(mixing):
    """The matrix has even square size, exact rational entries, and preserves the symplectic
    form."""
    if not isinstance(mixing, Matrix):
        return False
    size, columns = mixing.shape
    if size != columns or size % 2 or not all(_rational(x) for row in mixing.rows for x in row):
        return False
    form = _symplectic_form(size // 2)
    return _commutator_matrix(mixing, form) == form


def _symplectic_form(modes):
    return matrix(
        *(
            tuple(int(j == i + modes) - int(i == j + modes) for j in range(2 * modes))
            for i in range(2 * modes)
        )
    )


def _commutator_matrix(mixing, form):
    return mixing @ form @ transpose(mixing)


def _annihilation_row(mixing, mode):
    """Coefficients of every a and a-dagger in b = (x' + i p') / 2."""
    modes = mixing.shape[0] // 2
    x, p = mixing.rows[mode], mixing.rows[mode + modes]
    return tuple(
        (
            (_ONE * (x[j] + p[j + modes]) + _I * (p[j] - x[j + modes])) / 2,
            (_ONE * (x[j] - p[j + modes]) + _I * (p[j] + x[j + modes])) / 2,
        )
        for j in range(modes)
    )


def bosonic_modes(mixing):
    """Return (annihilator, creator) for each mode of an exact symplectic quadrature matrix.

    Supply a Totum matrix acting on x_1,...,x_n,p_1,...,p_n, with x = a + a-dagger and
    p = -i(a - a-dagger). The supplied matrix must preserve the symplectic form exactly.
    Each returned operator acts on a many_particles occupation state.
    """
    if not _canonical_coordinates(mixing):
        raise ChemError("give an even square rational matrix preserving the symplectic form")
    modes = []
    for mode in range(mixing.shape[0] // 2):
        row = _annihilation_row(mixing, mode)
        lower, raise_ = [], []
        for j, (u, v) in enumerate(row):
            a, adjoint = _many.remove_boson(j), _many.add_boson(j)
            lower.extend(((u, a), (v, adjoint)))
            raise_.extend(((v.conjugate, a), (u.conjugate, adjoint)))
        modes.append((_many.mixed(lower), _many.mixed(raise_)))
    return tuple(modes)


@law(when=_canonical_coordinates)
def bogoliubov_keeps_commutators(mixing):
    """Canonical quadrature mixing preserves [b_i, b_j-dagger] = delta_ij and [b_i, b_j] = 0.

    The matrix has even square size, exact rational entries, and preserves the symplectic form.
    The algebraic identity holds over the reals for every mixing, including a squeeze with
    u^2 - v^2 = 1. The operator interface takes rational quadrature entries.
    """
    rows = [_annihilation_row(mixing, j) for j in range(mixing.shape[0] // 2)]
    for i, row_i in enumerate(rows):
        for j, row_j in enumerate(rows):
            pairs = tuple(zip(row_i, row_j, strict=True))
            if sum(u * s.conjugate - v * t.conjugate for (u, v), (s, t) in pairs) != _ONE * int(
                i == j
            ):
                return False
            if sum(u * t - v * s for (u, v), (s, t) in pairs) != 0 * _ONE:
                return False
    return True


def _unit(x, unit):
    return isinstance(x, (Quantity, Unknown)) and x.dimension == quantity("1 " + unit).dimension


def _positive(x, unit, name):
    if not (_unit(x, unit) and x > 0 * x):
        raise ChemError(f"the {name} must be a quantity in {unit} above zero: {x!r}")


def push_energy(density, mass, length):
    """Return the mean-field energy g n with g = 4 pi hbar^2 a / m."""
    _positive(density, "m^-3", "density")
    _positive(mass, "kg", "mass")
    _positive(length, "m", "scattering length")
    return 4 * pi * _HBAR**2 * length * density / mass


def excitation_energy(kinetic, push):
    """Return sqrt(e (e + 2 g n)) for nonnegative free energy e and positive push g n."""
    if not (_unit(kinetic, "J") and kinetic >= 0 * kinetic):
        raise ChemError("the kinetic energy must be a quantity in J at or above zero")
    _positive(push, "J", "push")
    return sqrt(kinetic * (kinetic + 2 * push))


def sound_speed(density, mass, length):
    """Return the uniform-gas prediction sqrt(g n / m) for a cold repulsive condensate."""
    return sqrt(push_energy(density, mass, length) / mass)


def _cold_dilute(density, mass, length, thermal_share):
    return (
        _unit(density, "m^-3")
        and _unit(mass, "kg")
        and _unit(length, "m")
        and density > 0 * density
        and mass > 0 * mass
        and length > 0 * length
        and density * length**3 < exact("1/1000")
        and _rational(thermal_share)
        and 0 <= thermal_share <= exact("1/10")
    )


def _spectrum_range(energy, momentum, density, mass, length, thermal_share):
    """The uniform condensate has positive mass, density and scattering length, n a^3 below
    1/1000, at most a tenth of its atoms thermally depleted, and 0 <= p a < hbar/10. The
    comparison takes an energy."""
    return (
        _unit(energy, "J")
        and _unit(momentum, "kg m/s")
        and _cold_dilute(density, mass, length, thermal_share)
        and momentum >= 0 * momentum
        and momentum * length < _HBAR / 10
    )


@law(when=_spectrum_range)
def bogoliubov_spectrum(energy, momentum, density, mass, length, thermal_share):
    """An excitation of momentum p costs sqrt(e (e + 2 g n)), where e = p^2 / (2 m).

    The uniform condensate has positive mass, density and scattering length, n a^3 below 1/1000,
    at most a tenth of its atoms thermally depleted, and 0 <= p a < hbar/10. The comparison takes
    an energy. The formula is exact for the quadratic model. For a gas it is a leading-order,
    zero-temperature prediction. The range selects cold, dilute samples and long waves compared
    with the scattering length. It supplies no bound on corrections to the model.
    """
    return agrees(
        energy, excitation_energy(momentum**2 / (2 * mass), push_energy(density, mass, length))
    )


def _sound_range(speed, density, mass, length, thermal_share):
    """The uniform condensate has positive mass, density and scattering length, n a^3 below
    1/1000, and at most a tenth of its atoms thermally depleted. The comparison takes a
    speed."""
    return _unit(speed, "m/s") and _cold_dilute(density, mass, length, thermal_share)


@law(when=_sound_range)
def bogoliubov_sound(speed, density, mass, length, thermal_share):
    """The long-wave slope in a uniform condensate is the sound speed sqrt(g n / m).

    The uniform condensate has positive mass, density and scattering length, n a^3 below 1/1000,
    and at most a tenth of its atoms thermally depleted. The comparison takes a speed.
    This is the zero-temperature slope of the quadratic spectrum. Finite temperature and
    terms beyond the quadratic approximation can shift a measured speed.
    """
    return agrees(speed, sound_speed(density, mass, length))


@theorem
def commutators_follow_the_symplectic_form_for_every_mixing():
    """Each input mode contributes to the two output quadrature rows by bilinearity.

    Write the two rows' coefficients on one input (x,p) as (a,b) and (c,d).
    Their commutator, in units of 2i, is the entry of S J S^T. Different input
    modes commute, so adding over any number of modes gives that matrix.
    The final two identities convert the canonical entries back to the b brackets,
    in units of 1/2, as real and imaginary parts.
    """
    a, b, c, d = (unknown(name) for name in ("a", "b", "c", "d"))
    rows = matrix((a, b), (c, d))
    bracket = _commutator_matrix(rows, _symplectic_form(1)).rows
    u, v = unknown("u"), unknown("v")
    squeeze = matrix((u + v, 0), (0, u - v))
    norm = _commutator_matrix(squeeze, _symplectic_form(1)).rows[0][1]
    delta = unknown("Kronecker delta")
    # [x_i,x_j] and [p_i,p_j] vanish, while [x_i,p_j] = 2i delta_ij.
    xx, xp, px, pp = 0 * delta, delta, -delta, 0 * delta
    return (
        show(bracket[0][0] == 0)
        and show(bracket[0][1] == a * d - b * c)
        and show(bracket[1][0] == b * c - a * d)
        and show(bracket[1][1] == 0)
        and show(norm == u**2 - v**2)
        and show((xp - px) / 2 == delta)
        and show((xx + pp) / 2 == 0)
        and show((xx - pp) / 2 == 0)
        and show((xp + px) / 2 == 0)
    )


@theorem
def each_pair_has_the_bogoliubov_spectrum_and_long_wave_slope():
    """For e > 0 and q = g n > 0, the pair generator has eigenvalues +/- E.

    In (a_k, a_-k dagger) coordinates the generator has rows (e+q,q), (-q,-e-q).
    Its square is E^2 I. For momentum p > 0, (E/p)^2 = q/m + p^2/(4 m^2).
    The second term goes to zero at p = 0, leaving the square of the sound speed.
    """
    e, q = unknown("e", "J", above=0), unknown("g n", "J", above=0)
    a = e + q
    generator = matrix((a, q), (-q, -a))
    squared = (generator @ generator).rows
    energy = sqrt(e * (e + 2 * q))
    p = unknown("p", "kg m/s", above=0)
    mass = unknown("m", "kg", above=0)
    free = p**2 / (2 * mass)
    slope_squared = free * (free + 2 * q) / p**2
    # These two unnormalized eigenvectors span the pair for every positive e and q.
    raised, lowered = vector(a + energy, -q), vector(-q, a + energy)
    positive, negative = (generator @ raised).entries, (generator @ lowered).entries
    return (
        show(squared[0][0] == energy**2)
        and show(squared[1][1] == energy**2)
        and show(squared[0][1] == 0)
        and show(squared[1][0] == 0)
        and show(energy > 0)
        and show(positive[0] == energy * raised.entries[0])
        and show(positive[1] == energy * raised.entries[1])
        and show(negative[0] == -energy * lowered.entries[0])
        and show(negative[1] == -energy * lowered.entries[1])
        and show((a + energy) ** 2 - q**2 == 2 * energy * (a + energy))
        and show(slope_squared == q / mass + p**2 / (4 * mass**2))
        and show(sqrt(q / mass) ** 2 == q / mass)
    )


_matrices = use("matrices")
_EV = quantity("1 eV")


def _sector_ground(kinetic, push, imbalance):
    """Lowest level in one occupation sector, keeping occupations (j+imbalance, j), j=0..14."""
    free = kinetic / push
    size = 15
    # In units of push. a_k-dagger a_-k-dagger takes (n,m) to (n+1,m+1)
    # with matrix element sqrt((n+1)(m+1)); its adjoint gives the reverse step.
    links = [sqrt(j * (j + imbalance)) for j in range(1, size)]
    table = _matrices.Matrix(
        [
            [
                (free + 1) * (2 * j + imbalance)
                if i == j
                else links[min(i, j)]
                if abs(i - j) == 1
                else 0
                for i in range(size)
            ]
            for j in range(size)
        ]
    )
    return _matrices.eigenvalue(table, 0, -2, (imbalance + 1) * (free + 1), halvings=32) * push


def _occupation_gap(kinetic, push):
    """Subtract two lowest occupation-sector eigenvalues of the 15-state pair Hamiltonian."""
    return _sector_ground(kinetic, push, 1) - _sector_ground(kinetic, push, 0)


def _ladder_range(kinetic, push):
    """Both inputs are energies, the push is positive, and kinetic energy is from one quarter
    to 50 times the push."""
    return (
        _unit(kinetic, "J")
        and _unit(push, "J")
        and push > 0 * push
        and push <= 4 * kinetic <= 200 * push
    )


@reduction(
    of=_occupation_gap,
    when=_ladder_range,
    tried=[(_EV / 4, _EV), (_EV, _EV), (50 * _EV, _EV)],
    within=exact("1e-6"),
)
def bogoliubov_energy(kinetic, push):
    """The closed-form excitation energy replaces the gap between two truncated occupation sectors.

    Both inputs are energies, the push is positive, and kinetic energy is from one quarter to
    50 times the push. Cutting the ladder to 15 states per sector changes the gap. The trials
    compare the formula and finite matrix to one part per million.
    """
    return excitation_energy(kinetic, push)


def _commute(first, second, state):
    return _ladder.added(first(second(state)), _ladder.scaled(second(first(state)), -_ONE))


@theorem
def mixing_preserves_the_raw_operators_including_a_complex_phase():
    """Squeeze two modes and rotate one by a quarter turn, then take both kinds of brackets."""
    u, v = exact("5/4"), exact("3/4")
    # The first and third rows are the rotated quadratures of the first output mode.
    mixing = matrix((0, 0, -u, v), (v, u, 0, 0), (u, v, 0, 0), (0, 0, -v, u))
    if not bogoliubov_keeps_commutators(mixing):
        return False
    modes = bosonic_modes(mixing)
    vacuum = {(0, 0): _ONE}
    wave = {(1, 2): _ONE, (2, 0): turn(1 / 3)}
    return not bogoliubov_keeps_commutators.applies(matrix((1, 0), (0, 2))) and all(
        _commute(lower, create, state) == (state if i == j else {})
        and _commute(lower, remove, state) == {}
        for state in (vacuum, wave)
        for i, (lower, _) in enumerate(modes)
        for j, (remove, create) in enumerate(modes)
    )


@theorem
def the_sum_of_raw_pairs_equals_the_sum_of_independent_excitations():
    """For two opposite-momentum pairs, compare both Hamiltonians on occupation states.

    The raw sum has e = 2, 4 and g n = 15, 30 in a common energy unit. The transformed
    sum has excitation energies 8 and 16 and the vacuum shift (8-17) + (16-34).
    The sums are evaluated with occupation-changing operators.
    """
    product = _many.one_after_another
    raw, diagonal = [], []
    for k, energy, a, b in ((0, 8, 17, 15), (2, 16, 34, 30)):
        first, second = _many.add_boson(k), _many.add_boson(k + 1)
        left, right = _many.remove_boson(k), _many.remove_boson(k + 1)
        raw.extend(
            (
                (_ONE * a, product(first, left)),
                (_ONE * a, product(second, right)),
                (_ONE * b, product(first, second)),
                (_ONE * b, product(left, right)),
            )
        )
        u, v = _ONE * exact("5/4"), _ONE * exact("3/4")
        for add, remove, partner_add, partner_remove in (
            (first, left, second, right),
            (second, right, first, left),
        ):
            lower = _many.mixed(((u, remove), (v, partner_add)))
            raise_ = _many.mixed(((u, add), (v, partner_remove)))
            diagonal.append((_ONE * energy, product(raise_, lower)))
    h, separated = _many.mixed(raw), _many.mixed(diagonal)
    return all(
        h(state) == _ladder.added(separated(state), _ladder.scaled(state, -27 * _ONE))
        for state in ({(0, 0, 0, 0): _ONE}, {(1, 0, 2, 1): _ONE, (0, 2, 1, 0): _I})
    )


@theorem
def cold_dilute_gases_have_sound_and_other_cases_are_refused():
    """Use a cold uniform sample, and try dense, thermally depleted and short-wave cases."""
    density, mass, length = quantity("1e20 m^-3"), quantity("4e-26 kg"), quantity("3 nm")
    speed = sound_speed(density, mass, length)
    momentum = quantity("1e-28 kg m/s")
    energy = excitation_energy(momentum**2 / (2 * mass), push_energy(density, mass, length))
    return (
        bogoliubov_sound(speed, density, mass, length, 0)
        and bogoliubov_spectrum(energy, momentum, density, mass, length, 0)
        and not bogoliubov_sound.applies(speed, density, mass, length, exact("1/5"))
        and not bogoliubov_sound.applies(speed, 10**6 * density, mass, length, 0)
        and not bogoliubov_spectrum.applies(energy, 1000 * momentum, density, mass, length, 0)
        and not bogoliubov_energy.applies(_EV / 10, _EV)
    )


_SODIUM_SOUND = source(
    "andrews-1998-sodium-sound",
    "Erratum: Propagation of Sound in a Bose-Einstein Condensate",
    year=1998,
    doi="10.1103/PhysRevLett.80.2967",
)


def sodium_sound_residuals():
    """Return measured minus predicted axial speeds at the leftmost and rightmost plotted points.

    Pulse positions versus time gave the measured speeds independently of the sound formula
    (Andrews et al., Phys. Rev. Lett. 79, 553, 1997, doi:10.1103/PhysRevLett.79.553).
    The corrected plot's densities come from cloud lengths and trap frequencies, using a
    Thomas-Fermi profile and the same nominal 2.75 nm spectroscopic scattering length as the
    prediction. Thus these are independent speed measurements with model-dependent densities.
    The 1998 erratum gives the axial prediction sqrt(g n_peak / (2 m)) for an elongated trap
    with radial Thomas-Fermi equilibrium.

    Digitized centers (density in 10^14 cm^-3, speed in mm/s) are (0.80, 5.4) and (7.4, 10.0).
    The parenthesized digits read the plotted statistical bars to the displayed precision;
    they omit systematic errors. The nominal misses are about +2.2 and +0.1 mm/s. Totum's
    three-standard-uncertainty intervals contain zero at both points. The erratum notes that
    decompressing the trap makes it less elongated, where the axial approximation may break down.
    """
    sodium = use("isotopes").isotope(Na, 23).mass
    length = quantity("2.75 nm")  # Nominal spectroscopic input, quoted in the original paper.
    return tuple(
        measured(speed, _SODIUM_SOUND)
        - sound_speed(measured(density, _SODIUM_SOUND), sodium, length) / sqrt(2)
        for density, speed in (
            ("0.80(8)e20 m^-3", "5.4(5) mm/s"),
            ("7.4(4)e20 m^-3", "10.0(10) mm/s"),
        )
    )


@theorem
def the_corrected_sodium_plot_still_has_a_low_density_miss():
    """The nominal low-density miss exceeds 2 mm/s, with a smaller miss at high density."""
    low, high = sodium_sound_residuals()
    return (
        low.value > quantity("2 mm/s").value
        and abs(high.value) < quantity("0.2 mm/s").value
        and low.least <= 0 <= low.most
        and high.least <= 0 <= high.most
    )
