"""What happens when a heavy nucleus catches a neutron and splits.

It breaks into two lighter nuclei and throws out a few neutrons. The two parts have too many
neutrons to be stable, so each then turns neutrons into protons, step by step, for seconds to
years. A few of them throw out a neutron late, and these few make a reactor easy to steer.

A slow neutron that meets a nucleus may also just stay in it. How often each happens is measured,
as an area: a nucleus of 100 barns is hit as often as a disc of that size would be. The reactor
reference areas are for neutrons at 2200 m/s. The threshold law describes how an absorption
area changes with speed.
"""

from totum.units import middle

use("sources")

# Other programs of the library that this one builds on.
_binding = use("binding")
_decay = use("decay")
_isotopes = use("isotopes")
_particles = use("particles")
_probability = use("probability")
_reactions = use("nuclear_reactions")

# The barn, the unit of area for nuclei, and the speed of a slow neutron.
barn = quantity("1e-28 m^2")
slow_speed = quantity("2200 m/s")

# Where the measured areas come from.
# IAEA, Handbook of Nuclear Data for Safeguards, table A-5

# All three energies are in MeV, multiplied by A^(1/3) as in the mass formula.
_a, _z, _s, _c, _k = (unknown(name) for name in ("A", "Z", "surface", "coulomb", "curvature"))


@law(
    over=(_s, _c, _k),
    source="Bohr and Wheeler, Phys. Rev. 56, 426 (1939), https://doi.org/10.1103/PhysRev.56.426",
)
def liquid_drop_deformation(surface, coulomb, curvature):
    """The quadratic coefficient of a small volume-preserving quadrupole distortion.

    The deformation changes the surface cost by +2/5 and the Coulomb cost by -1/5
    of their spherical values per squared deformation amplitude. The other mass formula
    terms are unchanged in this drop model.
    """
    return 5 * curvature == 2 * surface - coulomb


def _heavy_charged_drop(protons, mass_number, curvature):
    """At least 40 nucleons, with a positive proton count at most the mass number."""
    return mass_number >= 40, protons >= 1, mass_number >= protons


# At zero stiffness the sphere is marginal at quadratic order.
fissility_limit = 2 * _binding.surface_coefficient / _binding.coulomb_coefficient
"""The liquid-drop instability threshold, about 50.07 in Z(Z-1)/A."""


@law(
    when=_heavy_charged_drop,
    over=(_z, _a, _k),
    context=(_s, _c),
    from_=[
        (_binding.mass_formula_surface, (_a, _s)),
        (_binding.mass_formula_coulomb, (_z, _c)),
        (liquid_drop_deformation, (_s, _c, _k)),
    ],
    example=[_a == 40, _z == 1, _s == 712, _c == 0, _k == exact("284.8")],
)
def quadrupole_stiffness(protons, mass_number, curvature):
    """A spherical liquid drop loses its restoring stiffness at the Bohr-Wheeler limit.

    Curvature here is the quadratic energy coefficient in MeV multiplied by A^(1/3).
    It changes sign at Z(Z-1)/A = 2 a_s/a_c, about 50.07 with the mass formula's
    coefficients. In the large-Z convention Z(Z-1) is replaced by Z², a relative
    correction of 1/Z to Z². Above the threshold, a small quadrupole deformation lowers
    the energy. Below it, spontaneous fission can still tunnel through a barrier.
    Shell corrections and decay lifetimes are outside the liquid-drop result.
    """
    return 5 * curvature == _binding.coulomb_coefficient * (
        fissility_limit * mass_number - protons * (protons - 1)
    )


def fissility(protons, mass_number):
    """The ratio of Coulomb cost to twice the surface cost in the mass formula."""
    if type(protons) is not int or type(mass_number) is not int:
        raise ChemError("give integer proton and mass numbers")
    if not quadrupole_stiffness.applies(protons, mass_number, 0):
        raise ChemError("fissility needs at least 40 nucleons and a proton count from 1 to A")
    return protons * (protons - 1) / (mass_number * fissility_limit)


_r, _d, _n = (unknown(name) for name in ("rate", "denominator", "normalization"))


def _single_absorption_pole(rate, denominator, normalization):
    """Positive rate coefficient, pole denominator and threshold normalization."""
    return rate > 0, denominator > 0, normalization > 0


@law(
    when=_single_absorption_pole,
    over=(_r, _d, _n),
    source="E. Fermi, Neutron Physics (1951), §5.1, https://www.orau.org/health-physics-museum/files/library/neutronfermi.pdf",
)
def absorption_pole(rate, denominator, normalization):
    """Single-level Breit-Wigner absorption for a slow s-wave neutron.

    Use consistent units. The rate coefficient is the cross section times the
    neutron-target relative speed v. The
    denominator is [(E-E_r)^2 + Gamma(E)^2/4] divided by its nonzero threshold value.
    The normalization is the threshold rate coefficient. The Breit-Wigner numerator
    before multiplying by v has a factor 1/k² and partial widths Gamma_n and Gamma_out.
    With k proportional to v, Gamma_n proportional to v, and constant Gamma_out,
    multiplying by v leaves a constant numerator. This assumes one pole, negligible
    background, and an open exothermic exit channel. The elastic pole in scattering has
    two entrance widths and describes a different cross section.
    """
    return denominator * rate == normalization


_capture_error = exact("0.01")


def _threshold_tail(rate, denominator, normalization):
    """Positive rate and normalization. The pole denominator is within 1% of its threshold value."""
    return (
        rate > 0,
        normalization > 0,
        denominator >= 1 - _capture_error,
        denominator <= 1 + _capture_error,
    )


@law(
    when=_threshold_tail,
    over=(_r, _d, _n),
    from_=[absorption_pole],
    example=[_r == 1, _d == 1, _n == 1],
)
def inverse_speed_capture(rate, denominator, normalization):
    """The threshold normalization divided by speed approximates the absorption area within 1%.

    Relative to the pole cross section, the error is |D/D(0) - 1|. Multiplying
    both cross sections by the same positive speed preserves that relative error.
    The bound compares two forms of the single-level model; it excludes background and
    other partial waves. Near resonances the denominator can vary and the range can fail.
    """
    margin = _capture_error * rate
    return (normalization - rate - margin) * (normalization - rate + margin) <= 0


@theorem
def the_liquid_drop_stiffness_changes_sign():
    """Synthetic drops below and above the limit have opposite stiffness."""
    below = 100 * fissility_limit - 70 * 69
    above = 100 * fissility_limit - 73 * 72
    scale = _binding.coulomb_coefficient / 5
    return (
        fissility(70, 100) < 1 < fissility(73, 100)
        and below > 0 > above
        and quadrupole_stiffness(70, 100, scale * below)
        and quadrupole_stiffness(73, 100, scale * above)
        and not quadrupole_stiffness.applies(20, 39, 0)
    )


@theorem
def the_inverse_speed_range_excludes_a_changing_pole():
    """The 1% claim includes its boundary and refuses a denominator reduced by half."""
    return (
        absorption_pole(100, 1, 100)
        and not absorption_pole.applies(100, 0, 100)
        and inverse_speed_capture(100, exact("0.99"), 99)
        and inverse_speed_capture(100, exact("1.01"), 101)
        and not inverse_speed_capture.applies(100, exact("0.5"), 50)
    )


_BORON = "safford-1960-boron"

# The total-area table has no uncertainty column. The bounds on the totals here
# account only for the last printed digit; the theorem compares central values.
_boron_scattering = measured("4.0(5)", _BORON) * barn
_boron_anchor = measured("3775(1)", _BORON) * barn - _boron_scattering


@theorem
def boron_10_absorption_follows_inverse_speed():
    """Nine independent-energy transmission points test the shape after one normalization.

    Safford et al. measured total areas with a neutron crystal spectrometer. Subtract
    their scattering estimate of 4.0 ± 0.5 barns to obtain absorption, predominantly
    boron-10(n, alpha). Use the 0.026 eV point alone to set the scale, then predict the
    other EXFOR 11234004 points using the square root of the inverse energy ratio.
    Their central residuals (prediction minus observation) run from -0.303% to
    +0.396%. This is a test of the energy dependence with a measured normalization.
    The source's small corrections for sulfur and boron-11 assume inverse speed;
    the boron-10 transmission itself was measured at each energy.
    """
    relative_errors = []
    for energy, total in (
        ("0.0046", 8960),
        ("0.0070", 7243),
        ("0.0090", 6414),
        ("0.0132", 5298),
        ("0.0186", 4476),
        ("0.0350", 3260),
        ("0.0500", 2719),
        ("0.0900", 2030),
        ("0.1010", 1920),
    ):
        observed = measured(f"{total}(1)", _BORON) * barn - _boron_scattering
        predicted = _boron_anchor * sqrt(exact("0.026") / exact(energy))
        relative_errors.append(middle(predicted / observed - 1))
    return exact("-0.00303") < min(relative_errors) < exact("-0.00302") and exact("0.00395") < max(
        relative_errors
    ) < exact("0.00396")


# The heavy nuclei of reactors: uranium-235 splits, uranium-238 mostly keeps the
# neutron, and plutonium-239 is made from uranium-238 and splits too.
uranium_235, uranium_238 = _isotopes.isotope(U, 235), _isotopes.isotope(U, 238)
plutonium_239 = _isotopes.isotope(Pu, 239)

# How well each nucleus makes a slow neutron split it, or keeps it.
split_area = {uranium_235: measured("582.6(11)", "iaea-nuclear-data-safeguards") * barn}
capture_area = {
    uranium_235: measured("98.8(8)", "iaea-nuclear-data-safeguards") * barn,
    uranium_238: measured("2.683(12)", "iaea-nuclear-data-safeguards") * barn,
    C: measured("0.00350(7)", "neutron-news-1992") * barn,
    O: measured("0.00019(2)", "neutron-news-1992") * barn,
}

# How well it only bounces one off.
bounce_area = {
    U: measured("8.908(11)", "neutron-news-1992") * barn,
    C: measured("5.551(3)", "neutron-news-1992") * barn,
    O: measured("4.232(6)", "neutron-news-1992") * barn,
}

# How often uranium-235 throws out 0, 1, 2, ... neutrons at once: Holden and Zucker, report
# BNL-NCS-35513 (1984), table XXI. Rounding makes the table add up to 1.0000003.
_counted = [exact("0.0317223"), exact("0.1717071"), exact("0.3361991"), exact("0.3039695")]
_counted += [exact("0.1269459"), exact("0.0266793"), exact("0.0026322"), exact("0.0001449")]

# Each chance over their sum, so that the chances add up to exactly one.
neutrons_at_once = {number: chance / sum(_counted) for number, chance in enumerate(_counted)}

# The late neutrons of uranium-235: the half-life of each group, and its share of all neutrons
# (Keepin 1965). They come from parts such as bromine-87.
late_neutrons = [
    (quantity(half_life), exact(share))
    for half_life, share in (
        ("55.7 s", "0.00021"),
        ("22.7 s", "0.00142"),
        ("6.22 s", "0.00127"),
        ("2.30 s", "0.00257"),
        ("0.610 s", "0.00075"),
        ("0.230 s", "0.00027"),
    )
]


def _ways(heavy, rows):
    """Read the two parts, and work out how many neutrons are left over."""
    found = []

    # The nucleus took in one neutron, so its mass number is one more than
    # before.
    for (big, a), (small, b) in rows:
        parts = _isotopes.isotope(big, a), _isotopes.isotope(small, b)
        found.append((*parts, heavy.mass_number + 1 - a - b))
    return found


# A few of the hundreds of ways to split, all among the common ones. One part is nearly always
# heavier than the other.
ways_to_split = {
    uranium_235: _ways(
        uranium_235,
        [
            ((Ba, 141), (Kr, 92)),
            ((Xe, 140), (Sr, 94)),
            ((Cs, 140), (Rb, 93)),
            ((I, 137), (Y, 96)),
            ((Te, 134), (Zr, 99)),
            ((Ba, 144), (Kr, 90)),
        ],
    ),
    plutonium_239: _ways(
        plutonium_239,
        [
            ((Ba, 144), (Sr, 94)),
            ((Cs, 141), (Y, 96)),
            ((Xe, 138), (Zr, 99)),
            ((I, 135), (Nb, 102)),
            ((Te, 134), (Mo, 103)),
        ],
    ),
}


def energy_of(heavy, way):
    """The energy set free at once, from the mass that is gone."""
    # The nucleus and the neutron it caught, against the two parts and the loose
    # neutrons.
    first, second, neutrons = way
    before = [heavy, _particles.neutron]
    return _binding.energy_released(before, [first, second, *[_particles.neutron] * neutrons])


def steps_to_rest(part):
    """The nuclei that a part turns into, one neutron at a time, until one is stable."""
    # Each beta decay turns one neutron into a proton, until the nucleus no
    # longer decays.
    chain = [part]
    while not chain[-1].stable:
        chain.append(_decay.beta_decay(chain[-1]))
    return chain


def energy_later(way):
    """The energy that both parts set free on their way to rest. Neutrinos take some of it away."""
    # Every nucleus in each chain decays, except the stable one at the end.
    return sum(
        _decay.beta_energy(nucleus) for part in way[:2] for nucleus in steps_to_rest(part)[:-1]
    )


# The spread of the bell curve, in neutrons, that `likely_neutrons` uses for
# every nucleus.
_BELL = exact("1.08")


def likely_neutrons(mean):
    """The chances of 0, 1, 2, ... neutrons, from their mean alone.

    Terrell (Phys. Rev. 108, 783, 1957) found that they follow a bell curve of the same spread for
    every nucleus. Approximate: each chance is right to about 0.02.
    """
    # The height of the bell at 0 to 8 neutrons, scaled so that the chances add
    # up to one.
    heights = {n: exp(-((n - mean) ** 2) / (2 * _BELL**2)) for n in range(9)}
    total = sum(heights.values())
    return {n: height / total for n, height in heights.items()}


def dies_out(chances):
    """The chance that a chain started by one neutron ends by itself.

    `chances` says how many neutrons each neutron gives rise to. A chain dies if all of the chains
    that its first neutrons start do, so the chance is its own average power. Starting from 0,
    repeating this climbs to the answer.
    """
    # Repeat 200 times. Each round is cut to 15 decimal places, so the fractions
    # stay short.
    ended = exact(0)
    for _ in range(200):
        ended = sum(chance * ended**n for n, chance in chances.items())
        ended = round(getattr(ended, "value", ended) * 10**15) / 10**15
    return ended


@law
def split_is_complete(heavy, way):
    """The parts and loose neutrons add up to the nucleus and the neutron it caught."""
    first, second, neutrons = way

    # Protons are counted on both sides, and so are protons and neutrons
    # together.
    return (
        first.protons + second.protons == heavy.protons
        and first.mass_number + second.mass_number + neutrons == heavy.mass_number + 1
    )


@theorem
def nothing_is_lost_in_any_split():
    """Every way to split listed here keeps every proton and neutron, for both
    nuclei."""
    return all(
        split_is_complete(heavy, way) for heavy, ways in ways_to_split.items() for way in ways
    )


@theorem
def barium_141_is_four_steps_from_rest():
    """Hahn and Strassmann found barium in irradiated uranium in 1938, and could not believe it."""
    names = [nucleus.name for nucleus in steps_to_rest(_isotopes.isotope(Ba, 141))]
    return names == ["Ba-141", "La-141", "Ce-141", "Pr-141"]


@theorem
def a_split_frees_about_200_megaelectronvolts_in_all():
    """About 180 come at once and about 20 later, for these ways, averaged."""

    def mean(amounts):
        """The average of a list of amounts."""
        return sum(amounts) / len(amounts)

    def holds(heavy, ways):
        """The average energy, at once and later, falls in the claimed ranges
        for this nucleus."""
        at_once = mean([energy_of(heavy, way) for way in ways])
        later = mean([energy_later(way) for way in ways])
        return quantity("170 MeV") < at_once < quantity("200 MeV") and quantity(
            "15 MeV"
        ) < later < quantity("30 MeV")

    return all(holds(*case) for case in ways_to_split.items())


@theorem
def uranium_throws_out_2_4_neutrons_on_average():
    """Each split of uranium-235 frees 2.414 neutrons on average.

    That is more than one, so each split can cause more than one more: a chain
    reaction.
    """
    return _probability.chances_add_to_one(neutrons_at_once) and abs(
        _probability.mean(neutrons_at_once) - exact("2.414")
    ) < exact("0.001")


@theorem
def a_bell_curve_fits_the_number_of_neutrons():
    """Given only the mean, Terrell's bell curve gets each chance right to
    within 0.02."""
    curve = likely_neutrons(_probability.mean(neutrons_at_once))
    return all(abs(curve[n] - chance) < exact("0.02") for n, chance in neutrons_at_once.items())


@theorem
def a_chain_can_die_of_bad_luck():
    """If each neutron gives 0 or 2 with equal chance, every chain ends. At 2 in 3, half do."""
    # Each neutron gives rise to 0 or 2 others: equally often, or 2 twice as
    # often as 0.
    even, good = {0: exact("1/2"), 2: exact("1/2")}, {0: exact("1/3"), 2: exact("2/3")}
    return dies_out(even) > exact("0.98") and abs(dies_out(good) - exact("1/2")) < exact("1e-9")


@theorem
def late_neutrons_are_one_in_150():
    """They make the average neutron wait 0.08 s, a hundred times longer than its slowing takes."""
    # The share of all neutrons that come late, and their average wait, weighted
    # by share.
    shares = sum(share for _, share in late_neutrons)
    wait = sum(_decay.mean_life(half_life) * share for half_life, share in late_neutrons)
    return exact("1/160") < shares < exact("1/150") and (
        quantity("0.08 s") < wait < quantity("0.09 s")
    )


@theorem
def slowing_down_helps_uranium_235_win():
    """Only 1 atom in 139 is uranium-235, yet 55% of the slow neutrons caught make one split."""
    # In natural uranium, how often a slow neutron is caught by uranium-235 and
    # splits it, against how often it is kept by either isotope.
    share = uranium_235.abundance
    split = share * split_area[uranium_235]
    kept = share * capture_area[uranium_235] + (1 - share) * capture_area[uranium_238]

    # A fission neutron of 2 MeV needs over 100 hits with carbon-12 to slow to
    # 0.025 eV.
    return (
        exact("0.5") < split / (split + kept) < exact("0.6")
        and _reactions.hits_to_slow(12, quantity("2 MeV"), quantity("0.025 eV")) > 100
    )
