"""What the sky programs of the library refuse, and what they used to get wrong."""

from itertools import pairwise
from typing import Any

import pytest

from totum import ChemError, certificates, exact, exp, measured, quantity, use
from totum.checker import Result, check
from totum.units import middle
from totum.witness import Book

SOURCE = "test"
MEV = quantity("1 MeV")


def test_tully_fisher_constant_is_measured_so_the_factor_of_three_is_only_ruled_out_or_not() -> (
    None
):
    """47 +- 6 is a fit, so it carries bounds, and with them no galaxy is decided to be within 3."""
    g = use("galaxies")
    mass, speed = g.baryon_mass(exact("10"), exact("3")), measured("131.2(49) km/s", SOURCE)
    assert g.tully_fisher_constant.measured
    assert g.tully_fisher(mass, speed)
    assert not g.tully_fisher(10 * mass, speed)
    with pytest.raises(ChemError, match="bounds overlap"):
        assert (
            g.tully_fisher_constant * speed**4 / 3 < mass < 3 * g.tully_fisher_constant * speed**4
        )


@pytest.mark.parametrize("speed", ["49 km/s", "30 km/s", "-100 km/s"])
def test_tully_fisher_is_refused_below_50_kilometres_a_second(speed: str) -> None:
    g = use("galaxies")
    assert not g.tully_fisher.applies(g.baryon_mass(exact("10"), exact("3")), quantity(speed))


def test_tully_fisher_reaches_the_range_through_the_bounds_of_the_speed() -> None:
    g = use("galaxies")
    mass = g.baryon_mass(exact("10"), exact("3"))
    assert g.tully_fisher.applies(mass, measured("45(2) km/s", SOURCE))
    assert not g.tully_fisher.applies(mass, measured("40(2) km/s", SOURCE))
    assert not g.tully_fisher.applies(-mass, quantity("100 km/s"))


def test_a_speed_with_no_unit_is_refused_by_the_tully_fisher_range() -> None:
    g = use("galaxies")
    with pytest.raises(ChemError, match="cannot"):
        g.tully_fisher.applies(g.baryon_mass(exact("10"), exact("3")), 100)


def test_the_jeans_range_is_closed_for_zero_and_negative_gas() -> None:
    g = use("galaxies")
    speed, density = quantity("0.2 km/s"), quantity("1e-18 kg/m^3")
    long = 2 * g.jeans_length(speed, density)
    assert g.doubling_time.applies(speed, density, long)
    assert not g.doubling_time.applies(-speed, density, long)
    assert not g.doubling_time.applies(speed, -density, long)
    assert not g.doubling_time.applies(speed, density, -long)
    with pytest.raises(ChemError, match="the density must be above zero"):
        g.jeans_length(speed, -density)


def test_growth_of_lumps_is_refused_for_an_end_at_zero_or_below() -> None:
    """A last size of 0 used to be answered with a growth of 0."""
    g = use("galaxies")
    assert g.growth_factor.applies(exact("1/20"), exact("1/5"))
    assert not g.growth_factor.applies(exact("1/20"), exact(0))
    assert not g.growth_factor.applies(exact("1/20"), exact("-1/5"))


def test_a_lens_must_be_nearer_than_its_source() -> None:
    g = use("galaxies")
    with pytest.raises(ChemError, match="the lens must be nearer than the source"):
        g.distances("0.9", "0.2")
    with pytest.raises(ChemError, match="the redshift must not be below zero"):
        g.comoving_distance(exact("-1/2"))


def test_the_free_fall_time_is_refused_for_negative_density() -> None:
    g = use("galaxies")
    assert not g.free_fall_time.applies(quantity("-1e-18 kg/m^3"))


def test_a_round_mass_needs_a_positive_radius_and_pull() -> None:
    g = use("galaxies")
    with pytest.raises(ChemError, match="the radius must be above zero"):
        g.circular_speed(quantity("1 m^3 s^-2"), quantity("-1 m"))
    with pytest.raises(ChemError, match="the pull must be above zero"):
        g.circular_speed(quantity("0 m^3 s^-2"), quantity("1 m"))


def test_the_neutron_share_is_refused_above_5_mev_and_for_odd_families() -> None:
    f = use("first_minutes")
    with pytest.raises(ChemError, match="start at 5 MeV"):
        f.neutron_share(6 * MEV, 3)
    with pytest.raises(ChemError, match="the temperature must be above zero: it is -1"):
        f.neutron_share(-MEV, 3)
    for families in (0, -1, 2.5):
        with pytest.raises(ChemError, match="whole number from 1 up"):
            f.age_at(MEV, families)
    with pytest.raises(ChemError, match="whole number from 1 up"):
        f.freeze_out_temperature(0)


def test_the_radiation_rate_stops_at_10_mev_where_muons_begin() -> None:
    f = use("first_minutes")
    assert f.radiation_rate.applies(quantity("9.9 MeV"), 3)
    assert not f.radiation_rate.applies(quantity("10 MeV"), 3)
    assert not f.radiation_rate.applies(quantity("100 MeV"), 3)
    assert f.weak_rate.applies(quantity("9.9 MeV"))
    assert not f.weak_rate.applies(quantity("10 MeV"))


@pytest.mark.parametrize("temperature", ["0 MeV", "-1 MeV"])
def test_the_rate_ranges_are_closed_for_zero_and_negative_temperatures(temperature: str) -> None:
    """Both used to be open below 51 keV, which a negative temperature satisfies."""
    f = use("first_minutes")
    assert not f.radiation_rate.applies(quantity(temperature), 3)
    assert not f.weak_rate.applies(quantity(temperature))
    assert not f.radiation_rate.applies(MEV * 2, 0)


def test_the_bottleneck_search_refuses_a_ratio_it_cannot_reach() -> None:
    """A ratio outside 3e-15 to 2e-3 used to be answered with the end of the search."""
    f = use("first_minutes")
    for ratio in ("1e-20", "1e-2"):
        with pytest.raises(ChemError, match="from 3e-15 to 2e-3"):
            f.bottleneck_temperature(exact(ratio))
    with pytest.raises(ChemError, match="baryons per photon must be above zero"):
        f.bottleneck_temperature(exact(-1))
    assert (
        quantity("0.080 MeV")
        < f.bottleneck_temperature(f.baryons_per_photon)
        < quantity("0.085 MeV")
    )


def test_deuterium_in_balance_needs_a_share_of_protons_from_0_to_1() -> None:
    f = use("first_minutes")
    with pytest.raises(ChemError, match="from 0 to 1"):
        f.deuterium_per_neutron(quantity("0.1 MeV"), f.baryons_per_photon, exact(2))


def test_helium_and_deuterium_laws_are_closed_for_negative_inputs() -> None:
    f = use("first_minutes")
    t, ratio = quantity("0.05 MeV"), f.baryons_per_photon
    assert f.neutrons_end_up_in_helium.applies(exact("0.25"), exact("1/7"), t, ratio)
    assert not f.neutrons_end_up_in_helium.applies(exact("0.25"), exact("-1/7"), t, ratio)
    assert not f.neutrons_end_up_in_helium.applies(exact("0.25"), exact("1/7"), -t, ratio)
    assert not f.photons_hold_deuterium_back.applies(exact("-1"), quantity("0.1 MeV"), ratio)
    assert not f.photons_hold_deuterium_back.applies(exact(0), -quantity("0.1 MeV"), ratio)


def test_the_ionised_share_keeps_its_digits_when_the_gas_is_nearly_all_free() -> None:
    """The textbook root lost every digit above 5000 K, and the Saha law then could not decide."""
    o = use("oldest_light")
    t = quantity("5000 K")
    atoms = o.hydrogen_atoms(t / quantity("2.7255 K") - 1)
    share = o.ionised_share(t, atoms)
    assert share.error < share.value * exact("1e-6")
    assert o.saha.applies(share, t, atoms)
    assert o.saha(share, t, atoms)


def test_the_saha_range_ends_between_6000_and_6500_kelvin_where_helium_joins() -> None:
    o = use("oldest_light")
    background = quantity("2.7255 K")
    for kelvin, expected in (("6000 K", True), ("6500 K", False)):
        t = quantity(kelvin)
        atoms = o.hydrogen_atoms(t / background - 1)
        assert o.saha.applies(o.ionised_share(t, atoms), t, atoms) is expected


def test_the_saha_range_is_closed_for_shares_and_temperatures_out_of_bounds() -> None:
    o = use("oldest_light")
    t, atoms = quantity("3000 K"), o.hydrogen_atoms(1089)
    assert not o.saha.applies(exact(1), t, atoms)
    assert not o.saha.applies(exact(0), t, atoms)
    assert not o.saha.applies(exact("1/2"), -t, atoms)
    assert not o.saha.applies(exact("1/2"), t, -atoms)


def test_photon_density_range_is_closed_for_zero_and_negative_temperatures() -> None:
    o = use("oldest_light")
    assert o.photon_density.applies(quantity("1e9 K"))
    assert not o.photon_density.applies(quantity("0 K"))
    assert not o.photon_density.applies(quantity("-3 K"))


def test_the_sky_distances_refuse_what_has_no_meaning() -> None:
    o = use("oldest_light")
    for bad in (-1, exact("-1/2")):
        with pytest.raises(ChemError, match="the redshift must not be below zero"):
            o.comoving_distance(bad)
    with pytest.raises(ChemError, match="whole number from 1 up"):
        o.comoving_distance(exact(10), slices=0)
    with pytest.raises(ChemError, match="below it"):
        o.sound_horizon(exact(10**7))
    with pytest.raises(ChemError, match="the temperature must be above zero"):
        o.radiation_share(quantity("-2.7 K"))
    with pytest.raises(ChemError, match="the redshift must be above -1"):
        o.hydrogen_atoms(-2)


def test_a_negative_deviation_is_judged_by_its_size() -> None:
    """-5 ppm of the peak used to pass trivially, and so did -5000 ppm."""
    o = use("oldest_light")
    peak = quantity("1 J")
    assert o.perfect_blackbody(peak / 20000, peak)
    assert not o.perfect_blackbody(-peak / 100, peak)
    with pytest.raises(ChemError, match="the peak must be above zero"):
        o.perfect_blackbody(peak / 20000, -peak)


def test_tully_fisher_takes_a_heavy_galaxy_and_refuses_one_nine_times_too_heavy() -> None:
    """SPARC table 1: F574-1 is 1.85 times the rule, and UGC 7125 is 8.8 times."""
    galaxies = use("galaxies")

    def holds(light: str, gas: str, speed: str) -> Any:
        mass_ = galaxies.baryon_mass(measured(light, "SPARC"), measured(gas, "SPARC"))
        return galaxies.tully_fisher(mass_, measured(f"{speed} km/s", "SPARC"))

    assert holds("6.537(596)", "3.524(1)", "97.8(41)")
    assert not holds("2.712(80)", "4.629(1)", "65.2(21)")


@pytest.mark.parametrize(
    ("first", "last"), [("1/10", "1/40"), ("1/10", "1/100"), ("1/5", "1/1000")]
)
def test_growth_of_lumps_is_refused_for_an_end_before_the_start(first: str, last: str) -> None:
    """Steps run backwards missed the formula by 1.2%, 10% and 99% there, and were still allowed."""
    g = use("galaxies")
    assert not g.growth_factor.applies(exact(first), exact(last))
    assert g.growth_factor.applies(exact(first), exact(first))
    assert g.growth_factor.applies(exact(first), exact(first) * exact("26/25"))


def test_tully_fisher_refuses_a_mass_far_too_light_as_well_as_one_too_heavy() -> None:
    """The low end went below zero for six of nine galaxies, so any light mass passed."""
    galaxies = use("galaxies")
    mass = galaxies.baryon_mass(measured("10.041(28)", SOURCE), measured("3.199(1)", SOURCE))
    speed = measured("131.2(49) km/s", SOURCE)  # NGC 2403
    assert galaxies.tully_fisher(mass, speed)
    assert galaxies.tully_fisher(mass / 5, speed)
    assert not galaxies.tully_fisher(mass / 20, speed)
    assert not galaxies.tully_fisher(mass / 1000000, speed)
    assert not galaxies.tully_fisher(10 * mass, speed)


def test_a_closed_space_is_refused_where_its_sine_wraps_round() -> None:
    """A curvature of -1 at redshift 1089.92 used to give a distance of -6.7e25 m."""
    o = use("oldest_light")
    with pytest.raises(ChemError, match="wraps round"):
        o.comoving_distance(exact("1089.92"), -1)
    with pytest.raises(ChemError, match="expansion stops"):
        o.comoving_distance(exact(10), -5)
    assert o.comoving_distance(exact("1089.92"), exact("-0.5")) > 0 * quantity("1 m")
    assert o.comoving_distance(exact("1089.92"), exact("0.9")) > 0 * quantity("1 m")


@pytest.mark.parametrize("shift", ["-2", "-1/2", "1", "3/2"])
def test_the_first_peak_shift_is_a_share_from_0_to_1(shift: str) -> None:
    o = use("oldest_light")
    with pytest.raises(ChemError, match="share from 0 to 1"):
        o.first_peak(o.first_peak_measured, o.angle_measured, exact(shift))


def test_the_radiation_rate_edges_are_the_ones_in_the_code() -> None:
    """The edges are 3 electron masses (1.533 MeV), a tenth of one (51.1 keV), and 100 eV."""
    f = use("first_minutes")
    assert f.radiation_rate.applies(quantity("1.534 MeV"), 3)
    assert not f.radiation_rate.applies(quantity("1.51 MeV"), 3)
    assert f.radiation_rate.applies(quantity("51 keV"), 3)
    assert not f.radiation_rate.applies(quantity("51.2 keV"), 3)
    assert f.radiation_rate.applies(quantity("100 eV"), 3)
    assert not f.radiation_rate.applies(quantity("50 eV"), 3)


def test_a_speed_whose_bounds_reach_zero_is_no_test_of_tully_and_fisher() -> None:
    """The rule then had no lower side, and took 1e24 kg for a galaxy."""
    g = use("galaxies")
    wide = measured("55(30) km/s", "made up for this test")
    assert not g.tully_fisher.applies(quantity("1e24 kg"), wide)
    narrow = measured("55(5) km/s", "made up for this test")
    assert g.tully_fisher.applies(quantity("1e24 kg"), narrow)
    assert not g.tully_fisher(quantity("1e24 kg"), narrow)


def test_the_tables_of_the_glow_leave_out_no_frequency() -> None:
    """Both tables of Fixsen 1996 have 43 rows. Once the last one was missing from each."""
    o = use("oldest_light")
    assert [row[0] for row in o.monopole_table] == [row[0] for row in o.dipole_table]
    assert len(o.monopole_table) == 43
    assert o.monopole_table[-1] == (exact("21.33"), -432, 282)
    assert o.dipole_table[-1] == (exact("21.33"), 45, 139)


def test_a_moment_out_of_reach_has_no_plasma() -> None:
    f = use("first_minutes")
    assert f.conditions(quantity("100 keV"), 3).growth > quantity("0 Hz")
    for t in ("5 keV", "20 MeV"):
        with pytest.raises(ChemError):
            f.conditions(quantity(t), 3)


def test_light_nuclei_are_followed_only_where_they_burn() -> None:
    n = use("light_nuclei")
    for t in ("5 keV", "200 keV", "1 MeV"):
        with pytest.raises(ChemError, match="from 200 keV down to 10 keV"):
            n.burn(until=quantity(t))
    for ratio in (0, -1):
        with pytest.raises(ChemError, match="from 1e-11 to 1e-9"):
            n.burn(ratio=exact(ratio))


@pytest.mark.parametrize("careful", ["0", "-1", "2"])
def test_light_nuclei_need_steps_of_a_size_that_means_something(careful: str) -> None:
    with pytest.raises(ChemError, match=r"from 0\.01 to 1"):
        use("light_nuclei").burn(careful=careful)


def test_first_atoms_need_steps_and_a_rate_above_zero() -> None:
    a = use("first_atoms")
    for steps in (0, -5, exact("121/2")):
        with pytest.raises(ChemError, match="steps"):
            a.follow(steps=steps)
    for faster in (0, -1):
        with pytest.raises(ChemError, match="above zero"):
            a.follow(faster=exact(faster))
    with pytest.raises(ChemError, match="redshift"):
        a.ways_down(exact(-5), exact("1/2"))


def test_light_nuclei_do_not_depend_on_where_the_steps_fall() -> None:
    """A run that stops on its way, and one with finer steps, see the same nuclei."""
    n = use("light_nuclei")
    halfway = quantity("60 keV")
    rough, fine = n.burn(until=halfway), n.burn(until=halfway, careful="0.1")
    assert fine.steps > 2 * rough.steps
    assert abs(rough.helium_share / fine.helium_share - 1) < exact("0.005")
    assert abs(rough.deuterium / fine.deuterium - 1) < exact("0.02")


def test_more_nucleons_leave_less_deuterium_and_more_lithium() -> None:
    n = use("light_nuclei")
    few, many = (n.burn(ratio=exact(x)) for x in ("5e-10", "8e-10"))
    assert few.deuterium > many.deuterium
    assert few.helium_4 < many.helium_4
    assert few.beryllium < many.beryllium


def test_first_atoms_refuse_a_path_or_a_share_that_makes_no_sense() -> None:
    a = use("first_atoms")
    for start, end in ((1700, 1700), (1600, 1700), (1700, 100)):
        with pytest.raises(ChemError, match="the redshifts must fall"):
            a.follow(start=start, end=end)
    for share in (-1, 1):
        with pytest.raises(ChemError, match="share of free electrons"):
            a.ways_down(exact(1100), exact(share))
    path = a.follow(end=1200, steps=60)
    with pytest.raises(ChemError, match="does not reach"):
        a.share_at(path, exact(1100))
    with pytest.raises(ChemError, match="start it earlier"):
        a.light_set_free([(exact(700), exact("0.002")), (exact(300), exact("0.0007"))])


def test_the_share_of_free_electrons_only_falls() -> None:
    a = use("first_atoms")
    shares = [share for _, share in a.follow(steps=60)]
    assert all(0 < later < earlier < 1 for earlier, later in pairwise(shares))


def test_a_neutron_decays_slower_while_electrons_and_neutrinos_fill_the_room() -> None:
    """At 200 keV it is 11% slower than a free one. The program used to take the free rate."""
    f, life = use("first_minutes"), use("beta_spectrum").neutron_mean_life
    # The life is measured, but it sets both rates, so its error is not in their ratio.
    shares: list[Any] = [
        middle(f.conditions(quantity(t), 3).decays * life) for t in ("200 keV", "10 keV")
    ]
    hot, cold = shares
    assert exact("0.88") < hot < exact("0.91")
    assert abs(cold - 1) < exact("0.001")


def test_protons_turn_back_less_once_the_neutrinos_are_cooler_than_the_light() -> None:
    """It used to follow the balance at the heat of the light, 1.6% too often at 0.5 MeV."""
    f = use("first_minutes")
    for t, low, high in (("5 MeV", "0.999", "1.001"), ("0.5 MeV", "0.975", "0.99")):
        now = f.conditions(quantity(t), 3)
        balance = exp(-f.mass_difference / quantity(t))
        met = now.into_protons - now.decays
        ratio = middle(now.into_neutrons / (met * balance))
        assert exact(low) < ratio < exact(high)


def test_steps_too_few_for_the_first_atoms_are_refused() -> None:
    """With 5 steps the share of free electrons was -1.02, and nothing said so."""
    a = use("first_atoms")
    for steps in (1, 5, 10, 59):
        with pytest.raises(ChemError, match="from 60 to 10000 steps"):
            a.follow(steps=steps)


def test_what_is_not_a_number_is_refused_by_the_early_universe() -> None:
    a, n = use("first_atoms"), use("light_nuclei")
    asks: list[tuple[Any, dict[str, Any]]] = [
        (n.burn, {"ratio": "x"}),
        (n.burn, {"careful": None}),
        (a.follow, {"start": "a"}),
        (a.follow, {"faster": "x"}),
        (a.ways_down, {"redshift": exact(1300), "share": "x"}),
    ]
    for ask, given in asks:
        with pytest.raises(ChemError, match="must be a number"):
            ask(**given)
    for path in ([], [(exact(1000), exact("1/2"))]):
        with pytest.raises(ChemError, match="at least two points"):
            a.light_set_free(path)


@pytest.mark.parametrize("ratio", ["1", "1e-12", "1e-8"])
def test_nucleons_for_each_photon_are_followed_only_near_what_is_seen(ratio: str) -> None:
    with pytest.raises(ChemError, match="from 1e-11 to 1e-9"):
        use("light_nuclei").burn(ratio=exact(ratio))


@pytest.mark.parametrize("ratio", ["1e-11", "1e-9"])
def test_no_amount_of_a_nucleus_falls_below_zero_at_the_ends_of_the_range(ratio: str) -> None:
    """At 1e-8 nearly all deuterium burns, and steps in time left -1.4e-12 of it."""
    made = use("light_nuclei").burn(ratio=exact(ratio))
    for name in ("neutrons", "deuterium", "tritium", "helium_3", "lithium", "beryllium"):
        assert getattr(made, name) > 0, name


@pytest.mark.parametrize("end", [700, 1000, 1080])
def test_a_path_that_ends_too_early_does_not_say_when_the_light_got_out(end: int) -> None:
    """Below its end the share stays as it is. That gave 1086 for 700, and 635 for 1000."""
    a = use("first_atoms")
    with pytest.raises(ChemError, match="follow it to a lower redshift"):
        a.light_set_free(a.follow(end=end))


@pytest.mark.parametrize("start", [1200, 1400, 1599, 1900])
def test_atoms_are_followed_only_from_where_the_balance_still_holds(start: int) -> None:
    """From 1300 the light got out at 1104, as the share there was far below what it should be."""
    with pytest.raises(ChemError, match="from 1600 to 1800"):
        use("first_atoms").follow(start=start)


def test_the_ends_of_the_path_hardly_move_the_light() -> None:
    a = use("first_atoms")
    usual = a.light_set_free(a.follow())
    for start, end, near in ((1600, 200, "0.05"), (1800, 200, "0.05"), (1700, 400, "0.3")):
        found = a.light_set_free(a.follow(start=start, end=end))
        assert abs(found - usual) < exact(near), (start, end)


def test_numbers_for_the_first_atoms_may_be_exact_or_text() -> None:
    """They were let through, and then failed with a `TypeError`."""
    a = use("first_atoms")
    usual = a.follow(steps=60)
    assert a.follow(steps=exact("60")) == usual
    assert a.follow(start="1700", end="200", steps="60", faster="1") == usual
    assert a.share_at(usual, "1100") == a.share_at(usual, 1100)
    assert a.ways_down("1100", "0.5").torn_apart == a.ways_down(1100, exact("0.5")).torn_apart
    for steps in ("x", None, "60.5", exact("121/2")):
        with pytest.raises(ChemError, match="steps"):
            a.follow(steps=steps)
    with pytest.raises(ChemError, match="exact number"):
        a.follow(steps=quantity("60"))
    with pytest.raises(ChemError, match="`redshift` must be a number"):
        a.share_at(usual, None)


def test_the_nucleons_for_each_photon_may_be_text() -> None:
    n = use("light_nuclei")
    text, number = (n.burn(ratio=x, careful="0.8") for x in ("6e-10", exact("6e-10")))
    assert text.helium_share == number.helium_share


def test_a_light_boost_requires_the_lorentz_factor_of_its_speed() -> None:
    light = use("relativity")
    case = (0, 2, quantity("1 Hz"), quantity("2 Hz"), 0, 0)
    for law in (
        light.boosted_light_frequency,
        light.boosted_light_direction,
        light.light_aberration,
        light.transverse_doppler,
    ):
        assert not law.applies(*case)


EVENT = """
einstein = use("einstein_equations")

def event():
    \"\"\"The coordinates of an event outside a mass, as numbers that nobody has chosen.\"\"\"
    return [unknown("t"), unknown("r", above=0), unknown("u"), unknown("angle")]
"""


def _checked(source: str) -> Result:
    return check(EVENT + source, "every_event.totum.py")


def _proved_again(result: Result) -> None:
    assert result.theorems
    book = Book()
    assert all(book.add(proved) for proved in result.theorems)
    assert not certificates.check(book.data()).problems


def test_curvature_for_every_event_proves_schwarzschild_empty() -> None:
    result = _checked(
        """
@theorem
def schwarzschild_is_empty_at_every_event():
    M = unknown("M", above=0)
    t, r, u, angle = event()
    with given(r > 2 * M, u < 1, u > -1, example=[M == 1, r == 7, u == exact("3/5")]):
        found = einstein.Curvature(einstein.kerr(M, 0), (t, r, u, angle))
        return einstein.empty_space(found)
"""
    )
    assert not result.problems
    [proved] = result.theorems
    assert proved.name == "schwarzschild_is_empty_at_every_event"
    _proved_again(result)


def test_curvature_for_every_event_refuses_a_wrong_metric_and_names_a_case() -> None:
    result = _checked(
        """
@theorem
def a_wrong_metric_is_refused():
    M = unknown("M", above=0)
    t, r, u, angle = event()
    with given(r > 2 * M, u < 1, u > -1, example=[M == 1, r == 7, u == exact("3/5")]):
        def wrong(t, r, u, angle):
            \"\"\"Schwarzschild's metric with a wrong amount of slowing.\"\"\"
            f = 1 - 2 * M / r + M**2 / r**3
            return [
                [-f, 0, 0, 0],
                [0, 1 / f, 0, 0],
                [0, 0, r**2 / (1 - u**2), 0],
                [0, 0, 0, r**2 * (1 - u**2)],
            ]

        return einstein.empty_space(einstein.Curvature(wrong, (t, r, u, angle)))
"""
    )
    [problem] = result.problems
    assert "does not hold in every case: it fails for" in problem.message
    assert " r = " in problem.message


def test_reissner_nordstrom_solves_einstein_maxwell_for_every_event() -> None:
    result = _checked(
        """
@theorem
def a_charged_mass_solves_einstein_and_maxwell():
    M, Q = unknown("M", above=0), unknown("Q")
    t, r, u, angle = event()
    outside = r**2 - 2 * M * r + Q**2
    example = [M == 2, Q == 1, r == 7, u == exact("3/5")]
    with given(outside > 0, r > M, u < 1, u > -1, example=example):
        found = einstein.Curvature(einstein.charged(M, Q), (t, r, u, angle))
        field = einstein.coulomb(Q)
        return einstein.field_obeys_maxwell(found, field) and einstein.field_curves_space(
            found, field
        )
"""
    )
    assert not result.problems
    _proved_again(result)


def test_a_pivot_that_may_be_zero_is_refused_with_its_message() -> None:
    result = _checked(
        """
@theorem
def a_metric_that_may_not_invert_is_refused():
    t, r, u, angle = event()
    with given(u < 1, u > -1, r > 0):

        def pinched(t, r, u, angle):
            \"\"\"A metric that has no inverse where r is 1.\"\"\"
            return [[-1, 0, 0, 0], [0, r - 1, 0, 0], [0, 0, r**2, 0], [0, 0, 0, r**2]]

        return einstein.empty_space(einstein.Curvature(pinched, (t, r, u, angle)))
"""
    )
    [problem] = result.problems
    assert "the metric has no inverse where" in problem.message
    assert "r - 1" in problem.message or "- 1 + r" in problem.message
    assert "given" in problem.message


def test_an_event_of_numbers_and_unknowns_together_is_refused() -> None:
    result = _checked(
        """
@theorem
def a_mixed_event_is_refused():
    t, r, u, angle = event()
    return einstein.empty_space(einstein.Curvature(einstein.flat, (0, r, 1, 2)))
"""
    )
    [problem] = result.problems
    assert "an event is four numbers or four unknowns" in problem.message


def test_flat_space_has_no_curvature_at_every_event_in_round_coordinates() -> None:
    result = _checked(
        """
@theorem
def round_coordinates_alone_do_not_curve_space():
    t, r, u, angle = event()
    with given(r > 0, u < 1, u > -1, example=[r == 7, u == exact("3/5")]):
        found = einstein.Curvature(einstein.kerr(0, 0), (t, r, u, angle))
        return einstein.has_no_curvature(found)
"""
    )
    assert not result.problems
    _proved_again(result)


def test_a_cosmological_constant_curves_empty_space_by_that_amount_at_every_event() -> None:
    result = _checked(
        """
@theorem
def dark_energy_curves_every_event_alike():
    M, L = unknown("M", above=0), unknown("L")
    t, r, u, angle = event()
    # Where the clocks of those at rest run: between the two horizons.
    example = [M == 1, L == exact("1/1000"), r == 7, u == exact("3/5")]
    with given(r - 2 * M - L * r**3 / 3 > 0, r > 0, u < 1, u > -1, example=example):
        found = einstein.Curvature(einstein.kerr(M, 0, L), (t, r, u, angle))
        return einstein.dark_energy_curves_space(found, L)
"""
    )
    assert not result.problems
    _proved_again(result)


def test_a_metric_with_a_cross_term_has_its_inverse_for_every_event() -> None:
    result = _checked(
        """
@theorem
def the_inverse_of_a_dragged_block_is_an_inverse_at_every_event():
    t, r, u, angle = event()

    def dragged(t, r, u, angle):
        \"\"\"Time and the angle round are tied by a cross term, as in a turning mass.\"\"\"
        return [[0, 0, 0, r], [0, 1, 0, 0], [0, 0, 1, 0], [r, 0, 0, 1]]

    with given(r > 0, example=[r == 7]):
        found = einstein.Curvature(dragged, (t, r, u, angle))
        table, inverse = found.metric, found.inverse
        return all(
            sum(table[a][c] * inverse[c][b] for c in range(4)) == (1 if a == b else 0)
            for a in range(4)
            for b in range(4)
        )
"""
    )
    assert not result.problems
    _proved_again(result)
