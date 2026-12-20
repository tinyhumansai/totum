"""What the sky programs of the library refuse, and what they used to get wrong."""

import json
import re
from itertools import pairwise
from typing import Any

import pytest

from totum import (
    ChemError,
    agrees,
    amplitude,
    certificates,
    change,
    det,
    exact,
    exp,
    matrix,
    measured,
    quantity,
    show,
    source,
    sqrt,
    unknown,
    use,
)
from totum import given as assuming
from totum.checker import check, run
from totum.evidence import gather
from totum.library import LIBRARY, check_once
from totum.units import middle
from totum.witness import Book

SOURCE = source("test-cosmos-galaxy", "Galaxy test data")
MEV = quantity("1 MeV")
README_PROGRAMS = re.findall(
    r"^```python totum\n(.*?)^```",
    (LIBRARY / "cosmos/README.md").read_text(encoding="utf-8"),
    re.M | re.S,
)


@pytest.fixture(scope="module")
def causal_proofs() -> dict[str, Any]:
    result = check_once(LIBRARY / "cosmos/causal_structure.totum.py")
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        book.add(one)
    for law in result.laws:
        book.add_law(law)
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    return data


def test_converging_light_focuses_within_two_over_theta(causal_proofs: dict[str, Any]) -> None:
    proved(
        causal_proofs,
        "inverse_expansion_is_the_reciprocal_before_the_hit",
        "converging_initial_expansion_sets_the_deadline",
        "inverse_expansion_hits_zero",
        "the_focusing_deadline_rescales_with_the_affine_parameter",
    )
    [first_hit] = [
        statement for statement in causal_proofs["statements"] if statement["rule"] == "hits"
    ]
    assert first_hit["counts"][1] == [["1/2", []]]
    [claim] = [
        shown
        for name, shown in certificates.check(causal_proofs).theorems
        if name == "inverse_expansion_hits_zero"
    ]
    [lines] = claim
    assert "at every moment: shear_squared >= 0 and Rkk >= 0" in lines
    assert lines[-1] == (
        "so, at the start or later, unless the motion ends first: q == 0 and "
        "lam * theta0 * (1 / (-theta0)) - theta0 * lam0 * (1 / (-theta0)) "
        "+ 2 * (1 / (-theta0)) >= 0"
    )


def test_raychaudhuri_holds_for_radial_light_in_schwarzschild_at_every_event(
    causal_proofs: dict[str, Any],
) -> None:
    [steps] = [
        shown
        for name, shown in certificates.check(causal_proofs).theorems
        if name == "radial_schwarzschild_obeys_raychaudhuri"
    ]
    # The last step is the optical identity. Its premises include the two zero
    # angular momenta and the radial null shell, with no restriction at r = 2M.
    assert steps[-1][0] == (
        "given: r > 0 and u + 1 > 0 and -u + 1 > 0 and p_u == 0 and p_angle == 0 and "
        "2 * r * p_v * p_r * (1 / (r)) + r * p_r**2 * (1 / (r)) "
        "- 2 * p_r**2 * M * (1 / (r)) == 0 and M > 0"
    )


@pytest.mark.library_program("cosmos/causal_structure")
def test_kretschmann_is_the_same_in_schwarzschild_and_eddington_finkelstein_charts(
    causal_proofs: dict[str, Any],
) -> None:
    proved(
        causal_proofs, "kretschmann_is_the_same_in_schwarzschild_and_eddington_finkelstein_charts"
    )
    einstein = use("einstein_equations")
    mass = exact(2)
    schwarzschild = einstein.kerr(mass, 0)
    ingoing = use("causal_structure").ingoing_schwarzschild(mass)
    for radius in (3, 5):
        event = (0, radius, exact("3/5"), 0)
        expected = 48 * mass**2 / radius**6
        assert einstein.Curvature(schwarzschild, event).strength == expected
        assert einstein.Curvature(ingoing, event).strength == expected


@pytest.mark.library_program("cosmos/causal_structure")
def test_the_horizon_is_not_a_curvature_singularity(causal_proofs: dict[str, Any]) -> None:
    proved(causal_proofs, "the_horizon_is_not_a_curvature_singularity")
    einstein = use("einstein_equations")
    mass = exact(2)
    horizon = (0, 2 * mass, exact("3/5"), 0)
    ingoing = use("causal_structure").ingoing_schwarzschild(mass)
    assert einstein.Curvature(ingoing, horizon).strength == exact("3/64")
    with pytest.raises(ZeroDivisionError):
        einstein.kerr(mass, 0)(*horizon)


def test_every_sphere_inside_the_horizon_is_trapped(causal_proofs: dict[str, Any]) -> None:
    proved(
        causal_proofs,
        "future_radial_null_expansions",
        "schwarzschild_interior_spheres_are_trapped",
        "reissner_nordstrom_between_horizons_is_trapped",
        "reissner_nordstrom_below_inner_horizon_is_untrapped",
    )
    expansions = use("causal_structure").radial_null_expansions
    # M = 5, Q = 4 give charged horizons at r = 2 and r = 8.
    for radius, lapse in (
        (1, -9),  # Schwarzschild
        (4, exact("-1/2")),  # Between the charged horizons
    ):
        outgoing, ingoing = expansions(exact(radius), exact(lapse), exact(1), exact(1))
        assert outgoing < 0 and ingoing < 0

    for radius, lapse in ((1, 7), (2, 0), (8, 0)):
        outgoing, ingoing = expansions(exact(radius), exact(lapse), exact(1), exact(1))
        assert outgoing >= 0 and ingoing < 0


def test_penrose_focusing_from_a_trapped_sphere(causal_proofs: dict[str, Any]) -> None:
    theorems = {one["name"]: one["shows"] for one in causal_proofs["theorems"]}
    [focus_index] = theorems["trapped_sphere_outgoing_rays_focus"]
    [first_hit_index] = theorems["inverse_expansion_hits_zero"]
    statements = causal_proofs["statements"]
    joined = statements[focus_index]
    assert joined["rule"] == "joined"
    [link] = joined["links"]
    assert link["statement"] == first_hit_index
    assert len(link["start"]) == 2
    [steps] = [
        shown
        for name, shown in certificates.check(causal_proofs).theorems
        if name == "trapped_sphere_outgoing_rays_focus"
    ]
    assert any("at every moment: Rkk >= 0" in step for step in steps)
    assert any("unless the motion ends first" in line for step in steps for line in step)


def test_focusing_is_refused_without_the_null_energy_condition(
    causal_proofs: dict[str, Any],
) -> None:
    proved(causal_proofs, "negative_curvature_can_prevent_focusing")
    result = check(
        """
causal = use("causal_structure")

@theorem
def focus_despite_negative_curvature():
    q = unknown("q")
    return hits(q, [(q, causal.inverse_expansion_rate(q, 0, -1 / 2))], rising_by=1 / 2)
""",
        "negative_null_curvature.totum.py",
    )
    [problem] = result.problems
    assert "may rise more slowly" in problem.message


@pytest.mark.library_program("cosmos/causal_structure")
def test_penrose_argument_uses_focusing_and_the_global_obstruction(
    causal_proofs: dict[str, Any],
) -> None:
    theorems = {one["name"]: one["shows"] for one in causal_proofs["theorems"]}
    statements = causal_proofs["statements"]
    replayed = dict(certificates.check(causal_proofs).theorems)
    topology_name = "noncompact_cauchy_surface_rules_out_full_normal_coverage"
    [topology_index] = theorems[topology_name]
    [topology] = replayed[topology_name]
    assert any("slice_compact == 0" in line for line in topology)
    for surface, focus in (
        ("sphere", "trapped_sphere_outgoing_rays_focus"),
        ("surface", "inverse_expansion_hits_zero"),
    ):
        name = f"penrose_trapped_{surface}_implies_future_null_incompleteness"
        [index] = theorems[name]
        proof = statements[index]
        assert proof["rule"] == "joined"
        assert [link["statement"] for link in proof["links"]] == theorems[focus]
        assert any(
            line[:2] == ["use", topology_index] for steps in proof["proofs"] for line in steps
        )
        [step] = replayed[name]
        assert any("slice_compact == 0" in line for line in step)
        assert step[-1].startswith("so, at the start or later, unless the motion ends first:")
        assert "-normal_continuation + 1 > 0" in step[-1]
        assert "-lam + 2 >= 0" in step[-1]
        assert any("shear_squared >= 0" in line for line in step) == (surface == "surface")


def test_hawking_flux_violates_the_null_energy_condition_on_outgoing_rays(
    causal_proofs: dict[str, Any],
) -> None:
    causal = use("causal_structure")
    proved(causal_proofs, "hawking_flux_breaks_the_null_energy_condition")
    flux = causal.hawking_null_stress
    # A future outgoing generator with dv/dlambda = 2, at radius 4 and mass rate -1/8.
    assert flux(exact(4), exact("-1/8"), exact(2), exact("-1/16"))
    assert not flux(exact(4), exact("-1/8"), exact(2), exact("1/16"))
    for radius, mass_rate, advanced_rate in ((0, -1, 1), (4, 0, 1), (4, -1, 0)):
        assert not flux.applies(exact(radius), exact(mass_rate), exact(advanced_rate), exact(-1))
        with pytest.raises(ChemError, match="mass rate is negative"):
            flux(exact(radius), exact(mass_rate), exact(advanced_rate), exact(-1))


def test_gravity_slows_time_is_derived_from_the_schwarzschild_metric() -> None:
    curved = use("curved_spacetime")
    metric, clock = curved.schwarzschild_metric, curved.gravity_slows_time
    assert metric.standing == "core"
    assert "Schwarzschild" in metric.source and "1916" in metric.source
    assert metric(1, 4, 4, 1, 2, 2)
    assert not metric(1, 4, 4, 1, 2, 3)
    assert clock.standing == "derived"
    assert clock.declaration is not None and clock.declaration.proof is not None
    assert [application.law for application in clock.declaration.applications] == [metric]

    light_speed = use("constants").speed_of_light
    unit_mass = quantity("3 m") * light_speed**2
    radius = quantity("8 m")
    assert clock(quantity("1 s"), quantity("2 s"), unit_mass, radius)
    assert not clock(quantity("3 s"), quantity("2 s"), unit_mass, radius)


def test_a_derived_clock_rate_outside_its_range_is_refused() -> None:
    curved = use("curved_spacetime")
    light_speed = use("constants").speed_of_light
    pull = quantity("1 m") * light_speed**2
    duration = quantity("1 s")
    assert curved.gravity_slows_time.applies(duration, duration, pull, quantity("3 m"))
    for distance in (quantity("1 m"), quantity("2 m")):
        assert not curved.gravity_slows_time.applies(duration, duration, pull, distance)
        with pytest.raises(ChemError, match="beyond the Schwarzschild radius"):
            curved.gravity_slows_time(duration, duration, pull, distance)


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
    reference = "sparc-2016"

    def holds(light: str, gas: str, speed: str) -> Any:
        mass_ = galaxies.baryon_mass(measured(light, reference), measured(gas, reference))
        return galaxies.tully_fisher(mass_, measured(f"{speed} km/s", reference))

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
    with pytest.raises(ChemError, match=r"first_peak.*share from 0 to 1"):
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
    reference = source("test-cosmos-speed", "Synthetic galaxy velocity")
    wide = measured("55(30) km/s", reference)
    assert not g.tully_fisher.applies(quantity("1e24 kg"), wide)
    narrow = measured("55(5) km/s", reference)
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


def test_shapiro_delay_has_a_named_metric_proof() -> None:
    law = use("curved_spacetime").shapiro_time_density
    assert law.standing == "derived"
    book = Book()
    book.add_law(law)
    assert not certificates.check(book.data()).problems


def test_shapiro_delay_at_fixed_endpoints() -> None:
    gravity = use("curved_spacetime")
    c = use("constants").speed_of_light
    metre = quantity("1 m")
    assert agrees(
        gravity.shapiro_delay(0 * metre * c**2, metre, 2 * metre, 3 * metre), quantity("0 s")
    )
    delay = gravity.shapiro_delay(metre * c**2 / 4, metre, 2 * metre, 3 * metre)
    assert agrees(delay, gravity.shapiro_delay(metre * c**2 / 4, metre, 3 * metre, 2 * metre))
    assert quantity("13.66 ns") < delay < quantity("13.67 ns")


def test_shapiro_delay_refuses_a_turn_on_the_photon_sphere() -> None:
    gravity = use("curved_spacetime")
    c = use("constants").speed_of_light
    metre = quantity("1 m")
    with pytest.raises(ChemError, match="photon sphere"):
        gravity.shapiro_delay(metre * c**2 / 3, metre, 2 * metre, 3 * metre)


EVENT = """
einstein = use("einstein_equations")

def event():
    \"\"\"The coordinates of an event outside a mass, as numbers that nobody has chosen.\"\"\"
    return [unknown("t"), unknown("r", above=0), unknown("u"), unknown("angle")]
"""


def _checked(source: str) -> Any:
    return check(EVENT + source, "every_event.totum.py")


def _proved_again(result: Any) -> None:
    book = Book()
    assert all(book.add(proved) for proved in result.theorems)
    assert not certificates.check(book.data()).problems


@pytest.mark.library_program("cosmos/einstein_equations")
def test_rosens_plane_wave_singularity_is_only_in_the_coordinates() -> None:
    result = check_once(LIBRARY / "cosmos/einstein_equations.totum.py")
    assert result.ok, result.problems
    [wave_proof] = [
        proof
        for proof in result.theorems
        if proof.name == "rosens_plane_wave_singularity_is_only_in_the_coordinates"
    ]
    book = Book()
    assert book.add(wave_proof)
    assert not certificates.check(book.data()).problems

    einstein = use("einstein_equations")
    brinkmann = einstein.wave(lambda _: -1)
    at_caustic = einstein.Curvature(brinkmann, (1, 2, 3, 1))
    assert at_caustic.strength == 0
    assert at_caustic.riemann[0][1][0][1] == 1
    assert at_caustic.riemann[0][2][0][2] == -1


@pytest.mark.library_program("cosmos/einstein_equations")
def test_a_wrong_pull_back_is_refused() -> None:
    result = _checked(
        """
def to(t, x, y, z):
    return t + x**2, 2 * x, y, z

@theorem
def pulled_back_flat_metric():
    t, x, y, z = event()
    actual = einstein.pulled_back(einstein.flat, to)
    table = actual(t, x, y, z)
    show(table[0][1] == -2 * x)
    show(table[1][1] == 4 - 4 * x**2)

    expanding = einstein.expanding(lambda t: t)
    composed = pulled_back(expanding, to)
    return show(composed(t, x, y, z)[0][0] == -(t + x**2)**2)
"""
    )
    assert result.ok, result.problems
    _proved_again(result)

    refused = _checked(
        """
def to(t, x, y, z):
    return t + x**2, 2 * x, y, z

@theorem
def omitting_the_jacobian():
    t, x, y, z = event()
    with given(x == 1, example=[x == 1]):
        wrong = einstein.flat(*to(t, x, y, z))
        actual = pulled_back(einstein.flat, to)(t, x, y, z)
        return show(wrong[0][1] == actual[0][1])
"""
    )
    [problem] = refused.problems
    assert "does not hold in every case: it fails for r = 1" in problem.message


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
        f = 1 - 2 * M / r + M**2 / r**3

        def wrong(t, r, u, angle):
            \"\"\"Schwarzschild's metric with a wrong amount of slowing.\"\"\"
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
    M, Q = unknown("M", above=0), unknown("Q", above=0)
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


def test_kerr_is_empty_at_every_event_outside_the_horizon() -> None:
    result = _checked(
        """
@theorem
def kerr_is_empty():
    M, a = unknown("M", above=0), unknown("a")
    t, r, u, angle = event()
    delta = r**2 - 2 * M * r + a**2
    # A point outside the horizon but inside the ergoregion.
    example = [M == 2, a == exact("-3/2"), r == exact("7/2"), u == exact("3/5")]
    with given(a**2 < M**2, r > M, delta > 0, u < 1, u > -1, example=example):
        found = einstein.Curvature(einstein.kerr(M, a), (t, r, u, angle))
        return einstein.empty_space(found)
"""
    )
    assert not result.problems, result.problems
    _proved_again(result)


def test_kerr_with_a_wrong_drag_term_is_refused_with_a_case() -> None:
    result = _checked(
        """
@theorem
def kerr_with_wrong_drag_is_empty():
    t, r, u, angle = event()
    metric = einstein.kerr(2, 1)

    def wrong(t, r, u, angle):
        table = metric(t, r, u, angle)
        # Mix dt with r dφ in the metric. The determinant is unchanged, but since
        # r varies, dt + r dφ is not the differential of a time coordinate.
        time, drag = table[0][0], table[0][3]
        table[0][3] = table[3][0] = drag + r * time
        table[3][3] = table[3][3] + 2 * r * drag + r**2 * time
        return table

    wrong._determinant_factors = metric._determinant_factors
    delta = r**2 - 4 * r + 1
    with given(r > 2, delta > 0, u < 1, u > -1, example=[r == 7, u == exact("3/5")]):
        found = einstein.Curvature(wrong, (t, r, u, angle))
        return show(found.ricci[0][0] == 0)
"""
    )
    [problem] = result.problems
    claim, separator, case = problem.message.partition(
        " does not hold in every case: it fails for "
    )
    assert separator, problem.message
    assert claim.endswith(" == 0'")
    assert "r = " in case
    assert "u = " in case


def test_kerr_newman_solves_einstein_maxwell_for_every_event() -> None:
    result = _checked(
        """
@theorem
def a_turning_charge_solves_einstein_and_maxwell():
    M, a, Q = unknown("M", above=0), unknown("a"), unknown("Q")
    t, r, u, angle = event()
    delta = r**2 - 2 * M * r + a**2 + Q**2
    example = [M == 2, a == 1, Q == -1, r == 7, u == exact("3/5")]
    with given(a**2 + Q**2 < M**2, r > M, delta > 0, u < 1, u > -1, example=example):
        found = einstein.Curvature(einstein.kerr_newman(M, a, Q), (t, r, u, angle))
        field = einstein.rotating_field(a, Q)
        return einstein.field_obeys_maxwell(found, field) and einstein.field_curves_space(
            found, field
        )
"""
    )
    assert not result.problems, result.problems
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
    M, L = unknown("M", above=0), unknown("L", above=0)
    t, r, u, angle = event()
    # Where the clocks of those at rest run: between the two horizons.
    example = [M == 1, L == exact("1/1000"), r == 7, u == exact("3/5")]
    with given(r - 2 * M - L * r**3 / 3 > 0, r > 0, u < 1, u > -1, example=example):
        found = einstein.Curvature(einstein.kerr(M, 0, L), (t, r, u, angle))
        return show(einstein.dark_energy_curves_space(found, L))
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
        drag = r * (1 - u**2)
        return [[-1, 0, 0, drag], [0, 1, 0, 0], [0, 0, 1, 0], [drag, 0, 0, r**2]]

    with given(u < 1, u > -1, r > 1, example=[r == 7, u == exact("3/5")]):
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


BLACK_HOLES = LIBRARY / "cosmos/rotating_black_holes.totum.py"


@pytest.fixture(scope="module")
def black_hole_proofs() -> dict[str, Any]:
    """The proofs of the black hole program, as another program would read them from a file."""
    result = check(BLACK_HOLES.read_text(encoding="utf-8"), str(BLACK_HOLES))
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        book.add(one)  # The theorems about numbers have no proof to write down.
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    return data


def proved(data: dict[str, Any], *names: str) -> None:
    """Every name is a theorem of the program, whose proof the independent checker accepted."""
    assert set(names) <= {one["name"] for one in data["theorems"]}


def refused(claim: str) -> str:
    """What the prover says of a claim about the black holes that is false in some case."""
    program = f"""
_holes = use("rotating_black_holes")

@theorem
def wrong():
    '''A claim that must be refused.'''
    mass_, turn = unknown("M", above=0), unknown("a")
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1]):
        return show({claim})
"""
    result = check(program, "wrong.totum.py")
    assert not result.ok
    return result.problems[0].message


def test_the_last_orbit_is_least_energy_for_every_radius(
    black_hole_proofs: dict[str, Any],
) -> None:
    proved(
        black_hole_proofs,
        "the_energy_derivatives_reduce_to_the_last_orbit_polynomial",
        "the_last_orbit_is_least_energy_for_every_radius",
        "the_last_orbit_at_full_prograde_spin_is_a_boundary",
    )


def test_kerr_light_rings_for_every_spin(black_hole_proofs: dict[str, Any]) -> None:
    """The two exterior equatorial null circles exist and follow the affine rates."""
    proved(
        black_hole_proofs,
        "kerr_light_rings_for_every_spin",
        "the_equatorial_light_rings_follow_the_geodesic_rates",
    )


def test_first_law_of_black_holes_for_every_mass_and_spin(
    black_hole_proofs: dict[str, Any],
) -> None:
    """dM = k dA / 8 pi + W dJ for every mass above zero and every turn below the mass."""
    proved(black_hole_proofs, "the_first_law_holds_for_every_mass_and_spin")
    assert "does not hold in every case" in refused(
        "_holes.edge_gravity(mass_, turn) * 2 * change(mass_ * _holes.horizon(mass_, turn),"
        " [(mass_, 1)]) == 1"
    )


def test_smarr_formula_for_every_mass_and_spin(black_hole_proofs: dict[str, Any]) -> None:
    """M = 2 W J + k A / 4 pi, and the first law along a change of scale gives it."""
    proved(
        black_hole_proofs,
        "smarrs_formula_holds_for_every_mass_and_spin",
        "the_first_law_along_a_change_of_scale_is_smarrs_formula",
    )
    assert "does not hold in every case" in refused(
        "_holes.drag_at_edge(mass_, turn) * mass_ * turn"
        " + _holes.edge_gravity(mass_, turn) * mass_ * _holes.horizon(mass_, turn) == mass_"
    )


def test_irreducible_mass_recovers_the_29_percent_at_full_turn(
    black_hole_proofs: dict[str, Any],
) -> None:
    """M^2 = M_irr^2 + J^2 / (4 M_irr^2), and at a = M the irreducible mass is M / sqrt(2)."""
    proved(
        black_hole_proofs,
        "the_irreducible_mass_is_what_the_edge_leaves",
        "a_turning_hole_stores_energy",
    )
    holes = use("rotating_black_holes")
    assert agrees(holes.irreducible_mass(exact(1), exact(1)) ** 2, exact("1/2"))
    assert exact("0.292") < 1 - holes.irreducible_mass(exact(1), exact(1)) < exact("0.293")
    assert agrees(holes.irreducible_mass(exact(7), exact(0)), 7)


def test_the_pull_at_the_edge_is_above_zero_until_full_turn(
    black_hole_proofs: dict[str, Any],
) -> None:
    """The third law in its static form: k > 0 for every a below M, and k = 0 at a = M."""
    proved(black_hole_proofs, "the_pull_at_the_edge_is_above_zero_until_full_turn")
    assert "does not hold in every case" in refused("_holes.edge_gravity(mass_, turn) > 1")


def test_edges_never_shrink_is_derived_from_focusing(causal_proofs: dict[str, Any]) -> None:
    """Replay the local first hit and the two area implications."""
    theorems = {one["name"]: one["shows"] for one in causal_proofs["theorems"]}
    [span_index] = theorems["negative_expansion_focuses_within_a_supplied_affine_span"]
    [hit_index] = theorems["inverse_expansion_hits_zero"]
    statements = causal_proofs["statements"]
    assert statements[span_index]["rule"] == "joined"
    assert statements[span_index]["links"][0]["statement"] == hit_index

    edge_law = use("rotating_black_holes").edges_never_shrink
    assert edge_law.standing == "derived"
    [application] = edge_law.declaration.applications
    area_law = application.law
    assert area_law.name == "transported_horizon_area_never_shrinks"
    assert area_law.standing == "derived"
    [focusing] = area_law.declaration.applications
    assert focusing.law.name == "integrated_horizon_focusing_bound"

    book = Book()
    book.add_law(edge_law)
    assert not certificates.check(json.loads(json.dumps(book.data()))).problems


def test_the_area_law_names_its_range() -> None:
    """The area law requires enough lookahead and an image contained in the late cut."""
    law = use("rotating_black_holes").edges_never_shrink
    assert law(2, 2, 3, 1)
    assert law(2, 2, 2, 1)
    assert not law(2, 1, 1, 1)
    for case in ((0, 1, 2, 1), (1, 0, 2, 1), (1, 1, 2, 0), (2, 1, 1, 2), (2, 2, 1, 1)):
        assert not law.applies(*case)
        with pytest.raises(ChemError, match="margin is at most the loss"):
            law(*case)
    words = " ".join(law.statement.split())
    assert "null energy condition" in words
    assert "no future end points" in words
    assert "disjoint images" in words


def test_shining_shrinks_the_edge_of_a_turning_hole(black_hole_proofs: dict[str, Any]) -> None:
    proved(black_hole_proofs, "shining_shrinks_the_edge_of_a_turning_hole")


@pytest.mark.parametrize(
    ("example", "claims"),
    [
        (
            "black_holes_are_not_cold",
            [
                "_holes.the_first_law_holds_for_every_mass_and_spin()",
                "_holes.an_entropy_makes_a_black_hole_warm()",
                "_holes.a_warm_hole_that_never_shines_breaks_the_second_law()",
            ],
        ),
        (
            "hawking_radiation",
            [
                "_quanta.mode_mixing_gives_the_bose_einstein_number_for_every_frequency()",
                "_quanta.the_entropy_must_be_a_quarter_of_the_area()",
                "_quanta.the_area_entropy_accounts_for_heat_along_every_kerr_change()",
                "_holes.a_smaller_black_hole_is_hotter()",
                "_holes.shining_shrinks_the_edge_of_a_turning_hole()",
                "_holes.blackbody_mass_cubed_falls_at_a_constant_rate()",
            ],
        ),
    ],
)
def test_black_hole_examples_use_the_library_theorems(example: str, claims: list[str]) -> None:
    path = LIBRARY.parent.parent / "examples" / f"{example}.totum.py"
    result = check(path.read_text(encoding="utf-8"), str(path))
    assert result.ok, result.problems
    assert [evidence.claim for evidence in result.assertions] == [
        f"assert {claim}" for claim in claims
    ]
    assert not result.theorems


def test_photon_sphere_is_at_three_masses_for_every_mass() -> None:
    curved = use("curved_spacetime")
    assert curved.photon_sphere_radius(exact("7/3")) == exact(7)
    result = check(
        """
curved = use("curved_spacetime")

@theorem
def the_only_stationary_photon_orbit_is_at_three_masses():
    mass, distance = unknown("M", above=0), unknown("r")
    with given(distance > 2 * mass, example=[mass == 2, distance == 7]):
        potential = curved.effective_potential(mass, distance, 1, 0)
        slope = change(potential, [(distance, 1)])
        with given(slope == 0, example=[mass == 2, distance == 6]):
            return show(distance == curved.photon_sphere_radius(mass))
""",
        "photon_sphere.totum.py",
    )
    assert not result.problems
    _proved_again(result)


def test_friedmann_includes_radiation_curvature_and_vacuum() -> None:
    expansion = use("expansion")
    # At a = 1/2 the four contributions to a^4 H^2/H0^2 are 1/8, 1/4, -1/16, 5/128.
    assert expansion.friedmann_constraint(
        exact("45/128"), exact("1/2"), exact("1/2"), exact("1/8"), exact("-1/4"), exact("5/8")
    )
    assert expansion.friedmann_acceleration(
        exact("-1/4") + exact("5/128"), exact("1/2"), exact("1/2"), exact("1/8"), exact("5/8")
    )


def test_flat_friedmann_has_a_checked_derivation_and_keeps_the_old_rate() -> None:
    expansion = use("expansion")
    assert expansion.flat_friedmann.standing == "derived"
    assert expansion.flat_friedmann(exact("9/32"), exact("1/2"), exact("1/2"))
    size = exact("1/2")
    predicted = middle(expansion.hubble_constant) * sqrt(1 + 7 * middle(expansion.matter_share))
    assert agrees(expansion.expansion_rate(size), predicted)
    assert expansion.friedmann(predicted, size)
    assert not expansion.friedmann(-predicted, size)
    assert not expansion.friedmann.applies(expansion.hubble_constant, exact("1/100"))


def test_cmb_rulers_distinguish_last_scattering_from_drag() -> None:
    cmb = use("cmb_perturbations")
    assert cmb.drag_redshift < 1089
    assert cmb.bao_ruler(140 * use("expansion").megaparsec, cmb.drag_redshift) is False
    assert cmb.bao_ruler(cmb.drag_sound_horizon(), cmb.drag_redshift)
    assert not cmb.bao_ruler.applies(cmb.drag_sound_horizon(), -1)


def test_sachs_wolfe_sign_and_silk_diffusion_coefficient() -> None:
    cmb = use("cmb_perturbations")
    assert cmb.sachs_wolfe(exact("-3e-6"), exact("-1e-6"))
    assert not cmb.sachs_wolfe(exact("-3e-6"), exact("1e-6"))
    assert cmb.diffusion_per_distance(0, quantity("1 m^-1")) == exact("8/45") * quantity("1 m")
    with pytest.raises(ChemError, match="positive opacity"):
        cmb.diffusion_per_distance(0, quantity("0 m^-1"))


QUANTA = LIBRARY / "cosmos/hawking_quanta.totum.py"


@pytest.fixture(scope="module")
def quanta_proofs() -> dict[str, Any]:
    """The proofs of the program on the mixing of waves at a horizon, read again from a file."""
    result = check(QUANTA.read_text(encoding="utf-8"), str(QUANTA))
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        book.add(one)
    for law in result.laws:
        book.add_law(law)
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    return data


def test_mode_mixing_gives_the_bose_einstein_number_for_every_frequency(
    quanta_proofs: dict[str, Any],
) -> None:
    """|beta|^2 = 1 / (e^(2 pi omega / kappa) - 1), the Planck number at T = kappa / 2 pi."""
    proved(
        quanta_proofs,
        "the_ratio_follows_from_the_fourier_projections",
        "the_two_laws_leave_one_number_in_the_mode",
        "mode_mixing_gives_the_bose_einstein_number_for_every_frequency",
    )

    checked = certificates.check(quanta_proofs)
    assert ("mode_mixing", "derived") in checked.laws
    words = dict(checked.law_words)["mode_mixing"]
    assert any(
        "from theorem the_ratio_follows_from_the_fourier_projections" in line for line in words
    )
    assert any("gamma_integral_re" in line and "abel=True" in line for line in words)


def test_a_mixing_relation_without_unit_norm_is_refused() -> None:
    """With only |beta|^2 = w |alpha|^2, |alpha|^2 and so the number are free: no thermal number."""
    program = """
_quanta = use("hawking_quanta")

@theorem
def wrong():
    '''The mixing law alone fixes the number of quanta.'''
    alpha2, beta2, weight = unknown("alpha2"), unknown("beta2"), unknown("w")
    case = [alpha2 == 4, beta2 == 2, weight == exact("1/2")]
    with given(alpha2 > 0, beta2 >= 0, weight > 0, weight < 1, example=case):
        with given(beta2 == weight * alpha2, example=case):
            return show(beta2 == _quanta.number_in_the_mode(weight))
"""
    result = check(program, "wrong.totum.py")
    assert not result.ok
    assert "does not hold in every case" in result.problems[0].message
    quanta = use("hawking_quanta")
    assert not quanta.unit_norm(4, 2)


def test_the_quarter_in_the_entropy_follows_from_the_first_law_and_the_temperature(
    quanta_proofs: dict[str, Any],
) -> None:
    """eta = 1/4 for every mass and turn, and no other share gives T = kappa / 2 pi."""
    proved(
        quanta_proofs,
        "the_entropy_must_be_a_quarter_of_the_area",
        "the_area_entropy_accounts_for_heat_along_every_kerr_change",
    )
    program = """
_holes = use("rotating_black_holes")
_quanta = use("hawking_quanta")

@theorem
def wrong():
    '''A third of the area as entropy gives the temperature of the horizon: false.'''
    mass_, turn, circle = unknown("M", above=0), unknown("a"), unknown("pi", above=3)
    with given(turn**2 < mass_**2, example=[mass_ == 5, turn == 3, circle == 4]):
        warmth = _holes.heat_per_entropy(mass_, turn, exact("1/3"), circle)
        pull = _holes.edge_gravity(mass_, turn)
        return show(warmth == _quanta.hawking_temperature(pull, circle))
"""
    result = check(program, "wrong.totum.py")
    assert not result.ok
    assert "does not hold in every case" in result.problems[0].message
    assert use("hawking_quanta").entropy_share == exact("1/4")


def test_an_accelerated_observer_sees_the_same_spectrum_at_a_over_two_pi(
    quanta_proofs: dict[str, Any],
) -> None:
    """Unruh's temperature is the law with kappa replaced by a, and a hole's is its pull's."""
    proved(quanta_proofs, "an_accelerated_observer_sees_the_same_spectrum_at_a_over_two_pi")
    q = use("hawking_quanta")
    acceleration = quantity("9.81 m s^-2")
    kelvin = (q.temperature_of_pull(acceleration) / quantity("1 K")).value
    assert exact("3.9e-20") < kelvin < exact("4.0e-20")
    mass_ = use("stars").solar_mass
    assert agrees(
        q.temperature_of_pull(q.pull_of_a_still_hole(mass_)),
        use("rotating_black_holes").temperature(mass_),
    )


def test_the_laws_of_the_mixing_refuse_what_is_not_a_mode() -> None:
    """Both Fourier inputs must be positive and a square cannot be negative."""
    q = use("hawking_quanta")
    assert q.mode_mixing.applies(1, 1)
    assert q.mode_mixing(1, 1)
    assert not q.mode_mixing.applies(0, 1)
    assert not q.mode_mixing.applies(1, 0)
    assert not q.unit_norm.applies(0, -1)
    with pytest.raises(ChemError, match="both positive"):
        q.mode_mixing(1, 0)


def test_geodesic_rates_keep_energy_and_angular_momentum_in_schwarzschild() -> None:
    geodesics, einstein = use("geodesics"), use("einstein_equations")
    coordinates = tuple(unknown(name) for name in ("t", "r", "u", "phi"))
    _, r, u, _ = coordinates
    p_t, _, _, p_phi = momenta = tuple(unknown("p_" + name) for name in ("t", "r", "u", "phi"))
    mass = unknown("mass", above=0)
    with (
        gather(
            "conservation",
            test_geodesic_rates_keep_energy_and_angular_momentum_in_schwarzschild.__code__,
        ),
        assuming(r > 2 * mass, u > -1, u < 1),
    ):
        rates = geodesics.rates(einstein.kerr(mass, 0), coordinates, momenta)
        assert all(
            variable is expected
            for (variable, _), expected in zip(rates, (*coordinates, *momenta), strict=True)
        )
        assert show(change(-p_t, rates) == 0)
        assert show(change(p_phi, rates) == 0)


@pytest.mark.parametrize("kind", ["schwarzschild", "reissner_nordstrom", "kerr"])
def test_geodesic_rates_keep_the_mass_shell_for_every_metric_tested(kind: str) -> None:
    geodesics, einstein = use("geodesics"), use("einstein_equations")
    coordinates = tuple(unknown(name) for name in ("t", "r", "u", "phi"))
    _, r, u, _ = coordinates
    momenta = tuple(unknown("p_" + name) for name in ("t", "r", "u", "phi"))
    mass = unknown("mass", above=0)
    metric = {
        "schwarzschild": einstein.kerr(mass, 0),
        "reissner_nordstrom": einstein.charged(mass, exact("1/2")),
        "kerr": einstein.kerr(mass, exact("1/2")),
    }[kind]
    with (
        gather(
            "conservation", test_geodesic_rates_keep_the_mass_shell_for_every_metric_tested.__code__
        ),
        assuming(r > 2 * mass, u > -1, u < 1),
    ):
        determinant = det(matrix(*metric(*coordinates)))
        sigma = r**2 + (u / 2) ** 2 if kind == "kerr" else r**2
        # Establish the sign in its factored form. The expanded Kerr determinant is too
        # large for the inverse's automatic sign search to find this cancellation.
        assert show(determinant == -(sigma**2))
        assert show(sigma > 0)
        with assuming(determinant < 0):
            rates = geodesics.rates(metric, coordinates, momenta)
            assert show(change(geodesics.mass_shell(metric, coordinates, momenta), rates) == 0)


@pytest.mark.parametrize("table", [[], [[0] * 3] * 4, [[0] * 4] * 5, [[0] * 4] * 3 + [[0] * 3]])
def test_geodesic_rates_refuse_a_metric_that_is_not_a_four_by_four_table(
    table: list[list[int]],
) -> None:
    geodesics = use("geodesics")
    coordinates = tuple(unknown(name) for name in ("t", "r", "u", "phi"))
    momenta = tuple(unknown("p_" + name) for name in ("t", "r", "u", "phi"))
    with pytest.raises(ChemError, match="4 by 4 table"):
        geodesics.rates(lambda *_: table, coordinates, momenta)


def test_geodesic_rates_use_affine_time_in_a_time_dependent_metric() -> None:
    geodesics, einstein = use("geodesics"), use("einstein_equations")
    t = unknown("t", above=0)
    coordinates = (t, *(unknown(name) for name in "xyz"))
    p_t, p_x, p_y, p_z = momenta = tuple(unknown("p_" + name) for name in "txyz")
    metric = einstein.expanding(lambda time: time)
    shell = (-(p_t**2) + p_x**2 + p_y**2 + p_z**2) / t**2
    motion = geodesics.rates(metric, coordinates, momenta)
    assert show(geodesics.mass_shell(metric, coordinates, momenta) == shell)
    assert show(motion[0][1] == -p_t / t**2)
    assert show(motion[1][1] == p_x / t**2)
    assert show(motion[4][1] == shell / t)
    assert show(motion[5][1] == 0)


@pytest.mark.parametrize("symbolic", [False, True])
def test_geodesic_rates_refuse_a_nonsymmetric_metric(symbolic: bool) -> None:
    geodesics = use("geodesics")
    coordinates = tuple(unknown(name) for name in "txyz")
    momenta = tuple(unknown("p_" + name) for name in "txyz")
    entry = coordinates[1] if symbolic else 1
    table = matrix([-1, 0, 0, entry], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1])
    with pytest.raises(ChemError, match="metric must be symmetric"):
        geodesics.rates(lambda *_: table, coordinates, momenta)


def test_geodesic_rates_raise_momenta_with_off_diagonal_entries() -> None:
    geodesics = use("geodesics")
    coordinates = tuple(unknown(name) for name in "txyz")
    p_t, p_x, p_y, p_z = momenta = tuple(unknown("p_" + name) for name in "txyz")
    table = matrix([-1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0])
    motion = geodesics.rates(lambda *_: table, coordinates, momenta)
    for (_, rate), expected in zip(motion, (p_z, p_x, p_y, p_t + p_z, 0, 0, 0, 0), strict=True):
        assert show(rate == expected)


def test_birkhoff_checks_static_vacuum_across_a_radial_interval() -> None:
    result = _checked(
        """
def radial(r):
    return 1 - 2 / r

def clock(r):
    return 4 * radial(r)

def radial_with_matter(r):
    return 1 + (r - 4) ** 4

@theorem
def the_vacuum_converse_uses_the_whole_radial_profile():
    t, r, u, angle = event()
    with given(r >= 4, r <= 8, u > -1, u < 1, example=[r == 4, u == 0]):
        assert not einstein.birkhoff_static_vacuum.applies(
            radial_with_matter, radial_with_matter, t, r, u, angle, 4
        )
        assert not einstein.birkhoff_static_vacuum.applies(clock, radial, t, r, u, angle, 2)
        return show(einstein.birkhoff_static_vacuum(clock, radial, t, r, u, angle, 4))
"""
    )
    assert not result.problems
    _proved_again(result)


@pytest.mark.xdist_group("scalar_fields")
def test_separated_wave_solves_the_wave_equation_for_every_event(
    scalar_field_proofs: dict[str, Any],
) -> None:
    proved(
        scalar_field_proofs,
        "the_tortoise_derivative_is_the_radial_derivative_times_the_lapse",
        "separation_gives_the_regge_wheeler_equation_at_every_event",
    )
    result = check(
        """
fields, einstein = use("black_hole_fields"), use("einstein_equations")

@theorem
def a_nonconstant_harmonic_has_a_static_solution():
    t, r, u, angle = unknown("t"), unknown("r"), unknown("u"), unknown("angle")
    mass = unknown("M", above=0)
    with given(r > 2 * mass, u > -1, u < 1, example=[mass == 1, r == 4, u == 0]):
        # The l=1 harmonic u=cos(theta) multiplies the static field r-M.
        radial = r * (r - mass)
        event = (t, r, u, angle)
        operator = fields.wave_operator(einstein.kerr(mass, 0), event, radial * u / r)
        return show(operator == 0) and show(
            fields.radial_wave_residual(mass, r, 1, t, radial) == 0
        )

@theorem
def a_nonzero_residual_has_the_same_factor_at_every_event():
    t, r, u, angle = unknown("t"), unknown("r"), unknown("u"), unknown("angle")
    mass = unknown("M", above=0)
    with given(r > 2 * mass, u > 0, u < 1, example=[mass == 1, r == 4, u == 1/2]):
        radial = 1 + t**2
        operator = fields.wave_operator(einstein.kerr(mass, 0), (t, r, u, angle), radial * u / r)
        residual = fields.radial_wave_residual(mass, r, 1, t, radial)
        return show((r - 2 * mass) * operator == u * residual) and show(operator < 0)
""",
        "separated_scalar_wave.totum.py",
    )
    assert not result.problems
    _proved_again(result)


SCALAR_FIELDS = LIBRARY / "cosmos/black_hole_fields.totum.py"


@pytest.fixture(scope="module")
def scalar_field_proofs() -> dict[str, Any]:
    result = check_once(SCALAR_FIELDS)
    assert result.ok, result.problems
    book = Book()
    numeric = {
        "schutz_will_scalar_benchmark_for_gw150914",
        "the_schutz_will_equations_require_positive_peak_terms",
    }
    for theorem in result.theorems:
        if theorem.name not in numeric:
            assert book.add(theorem), theorem.name
    data = book.data()
    assert not certificates.check(data).problems
    return data


@pytest.mark.xdist_group("scalar_fields")
def test_regge_wheeler_potential_is_positive_outside_the_horizon(
    scalar_field_proofs: dict[str, Any],
) -> None:
    fields = use("black_hole_fields")
    proved(scalar_field_proofs, "regge_wheeler_potential_is_positive_outside_the_horizon")
    assert fields.regge_wheeler_potential(1, 4, 0) == exact("1/64")
    assert fields.regge_wheeler_potential(1, 4, 1) == exact("5/64")
    with pytest.raises(ChemError, match="strictly greater than twice the mass"):
        fields.regge_wheeler_potential(1, 2, 0)
    with pytest.raises(ChemError, match="degree must be nonnegative"):
        fields.regge_wheeler_potential(1, 4, -1)
    with pytest.raises(ChemError, match="mass must be positive"):
        fields.regge_wheeler_potential(0, 4, 0)


@pytest.mark.xdist_group("scalar_fields")
def test_the_peak_of_the_potential_approaches_the_light_ring(
    scalar_field_proofs: dict[str, Any],
) -> None:
    proved(
        scalar_field_proofs,
        "the_scalar_potential_has_one_stationary_radius",
        "the_scalar_potential_rises_then_falls",
        "the_peak_of_the_potential_approaches_the_light_ring",
        "the_peak_curvature_comes_from_the_tortoise_derivative",
    )


@pytest.mark.xdist_group("scalar_fields")
def test_mode_energy_has_a_local_balance(scalar_field_proofs: dict[str, Any]) -> None:
    proved(
        scalar_field_proofs,
        "mode_energy_changes_by_boundary_flux",
        "a_nonzero_mode_has_positive_energy_density",
    )
    fields = use("black_hole_fields")
    assert fields.mode_energy_density(1, 4, 1, 8, 3, 4) == 15
    assert fields.mode_energy_flux(3, 4) == -12


@pytest.mark.xdist_group("scalar_fields")
def test_schutz_will_scalar_benchmark_for_gw150914_reports_the_residuals() -> None:
    result = check_once(SCALAR_FIELDS)
    assert result.ok, result.problems
    assert "schutz_will_scalar_benchmark_for_gw150914" in {one.name for one in result.theorems}


@pytest.mark.xdist_group("scalar_fields")
def test_schutz_will_ringing_uses_peak_curvature_for_both_lowest_modes() -> None:
    fields = use("black_hole_fields")
    # Evaluate the first-order WKB equation at the positive root of the peak quadratic.
    # The expected intervals round out the components in units G = c = M = 1.
    for degree, overtone, real_bounds, decay_bounds in (
        (2, 0, ("0.50631", "0.50632"), ("0.09612", "0.09613")),
        (2, 1, ("0.56109", "0.56110"), ("0.26021", "0.26022")),
        (30, 0, ("5.87183", "5.87184"), ("0.09622", "0.09623")),
    ):
        for mass in (1, 2):
            real, decay = fields.schutz_will_frequency(mass, degree, overtone)
            assert exact(real_bounds[0]) < mass * real < exact(real_bounds[1])
            assert exact(decay_bounds[0]) < mass * decay < exact(decay_bounds[1])


@pytest.mark.xdist_group("scalar_fields")
def test_schutz_will_ringing_refuses_inputs_outside_its_range() -> None:
    fields = use("black_hole_fields")
    for mass, degree, overtone, message in (
        (0, 2, 0, "mass must be positive"),
        (1, 1, 0, "degree must be a whole number at least two"),
        (1, exact("5/2"), 0, "degree must be a whole number at least two"),
        (1, 2, 2, "overtone must be zero or one"),
    ):
        with pytest.raises(ChemError, match=message):
            fields.schutz_will_frequency(mass, degree, overtone)


@pytest.mark.xdist_group("scalar_fields")
def test_schutz_will_frequency_quartic_is_derived_from_the_peak_equations() -> None:
    law = use("black_hole_fields").schutz_will_frequency_quartic
    assert law.standing == "derived"
    assert law.declaration is not None and law.declaration.proof is not None
    assert len(law.declaration.applications) == 2


@pytest.mark.library_program("cosmos/kerr_modes")
def test_kerr_quadrupole_certifies_one_shared_frequency_and_separation_constant() -> None:
    modes = use("kerr_modes")
    frequency, separation = modes.certify_quadrupole()
    assert exact("0.415841349795") < frequency.re < exact("0.415841349798")
    assert exact("-0.087863833925") < frequency.im < exact("-0.087863833922")
    assert exact("3.679899658860") < separation.re < exact("3.679899658864")
    assert exact("0.069875884282") < separation.im < exact("0.069875884286")

    with pytest.raises(ChemError, match="could not certify a coupled Kerr mode"):
        modes.certify_quadrupole(
            amplitude(frequency.re.value, frequency.im.value),
            amplitude(separation.re.value + exact("1e-8"), separation.im.value),
        )


@pytest.mark.library_program("cosmos/stationary_horizons")
def test_killing_horizon_checks_normality_and_surface_gravity() -> None:
    horizons = use("stationary_horizons")

    def metric(r: Any, x: Any) -> list[list[Any]]:
        return [[r * (-2 * x), 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

    horizon = horizons.KillingHorizon(metric, 0)
    assert horizon.section(2) == (2, 1)
    assert horizon.section(3) == (3, 1)
    with pytest.raises(ChemError, match="generator must be normal"):
        horizons.KillingHorizon(metric, 1).section(2)
    with pytest.raises(ChemError, match="generator must be normal"):
        horizons.KillingHorizon(metric, 0, exact("1/2")).section(2)

    def tangent_only(r: Any, x: Any) -> list[list[Any]]:
        return [[x, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

    with pytest.raises(ChemError, match="squared generator norm must be constant"):
        horizons.KillingHorizon(tangent_only, 0).section(0)


@pytest.mark.library_program("cosmos/stationary_horizons")
def test_kerr_newman_first_law_includes_independent_electric_work() -> None:
    horizons = use("stationary_horizons")
    # M = 13, a = 3, Q = -4, r+ = 25. Vary Q at fixed radius and spin.
    assert horizons.kerr_newman_horizon(25, 3, -4).section(exact("1/2")) == (
        exact("6/317"),
        634**2,
    )
    assert horizons.kerr_newman_first_law(25, 3, -4, 0, 0, 1)


@pytest.mark.library_program("cosmos/stationary_horizons")
def test_stationary_horizon_proofs_replay() -> None:
    result = check_once(LIBRARY / "cosmos/stationary_horizons.totum.py")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        book.add(theorem)
    data = json.loads(json.dumps(book.data()))
    proved(
        data,
        "kerr_newman_has_constant_surface_gravity_and_potential",
        "the_charged_first_law_holds_for_every_subextremal_variation",
        "scaling_the_charged_first_law_gives_smarrs_formula",
    )
    assert not certificates.check(data).problems


@pytest.mark.library_program("cosmos/stationary_horizons")
def test_kerr_newman_horizon_covers_charged_spheres_and_refuses_extremality() -> None:
    horizons = use("stationary_horizons")
    # R = 4, a = 0, Q = 2 gives M = 5/2 and κ = (R-M)/R².
    horizon = horizons.kerr_newman_horizon(4, 0, 2)
    assert horizon.section(exact("-1/2")) == (exact("3/32"), 256)
    with pytest.raises(ChemError, match="away from the polar axis"):
        horizon.section(1)
    with pytest.raises(ChemError, match="give an outer radius"):
        horizons.kerr_newman_horizon(5, 3, 4)


@pytest.mark.library_program("cosmos/hawking_scattering")
def test_scalar_hawking_transmission_and_band_power() -> None:
    scattering = use("hawking_scattering")
    low, high = scattering.transmission_bounds(1, exact("1/8"), 0)
    assert exact("0.238") < low < exact("0.239")
    assert high == 1
    low_l1, _ = scattering.transmission_bounds(1, exact("1/8"), 1)
    assert 0 < low_l1 < low
    assert scattering.transmission_bounds(2, exact("1/16"), 0) == (low, high)
    assert scattering.transmission_bounds(1, exact("1/1000000"), 0) == (0, 1)

    lower, upper = scattering.s_wave_band_power_bounds(1)
    assert exact("0.0000016") < lower < exact("0.0000017")
    assert exact("0.00016") < upper < exact("0.00017")
    assert scattering.s_wave_band_power_bounds(2) == (lower / 4, upper / 4)


@pytest.mark.library_program("cosmos/hawking_scattering")
def test_scalar_hawking_bounds_refuse_inputs_outside_their_range() -> None:
    scattering = use("hawking_scattering")
    for mass, frequency, degree, message in (
        (0, 1, 0, "mass must be positive"),
        (1, 0, 0, "frequency must be positive"),
        (1, unknown("omega", above=0), 0, "frequency must be positive and exact"),
        (1, 1, -1, "degree must be a nonnegative whole number"),
        (1, 1, exact("1/2"), "degree must be a nonnegative whole number"),
    ):
        with pytest.raises(ChemError, match=message):
            scattering.transmission_bounds(mass, frequency, degree)
    with pytest.raises(ChemError, match="mass must be positive"):
        scattering.s_wave_band_power_bounds(-1)
    with pytest.raises(ChemError, match="mass must be positive and exact"):
        scattering.s_wave_band_power_bounds(quantity("1 kg"))


@pytest.mark.library_program("cosmos/hawking_scattering")
def test_scalar_hawking_scattering_proofs_replay() -> None:
    result = check_once(LIBRARY / "cosmos/hawking_scattering.totum.py")
    assert result.ok, result.problems
    assert not result.left_out
    _proved_again(result)


@pytest.fixture(scope="module")
def linear_gravity_proofs() -> dict[str, Any]:
    result = check_once(LIBRARY / "cosmos/linear_gravity.totum.py")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    replayed = certificates.check(data)
    assert not replayed.problems, replayed.problems
    return data


def linear_gravity_components(proofs: dict[str, Any], name: str) -> int:
    """Count components with replayed derivatives in a theorem's conclusions."""
    [theorem] = [theorem for theorem in proofs["theorems"] if theorem["name"] == name]
    return sum(proofs["statements"][index]["rule"] == "partials" for index in theorem["shows"])


@pytest.mark.library_program("cosmos/linear_gravity")
def test_gravitational_waves_move_at_the_speed_of_light(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    names = {theorem["name"] for theorem in linear_gravity_proofs["theorems"]}
    assert "a_vacuum_plane_wave_has_a_null_wave_vector" in names
    assert "a_cosine_plane_wave_reduces_the_lorenz_and_vacuum_equations" in names
    result = check("""
linear = use("linear_gravity")
event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
# Spatial covector (3, 4, 0), with the plus axes along (-4, 3, 0) and z.
h = linear.vacuum_plane_wave(
    [[0, 0, 0, 0], [0, 16, -12, 0], [0, -12, 9, 0], [0, 0, 0, -25]],
    (-5, 3, 4, 0),
)
@theorem
def the_oblique_mode_is_vacuum():
    curvature = linear.linear_curvature(h, event)
    return all(show(entry == 0) for row in curvature.einstein for entry in row)
""")
    assert result.ok, result.problems
    _proved_again(result)


@pytest.mark.library_program("cosmos/linear_gravity")
def test_gravitational_waves_have_exactly_two_polarizations(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    proofs = linear_gravity_proofs
    [theorem] = [
        theorem
        for theorem in proofs["theorems"]
        if theorem["name"] == "a_null_plane_wave_has_exactly_two_polarizations"
    ]
    witnesses = [
        proofs["statements"][index]["matrix_rank"]
        for index in theorem["shows"]
        if "matrix_rank" in proofs["statements"][index]
    ]
    assert sorted(
        (len(witness["matrix"]), len(witness["pivots"]), len(witness["null_vectors"]))
        for witness in witnesses
    ) == [(4, 4, 0), (4, 4, 6), (8, 8, 2)]
    assert any(
        theorem["name"] == "spatial_rotations_preserve_the_plane_wave_constraints"
        for theorem in proofs["theorems"]
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_a_massive_wave_vector_is_refused_in_vacuum() -> None:
    result = check("""
linear = use("linear_gravity")
# This transverse traceless amplitude obeys Lorenz gauge, even for k² = -3.
linear.vacuum_plane_wave(
    [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 0]],
    (-2, 0, 0, 1),
)
""")
    [problem] = result.problems
    assert problem.message == "a nonzero vacuum plane wave requires a null wave vector"


@pytest.mark.library_program("cosmos/linear_gravity")
def test_linear_riemann_matches_the_textbook_formula_for_every_ripple(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "linear_riemann_matches_the_textbook_formula_for_every_ripple"
        )
        == 256
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_linear_riemann_has_the_riemann_symmetries_for_every_ripple(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "linear_riemann_has_the_riemann_symmetries_for_every_ripple"
        )
        == 3 * 256
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_exact_curvature_agrees_with_linear_gravity_for_every_ripple(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "exact_riemann_has_the_linear_curvature_of_every_ripple"
        )
        == 1 + 3 * 16 + 2 * 256 + 3 * 21
    )
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "exact_riemann_has_the_riemann_symmetries_for_every_ripple"
        )
        == 256 - 21
    )
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "exact_contractions_have_the_linear_curvature_of_every_ripple"
        )
        == 16 + 1 + 16
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_linearised_bianchi_identity_holds_for_every_ripple(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "linearised_bianchi_identity_holds_for_every_ripple"
        )
        == 4
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_a_conserved_source_keeps_its_mass_and_its_dipole_does_not_accelerate(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "source_mass_and_dipole_divergence_identities"
        )
        == 7
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_tensor_virial_theorem_for_every_conserved_source(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(linear_gravity_proofs, "source_tensor_virial_divergence_identity")
        == 9
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_an_unconserved_source_is_refused_with_a_counterexample() -> None:
    result = check("""
linear = use("linear_gravity")

def growing_density(t, x, y, z):
    # The source vanishes on every face of the box [-1, 1]^3 and carries no momentum.
    density = t * (1 - x**2) * (1 - y**2) * (1 - z**2)
    return [[density, 0, 0, 0], [0]*4, [0]*4, [0]*4]

@theorem
def the_density_grows_at_the_centre_without_any_flux():
    t = unknown("t")
    return show(partial(growing_density(t, 0, 0, 0)[0][0], t) == 1)

@theorem
def reject_the_growing_density():
    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    linear.require_conserved_source(growing_density, event)
    return True
""")
    _proved_again(result)
    [problem] = result.problems
    assert problem.message == "source conservation requires ∂_a T^a0 = 0"


@pytest.mark.library_program("cosmos/linear_gravity")
def test_a_translated_null_source_is_conserved() -> None:
    result = check("""
linear = use("linear_gravity")

@theorem
def density_and_flux_move_together():
    def stress(t, x, y, z):
        density = (x - t)**2
        return [[density, density, 0, 0], [density, density, 0, 0], [0]*4, [0]*4]

    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    linear.require_conserved_source(stress, event)
    return True
""")
    assert result.ok, result.problems


@pytest.mark.library_program("cosmos/linear_gravity")
def test_a_wrong_sign_in_the_linear_ricci_tensor_is_refused() -> None:
    result = check("""
linear = use("linear_gravity")

@theorem
def wrong_time_contraction():
    def h(t, x, y, z):
        return [[x**2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    curve = linear.linear_curvature(h, event)
    return show(curve.ricci[1][1] == -1)
""")
    [problem] = result.problems
    assert problem.message == "'2 == 0' does not hold: there is no unknown in it, and it is false"


@pytest.mark.library_program("cosmos/linear_gravity")
def test_diagonal_ripple_agrees_with_the_first_order_part_of_exact_curvature() -> None:
    result = check("""
gravity = use("einstein_equations")
linear = use("linear_gravity")

@theorem
def diagonal_curvature():
    def h(t, x, y, z):
        return [[x**2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

    t, x, y, z, eps = (unknown(axis) for axis in ("t", "x", "y", "z", "eps"))
    event = (t, x, y, z)
    family = linear.ripple(h)
    coefficient = linear.linear_curvature(h, event)
    with given(1 - eps*x**2 > 0):
        full = gravity.Curvature(lambda t, x, y, z: family(t, x, y, z, eps), event)
        return (
            show(first_order(full.riemann[0][1][0][1], eps) == coefficient.riemann[0][1][0][1])
            and show(first_order(full.ricci[1][1], eps) == coefficient.ricci[1][1])
            and show(first_order(full.scalar, eps) == coefficient.scalar)
            and show(first_order(full.einstein[2][2], eps) == coefficient.einstein[2][2])
        )
""")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    assert not certificates.check(book.data()).problems


@pytest.mark.library_program("cosmos/linear_gravity")
def test_ripple_refuses_an_asymmetric_metric() -> None:
    linear = use("linear_gravity")
    metric = linear.ripple(lambda *_: [[0, 1, 0, 0], [0] * 4, [0] * 4, [0] * 4])
    with pytest.raises(ChemError, match="give the ripple as a symmetric four by four table"):
        metric(0, 0, 0, 0, 1)


@pytest.mark.library_program("cosmos/linear_gravity")
def test_ripple_refuses_a_table_that_is_symmetric_only_for_some_values() -> None:
    result = check("""
linear = use("linear_gravity")

@theorem
def asymmetric_ripple():
    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    F = field("F", of=event, order=2)
    G = field("G", of=event, order=2)

    def h(t, x, y, z):
        return [[0, F(t, x, y, z), 0, 0], [G(t, x, y, z), 0, 0, 0], [0] * 4, [0] * 4]

    linear.linear_curvature(h, event)
    return True
""")
    [problem] = result.problems
    assert problem.message == "give the ripple as a symmetric four by four table"


@pytest.mark.library_program("cosmos/linear_gravity")
@pytest.mark.parametrize("source", README_PROGRAMS)
def test_each_program_in_the_cosmos_readme_works_on_its_own(
    source: str, capsys: pytest.CaptureFixture[str]
) -> None:
    result = check(source, "readme.totum.py")
    assert not result.problems, result.problems
    assert not run(result)
    for line in capsys.readouterr().out.splitlines():
        assert line in source


@pytest.mark.library_program("cosmos/linear_gravity")
def test_pure_gauge_ripples_have_no_curvature(linear_gravity_proofs: dict[str, Any]) -> None:
    assert (
        linear_gravity_components(linear_gravity_proofs, "pure_gauge_ripples_have_no_curvature")
        == 256
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_linear_gravity_replays_lorenz_gauge_and_transport_premises(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    for name, count in (
        ("lorenz_gauge_turns_einsteins_equations_into_the_wave_equation", 16),
        ("a_supplied_gauge_solution_reaches_lorenz_gauge", 4),
        ("the_lorenz_wave_equation_with_matter", 16),
        ("the_gauge_ripple_inherits_transport", 16),
    ):
        [theorem] = [row for row in linear_gravity_proofs["theorems"] if row["name"] == name]
        given_residuals = [
            linear_gravity_proofs["statements"][index]["given_residuals"]
            for index in theorem["shows"]
            if "given_residuals" in linear_gravity_proofs["statements"][index]
        ]
        assert len(given_residuals) == count
        assert all(any(residuals) for residuals in given_residuals)

    assert (
        linear_gravity_components(
            linear_gravity_proofs, "einstein_tensor_and_wave_operator_differ_by_divergence_terms"
        )
        == 16
    )
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "the_gauge_change_shifts_the_divergence_by_box_xi"
        )
        >= 4
    )
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "the_wave_equation_with_matter_holds_for_a_constant_dust_ripple"
        )
        >= 16
    )

    result = check("""
linear = use("linear_gravity")

@theorem
def a_nonzero_wave_operator_with_a_source():
    def h(t, x, y, z):
        return [[-x**2, 0, 0, 0], [0, -x**2, 0, 0],
                [0, 0, -x**2, 0], [0, 0, 0, -x**2]]

    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    wave = linear.lorenz_wave_operator(h, event)
    einstein = linear.linear_curvature(h, event).einstein
    return show(wave[0][0] == -4) and show(einstein[0][0] == 2)
""")
    assert result.ok, result.problems
    _proved_again(result)


@pytest.mark.library_program("cosmos/linear_gravity")
def test_gauge_waves_move_at_any_speed_and_carry_no_curvature(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "a_gauge_wave_of_any_slowness_is_transported_and_flat"
        )
        == 272
    )


@pytest.mark.library_program("cosmos/linear_gravity")
@pytest.mark.parametrize("premise", ["True", "x == 0"])
def test_without_the_lorenz_condition_the_wave_form_is_refused(premise: str) -> None:
    result = check(f"""
linear = use("linear_gravity")

@theorem
def a_non_lorenz_ripple():
    def h(t, x, y, z):
        return [[x**2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]

    t, x, y, z = (unknown(axis) for axis in ("t", "x", "y", "z"))
    event = (t, x, y, z)
    curvature = linear.linear_curvature(h, event)
    bar = linear.trace_reversed(h, event)
    with given({premise}):
        box = partial(partial(bar[2][2], x), x)
        show(2 * curvature.einstein[2][2] + box == -1)
        linear.lorenz_wave_operator(h, event)
    return True
""")
    [problem] = result.problems
    assert (
        problem.message
        == "the wave form requires the Lorenz condition and its first derivatives to vanish"
    )


@pytest.mark.library_program("cosmos/einstein_equations")
def test_curvature_replays_second_slopes_of_a_metric_field() -> None:
    result = check("""
gravity = use("einstein_equations")

@theorem
def warped_plane_curvature():
    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    x = event[1]
    F = field("F", of=[x], order=2)

    def metric(t, x, y, z):
        return [[-1, 0, 0, 0], [0, 1, 0, 0], [0, 0, F(x)**2, 0], [0, 0, 0, 1]]

    with given(F(x) > 0):
        curvature = gravity.Curvature(metric, event)
        return show(curvature.riemann[1][2][1][2] == -F(x)*partial(partial(F(x), x), x))
""")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    assert not certificates.check(book.data()).problems


@pytest.mark.library_program("cosmos/linear_gravity")
def test_brinkmanns_exact_wave_is_plus_polarized_at_first_order(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "brinkmanns_exact_wave_is_plus_polarized_at_first_order"
        )
        >= 16
    )


@pytest.mark.library_program("cosmos/linear_gravity")
def test_plus_polarization_stretches_and_squeezes_a_ring(
    linear_gravity_proofs: dict[str, Any],
) -> None:
    assert (
        linear_gravity_components(
            linear_gravity_proofs, "a_plus_wave_stretches_and_squeezes_a_ring"
        )
        >= 9
    )
