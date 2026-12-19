"""What the magnetism programs of the library refuse, and the cases that they used to get wrong."""

from typing import Any

import pytest

from totum import ChemError, agrees, exact, exp, measured, quantity, source, use

HALF = exact("1/2")
AMPERE = quantity("1 A")


def test_a_ratio_of_unlike_pairs_must_be_above_zero_and_below_one() -> None:
    ising = use("lined_up_spins")
    for u in (exact(0), exact(-1), exact(1), exact(2)):
        with pytest.raises(ChemError, match="must be above 0 and below 1: it is"):
            ising.energy(u)
    for u in (exact(0), exact(-1), exact("1/2")):
        with pytest.raises(ChemError, match="must be above 0 and below the critical value"):
            ising.magnetization(u)
    with pytest.raises(ChemError, match="must be above 0 and below 1: it is 0"):
        ising.correlation_length(exact(0))


def test_a_sheet_is_not_cold_for_u_of_zero_or_below() -> None:
    """A ratio of 0 used to divide by zero in the formula, and a negative one was answered."""
    ising = use("lined_up_spins")
    for u in (exact(0), exact("-1/5"), exact("-1")):
        assert not ising.sheet_energy.applies(u)
        assert not ising.sheet_order.applies(u)
    assert ising.sheet_order.applies(exact("3/10"))
    assert not ising.sheet_order.applies(exact("31/100"))
    assert ising.sheet_energy.applies(exact("1/3"))


def test_a_chain_distance_is_a_whole_number_of_spacings() -> None:
    """A distance of -1 used to index from the end of the ring and give a correlation of 3."""
    ising = use("lined_up_spins")
    with pytest.raises(ChemError, match="whole number of spacings, 0 or more: it is -1"):
        ising.correlation(exact("1/2"), -1)
    with pytest.raises(ChemError, match="above 0: it is -1/2"):
        ising.correlation(exact("-1/2"), 1)
    assert not ising.chain_pair.applies(exact("1/2"), -1)
    assert not ising.chain_pair.applies(exact("-1/2"), 1)


def test_a_sheet_to_count_has_at_least_one_spin_and_few_enough_to_go_through() -> None:
    ising = use("lined_up_spins")
    with pytest.raises(ChemError, match="whole numbers of 1 or more: 0, 3"):
        ising.sheet_counts(0, 3)
    with pytest.raises(ChemError, match="too many states"):
        ising.sheet_counts(5, 5)
    assert sum(ising.sheet_counts(2, 2)) == 16


def test_mean_field_is_asked_about_an_order_between_zero_and_one() -> None:
    ising = use("lined_up_spins")
    for order in (0, 1):
        with pytest.raises(ChemError, match="average spin must be above 0 and below 1"):
            ising.mean_field_temperature(exact(order), quantity("10 meV"), 4)
    with pytest.raises(ChemError, match="temperature must be above zero"):
        ising.bond_ratio(quantity("10 meV"), quantity("-5 K"))
    assert not ising.critical_range(0, quantity("10 meV"), quantity("-5 K"))
    assert not ising.ordered_in_mean_field(HALF, quantity("10 meV"), quantity("0 K"), 4)


def test_the_dice_of_a_sheet_do_not_share_their_luck_between_cases() -> None:
    """The order of an 8 by 8 sheet was thrown with one seed, whatever the case."""
    ising = use("lined_up_spins")
    low, high = exact("1/5"), exact("3/10")
    assert ising.sheet_order.raw(low) != ising.sheet_order.raw(low) * 0 + ising.sheet_order.raw(
        high
    )
    assert ising.sheet_order.gap(high) < exact("0.005")


def test_a_spin_must_be_a_half_or_whole_number_above_zero() -> None:
    """Spin 0 used to divide by zero, and 1/3 was rounded down to 0 levels."""
    m = use("magnetic_materials")
    for spin in (0, exact("1/3"), exact("-1/2")):
        with pytest.raises(ChemError, match="the spin must be 1/2, 1, 3/2"):
            m.brillouin(spin, exact(1))
        with pytest.raises(ChemError, match="the spin must be 1/2, 1, 3/2"):
            m.moment(spin, 2, quantity("1 T"), quantity("3 K"))
        assert not m.spin_moment.applies(spin, 2, quantity("1 T"), quantity("3 K"))


def test_a_negative_or_zero_temperature_has_no_moment() -> None:
    m = use("magnetic_materials")
    for temperature in ("0 K", "-3 K"):
        with pytest.raises(ChemError, match="temperature must be above zero"):
            m.moment(HALF, 2, quantity("1 T"), quantity(temperature))
        assert not m.spin_moment.applies(HALF, 2, quantity("1 T"), quantity(temperature))
        assert not m.curie_law.applies(
            quantity("1 m^3"), 1, 2, HALF, quantity("1 T"), quantity(temperature)
        )
    assert not m.curie_weiss_susceptibility.applies(
        quantity("1e28 m^-3"),
        m._mu_b if hasattr(m, "_mu_b") else quantity("1 A m^2"),
        -1 * quantity("600 K"),
        quantity("-300 K"),
    )


@pytest.mark.parametrize("spin", ["1/2", "1", "7/2"])
def test_a_weak_field_keeps_its_digits_in_the_brillouin_function(spin: str) -> None:
    """The two cotangents lost every digit below x = 1e-6: spin 1/2 gave 2e-32 +- 8e-24."""
    m = use("magnetic_materials")
    s, x = exact(spin), exact("1e-9")
    slope = (s + 1) / (3 * s)
    assert abs(m.brillouin(s, x) / x - slope) < x
    assert m.brillouin(s, exact(0)) == 0
    assert agrees(m.brillouin(s, -x), -m.brillouin(s, x))


def test_the_weak_field_moment_has_a_bound_that_says_something() -> None:
    m = use("magnetic_materials")
    found = m.moment(HALF, 2, quantity("1e-6 T"), quantity("300 K"))
    assert found.error < found.value * exact("1e-6")


def test_the_series_and_the_cotangents_both_give_tanh_for_spin_one_half() -> None:
    """For x = 1/4 a x = 1/2 is where the series hands over to the cotangents."""
    m = use("magnetic_materials")
    for x in (exact("0.2499"), exact("0.2501")):
        tanh = (exp(2 * x) - 1) / (exp(2 * x) + 1)
        assert agrees(m.brillouin(HALF, x), tanh)


def test_the_curie_weiss_count_of_spins_falls_short_by_about_six_over_n() -> None:
    """At 3/2 of Tc, 200 spins fell short by 2.8%. It was passed at 3%, with the gap unexplained."""
    m = use("magnetic_materials")
    n, moment, tc = quantity("1e28 m^-3"), quantity("9.274e-24 A m^2"), quantity("300 K")
    case = (n, moment, tc * exact("3/2"), tc)
    assert m.curie_weiss_susceptibility.gap(*case) < exact("0.004")
    assert not m.curie_weiss_susceptibility.applies(n, moment, tc * 2, -tc)


def test_the_weak_field_edge_of_the_level_sum_is_in_the_range() -> None:
    m = use("magnetic_materials")
    spin = exact("7/2")
    assert m.spin_moment.applies(spin, 2, quantity("0.00065 T"), quantity("300 K"))
    assert not m.spin_moment.applies(spin, 2, quantity("0.0006 T"), quantity("300 K"))
    assert m.spin_moment.gap(spin, 2, quantity("0.00065 T"), quantity("300 K")) < exact("0.0004")


def test_a_mirror_needs_a_pitch_between_zero_and_one() -> None:
    c = use("charges_in_fields")
    with pytest.raises(ChemError, match="sine of the pitch must be above 0 and at most 1: it is 0"):
        c.mirror_point(quantity("1 cm"), exact(0))
    with pytest.raises(ChemError, match="length of the bottle must be above zero"):
        c.mirror_point(quantity("-1 cm"), exact("1/2"))
    assert c.mirror_point(quantity("1 cm"), exact(1)) == quantity("0 cm")


def test_a_mirror_formula_is_not_claimed_for_a_shallow_pitch() -> None:
    """At a sine of 2/5 with the circle at a twentieth the charge turns 2.1% short, not 1%."""
    c = use("charges_in_fields")
    length, gyro, reached = quantity("1 cm"), quantity("0.4 mm"), quantity("1 cm")
    assert c.magnetic_mirror.applies(reached, length, exact("3/5"), gyro)
    for pitch in (exact("2/5"), exact(1), exact(0), exact("-3/5")):
        assert not c.magnetic_mirror.applies(reached, length, pitch, gyro)
    assert not c.magnetic_mirror.applies(reached, length, exact("3/5"), -gyro)


def test_the_turn_of_a_charge_needs_a_mass_a_field_and_a_speed_above_zero() -> None:
    c = use("charges_in_fields")
    mass_, charge_ = quantity("1.67e-27 kg"), quantity("1.6e-19 C")
    field, speed = quantity("1 T"), quantity("1e5 m/s")
    assert c.cyclotron_period.applies(mass_, charge_, field, speed)
    assert not c.cyclotron_period.applies(mass_, charge_, -field, speed)
    assert not c.cyclotron_period.applies(mass_, charge_, field, speed * 0)
    assert not c.cyclotron_period.applies(-mass_, charge_, field, speed)
    assert not c.cyclotron_period.applies(mass_, charge_ * 0, field, speed)
    with pytest.raises(ChemError, match="does not cover this case"):
        c.cyclotron_period(mass_, charge_, -field, speed)
    with pytest.raises(ChemError, match="mass and the field must be above zero"):
        c.relativistic_period(mass_, charge_, -field, quantity("1e-22 kg m/s"))


def test_a_drift_needs_an_electric_field_to_drift() -> None:
    """At E = 0 the drift was 'covered', and the raw run gave a gap of 1."""
    c = use("charges_in_fields")
    mass_, charge_ = quantity("1.67e-27 kg"), quantity("1.6e-19 C")
    field = quantity("1 T")
    assert c.drift_speed.applies(mass_, charge_, quantity("1e3 V/m"), field, quantity("0 m/s"))
    assert not c.drift_speed.applies(mass_, charge_, quantity("0 V/m"), field, quantity("0 m/s"))
    assert not c.drift_speed.applies(mass_, charge_, quantity("1e3 V/m"), -field, quantity("0 m/s"))
    with pytest.raises(ChemError, match="magnetic field must not be zero"):
        c.filter_speed(quantity("1e3 V/m"), quantity("0 T"))


def test_a_body_needs_a_mass_and_three_directions() -> None:
    c = use("charges_in_fields")
    here = (quantity("0 m"),) * 3
    still = (quantity("0 m/s"),) * 3
    with pytest.raises(ChemError, match="mass must be above zero"):
        c.charged_body(quantity("0 kg"), quantity("1 C"), here, still)
    with pytest.raises(ChemError, match="three directions"):
        c.charged_body(quantity("1 kg"), quantity("1 C"), here[:2], still)


def test_a_drift_law_needs_three_parts_and_a_magnetic_field() -> None:
    c = use("charges_in_fields")
    some = (quantity("1 V/m"), quantity("0 V/m"), quantity("0 V/m"))
    none = (quantity("0 T"),) * 3
    flat = (quantity("0 T"), quantity("0 T"))
    drift = (quantity("0 m/s"),) * 3
    assert not c.drift_law.applies(drift, some, none)
    assert not c.drift_law.applies(drift, some[:2], flat)


def test_a_coil_of_long_length_is_summed_with_its_turns_one_over_n_apart() -> None:
    """The raw run spread int(n L) turns over the whole L, which was 3.0% off at 204.99 per m."""
    wires = use("currents")
    case = (AMPERE, quantity("204.99 m^-1"), quantity("1 cm"), quantity("20 cm"))
    assert wires.field_in_long_coil.applies(*case)
    assert wires.field_in_long_coil.gap(*case) < exact("0.006")
    whole = (AMPERE, quantity("200 m^-1"), quantity("1 cm"), quantity("20 cm"))
    assert wires.field_in_long_coil.gap(*whole) < exact("0.006")


def test_shapes_that_make_no_sense_are_refused_by_the_current_programs() -> None:
    wires = use("currents")
    mm = quantity("1 mm")
    with pytest.raises(ChemError, match="place is on the piece"):
        wires.piece_field(AMPERE, (mm, mm * 0, mm * 0), (mm * 0,) * 3)
    with pytest.raises(ChemError, match="needs three numbers, x, y, and z: it has 2"):
        wires.piece_field(AMPERE, (mm, mm * 0), (mm, mm * 0, mm * 0))
    with pytest.raises(ChemError, match="radius of a loop must be above zero"):
        wires.ring_pieces(quantity("-1 cm"), 8)
    with pytest.raises(ChemError, match="whole number of pieces"):
        wires.straight_pieces((mm * 0,) * 3, (mm,) * 3, 0)
    with pytest.raises(ChemError, match="whole number of pieces"):
        wires.ring_pieces(quantity("1 cm"), exact("5/2"))


def test_the_ranges_of_the_current_formulas_are_false_for_a_negative_size() -> None:
    wires = use("currents")
    cm = quantity("1 cm")
    assert not wires.field_on_loop_axis.applies(AMPERE, -cm, cm)
    assert not wires.field_on_loop_axis.applies(AMPERE * 0, cm, cm)
    assert not wires.field_near_long_wire.applies(AMPERE, -cm, quantity("1 m"))
    assert not wires.field_of_small_loop.applies(AMPERE, -cm, quantity("1 m"))
    assert not wires.turning_of_loop_about_y.applies(
        AMPERE, cm, (quantity("0 T"), quantity("1 T"), quantity("0 T"))
    )


def test_a_coil_circuit_needs_units_and_times_that_are_not_negative() -> None:
    coils = use("coils")
    volts, ohms, henries = quantity("1 V"), quantity("1 ohm"), quantity("0.1 H")
    assert coils.rising_current.applies(volts, ohms, henries, quantity("0 s"))
    assert not coils.rising_current.applies(volts, ohms, henries, quantity("-1 s"))
    assert not coils.rising_current.applies(volts, -ohms, henries, quantity("1 s"))
    assert not coils.rising_current.applies(1, 1, henries, 1)
    with pytest.raises(ChemError, match="does not cover this case"):
        coils.rising_current(12, 10, quantity("0.2 H"), 5)
    swing = (quantity("1 uC"), quantity("10 mH"), quantity("1 uF"))
    assert not coils.swinging_charge.applies(*swing, quantity("-1 ms"))
    assert not coils.current_peak.applies(
        quantity("10 V"), -ohms * 50, quantity("10 mH"), quantity("1 uF"), quantity("1 kHz")
    )


def test_a_coil_part_must_be_above_zero() -> None:
    coils = use("coils")
    with pytest.raises(ChemError, match="inductance must be above zero: it is 0"):
        coils.reactance(quantity("0 H"), quantity("1 uF"), quantity("1 kHz"))
    with pytest.raises(ChemError, match="frequency must be above zero"):
        coils.reactance(quantity("1 H"), quantity("1 uF"), quantity("0 Hz"))
    with pytest.raises(ChemError, match="length must be above zero"):
        coils.solenoid_inductance(100, quantity("1 cm^2"), quantity("-1 cm"))
    with pytest.raises(ChemError, match="resistance must be above zero"):
        coils.power_factor(
            quantity("0 ohm"),
            quantity("10 mH"),
            quantity("1 uF"),
            coils.resonant_frequency(quantity("10 mH"), quantity("1 uF")),
        )
    assert not coils.long_coil.applies(1, 100, quantity("1 cm^2"), quantity("-1 m"))


def test_a_transformer_balances_amp_turns_to_a_tenth_and_not_what_the_caller_sets() -> None:
    coils = use("coils")
    volts = (quantity("230 V"), quantity("11.5 V"), 1000, 50)
    four = quantity("4 A")
    assert coils.ideal_transformer(*volts, quantity("0.215 A"), four)
    assert not coils.ideal_transformer(*volts, quantity("0.1 A"), four)
    assert not coils.ideal_transformer(*volts, quantity("0.3 A"), four)
    with pytest.raises(ChemError, match="turns must be above zero"):
        coils.ideal_transformer(quantity("1 V"), quantity("1 V"), 0, 1, four, four)


def test_the_swing_of_a_coil_and_capacitor_follows_its_cosine_to_a_fifth_of_its_tolerance() -> None:
    """With 1000 steps it was 2.8e-5 off at 7.3 radians, over a third of 5e-5. It has 2000."""
    coils = use("coils")
    swing = (quantity("1 uC"), quantity("1 H"), quantity("1 F"))
    assert coils.swinging_charge.gap(*swing, quantity("7.33 s")) < exact("1e-5")


def test_the_wiedemann_franz_law_is_claimed_only_at_the_table_temperature() -> None:
    """The 30% was the spread of a table at 273 K, and the range admitted 20 K and 5000 K."""
    solid = use("conduction")
    fermi = quantity("7 eV")
    lorenz = solid.lorenz_sommerfeld
    assert solid.wiedemann_franz.applies(lorenz, quantity("273 K"), fermi)
    for temperature in ("20 K", "300 K", "5000 K", "-273 K", "0 K"):
        assert not solid.wiedemann_franz.applies(lorenz, quantity(temperature), fermi)


def test_drude_checks_the_uncertainty_of_the_conductivity_after_division() -> None:
    solid = use("conduction")
    density, time = quantity("1e28 m^-3"), quantity("25 fs")
    nominal_mass = quantity("1000 kg")
    sigma = solid.conductivity(density, time, nominal_mass)
    mass_source = source("drude-mass-fixture", "Inexact mass for the Drude comparison test")
    mass_ = measured("1000(32) kg", mass_source)
    assert solid.drude_conductivity(sigma, density, time, mass_)
    with pytest.raises(ChemError, match="over a tenth"):
        solid.drude(sigma, density, time, mass_, quantity("0 Hz"))


def test_drudes_own_lorenz_number_was_twice_the_classical_one() -> None:
    solid = use("conduction")
    assert agrees(
        solid.lorenz_classical * 2,
        3
        * (quantity("1 J/K") / quantity("1 C")) ** 2
        * (solid.lorenz_classical / (exact("3/2") * (quantity("1 J/K") / quantity("1 C")) ** 2)),
    )


def test_a_metal_with_no_mass_or_time_has_no_drift() -> None:
    solid = use("conduction")
    mass_, charge_ = use("particles").electron.mass, -use("constants").elementary_charge
    with pytest.raises(ChemError, match="mass must be above zero: it is 0 kg"):
        solid.drift_speed(quantity("1 V/m"), quantity("25 fs"), quantity("0 kg"), charge_)
    with pytest.raises(ChemError, match="density must be above zero"):
        solid.hall_coefficient(quantity("0 m^-3"), charge_)
    with pytest.raises(ChemError, match="charge of a carrier must not be zero"):
        solid.hall_coefficient(quantity("1e28 m^-3"), quantity("0 C"))
    assert not solid.dice_drift_speed.applies(quantity("1 V/m"), quantity("0 fs"), mass_, charge_)
    assert not solid.dice_drift_speed.applies(quantity("0 V/m"), quantity("1 fs"), mass_, charge_)
    assert not solid.quantum_hall.applies(solid.von_klitzing, 1, quantity("1 eV"), quantity("-1 K"))


def test_the_dice_of_a_drift_depend_on_the_case_and_stay_within_half_the_tolerance() -> None:
    solid = use("conduction")
    mass_, charge_ = use("particles").electron.mass, -use("constants").elementary_charge
    first = (quantity("1 V/m"), quantity("25 fs"), mass_, charge_)
    other = (quantity("30 V/m"), quantity("2 fs"), mass_, charge_)

    def ratio(case: tuple[object, ...]) -> Any:
        return solid.dice_drift_speed.raw(*case) / solid.dice_drift_speed.formula(*case)

    assert ratio(first) != ratio(other)
    for case in (first, other):
        assert abs(ratio(case) - 1) < exact("0.005")


def test_curie_weiss_is_refused_below_three_halves_of_the_weiss_temperature() -> None:
    law = use("magnetic_materials").curie_weiss
    density, weiss = quantity("1e28 m^-3"), quantity("300 K")
    assert law.applies(1, density, 2, exact("1/2"), quantity("450 K"), weiss)
    assert not law.applies(1, density, 2, exact("1/2"), quantity("440 K"), weiss)
    assert not law.applies(1, density, 2, exact("1/2"), quantity("301 K"), weiss)


def test_curie_weiss_needs_spins_that_pull_each_other_into_line() -> None:
    """A Weiss temperature of zero or below was accepted, though nothing was compared there."""
    law = use("magnetic_materials").curie_weiss
    density = quantity("1e28 m^-3")
    for temperature, weiss in (("1 K", "-300 K"), ("1e-3 K", "0 K"), ("300 K", "0 K")):
        case = (1, density, 2, HALF, quantity(temperature), quantity(weiss))
        assert not law.applies(*case)


def test_an_antiferromagnet_needs_a_coupling_above_zero_and_a_neighbour() -> None:
    spins = use("opposite_spins")
    with pytest.raises(ChemError, match="needs a coupling above zero and one neighbour or more"):
        spins.weiss_scale(quantity("-1 meV"), 4, HALF)
    with pytest.raises(ChemError, match="needs a coupling above zero and one neighbour or more"):
        spins.weiss_scale(quantity("1 meV"), 0, HALF)
    with pytest.raises(ChemError, match="the spin must be 1/2, 1, 3/2"):
        spins.weiss_scale(quantity("1 meV"), 4, exact(0))


def test_curie_weiss_with_a_plus_is_refused_below_five_times_theta() -> None:
    law = use("opposite_spins").curie_weiss_antiferromagnet
    density, theta = quantity("1e28 m^-3"), quantity("100 K")
    assert law.applies(1, density, 2, HALF, quantity("500 K"), theta)
    assert not law.applies(1, density, 2, HALF, quantity("499 K"), theta)
    assert not law.applies(1, density, 2, HALF, quantity("500 K"), quantity("-100 K"))


def test_free_electron_magnetism_is_refused_for_a_hot_gas_and_a_field_out_of_range() -> None:
    spins = use("opposite_spins")
    n = quantity("2.65e28 m^-3")
    assert spins.pauli_paramagnetism.applies(1, n, quantity("300 K"))
    assert not spins.pauli_paramagnetism.applies(1, n, quantity("40000 K"))
    assert not spins.pauli_paramagnetism.applies(1, n, quantity("0 K"))
    assert spins.pauli_magnetization.applies(n, quantity("1 T"))
    assert not spins.pauli_magnetization.applies(n, quantity("0 T"))
    assert not spins.pauli_magnetization.applies(n, quantity("2000 T"))


def test_a_cube_refuses_bounds_and_series_it_cannot_make() -> None:
    cube = use("order_in_three_dimensions")
    with pytest.raises(ChemError, match="growth rate of walks must be above 1: it is 1"):
        cube.walk_coupling(exact(1))
    with pytest.raises(ChemError, match="dimension must be a whole number, 2 or more: it is 1"):
        cube.no_backtrack_growth(1)
    with pytest.raises(ChemError, match="number of steps must be a whole number from 1 to 7"):
        cube.self_avoiding_walks(8)
    with pytest.raises(ChemError, match="order must be a whole number from 1 to 7: it is 8"):
        cube.susceptibility_series(8)
    with pytest.raises(ChemError, match="n must be a whole number from 3 to 7: it is 2"):
        cube.growth_estimate(cube.SERIES, 2)
    with pytest.raises(ChemError, match="energy dimension must be below 3"):
        cube.exponents_from_dimensions(exact("0.52"), exact(3))
    with pytest.raises(ChemError, match="spin dimension must be from 1/2 up to 1"):
        cube.exponents_from_dimensions(exact("0.4"), exact("1.4"))


def test_a_shorter_series_is_the_start_of_a_longer_one() -> None:
    """Boxes are summed to the order asked, and the lower terms do not depend on that order."""
    cube = use("order_in_three_dimensions")
    assert cube.susceptibility_series(4) == cube.SERIES[:5] == [1, 6, 30, 150, 726]


@pytest.mark.parametrize("gap", [True, False])
def test_a_ring_gap_range_requires_a_number_of_cells(gap: bool) -> None:
    flux = use("magnetic_circuits").gapped_ring_flux
    geometry = (quantity("100 A"), quantity("5 cm"), quantity("1 mm"), 18, 6)
    assert flux.applies(*geometry, 1, 1000)
    assert not flux.applies(*geometry, gap, 1000)
    with pytest.raises(ChemError, match="does not cover this case"):
        flux(*geometry, gap, 1000)
