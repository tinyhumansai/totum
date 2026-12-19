"""Transport by particles that move between collisions.

The relaxation-time Boltzmann equation describes how collisions drive a
distribution towards local equilibrium. The dilute hard-sphere coefficients
use the binary collision operator, whose viscosity and thermal conductivity
require different relaxation times.
"""

from fractions import Fraction as _Fraction

use("sources")

_streaming = unknown("streaming", "s^-1")
_population, _equilibrium = unknown("population"), unknown("equilibrium")
_time = unknown("time", "s")


def _positive_relaxation_time(streaming, population, equilibrium, time):
    """The relaxation time is positive."""
    return time > 0


@law(
    when=_positive_relaxation_time,
    over=(_streaming, _population, _equilibrium, _time),
    source="Bhatnagar, Gross and Krook (1954), https://doi.org/10.1103/PhysRev.94.511",
)
def boltzmann_relaxation(streaming, population, equilibrium, time):
    """Along phase-space trajectories, collisions relax f towards f_eq at rate 1/time.

    Supply the full streaming derivative, including time, position and force
    terms. Use a positive relaxation time independent of velocity when taking
    moments. Population and equilibrium are dimensionless after dividing by the
    same fixed scale, as is any signed moment passed here. In a gas, the target
    must match the moments conserved by the collisions. For carriers scattering
    from a stationary lattice, the carrier momentum can relax.
    """
    return time * streaming == equilibrium - population


_first_time, _second_time = unknown("first time", "s"), unknown("second time", "s")
_first_rate, _second_rate = unknown("first rate", "s^-1"), unknown("second rate", "s^-1")


def _independent_times(first, second, combined):
    """The two independent channels and their combination have positive relaxation times."""
    return first > 0, second > 0, combined > 0


@law(
    when=_independent_times,
    over=(_first_time, _second_time, _time),
    context=(_first_rate, _second_rate),
    from_=[
        (boltzmann_relaxation, (_first_rate, 1, 0, _first_time)),
        (boltzmann_relaxation, (_second_rate, 1, 0, _second_time)),
        (boltzmann_relaxation, (_first_rate + _second_rate, 1, 0, _time)),
    ],
    example=[
        _first_time == quantity("2 s"),
        _second_time == quantity("3 s"),
        _time == quantity("1.2 s"),
        _first_rate == quantity("-0.5 s^-1"),
        _second_rate == -quantity("1 s^-1") / 3,
    ],
)
def matthiessen(first, second, combined):
    """Independent scattering channels relaxing the same mode add their inverse times.

    The Boltzmann premises evaluate the two collision operators on a unit
    departure from their common equilibrium. Independence lets those operators
    be added. At fixed carrier mass and density this also adds Drude resistivities.
    """
    return combined * (first + second) == first * second


_sigma = unknown("L11", "S/m")
_electric_cross = unknown("L12", "A/m")
_thermal_cross = unknown("L21", "A/m")
_temperature = unknown("temperature", "K")
_seebeck = unknown("Seebeck coefficient", "V/K")
_peltier = unknown("Peltier coefficient", "V")
_thermoelectric = (_sigma, _electric_cross, _thermal_cross, _temperature, _seebeck, _peltier)


def _linear_response(conductivity, electric_cross, thermal_cross, temperature, seebeck, peltier):
    """In linear response at zero magnetic field, conductivity and temperature are positive."""
    return conductivity > 0, temperature > 0


_ONSAGER = (
    "A. Georges, Notes on Thermodynamics of Thermoelectricity (2013), "
    "https://www.college-de-france.fr/media/antoine-georges/"
    "UPL8893859127406534291_notes_27mars2013_AGeorges_Thermodynamics.pdf"
)


@law(when=_linear_response, over=_thermoelectric, source=_ONSAGER)
def thermoelectric_reciprocity(
    conductivity, electric_cross, thermal_cross, temperature, seebeck, peltier
):
    """The electric and thermal cross responses agree at zero magnetic field.

    The currents are electric current and heat current. The forces are E and
    -grad(T)/T; these choices give L12 and L21 the same units.
    """
    return electric_cross == thermal_cross


@law(when=_linear_response, over=_thermoelectric, source=_ONSAGER)
def seebeck_effect(conductivity, electric_cross, thermal_cross, temperature, seebeck, peltier):
    """With the circuit open, the induced electric field is S times the temperature gradient.

    Setting the electric current L11 E - L12 grad(T)/T to zero gives this
    relation, with S = -dV/dT.
    """
    return conductivity * seebeck * temperature == electric_cross


@law(when=_linear_response, over=_thermoelectric, source=_ONSAGER)
def peltier_effect(conductivity, electric_cross, thermal_cross, temperature, seebeck, peltier):
    """With no temperature gradient, heat current is the Peltier coefficient times electric current.

    The two currents are L21 E and L11 E, respectively. The sign gives the
    direction of the heat flow for a positive current.
    """
    return conductivity * peltier == thermal_cross


@law(
    when=_linear_response,
    over=_thermoelectric,
    from_=[thermoelectric_reciprocity, seebeck_effect, peltier_effect],
    example=[
        _sigma == quantity("2 S/m"),
        _electric_cross == quantity("-0.01 A/m"),
        _thermal_cross == quantity("-0.01 A/m"),
        _temperature == quantity("250 K"),
        _seebeck == quantity("-20 uV/K"),
        _peltier == quantity("-5 mV"),
    ],
)
def kelvin_relation(conductivity, electric_cross, thermal_cross, temperature, seebeck, peltier):
    """The Peltier coefficient equals absolute temperature times the Seebeck coefficient."""
    return peltier == temperature * seebeck


_constants = use("constants")
_k = _constants.boltzmann
_d = unknown("diameter", "m")
_n = unknown("number density", "m^-3")
_m = unknown("molecular mass", "kg")
_thermal_momentum = unknown("thermal momentum", "kg m/s")
_eta = unknown("shear viscosity", "Pa s")
_kappa = unknown("thermal conductivity", "W m^-1 K^-1")
_GAS_SCOPE = exact("3/1000")


_path = unknown("mean free path", "m")
_area = unknown("cross section", "m^2")
_speed = unknown("mean speed", "m/s")
_relative = unknown("mean relative speed", "m/s")
_encounters = unknown("encounter rate", "s^-1")
_flights = (_path, _n, _area, _speed, _relative)


def _dilute_flights(path, density, area, speed, relative):
    """Density, cross section and mean speeds are positive, with n^2 area^3 below 0.00028."""
    return (
        density > 0,
        area > 0,
        speed > 0,
        relative > 0,
        density**2 * area**3 < exact("0.00028"),
    )


@law(
    when=_dilute_flights,
    over=(_encounters, _n, _area, _speed, _relative),
    source="Chapman and Cowling, The Mathematical Theory of Non-Uniform Gases, mean free path",
    agreement=True,
)
def hard_sphere_encounters(rate, density, area, speed, relative):
    """Per particle, the encounter rate is mean relative speed times cross section times density.

    Use the mean relative speed of two independently sampled particles. For a
    hard sphere of diameter d, the collision cross section is pi d^2.
    """
    return rate, density * area * relative


def _dilute_encounters(path, density, area, speed, relative, rate):
    """Density, cross section and mean speeds are positive, with n^2 area^3 below 0.00028."""
    return _dilute_flights(path, density, area, speed, relative)


@law(
    when=_dilute_encounters,
    over=(*_flights, _encounters),
    source="Distance per collision is distance per particle divided by its collision count",
    agreement=True,
)
def distance_between_encounters(path, density, area, speed, relative, rate):
    """Mean free path times the rate of encounters gives the mean distance per unit time."""
    return path * rate, speed


@law(
    when=_dilute_flights,
    over=_flights,
    context=(_encounters,),
    from_=[
        (hard_sphere_encounters, (_encounters, _n, _area, _speed, _relative)),
        (distance_between_encounters, (*_flights, _encounters)),
    ],
    example=[
        _path == quantity("500 m"),
        _n == quantity("0.001 m^-3"),
        _area == quantity("1 m^2"),
        _speed == quantity("1 m/s"),
        _relative == quantity("2 m/s"),
        _encounters == quantity("0.002 s^-1"),
    ],
    agreement=True,
)
def mean_free_path(path, density, area, speed, relative):
    """The mean path between collisions is mean speed divided by the encounter rate.

    In Maxwellian equilibrium, use a collision cross section of pi d^2 and
    a mean relative speed of sqrt(2) times the mean particle speed. This gives
    1 / (sqrt(2) pi n d^2). The cutoff in n^2 area^3 gives a solid volume
    fraction below 0.16 percent for hard spheres. Verification of the
    Maxwellian relative-speed integral waits on #321.
    """
    return path * density * area * relative, speed


def thermal_momentum(mass_, temperature):
    """Give sqrt(m k T / pi), the momentum scale in the hard-sphere coefficients."""
    if not mass_ > 0 * mass_ or not temperature > 0 * temperature:
        raise ChemError("thermal momentum needs positive mass and absolute temperature")
    return sqrt(mass_ * _k * temperature / pi)


def _dilute_coefficients(viscosity, conductivity, density, diameter, mass_, momentum):
    """Mass, thermal momentum, number density and diameter are positive, with n d^3 below 0.003."""
    return (
        mass_ > 0,
        momentum > 0,
        density > 0,
        diameter > 0,
        density * diameter**3 < _GAS_SCOPE,
    )


_gas = (_eta, _kappa, _n, _d, _m, _thermal_momentum)
_CHAPMAN_ENSKOG = (
    "Chapman and Cowling, The Mathematical Theory of Non-Uniform Gases, "
    "first Sonine approximation for hard spheres, "
    "https://farside.ph.utexas.edu/teaching/plasma/Plasma/node51.html"
)


@law(when=_dilute_coefficients, over=_gas, source=_CHAPMAN_ENSKOG, agreement=True)
def hard_sphere_viscosity(viscosity, conductivity, density, diameter, mass_, momentum):
    """The leading hard-sphere shear viscosity is 5 sqrt(m k T / pi) / (16 d^2).

    Use thermal_momentum(mass_, temperature) for the momentum scale. This is
    the first Sonine approximation for a classical, monatomic dilute gas with
    small gradients. A hard sphere has an energy-independent diameter.
    A certified derivation waits on the linearized binary collision integrals
    (#321). A single-time relaxation operator cannot give both
    hard-sphere coefficients.
    """
    return viscosity * diameter**2, exact("5/16") * momentum


@law(when=_dilute_coefficients, over=_gas, source=_CHAPMAN_ENSKOG, agreement=True)
def hard_sphere_thermal_conductivity(viscosity, conductivity, density, diameter, mass_, momentum):
    """The leading hard-sphere conductivity is 75 (k/m) sqrt(m k T / pi) / (64 d^2).

    Use thermal_momentum(mass_, temperature) for the momentum scale. This is
    the first Sonine approximation for a classical, monatomic dilute gas with
    small gradients. A certified derivation waits on the heat-current moment of
    the linearized binary collision operator (#321).
    """
    return conductivity * mass_ * diameter**2, exact("75/64") * _k * momentum


@law(
    when=_dilute_coefficients,
    over=_gas,
    from_=[hard_sphere_viscosity, hard_sphere_thermal_conductivity],
    example=[
        _eta == quantity("5 Pa s") / 16,
        _kappa == exact("75/64") * _k / quantity("1 m s"),
        _n == quantity("0.001 m^-3"),
        _d == quantity("1 m"),
        _m == quantity("1 kg"),
        _thermal_momentum == quantity("1 kg m/s"),
    ],
    agreement=True,
)
def eucken_factor(viscosity, conductivity, density, diameter, mass_, momentum):
    """Conductivity divided by viscosity and k/m is 15/4 in the first Sonine approximation.

    Equivalently the ratio to viscosity times the monatomic constant-volume
    specific heat 3 k/(2 m) is 5/2. With constant-pressure specific heat
    5 k/(2 m), this corresponds to Prandtl number 2/3. The ratio is exact for
    these two approximate hard-sphere coefficients.
    """
    return 4 * mass_ * conductivity, 15 * _k * viscosity


def _probability_vector(items):
    """Test a finite normalized probability vector with strictly positive exact entries."""
    return (
        isinstance(items, (list, tuple))
        and bool(items)
        and all(
            isinstance(value, (int, _Fraction)) and not isinstance(value, bool) and value > 0
            for value in items
        )
        and sum(items) == 1
    )


def _finite_equilibrium(population, equilibrium, time):
    """Equal-length normalized vectors have positive exact entries. Time is exact and positive."""
    return (
        _probability_vector(population)
        and _probability_vector(equilibrium)
        and len(population) == len(equilibrium)
        and isinstance(time, Quantity)
        and time.dimension == quantity("1 s").dimension
        and time.error == 0
        and time > 0 * time
    )


def entropy_production(population, equilibrium, time):
    """Give minus the time derivative of the relative H for fixed finite equilibrium."""
    if not _finite_equilibrium(population, equilibrium, time):
        raise ChemError("entropy production needs positive normalized probabilities and time")
    return (
        sum(
            (f - equal) * (log(f) - log(equal))
            for f, equal in zip(population, equilibrium, strict=True)
        )
        / time
    )


@law(when=_finite_equilibrium)
def finite_h_theorem(population, equilibrium, time):
    """Homogeneous relaxation of discrete velocities makes relative H nonincreasing.

    H is the sum of f_i log(f_i / f_eq_i), with equilibrium held fixed.
    Normalization cancels the terms without logarithms in dH/dt. The remaining
    terms each have sign given by the monotonicity of log, as proved below.
    The sign test uses the exact ordering of f and f_eq in each bin.
    For uniform equilibrium this is the usual H up to an additive constant.
    A single named derivation over every finite vector length waits on indexed
    logarithmic expressions in named laws (#321).
    """
    return all(
        boltzmann_relaxation((equal - f) / time, f, equal, time) and (equal - f) * (f - equal) <= 0
        for f, equal in zip(population, equilibrium, strict=True)
    )


@theorem
def each_discrete_velocity_contributes_nonpositive_relative_h_rate():
    """For every positive bin, relaxation and the log ordering give the sign of its H rate."""
    f, equal = unknown("f", above=0), unknown("f_eq", above=0)
    time, rate = unknown("tau", "s", above=0), unknown("rate", "s^-1")
    with given(boltzmann_relaxation(rate, f, equal, time)):
        with given(f > equal):
            if not (
                show(rate < 0)
                and show(log(f) > log(equal))
                and show(rate * (log(f) - log(equal)) < 0)
            ):
                return False
        with given(f < equal):
            if not (
                show(rate > 0)
                and show(log(f) < log(equal))
                and show(rate * (log(f) - log(equal)) < 0)
            ):
                return False
        with given(f == equal):
            return show(rate == 0)


_argon_mass = measured("39.948(1) Da", "nist-argon-atomic-weight")
# The face diagonal of the cubic crystal spans two nearest-neighbour intervals.
# At 4.2 K the X-ray lattice constant gives this geometrical diameter proxy.
_argon_diameter = measured(
    "531.18(5) pm", "barrett-meyer-1964", temperature=quantity("4.2 K")
) / sqrt(2)
# Table III, argon/helium capillary ratio on the helium reference scale at zero density.
_viscosity_temperature = quantity("298.15 K")
_argon_viscosity = measured(
    "22.570(16) uPa s", "may-berg-moldover-2007", temperature=_viscosity_temperature
)
# Table 4, transient hot-wire data extrapolated to zero density from 0 to 7 mol/L.
_conductivity_temperature = quantity("300.65 K")
_argon_conductivity = measured(
    "0.017836(179) W m^-1 K^-1", "nieto-de-castro-roder-1981", temperature=_conductivity_temperature
)


@theorem
def the_hard_sphere_argon_model_underpredicts_both_measurements():
    """The model gives 8.50% too little viscosity and 9.25% too little heat conduction.

    Compare a capillary viscosity at 298.15 K and a hot-wire conductivity at
    300.65 K, each extrapolated to zero density. Neither measurement uses
    this hard-sphere formula or its diameter. The conductivity uncertainty
    uses the paper's 1% instrument accuracy, larger than the fit uncertainty.
    The diameter is the solid nearest-neighbour spacing at 4.2 K, a proxy
    for the gas scattering diameter. The discrepancy includes that choice.
    """
    momentum_298 = thermal_momentum(_argon_mass, _viscosity_temperature)
    momentum_300 = thermal_momentum(_argon_mass, _conductivity_temperature)
    viscosity = exact("5/16") * momentum_298 / _argon_diameter**2
    conductivity = exact("75/64") * _k * momentum_300 / (_argon_mass * _argon_diameter**2)
    # The leading model coefficients are independent of density. Use a dilute
    # reference density for the range test and compare the same values to the
    # experimental intercepts at zero density.
    gas = quantity("1e25 m^-3"), _argon_diameter, _argon_mass
    return (
        hard_sphere_viscosity(viscosity, conductivity, *gas, momentum_298)
        and hard_sphere_thermal_conductivity(viscosity, conductivity, *gas, momentum_300)
        and exact("-0.088") < viscosity / _argon_viscosity - 1 < exact("-0.082")
        and exact("-0.123") < conductivity / _argon_conductivity - 1 < exact("-0.063")
    )


@theorem
def dilute_hard_spheres_obey_the_coefficients_and_dense_ones_are_refused():
    """At small packing fraction the checked coefficients give the same Eucken factor."""
    case = (
        quantity("5 Pa s") / 16,
        exact("75/64") * _k / quantity("1 m s"),
        quantity("0.001 m^-3"),
        quantity("1 m"),
        quantity("1 kg"),
        quantity("1 kg m/s"),
    )
    dense = (*case[:2], quantity("0.01 m^-3"), *case[3:])
    laws = [hard_sphere_viscosity, hard_sphere_thermal_conductivity, eucken_factor]
    return all(check(*case) and not check.applies(*dense) for check in laws)


@theorem
def the_mean_free_path_uses_the_relative_speed_and_refuses_dense_gas():
    """A rate of 0.002 per second and speed 1 m/s give 500 m between collisions."""
    path, rate = quantity("500 m"), quantity("0.002 s^-1")
    area = quantity("1 m^2")
    speed, relative = quantity("1 m/s"), quantity("2 m/s")
    case = quantity("0.001 m^-3"), area, speed, relative
    dense = quantity("0.1 m^-3"), area, speed, relative
    return (
        hard_sphere_encounters(rate, *case)
        and distance_between_encounters(path, *case, rate)
        and mean_free_path(path, *case)
        and not hard_sphere_encounters.applies(rate, *dense)
        and not distance_between_encounters.applies(path, *dense, rate)
        and not mean_free_path.applies(path, *dense)
    )


@theorem
def independent_relaxation_rates_add():
    """Channels with times of 2 s and 3 s relax together in 1.2 s."""
    first, second, joined = quantity("2 s"), quantity("3 s"), quantity("1.2 s")
    return (
        boltzmann_relaxation(-quantity("1 s^-1") / 2, 1, 0, first)
        and not boltzmann_relaxation.applies(quantity("0 s^-1"), 1, 0, -first)
        and matthiessen(first, second, joined)
        and not matthiessen.applies(first, second, -joined)
    )


@theorem
def a_negative_thermopower_carries_heat_against_positive_current():
    """At 250 K, a thermopower of -20 microvolts/K gives -5 millivolts of heat per charge."""
    case = (
        quantity("2 S/m"),
        quantity("-0.01 A/m"),
        quantity("-0.01 A/m"),
        quantity("250 K"),
        quantity("-20 uV/K"),
        quantity("-5 mV"),
    )
    cold = (*case[:3], quantity("0 K"), *case[4:])
    laws = [thermoelectric_reciprocity, seebeck_effect, peltier_effect, kelvin_relation]
    return all(check(*case) and not check.applies(*cold) for check in laws)


@theorem
def a_three_velocity_population_relaxes_without_increasing_h():
    """The rate is zero at equilibrium, and negative away from equilibrium."""
    population = (exact("1/6"), exact("1/3"), exact("1/2"))
    equilibrium = (exact("1/3"),) * 3
    time = quantity("2 s")
    return (
        finite_h_theorem(population, equilibrium, time)
        and entropy_production(population, equilibrium, time) > quantity("0 s^-1")
        and entropy_production(equilibrium, equilibrium, time) == quantity("0 s^-1")
        and not finite_h_theorem.applies((0, 0, 1), equilibrium, time)
    )
