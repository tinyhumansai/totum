"""How a metal carries current, heat, and a Hall voltage, from electrons that collide (Drude, 1900).

Free electrons are pushed by a field and stopped, now and then, by a collision. That alone gives
the resistance, the sideways Hall voltage that counts the carriers, and (with the quantum rule
for a crowd of fermions) the ratio of heat to current that Wiedemann and Franz found. In a thin
sheet of electrons at low temperature the Hall resistance does not grow smoothly with the field,
but climbs in steps of h / (n e^2), which von Klitzing found in 1980. A simple count of valence
electrons gets the sign of the Hall voltage wrong for some metals, such as beryllium and zinc.
"""

from bisect import bisect_right as _bisect
from zlib import crc32 as _crc

use("sources")

# The charge of an electron, the constants of Boltzmann and Planck,
# and the electron's mass.
_constants = use("constants")
_e, _k, _h = _constants.elementary_charge, _constants.boltzmann, _constants.planck
_hbar = _constants.reduced_planck
_electron = use("particles").electron.mass

# The quantum rule for a crowd of fermions, and the force of a
# magnetic field on a charge.
_identical = use("identical_particles")
_magnetism = use("magnetism")
_transport = use("transport")
_electron_gas = use("electron_gas")

# C. Kittel, Introduction to Solid State Physics, 5th ed. (1976), p. 178, via
# https://hyperphysics.gsu.edu/hbase/thermo/thercond.html
# G. B. Armen, Hall Effect Experiment, Univ. of Tennessee, 2007, table of values
# Janssen et al., Metrologia 49 (2012) 294, arXiv:1202.2985, section on the direct comparison

von_klitzing = _h / _e**2
"""The resistance quantum h / e^2. Each step of the Hall resistance is this over a whole number."""

lorenz_sommerfeld = pi**2 / 3 * (_k / _e) ** 2
"""The number that heat conduction over (electric conduction times temperature) comes to."""

lorenz_classical = exact("3/2") * (_k / _e) ** 2
"""What a classical gas of electrons gives. It is far too small. Drude himself printed twice this,
3 (k/e)^2 = 2.2e-8, by a slip of a factor of 2 in the time between collisions, and so seemed to
agree (Singh, arXiv:2403.19682)."""


def _above_zero(**parts):
    """Refuse a part that is not above zero, naming it: the mass must be above zero."""
    for name, value in parts.items():
        if not value > 0 * value:
            raise ChemError(f"the {name} must be above zero: it is {value}")


def drift_speed(field, time, mass_, charge_):
    """The average velocity along the field, when collisions come every `time` on average.

    A collision leaves an electron going in a random direction, so on average it starts again
    from rest. The speed gained meanwhile is charge * field / mass * time.
    """
    _above_zero(mass=mass_, time=time)
    return charge_ * field / mass_ * time


def conductivity(density, time, mass_):
    """The current per field of electrons that collide every `time`: n e^2 time / mass."""
    _above_zero(mass=mass_, time=time, density=density)
    return density * _e**2 * time / mass_


def resistivity_time(density, resistivity):
    """The time between collisions that gives a measured resistivity: mass / (n e^2 rho)."""
    _above_zero(density=density, resistivity=resistivity)
    return _electron / (density * _e**2 * resistivity)


def hall_coefficient(density, charge_):
    """The transverse field per current density and magnetic field: 1 / (n q)."""
    _above_zero(density=density)
    if not abs(charge_) > 0 * charge_:
        raise ChemError("the charge of a carrier must not be zero: give its sign and size")
    return 1 / (density * charge_)


def hall_voltage(current, field, density, charge_, thickness):
    """The voltage across a strip that carries a current, with the field at right angles to both."""
    _above_zero(thickness=thickness)
    return current * field * hall_coefficient(density, charge_) / thickness


def hall_resistance(field, sheet_density):
    """The Hall voltage over the current in a flat sheet of electrons: B / (n e)."""
    _above_zero(sheet_density=sheet_density)
    return field / (sheet_density * _e)


def landau_gap(field, mass_):
    """The spacing of the energy levels that a field forces on electrons: hbar e B / mass."""
    _above_zero(field=field, mass=mass_)
    return _hbar * _e * field / mass_


def _slow(conductivity_, density, time, mass_, frequency):
    """The field turns by less than a tenth of a radian per collision: 2 pi f time < 1/10."""
    return (
        density > 0 * density
        and mass_ > 0 * mass_
        and time > 0 * time
        and 0 * frequency <= frequency
        and 2 * pi * frequency * time < exact("1/10")
    )


_carrier_mass = unknown("mass", "kg")
_carrier_density = unknown("density", "m^-3")
_collision_time = unknown("tau", "s")
_carrier_charge = unknown("charge", "C")
_electric_field = unknown("field", "V/m")
_drift = unknown("velocity", "m/s")
_current = unknown("current", "A/m^2")
_carriers = (
    _carrier_mass,
    _carrier_density,
    _collision_time,
    _carrier_charge,
    _electric_field,
    _drift,
    _current,
)
_momentum_unit = quantity("1 kg m/s")
_drude_case = [
    _carrier_mass == quantity("1 kg"),
    _carrier_density == quantity("1 m^-3"),
    _collision_time == quantity("1 s"),
    _carrier_charge == quantity("-1 C"),
    _electric_field == quantity("1 V/m"),
    _drift == quantity("-1 m/s"),
    _current == quantity("1 A/m^2"),
]


def _relaxation_range(mass_, density, time, charge_, field, drift, current):
    """Carrier mass, number density, and relaxation time are positive."""
    return mass_ > 0, density > 0, time > 0


@law(
    when=_relaxation_range,
    over=_carriers,
    from_=[
        (
            _transport.boltzmann_relaxation,
            (
                -_carrier_charge * _electric_field / _momentum_unit,
                _carrier_mass * _drift / _momentum_unit,
                0,
                _collision_time,
            ),
        ),
    ],
    example=_drude_case,
)
def relaxation_momentum(mass_, density, time, charge_, field, drift, current):
    """At steady drift the electric force balances the mean momentum lost per relaxation time.

    In a uniform gas the steady streaming term's first momentum moment is minus the electric
    force per carrier, by integration by parts in momentum with a vanishing boundary term.
    The equilibrium drift is zero. Applying a constant relaxation time gives the moment law.
    The certificate starts at that projected equation. A checked continuum moment projection
    needs formula-valued law parameters and integration over momentum, tracked in #321.
    """
    return mass_ * drift == charge_ * field * time


@law(
    when=_relaxation_range,
    over=_carriers,
    source="Current density is charge carried per area per time",
)
def carrier_current(mass_, density, time, charge_, field, drift, current):
    """Current density is carrier charge times the density and drift velocity."""
    return current == density * charge_ * drift


@law(
    when=_relaxation_range,
    over=_carriers,
    from_=[relaxation_momentum, carrier_current],
    example=_drude_case,
)
def steady_drude_response(mass_, density, time, charge_, field, drift, current):
    """The steady current is linear in electric field with the Drude conductivity."""
    return mass_ * current == density * charge_**2 * time * field


_sigma = unknown("sigma", "S/m")
_unit_field = quantity("1 V/m")
_unit_mass, _unit_density, _unit_time = quantity("1 kg"), quantity("1 m^-3"), quantity("1 s")
_example_sigma = conductivity(_unit_density, _unit_time, _unit_mass)
_positive_carrier_case = [
    _carrier_mass == _unit_mass,
    _carrier_density == _unit_density,
    _collision_time == _unit_time,
]


def _ohmic_range(conductivity_, density, time, mass_):
    """Carrier mass, number density, and relaxation time are positive."""
    return mass_ > 0, density > 0, time > 0


@law(
    when=_ohmic_range,
    over=(_sigma, _carrier_density, _collision_time, _carrier_mass),
    context=(_drift,),
    example=[
        *_positive_carrier_case,
        _sigma == _example_sigma,
        _drift == drift_speed(_unit_field, _unit_time, _unit_mass, -_e),
    ],
    from_=[
        (
            steady_drude_response,
            (
                _carrier_mass,
                _carrier_density,
                _collision_time,
                -_e,
                _unit_field,
                _drift,
                _sigma * _unit_field,
            ),
        ),
    ],
    agreement=True,
)
def drude_conductivity(conductivity_, density, time, mass_):
    """The steady conductivity of electrons is n e^2 time / mass.

    The current is linear in the field, so a unit field identifies its coefficient.
    """
    return mass_ * conductivity_, density * _e**2 * time


@law(when=_slow)
def drude(conductivity_, density, time, mass_, frequency):
    """Use the derived steady conductivity for a field that hardly changes between collisions.

    The comparison uses the conductivity given by the derived `drude_conductivity` equation,
    dividing by the mass before comparing the error bounds. The slow-field range permits a
    steady approximation. A certificate of its error for a driven field would need to express
    and bound the time-dependent response (see #321).
    """
    return agrees(conductivity_, conductivity(density, time, mass_))


@theorem
def steady_drift_and_conductivity_agree_with_the_certified_response():
    """An exact case has negative drift and positive current for negative carriers."""
    mass_, density, time = quantity("1 kg"), quantity("1 m^-3"), quantity("1 s")
    charge_, field = quantity("-1 C"), quantity("1 V/m")
    drift = drift_speed(field, time, mass_, charge_)
    current = density * charge_ * drift
    laws = [relaxation_momentum, carrier_current, steady_drude_response]
    case = (mass_, density, time, charge_, field, drift, current)
    invalid = (quantity("0 kg"), *case[1:])
    sigma = conductivity(density, time, mass_)
    return (
        all(item(*case) and not item.applies(*invalid) for item in laws)
        and drude_conductivity(sigma, density, time, mass_)
        and not drude_conductivity.applies(sigma, density, time, quantity("0 kg"))
    )


def _weak(coefficient, density, charge_, field, time, mass_):
    """An electron turns by less than a tenth of a radian between collisions: e B time / mass."""
    return (
        density > 0 * density
        and abs(charge_) > 0 * charge_
        and mass_ > 0 * mass_
        and time > 0 * time
        and abs(charge_ * field) * time / mass_ < exact("1/10")
    )


@law(when=_weak)
def hall(coefficient, density, charge_, field, time, mass_):
    """The Hall coefficient is 1 / (n q): its sign is the sign of the carriers.

    A metal whose Hall coefficient is positive carries current as if by positive charges. That
    is not what counting one electron per valence electron predicts. In strong fields the
    electrons turn many times between collisions, and the coefficient changes.
    """
    return agrees(coefficient, hall_coefficient(density, charge_))


_thermal = unknown("kappa", "W m^-1 K^-1")
_temperature = unknown("temperature", "K")
_fermi = unknown("fermi_energy", "J")
_pi_squared = unknown("pi_squared")
_heat_unit = quantity("1 kg W m^-1 K^-1")


def _fermi_transport_range(thermal, density, time, mass_, temperature, fermi, pi_squared):
    """Mass, density, time, temperature, and pi squared are positive, and k T < E_Fermi / 10."""
    return (
        mass_ > 0,
        density > 0,
        time > 0,
        temperature > 0,
        pi_squared > 0,
        10 * _k * temperature < fermi,
    )


_fermi_transport = (
    _thermal,
    _carrier_density,
    _collision_time,
    _carrier_mass,
    _temperature,
    _fermi,
    _pi_squared,
)
_heat_drive = _carrier_density * _k**2 * _temperature * _pi_squared / (3 * _heat_unit)


_example_temperature = quantity("273 K")
_fermi_transport_case = [
    *_positive_carrier_case,
    _temperature == _example_temperature,
    _fermi == quantity("7 eV"),
    # The proof is quantified over the coefficient, so an exact 9 witnesses a nonempty range.
    _pi_squared == 9,
    _thermal == 3 * _unit_density * _k**2 * _example_temperature * _unit_time / _unit_mass,
]


@law(
    when=_fermi_transport_range,
    over=_fermi_transport,
    example=_fermi_transport_case,
    from_=[
        (
            _transport.boltzmann_relaxation,
            (-_heat_drive, _carrier_mass * _thermal / _heat_unit, 0, _collision_time),
        ),
    ],
    agreement=True,
)
def sommerfeld_heat_transport(thermal, density, time, mass_, temperature, fermi, pi_squared):
    """Electronic heat conductivity in the leading isotropic Sommerfeld model.

    The heat-current moment of streaming is driven by the temperature gradient. Per unit
    negative gradient its magnitude is C_V v_F^2 / 3, where the angular average gives 1/3.
    The leading heat capacity per volume is pi^2 n k^2 T / (2 E_F), as in electron_gas, and
    v_F^2 = 2 E_F / m. The equilibrium heat current is zero. The certificate uses the resulting
    moment equation. Checking the continuum projection and Fermi integral needs formula-valued
    laws and integrals over the momentum distribution (see #321).
    """
    return 3 * mass_ * thermal, pi_squared * density * _k**2 * temperature * time


def _wiedemann_franz_model_range(
    thermal, density, time, mass_, temperature, fermi, pi_squared, conductivity_
):
    """Mass, density, time, temperature, and pi squared are positive, and k T < E_Fermi / 10."""
    return _fermi_transport_range(thermal, density, time, mass_, temperature, fermi, pi_squared)


@law(
    when=_wiedemann_franz_model_range,
    over=(*_fermi_transport, _sigma),
    example=[*_fermi_transport_case, _sigma == _example_sigma],
    from_=[
        (sommerfeld_heat_transport, _fermi_transport),
        (drude_conductivity, (_sigma, _carrier_density, _collision_time, _carrier_mass, 0)),
    ],
    agreement=True,
)
def wiedemann_franz_model(
    thermal, density, time, mass_, temperature, fermi, pi_squared, conductivity_
):
    """With the same relaxation time for heat and charge, kappa = (pi^2/3)(k/e)^2 sigma T.

    This is an identity of the leading degenerate free-electron model. Supply the square of pi
    as a bounded quantity. The certificate works for every value of that coefficient so it can
    keep its bound in the comparison.
    """
    return 3 * _e**2 * thermal, pi_squared * _k**2 * conductivity_ * temperature


def _degenerate(lorenz, temperature, fermi):
    """The temperature is within 1 K of 273 K, and k T < E_Fermi / 10. The 30% is the spread of
    the table that it is tested on, and predicts nothing for metals outside that table."""
    return (
        quantity("272 K") <= temperature <= quantity("274 K")
        and fermi > 0 * fermi
        and _k * temperature * 10 < fermi
    )


@law(when=_degenerate, fitted_on="Kittel (1976), p. 178, 273 K column (30% comparison band only)")
def wiedemann_franz(lorenz, temperature, fermi):
    """Compare observed heat conduction over (electric conduction times temperature) with
    the derived `wiedemann_franz_model` value pi^2/3 (k/e)^2.

    Approximate: to 30% for the metals of Kittel's table at 273 K, where the measured numbers
    run from 9% under (copper) to 24% over (tungsten). It rests on collisions that change an
    electron's energy little. The 30% comparison band comes from the observed spread. This
    check uses the 273 K column, with no claim about 20 K or 5000 K, where the collisions that
    matter are different.
    """
    return abs(lorenz / lorenz_sommerfeld - 1) < exact("3/10")


def _resolved(resistance_, filling, gap, temperature):
    """The filling is a whole number, and the level spacing is over ten times k T."""
    return (
        (isinstance(filling, int) and not isinstance(filling, bool))
        and filling > 0
        and temperature > 0 * temperature
        and gap > 10 * _k * temperature
    )


@law(when=_resolved)
def quantum_hall(resistance_, filling, gap, temperature):
    """The Hall resistance of a flat sheet of electrons sits at h / (filling * e^2).

    The filling is how many Landau levels are full. It holds for the plateau between steps; the
    fractional steps (filling 1/3) are another effect that is not covered here.
    """
    return agrees(resistance_, von_klitzing / filling)


# Lattices. Edges: the infoboxes of Wikipedia's articles on each element, all at 20 C (from the
# CRC Handbook). Wikipedia's "Lattice constant" table is not used: its values for metals are
# computed and too small (copper 359.7 pm; it is 361.50 pm). The infoboxes print five digits, so
# the uncertainty is one unit in the last.


def _density_of_cube(atoms, edge, electrons_per_atom):
    """Free electrons per volume in a cube of this edge with these atoms."""
    return electrons_per_atom * atoms / edge**3


def _density_of_hexagon(a, c, electrons_per_atom):
    """Two atoms in a cell of base (sqrt 3 / 2) a^2 and height c."""
    return electrons_per_atom * 2 / (sqrt(3) / 2 * a**2 * c)


# Free electrons per volume, counting the valence electrons of each
# atom. A cubic cell holds two atoms in lithium (body-centred), and
# four in the others (face-centred).
_valence = {
    "Li": _density_of_cube(2, measured("350.93(1) pm", "wikipedia-element-infoboxes"), 1),
    "Cu": _density_of_cube(4, measured("361.50(1) pm", "wikipedia-element-infoboxes"), 1),
    "Ag": _density_of_cube(4, measured("408.60(1) pm", "wikipedia-element-infoboxes"), 1),
    "Au": _density_of_cube(4, measured("407.86(1) pm", "wikipedia-element-infoboxes"), 1),
    "Al": _density_of_cube(4, measured("404.93(1) pm", "wikipedia-element-infoboxes"), 3),
    "Be": _density_of_hexagon(
        measured("228.60(1) pm", "wikipedia-element-infoboxes"),
        measured("358.42(1) pm", "wikipedia-element-infoboxes"),
        2,
    ),
    "Zn": _density_of_hexagon(
        measured("266.46(1) pm", "wikipedia-element-infoboxes"),
        measured("494.55(1) pm", "wikipedia-element-infoboxes"),
        2,
    ),
}


def _kiel(number):
    """A Hall coefficient of Kiel's table, which gives it in cgs, in 1e-24, as m^3/C.

    The number is multiplied by the factor 9e13 that the page names. The unit label on the number
    is only a place holder. The table prints one to four digits, so the uncertainty is one unit in
    the last digit printed.
    """
    return measured(number + "e-24 m^3/C", "kiel-electrical-conductivity") * exact("9e13")


# Armen's table is in 1e-12 ohm cm/G, which is 1e-10 m^3/C per unit; it prints one digit.
# Measured Hall coefficients, mostly from Kiel's table; zinc is from Armen's.
_hall = {
    "Li": _kiel("-1.89(1)"),
    "Cu": _kiel("-0.6(1)"),
    "Ag": _kiel("-1.0(1)"),
    "Au": _kiel("-0.8(1)"),
    "Be": _kiel("2.7(1)"),
    "Zn": measured("1.0(1)e-10 m^3/C", "armen-2007"),
}

# Armen's values for the noble metals, to set beside Kiel's.
_armen_hall = {
    "Cu": measured("-5(1)e-11 m^3/C", "armen-2007"),
    "Ag": measured("-8(1)e-11 m^3/C", "armen-2007"),
    "Au": measured("-7(1)e-11 m^3/C", "armen-2007"),
}

# Lorenz numbers at 273 K, in 1e-8 V^2 K^-2.
_kittel = dict(
    row.split()
    for row in """Ag 2.31
Au 2.35
Cd 2.42
Cu 2.23
Ir 2.49
Mo 2.61
Pb 2.47
Pt 2.51
Sn 2.52
W 3.04
Zn 2.31""".splitlines()
)


def _lorenz(metal):
    """The Lorenz number of this metal in Kittel's table, give or take
    one in its last digit.
    """
    return measured(f"{_kittel[metal].replace('.', '')}(1)e-10 V^2 K^-2", "kittel-1976")


_THROWS = 1000  # a die is thrown this many times in `time`

# How many runs from one collision to the next the dice play out.
_RUNS = 800_000
_simulation = use("simulation")
_SPAN = 1 << 32  # the dice give whole numbers below this


def _run_ends():
    """For each length j of a run, the share of 2^32 under which a throw ends it at j or sooner.

    A run is j throws if the first j - 1 do not collide and the j-th does, so it ends by throw j
    with chance 1 - (1 - 1/1000)^j. The only thing used is the chance of a collision in one throw.
    """
    survive, ends = exact(1), []
    while not ends or ends[-1] < _SPAN - 1:
        survive *= 1 - exact(1) / _THROWS
        ends.append(int(_SPAN * (1 - survive)))
    return ends


# The table is the same for every case, so it is made once.
_RUN_ENDS = _run_ends()


def _bumped_by_dice(field, time, mass_, charge_):
    """Push electrons with a field, and throw a die a thousand times in `time` for a collision.

    On a throw of 1 in 1000 an electron collides and starts again from rest. Each throw gains
    charge * field / mass * (time / 1000) of speed. Throwing a die at every step is the same as
    drawing once how many throws pass before the next collision, from a table of their chances,
    so that 800,000 runs, which are 800 million throws, take a quarter of a second. The speed is
    averaged over all the throws. The dice scatter it by 0.15% (the spread of 20 seeds; the
    worst of 50 was 0.34%), and the mean is 0.1% under the formula's, because the throw that ends
    a run leaves no time to gain speed.
    The seed comes from the case, so that two cases do not share their luck. The dice are
    `simulation`'s.
    """
    dice = _simulation.Dice(_crc(f"{field} {time} {mass_} {charge_}".encode()))

    # A run of j throws gains speed on all but the last, so it adds
    # 0 + 1 + ... + (j - 1) steps of speed, over j throws.
    below, ends, total, kept = dice.below, _RUN_ENDS, 0, 0
    for _ in range(_RUNS):
        # One draw from the table says how long this run lasts.
        length = _bisect(ends, below(_SPAN)) + 1
        total, kept = total + length * (length - 1) // 2, kept + length
    return charge_ * field / mass_ * time / _THROWS * (exact(total) / kept)


def _electrons_in_a_field(field, time, mass_, charge_):
    """The mass and the time are above zero, and the field and the charge are not zero."""
    return (
        mass_ > 0 * mass_
        and time > 0 * time
        and abs(field) > 0 * field
        and abs(charge_) > 0 * charge_
    )


@reduction(
    of=_bumped_by_dice,
    tried=[
        (quantity("1 V/m"), quantity("25 fs"), _electron, -_e),
        (quantity("30 V/m"), quantity("2 fs"), _electron, -_e),
        (quantity("1 V/m"), quantity("1 ps"), 2 * _electron, _e),
    ],
    within=exact("0.01"),
    when=_electrons_in_a_field,
)
def dice_drift_speed(field, time, mass_, charge_):
    """The speed that a crowd of electrons drifts along a field, from `drift_speed`.

    Approximate: the dice agree with it to 0.34% in 50 seeds, 0.1% of which is the throw that ends
    a run. The bounds do not cover the dice. The field, the time, the mass, and the charge only
    scale both sides alike, so the gap depends on the dice and not on the case. The cases that
    are tried therefore try other dice, and say nothing special about the edges of the range.
    """
    return drift_speed(field, time, mass_, charge_)


# Free electrons per volume in copper, one per atom, and the freezing
# point of water, where Kittel's table is measured.
_copper = _valence["Cu"]
_hot = quantity("273 K")


@theorem
def collisions_every_25_femtoseconds_make_the_resistivity_of_copper():
    """With one electron per atom, the time that gives 1.69 microhm cm is about 25 fs.

    The time follows from the resistivity, so it is not a test. That the path gone between
    collisions at the Fermi speed is over a hundred atoms is one: collisions are not with the
    ions one by one, which Drude assumed.
    """
    # The measured resistivity of copper, and the collision time that
    # gives it.
    rho = measured("1.69(1)e-8 ohm m", "armen-2007")
    time = resistivity_time(_copper, rho)

    # Electrons at the top of the crowd move at the Fermi speed,
    # sqrt(2 E_F / m).
    fermi = _identical.fermi_energy(_copper, _electron)
    path = sqrt(2 * fermi / _electron) * time

    # Neighbouring atoms in copper's face-centred cube are half a face
    # diagonal apart.
    spacing = measured("361.50(1) pm", "wikipedia-element-infoboxes") / sqrt(2)
    return (
        quantity("20 fs") < time < quantity("30 fs")
        and path / spacing > 100
        and drude(
            conductivity(_copper, time, _electron), _copper, time, _electron, quantity("0 Hz")
        )
    )


@theorem
def a_field_that_turns_between_collisions_is_refused():
    """In red light, 4e14 Hz, the field turns through 60 radians during a 25 fs collision time."""
    # Copper's resistivity, as in the theorem above, gives a collision
    # time of about 25 fs.
    rho = quantity("1.69e-8 ohm m")
    time = resistivity_time(_copper, rho)
    return not drude.applies(1 / rho, _copper, time, _electron, quantity("4e14 Hz"))


@theorem
def a_conductivity_20_percent_too_high_is_false():
    """Copper with a 25 fs collision time is what the law says, and not 20% over."""
    time = quantity("25 fs")
    sigma = conductivity(_copper, time, _electron)

    # Also refused: a negative mass, a negative frequency, no time
    # between collisions, and no field.
    return (
        not drude(sigma * exact("1.2"), _copper, time, _electron, quantity("0 Hz"))
        and not drude.applies(sigma, _copper, time, -_electron, quantity("0 Hz"))
        and not drude.applies(sigma, _copper, time, _electron, quantity("-1 Hz"))
        and not dice_drift_speed.applies(quantity("1 V/m"), quantity("0 fs"), _electron, -_e)
        and not dice_drift_speed.applies(quantity("0 V/m"), time, _electron, -_e)
    )


@theorem
def the_hall_voltage_makes_the_force_on_a_carrier_balance():
    """Across a strip, the field that the Hall voltage makes cancels the magnetic push.

    The current runs along x, so the electrons run against it, and the field points along z. The
    force on them is `magnetism.force_on_charge`. A 10 A current in a copper strip 0.1 mm thick
    and 1 T gives a Hall voltage of about 7 uV. The push that is left is under a hundredth of the
    magnetic one: the lattice edge has a bound, and the two cancel only to that.
    """
    current, thickness, width = quantity("10 A"), quantity("0.1 mm"), quantity("1 cm")
    field = quantity("1 T")
    voltage = hall_voltage(current, field, _copper, -_e, thickness)

    # The drift speed of the electrons: the current over their charge per
    # length of the strip.
    speed = current / (_copper * _e * width * thickness)
    zero, still, no_field = quantity("0 V/m"), quantity("0 m/s"), quantity("0 T")

    # The electric field of the Hall voltage points across the strip, along y.
    force = _magnetism.force_on_charge(
        -_e, (-speed, still, still), (zero, voltage / width, zero), (no_field, no_field, field)
    )
    return quantity("7 uV") < abs(voltage) < quantity("8 uV") and all(
        abs(f) < _e * speed * field / 100 for f in force
    )


@theorem
def valence_electrons_get_the_size_of_the_hall_coefficient_of_four_metals_roughly():
    """Lithium, copper, silver, gold: the sign is right, the size is of the order of -1 / (n e).

    The measured coefficient over the one-electron-per-atom value, from Kiel's table, and Armen's:
    lithium 1.26; copper 0.73 and 0.68; silver 0.85 and 0.75; gold 0.68 and 0.66. So lithium is 26%
    over, and the three noble metals are 15% to 34% under. The tables print one digit for
    copper, silver and gold, so their bounds are wide, and the test settles only that each ratio is
    between a fifth and 1.4 and that lithium is over 1.1. A factor of 2 in n is not excluded for
    copper. The gaps are real: the cause lies in the bands, which Drude's model does not have.
    """
    # Each measured coefficient over what one free electron per atom predicts.
    metals = ("Li", "Cu", "Ag", "Au")
    ratio = {m: _hall[m] / hall_coefficient(_valence[m], -_e) for m in metals}
    armen = {m: _armen_hall[m] / hall_coefficient(_valence[m], -_e) for m in _armen_hall}
    return (
        all(exact("0.2") < r < exact("1.4") for r in ratio.values())
        and all(exact("0.2") < r < exact("1.4") for r in armen.values())
        and ratio["Li"] > exact("1.1")
        and all(_hall[m] < quantity("0 m^3/C") for m in metals)
    )


@theorem
def beryllium_and_zinc_have_the_wrong_sign():
    """Their measured Hall coefficients are positive, as if holes carried the current.

    Two valence electrons per atom predict a negative one, and Hall's law with electrons is false
    for them. Its size is also off, by a factor of 2 for zinc and 10 for beryllium. The cause is the
    bands of the crystal, which Drude's model does not have: an almost-full band conducts
    like a few positive charges.
    """
    # A weak field of 1 T and a 25 fs collision time, so that the law applies.
    case = (quantity("1 T"), quantity("25 fs"), _electron)
    return all(
        _hall[m] > quantity("0 m^3/C")
        and not hall(_hall[m], _valence[m], -_e, *case)
        and abs(_hall[m] / hall_coefficient(_valence[m], -_e)) > 1
        for m in ("Be", "Zn")
    )


@theorem
def aluminium_has_two_hall_coefficients_one_for_weak_and_one_for_strong_fields():
    """Weak field: -4e-11 (Armen), about the -1 / (n e) of three electrons per atom. Strong: +1e-10.

    Kiel gives +1.136e-24 cgs, +1.02e-10 m^3/C, which is within 2% of +1 / (n e) for one positive
    carrier per atom. A hole picture of that kind is the textbook reading (Kittel, quoted by the
    University of Washington handout). Kiel says positive values were measured 'under somewhat
    special conditions (low temperatures; single crystals with special orientations)'. The
    real condition is the strength of the field: when electrons turn many times between collisions
    (omega_c time well over 1, which needs cold, pure metal), the coefficient of aluminium goes
    from negative to positive, and is then twice as large as the weak-field one in size (Uhryn et
    al., arXiv:1712.05353, section 3; the Washington handout: aluminium differs strongly between
    the weak and strong field limits). Room temperature tables give the weak-field value.
    `hall` is a weak-field law and refuses the strong field.
    """
    kiel = _kiel("1.136(1)")
    armen = measured("-4(1)e-11 m^3/C", "armen-2007")

    # Three free electrons per atom, against one positive carrier, a
    # hole, per atom.
    free = hall_coefficient(_valence["Al"], -_e)
    one_hole = hall_coefficient(_valence["Al"] / 3, _e)
    zero = quantity("0 m^3/C")
    return (
        kiel > zero > armen
        and free < zero
        and abs(armen / free) < exact("3")
        and abs(kiel / one_hole - 1) < exact("0.05")
        and not hall.applies(
            kiel, _valence["Al"], -_e, quantity("100 T"), quantity("25 fs"), _electron
        )
    )


@theorem
def a_field_of_a_thousand_tesla_leaves_the_hall_law():
    """Copper's electrons turn through 4 radians between collisions there, and not at 1 T."""
    # e B time / m is 4 at 1000 T for a 25 fs collision time, and 0.004 at 1 T.
    case = (_valence["Cu"], -_e, quantity("1000 T"), quantity("25 fs"), _electron)
    inside = hall_coefficient(_valence["Cu"], -_e)
    return not hall.applies(inside, *case) and hall.applies(
        inside, case[0], -_e, quantity("1 T"), *case[3:]
    )


@theorem
def eleven_metals_have_a_lorenz_number_within_30_percent_of_the_sommerfeld_one():
    """The numbers are at 273 K (Kittel). Tungsten is the furthest: 24% over.

    The classical number, 3/2 (k/e)^2, is 1.11e-8 V^2/K^2 and is far from all of them,
    which the 30% fails on. Copper: 9% under. At 1e5 K, a plasma and no metal, kT rivals the
    Fermi energy and the law is refused.
    """
    # Copper's Fermi energy, some 7 eV, is far above k T at 273 K,
    # about 0.024 eV.
    fermi = _identical.fermi_energy(_copper, _electron)
    return (
        all(wiedemann_franz(_lorenz(m), _hot, fermi) for m in _kittel)
        and not wiedemann_franz(lorenz_classical, _hot, fermi)
        and not wiedemann_franz.applies(lorenz_sommerfeld, quantity("1e5 K"), fermi)
        and not wiedemann_franz.applies(lorenz_sommerfeld, quantity("20 K"), fermi)
        and not wiedemann_franz.applies(lorenz_sommerfeld, quantity("5000 K"), fermi)
        and not wiedemann_franz.applies(lorenz_sommerfeld, -_hot, fermi)
        and all(_lorenz(m) > exact("3/2") * lorenz_classical for m in _kittel)
    )


@theorem
def fermi_electrons_carry_less_heat_but_move_faster_and_their_number_stays_the_same():
    """Why 3/2 is wrong and pi^2/3 right: the classical heat capacity and speed were both wrong.

    Heat is carried like k = (1/3) C v^2 time. Fermi electrons hold pi^2/2 * n k * (k T / E_F)
    each instead of 3/2 n k, but move at the Fermi speed v^2 = 2 E_F / m instead of 3 k T / m.
    Together with the conductivity, the ratio is pi^2/3 (k/e)^2. `identical_particles` gives E_F.
    """
    fermi = _identical.fermi_energy(_copper, _electron)
    time = quantity("25 fs")

    # The heat capacity per volume of a Fermi crowd, and of a classical gas,
    # each used in k = (1/3) C v^2 time with its own squared speed.
    volume = quantity("1 m^3")
    amount = _copper * volume / _constants.avogadro
    heat = _electron_gas.sommerfeld_heat(amount, fermi, _hot) / volume
    thermal = heat * (2 * fermi / _electron) * time / 3
    classical = exact("3/2") * _copper * _k * (3 * _k * _hot / _electron) * time / 3
    sigma = conductivity(_copper, time, _electron)
    case = (thermal, _copper, time, _electron, _hot, fermi, pi**2)
    return (
        sommerfeld_heat_transport(*case)
        and not sommerfeld_heat_transport.applies(*case[:4], quantity("0 K"), *case[5:])
        and wiedemann_franz_model(*case, sigma)
        and agrees(thermal / (sigma * _hot), lorenz_sommerfeld)
        and not wiedemann_franz_model(2 * thermal, *case[1:], sigma)
        and not wiedemann_franz_model.applies(*case[:4], quantity("0 K"), *case[5:], sigma)
        and agrees(classical / (sigma * _hot), lorenz_classical)
    )


# Electrons in gallium arsenide move as if they had 0.063 of the mass
# of a free electron.
_gaas_mass = measured("0.063(1)", "ioffe-gaas") * _electron


@theorem
def gallium_arsenide_at_9_5_tesla_and_1_5_kelvin_is_inside_the_steps_and_room_temperature_is_not():
    """The sample of Janssen et al. had the second step (n = 2) there, 12906 ohm."""
    # At 9.5 T the levels are some 17 meV apart, while k T is 0.13 meV
    # at 1.5 K and 26 meV at 300 K.
    gap = landau_gap(quantity("9.5 T"), _gaas_mass)
    step = von_klitzing / 2
    return (
        quantity("10 meV") < gap < quantity("30 meV")
        and quantity("12906 ohm") < step < quantity("12907 ohm")
        and quantum_hall(step, 2, gap, quantity("1.5 K"))
        and not quantum_hall.applies(step, 2, gap, quantity("300 K"))
        and not quantum_hall.applies(step / exact("1/3"), exact("1/3"), gap, quantity("1.5 K"))
    )


@theorem
def graphene_and_gallium_arsenide_have_steps_that_differ_by_under_a_part_in_1e9():
    """The two differ by (-4.7 +- 8.6) parts in 1e11 at n = 2 (Janssen), which is no difference.

    This compares one material's step with the other's, so it does not compare either with
    h / (2 e^2). It rules out that a step depends on the material by 1e-9 or more.
    """
    # The relative difference between the two steps, give or take
    # 8.6e-11.
    both = measured("-4.7(86)e-11", "janssen-2012")
    return (
        agrees(both, 0)
        and abs(both) < exact("5e-10")
        and not agrees(both, exact("1e-9"))
        and not agrees(both, exact("-1e-9"))
    )


@theorem
def the_classical_hall_line_crosses_each_step_at_its_centre():
    """B / (n e) is the Drude answer; it equals h / (f e^2) where the filling f is n h / (e B)."""
    # A sheet with 3e15 electrons per m^2, and the field at which
    # exactly two levels are full.
    density = quantity("3e15 m^-2")
    field = density * _h / (2 * _e)
    step = von_klitzing / 2
    return agrees(hall_resistance(field, density), step) and all(
        not agrees(hall_resistance(field * x, density), step, within=quantity("1 ohm"))
        # 10% off that field, the classical line is well off the step.
        for x in (exact("0.9"), exact("1.1"))
    )
