"""Electronic stopping of protons in liquid water.

Multiply the mass stopping power by the water density to get the mean energy lost per length.
"""

from totum.units import middle

use("sources")

_constants = use("constants")
_particles = use("particles")

_KEV = quantity("1 keV")
_MASS_STOPPING = quantity("1 MeV cm^2/g")
_ELECTRON_REST = _particles.electron.mass * _constants.speed_of_light**2
_PROTON_REST = _particles.proton.mass * _constants.speed_of_light**2
_COULOMB_COUPLING = _constants.coulomb * _constants.elementary_charge**2

# This is the mean excitation energy used by ICRU 49 and NIST PSTAR for liquid water:
# https://physics.nist.gov/cgi-bin/Star/compos.pl?matno=276
# It is an empirical model input that predates the measurements below.
_EXCITATION = quantity("75 eV")
_MOLAR_MASS = mass(water) * quantity("1 g/mol")
_ELECTRONS_PER_MASS = 10 * _constants.avogadro / _MOLAR_MASS


def _water_window(kinetic_energy):
    """Protons in liquid water with kinetic energies from 4758 to 15243 keV, inclusive."""
    return (
        isinstance(kinetic_energy, Quantity)
        and kinetic_energy.dimension == _KEV.dimension
        and kinetic_energy.least >= (4758 * _KEV).value
        and kinetic_energy.most <= (15243 * _KEV).value
    )


def proton_mass_stopping_power(kinetic_energy):
    """Predict the positive electronic energy loss per unit mass thickness of liquid water."""
    if not _water_window(kinetic_energy):
        raise ChemError(_water_window.__doc__)
    gamma = 1 + kinetic_energy / _PROTON_REST
    beta_squared = 1 - 1 / gamma**2
    transfer_scale = 2 * _ELECTRON_REST * beta_squared * gamma**2
    mass_ratio = _ELECTRON_REST / _PROTON_REST
    maximum_transfer = transfer_scale / (1 + 2 * gamma * mass_ratio + mass_ratio**2)
    stopping_number = log(transfer_scale * maximum_transfer / _EXCITATION**2) / 2 - beta_squared
    prefactor = 4 * pi * _ELECTRONS_PER_MASS * _COULOMB_COUPLING**2
    return prefactor * stopping_number / (_ELECTRON_REST * beta_squared)


def _bethe_bloch_range(kinetic_energy, stopping_power):
    """Protons in liquid water with kinetic energies from 4758 to 15243 keV, inclusive."""
    return _water_window(kinetic_energy)


@law(when=_bethe_bloch_range)
def bethe_bloch(kinetic_energy, stopping_power):
    """The uncorrected relativistic Bethe-Bloch formula gives electronic mass stopping power.

    For hard collisions, changing Rutherford's scattering angle to electron recoil energy W
    gives a cross section per energy proportional to 1/W². Weighting by W and integrating
    gives a logarithm up to the relativistic maximum transfer to one electron. Soft collisions
    require the response of bound electrons. In Bethe's first Born treatment their oscillator
    strengths give the mean excitation energy I as a weighted geometric mean. The arbitrary
    split between hard and soft transfers cancels, leaving half the logarithm of
    (2 m_e c² β² γ²) W_max / I². Relativistic terms give the subtraction of β².
    See Particle Data Group, Passage of Particles Through Matter, 2024, sections 34.2-34.3.

    The certificate is open under tinyhumansai/totum#321. The screened, nonrelativistic
    Rutherford law in scattering covers hard collisions in its range. The full derivation
    also needs relativistic recoil, the bound-electron response, and their joint integration.

    This is the electronic loss for fully charged protons in liquid water. The implemented
    window spans the independent liquid-water data below. Shell, Barkas, Bloch, density-effect
    and nuclear stopping terms are omitted. The numerical error of the formula excludes these
    model errors.
    """
    if (
        not isinstance(stopping_power, Quantity)
        or stopping_power.dimension != _MASS_STOPPING.dimension
    ):
        raise ChemError(
            "give the mass stopping power in energy times area per mass, such as MeV cm^2/g"
        )
    return agrees(stopping_power, proton_mass_stopping_power(kinetic_energy))


_DATA = "siiskonen-2011-water"

# The IAEA table records each proton energy in keV and the cross section per atom in
# 10^-15 eV cm². Each water molecule has three atoms. The reported 4.6% uncertainty
# is rounded up to the last displayed digits for measured().
_OBSERVATIONS = [
    (
        energy * _KEV,
        measured(f"{cross_section}e-15 eV cm^2", _DATA) * 3 * _constants.avogadro / _MOLAR_MASS,
    )
    for energy, cross_section in (
        (4758, "0.8046(371)"),
        (4762, "0.8046(371)"),
        (6152, "0.6571(303)"),
        (7707, "0.5544(256)"),
        (9848, "0.4606(212)"),
        (11722, "0.4088(189)"),
        (13546, "0.3540(163)"),
        (15243, "0.3121(144)"),
    )
]


@theorem
def proton_stopping_is_held_against_liquid_water_data():
    """The greatest central miss in eight time-of-flight observations is +4.21% at 15.243 MeV.

    At 11.722 MeV the formula gives 1.48% less than measured. The reported uncertainty is 4.6%.
    Siiskonen et al. measured the energy lost in transmission by time of flight, independently
    of the stopping formula. The ICRU mean excitation energy was taken from earlier work.
    """
    misses = [
        proton_mass_stopping_power(energy) / middle(observed) - 1
        for energy, observed in _OBSERVATIONS
    ]
    return (
        all(abs(miss) < exact("0.046") for miss in misses)
        and exact("0.0420") < misses[-1] < exact("0.0422")
        and all(abs(miss) < misses[-1] for miss in misses[:-1])
        and exact("-0.0149") < misses[-3] < exact("-0.0147")
    )


@theorem
def the_water_window_refuses_both_ends_outside_the_data():
    """The law covers both measured endpoints and refuses energies immediately outside."""
    return (
        all(
            bethe_bloch.applies(energy, power)
            for energy, power in (_OBSERVATIONS[0], _OBSERVATIONS[-1])
        )
        and not bethe_bloch.applies(4757 * _KEV, _MASS_STOPPING)
        and not bethe_bloch.applies(15244 * _KEV, _MASS_STOPPING)
    )
