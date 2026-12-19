import pytest

from totum import ChemError, exact, quantity, use


def test_bethe_bloch_predicts_electronic_mass_stopping_in_liquid_water() -> None:
    stopping = use("stopping")
    energy = quantity("9.848 MeV")
    prediction = stopping.proton_mass_stopping_power(energy)

    # Siiskonen et al., time-of-flight transmission in liquid water, IAEA Sn2011.
    observation = quantity("46.18 MeV cm^2/g")
    assert abs(prediction / observation - 1) < exact("0.046")
    assert stopping.bethe_bloch.applies(energy, observation)
    assert stopping.bethe_bloch(energy, prediction)
    assert not stopping.bethe_bloch(energy, 2 * observation)


def test_bethe_bloch_refuses_energies_outside_the_water_window() -> None:
    stopping = use("stopping")
    for energy in ("4757 keV", "15244 keV", "10 m"):
        with pytest.raises(ChemError, match="4758 to 15243 keV"):
            stopping.proton_mass_stopping_power(quantity(energy))
