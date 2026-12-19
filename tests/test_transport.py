"""Transport limits, signed thermoelectric coefficients, and named proofs."""

import pytest

from totum import ChemError, agrees, exact, quantity, use
from totum.library import LIBRARY, check_once


def test_boltzmann_relaxes_toward_equilibrium_and_requires_positive_time() -> None:
    model = use("transport")
    rate = quantity("-2 s^-1")
    time = quantity("0.25 s")
    assert model.boltzmann_relaxation(rate, exact("3/4"), exact("1/4"), time)
    assert not model.boltzmann_relaxation(-rate, exact("3/4"), exact("1/4"), time)
    with pytest.raises(ChemError, match="does not cover"):
        model.boltzmann_relaxation(rate, exact("3/4"), exact("1/4"), -time)


def test_independent_relaxation_channels_add_rates() -> None:
    model = use("transport")
    case = (quantity("2 s"), quantity("3 s"), quantity("1.2 s"))
    assert model.matthiessen(*case)
    assert model.matthiessen.declaration.proof
    assert not model.matthiessen(*case[:2], quantity("5 s"))
    assert not model.matthiessen.applies(quantity("0 s"), *case[1:])


def test_kelvin_keeps_the_sign_of_the_seebeck_coefficient() -> None:
    model = use("transport")
    case = (
        quantity("2 S/m"),
        quantity("-0.01 A/m"),
        quantity("-0.01 A/m"),
        quantity("250 K"),
        quantity("-20 uV/K"),
        quantity("-5 mV"),
    )
    assert model.kelvin_relation(*case)
    assert model.kelvin_relation.declaration.proof
    assert not model.kelvin_relation(*case[:-1], -case[-1])
    assert not model.kelvin_relation.applies(*case[:3], quantity("0 K"), *case[4:])


def test_relative_entropy_stops_falling_at_the_equilibrium() -> None:
    model = use("transport")
    equilibrium = [exact("1/3"), exact("2/3")]
    population = [exact("1/2"), exact("1/2")]
    time = quantity("1 s")
    assert model.finite_h_theorem(population, equilibrium, time)
    assert model.entropy_production(population, equilibrium, time) > quantity("0 s^-1")
    assert agrees(model.entropy_production(equilibrium, equilibrium, time), quantity("0 s^-1"))
    assert not model.finite_h_theorem.applies([0, 1], equilibrium, time)


@pytest.mark.xdist_group("library")
def test_conduction_derivations_reach_the_boltzmann_premise() -> None:
    program = check_once(LIBRARY / "bulk" / "conduction.totum.py")
    assert not program.problems
    by_name = {found.name: found for found in program.laws}
    for name, premises in {
        "relaxation_momentum": {"boltzmann_relaxation"},
        "steady_drude_response": {"relaxation_momentum", "carrier_current"},
        "drude_conductivity": {"steady_drude_response"},
        "sommerfeld_heat_transport": {"boltzmann_relaxation"},
        "wiedemann_franz_model": {"drude_conductivity", "sommerfeld_heat_transport"},
    }.items():
        derived = by_name[name]
        assert derived.standing == "derived"
        declaration = derived.declaration
        assert declaration is not None and declaration.proof is not None
        assert {application.law.name for application in declaration.applications} == premises
