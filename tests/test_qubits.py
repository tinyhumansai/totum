"""What the programs on qubits and mixed states refuse, and drawing from them."""

import re
from collections.abc import Callable
from fractions import Fraction
from typing import Any

import pytest

from totum import ChemError, agrees, amplitude, exact, phase, pi, sample, thing, turn, use
from totum.checker import check
from totum.library import LIBRARY
from totum.units import Quantity

HALF = exact("1/2")


@pytest.fixture
def q() -> Any:
    return use("qubits")


def test_the_circuits_in_the_readme_run(capsys: pytest.CaptureFixture[str]) -> None:
    text = (LIBRARY / "information/README.md").read_text(encoding="utf-8")
    simulate, export = re.findall(r"```python totum\n(.*?)```", text, re.S)
    assert not check(simulate).problems
    capsys.readouterr()
    assert not check(export).problems
    shown = re.search(r"```text\n(.*?)```", text, re.S)
    assert shown
    assert capsys.readouterr().out == shown[1]


def test_a_pair_is_drawn_as_a_pair(q: Any) -> None:
    pair = q.run(q.start(2), q.hadamard(0), q.controlled_not(0, 1))
    results = sample(q.chances(pair), 1000, seed=1)
    assert set(results) == {(0, 0), (1, 1)}
    assert 440 < results.count((0, 0)) < 560


def test_openqasm_preserves_gate_and_operand_order(q: Any) -> None:
    circuit = (
        q.hadamard(2),
        q.controlled_not(2, 0),
        q.flip(1),
        q.sign_flip(2),
        q.quarter(0),
        q.eighth(1),
        *q.undone(q.quarter(0), q.eighth(1)),
        q.swap(2, 1),
        q.controlled(q.flip(2), 1, 0),
    )
    assert q.openqasm(3, *circuit, measure=True) == (
        "OPENQASM 3.0;\n"
        'include "stdgates.inc";\n'
        "qubit[3] q;\n"
        "bit[3] c;\n"
        "reset q;\n"
        "h q[2];\n"
        "cx q[2], q[0];\n"
        "x q[1];\n"
        "z q[2];\n"
        "s q[0];\n"
        "t q[1];\n"
        "tdg q[1];\n"
        "sdg q[0];\n"
        "swap q[2], q[1];\n"
        "ccx q[1], q[0], q[2];\n"
        "c = measure q;\n"
    )


def test_openqasm_uses_the_exact_matrix_over_the_gate_name(q: Any) -> None:
    m = use("matrices")
    alias = q.gate("my gate; reset q", m.Matrix([[0, 1], [1, 0]]), 39)
    assert q.openqasm(40, alias) == (
        'OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[40] q;\nreset q;\nx q[39];\n'
    )
    for unsupported in (
        q.gate("hadamard", m.identity(2), 0),
        q.gate("flip", q.flip(0).matrix * turn(HALF), 0),
        q.gate("quarter", m.diagonal(amplitude(1), phase(pi / 2)), 0),
        q.turned(0, exact("1/3")),
        q.phase_by(0, exact("1/127")),
    ):
        with pytest.raises(ChemError, match="has no supported exact OpenQASM gate"):
            q.openqasm(2, unsupported)


def test_openqasm_validates_the_register_and_its_operands(q: Any) -> None:
    assert q.openqasm(1).endswith("qubit[1] q;\nreset q;\n")
    for number in (True, 0, -1, HALF):
        with pytest.raises(ChemError, match="whole number of qubits from 1 up"):
            q.openqasm(number)
    with pytest.raises(ChemError, match="measure must be True or False"):
        q.openqasm(1, measure=1)
    with pytest.raises(ChemError, match=r"needs distinct qubits from 0 to 1"):
        q.openqasm(2, q.controlled_not(2, 0))
    with pytest.raises(ChemError, match=r"needs distinct qubits from 0 to 1"):
        q.openqasm(2, thing("invalid", matrix=q.flip(0).matrix, places=(True,)))
    with pytest.raises(ChemError, match="use a gate from qubits"):
        q.openqasm(1, "h q[0];")


def test_rejects_gates_that_make_no_sense(q: Any) -> None:
    m = use("matrices")
    with pytest.raises(ChemError, match="keep the chances"):
        q.gate("lossy", m.diagonal(1, HALF), 0)
    with pytest.raises(ChemError, match="needs a matrix of 4 rows"):
        q.gate("small", m.identity(2), 0, 1)
    with pytest.raises(ChemError, match="uses one qubit twice"):
        q.controlled_not(1, 1)
    with pytest.raises(ChemError, match="turns around 'x', 'y', or 'z'"):
        q.turned(0, HALF, "up")


def test_rejects_qubits_that_are_not_there(q: Any) -> None:
    """Python would read -1 as the last one, which nobody means here. No gate can have it."""
    with pytest.raises(ChemError, match="from 0 up"):
        q.flip(-1)
    with pytest.raises(ChemError, match="of 2"):
        q.apply(q.start(2), q.flip(2))
    for place in (-1, 2):
        with pytest.raises(ChemError, match="of 2"):
            q.measure(q.start(2), place)


def test_rejects_states_that_are_none(q: Any) -> None:
    for bits in ((), (0, 2)):
        with pytest.raises(ChemError, match="names no state"):
            q.basis(*bits)
    with pytest.raises(ChemError, match="do not add up to 1"):
        q.measure({(0,): amplitude(2)}, 0)


def test_says_how_many_outcomes_it_can_follow(q: Any) -> None:
    full = [q.hadamard(k) for k in range(12)]
    assert len(q.run(q.start(13), *full)) == 4096
    with pytest.raises(ChemError, match="at most 4096"):
        q.run(q.start(13), *full, q.hadamard(12))


def test_a_gate_with_an_error_gives_chances_with_a_bound(q: Any) -> None:
    """An angle in radians has pi in it, so nothing after it is exact."""
    m = use("matrices")
    tilt = q.gate("tilt", m.diagonal(amplitude(1), phase(1)), 0)
    found = q.chances(q.run(q.start(1), q.hadamard(0), tilt, q.hadamard(0)))
    assert found[(0,)].error > 0
    assert abs(found[(0,)] + found[(1,)] - 1) < exact("1e-30")
    results = q.measure(q.run(q.start(1), q.hadamard(0), tilt, q.hadamard(0)), 0)
    assert set(results) == {(0,), (1,)}


def test_a_mixture_is_checked_before_it_is_used() -> None:
    mixed, m = use("mixed_states"), use("matrices")
    up = m.column(turn(0), 0)
    with pytest.raises(ChemError, match="add up to 1/2, not 1"):
        mixed.mixture((HALF, up))
    with pytest.raises(ChemError, match="need 4 rows, not 2"):
        mixed.part(m.identity(2) / 2, (2, 2), (0,))
    with pytest.raises(ChemError, match="no parts"):
        mixed.part(m.identity(4) / 4, (2, 2), (2,))
    raising = m.Matrix([[0, 1], [0, 0]])
    with pytest.raises(ChemError, match="can be measured"):
        mixed.average(raising, m.identity(2) / 2)
    with pytest.raises(ChemError, match="real eigenvalues"):
        mixed.none_negative(raising)


def test_a_measurement_is_checked_before_it_is_used() -> None:
    measurement, m = use("measurement"), use("matrices")
    up, down = m.column(turn(0), 0), m.column(0, turn(0))
    with pytest.raises(ChemError, match="do not add up to certainty"):
        measurement.sharp(up)
    ways, rho = measurement.sharp(up, down), up @ up.dagger
    with pytest.raises(ChemError, match="never found"):
        measurement.after(ways, rho, 1)
    with pytest.raises(ChemError, match="not a state"):
        measurement.chances(ways, m.identity(2))


def test_entanglement_is_judged_only_where_the_rule_holds() -> None:
    entanglement, m = use("entanglement"), use("matrices")
    with pytest.raises(ChemError, match="for two qubits"):
        entanglement.are_entangled(m.identity(8) / 8)
    with pytest.raises(ChemError, match="not a state"):
        entanglement.are_entangled(m.identity(4))
    with pytest.raises(ChemError, match="more than two states"):
        entanglement.pair_tangle(m.identity(4) / 4)
    with pytest.raises(ChemError, match="leave the far qubit alone"):
        use("nonlocality").no_message(entanglement.singlet, use("qubits").flip(1), 1)


def test_an_outcome_that_surely_cannot_happen_is_dropped_whatever_its_number(q: Any) -> None:
    """With a gate that has an error, the zeros are ordinary amplitudes and not exact ones."""
    m = use("matrices")
    tilt = q.gate("tilt", m.diagonal(amplitude(1), phase(1)), 0)
    state = q.run(q.basis(1), tilt, tilt)
    assert set(state) == {(1,)}
    assert set(q.measure(state, 0)) == {(1,)}


def test_refuses_to_say_what_follows_a_result_that_may_be_impossible(q: Any) -> None:
    """The error of a whole turn in radians hides whether 1 can be found at all."""
    m = use("matrices")
    whole = q.gate("whole", m.diagonal(amplitude(1), phase(2 * pi)), 0)
    state = q.run(q.start(1), q.hadamard(0), whole, q.hadamard(0))
    assert set(state) == {(0,), (1,)}
    with pytest.raises(ChemError, match="may be impossible"):
        q.measure(state, 0)


def test_entropy_does_not_depend_on_where_the_search_for_levels_looks() -> None:
    """This chance is the middle of the range that the search starts from."""
    mixed, m = use("mixed_states"), use("matrices")
    middle = exact("1004973/1994000")
    found = mixed.entropy(m.diagonal(middle, 1 - middle))
    assert abs(found - 1) < exact("0.001")


@pytest.mark.parametrize("places", [(-1,), (2,), (0, 0)])
def test_a_part_is_named_by_qubits_that_are_there(places: tuple[int, ...]) -> None:
    entanglement = use("entanglement")
    for look in (entanglement.seen_from, entanglement.shared_bits, entanglement.stands_alone):
        with pytest.raises(ChemError, match="no part made of qubits"):
            look(entanglement.singlet, *places)


def test_a_state_must_be_complete_before_its_parts_are_judged() -> None:
    entanglement = use("entanglement")
    twice = {(0, 0): turn(0) * 2}
    with pytest.raises(ChemError, match="do not add up to 1"):
        entanglement.tangle(twice, 0)
    with pytest.raises(ChemError, match="do not add up to 1"):
        entanglement.density(twice)


def test_rejects_chances_that_are_none_and_states_that_are_none() -> None:
    mixed, entanglement, m = use("mixed_states"), use("entanglement"), use("matrices")
    up, down = m.column(turn(0), 0), m.column(0, turn(0))
    with pytest.raises(ChemError, match="chance below zero"):
        mixed.mixture((exact(2), up), (exact(-1), down))
    with pytest.raises(ChemError, match="not a state"):
        mixed.mixture((exact(1), up * 2))
    with pytest.raises(ChemError, match="not a state"):
        mixed.entropy(m.diagonal(HALF, 0))
    with pytest.raises(ChemError, match="not a state"):
        entanglement.pair_tangle(m.identity(4))


def test_a_result_is_named_by_its_place_in_the_list() -> None:
    """Python would read -1 as the last one."""
    measurement, m = use("measurement"), use("matrices")
    up, down = m.column(turn(0), 0), m.column(0, turn(0))
    for result in (-1, 2):
        with pytest.raises(ChemError, match="has no result"):
            measurement.after(measurement.sharp(up, down), down @ down.dagger, result)
    with pytest.raises(ChemError, match="at least once"):
        measurement.chance_to_stay(HALF, 0)


def test_refuses_matrices_and_states_that_are_too_large(q: Any) -> None:
    entanglement = use("entanglement")
    with pytest.raises(ChemError, match="at most 8 qubits"):
        q.as_matrix(9, q.flip(0))
    with pytest.raises(ChemError, match="at most 8 qubits"):
        entanglement.density(entanglement.cat(9))
    with pytest.raises(ChemError, match="at most 16 can be checked"):
        use("mixed_states").entropy(entanglement.density(entanglement.cat(5)))
    full = q.run(q.start(7), *[q.hadamard(k) for k in range(7)])
    with pytest.raises(ChemError, match="at most 4096"):
        q.beside(full, full)
    # One qubit of a large state is still a small matrix.
    assert entanglement.tangle(entanglement.cat(40), 39) == 1


@pytest.mark.parametrize("number", [10**18 + 9, Fraction(10**18 + 9, 2)])
def test_the_best_root_of_a_large_prime_has_a_bound(number: int | Fraction) -> None:
    root = use("matrices").best_root(number)
    assert root.error > 0
    assert agrees(root**2, number)


def two_and_three() -> tuple[Any, Any, Any]:
    """A system of two states and one of three, each alone, and both as one matrix."""
    m = use("matrices")
    two = m.diagonal(exact("1/3"), exact("2/3"))
    three = m.diagonal(exact("1/2"), exact("3/8"), exact("1/8"))
    return two, three, m.together(two, three)


def test_the_parts_of_a_whole_are_taken_in_the_order_they_were_put_together() -> None:
    """Two and three make six in either order, but only one order gives the parts back."""
    m, mixed = use("matrices"), use("mixed_states")
    two, three, whole = two_and_three()
    assert m.same(mixed.part(whole, (2, 3), (0,)), two)
    assert m.same(mixed.part(whole, (2, 3), (1,)), three)
    turned = m.together(m.pauli_x, m.identity(3))
    for state in (whole, whole * 2 / 2, (whole + whole) / 2, turned @ whole @ turned.dagger):
        with pytest.raises(ChemError, match="put together from parts in another order"):
            mixed.part(state, (3, 2), (0,))


def test_a_state_made_from_a_column_remembers_its_parts_too() -> None:
    m, mixed = use("matrices"), use("mixed_states")
    state = m.together(m.column(1, 0), m.column(0, 0, 1))
    with pytest.raises(ChemError, match="in another order"):
        mixed.part(mixed.pure(state), (3, 2), (0,))
    later = use("time_evolution").evolved(state, m.identity(6), exact(1))
    with pytest.raises(ChemError, match="in another order"):
        mixed.part(mixed.pure(later), (3, 2), (0,))


def test_a_change_in_time_remembers_the_parts_of_its_energy() -> None:
    m, evolution = use("matrices"), use("time_evolution")
    *_, whole = two_and_three()
    other = m.together(m.identity(3), m.pauli_x)
    step = evolution.change(whole, exact(1))
    assert step.cuts == whole.cuts
    with pytest.raises(ChemError, match="in another order"):
        step @ other
    with pytest.raises(ChemError, match="in another order"):
        evolution.earlier_view(other, whole, exact(1))


def test_neighbouring_parts_may_be_taken_as_one_or_split_further() -> None:
    m, mixed = use("matrices"), use("mixed_states")
    _, three, whole = two_and_three()
    larger = m.together(m.identity(4) / 4, whole)
    for sizes, keep in (((4, 2, 3), (1,)), ((2, 2, 2, 3), (2,)), ((8, 3), (1,)), ((4, 6), (1,))):
        assert mixed.is_state(mixed.part(larger, sizes, keep))
    assert m.same(mixed.part(larger, (8, 3), (1,)), three)
    # What is left still knows its parts, here four and three.
    left = mixed.part(larger, (4, 2, 3), (0, 2))
    assert m.same(mixed.part(left, (4, 3), (1,)), three)
    with pytest.raises(ChemError, match="in another order"):
        mixed.part(left, (3, 4), (0,))


def test_parts_that_are_taken_as_one_still_know_where_each_of_them_ends() -> None:
    """Taking two parts out together must not make it possible to swap them afterwards."""
    m, mixed = use("matrices"), use("mixed_states")
    two = m.diagonal(exact("1/3"), exact("2/3"))
    three = m.diagonal(exact("1/2"), exact("3/8"), exact("1/8"))
    whole = m.together(m.together(two, three), two)
    for sizes, keep in (((6, 2), (0,)), ((2, 3, 2), (0, 1))):
        pair = mixed.part(whole, sizes, keep)
        assert m.same(mixed.part(pair, (2, 3), (0,)), two)
        with pytest.raises(ChemError, match="put together from parts in another order"):
            mixed.part(pair, (3, 2), (0,))
    # The same for a pair that is not the first, and for one that moves to another place.
    last = mixed.part(m.together(two, m.together(three, two)), (2, 6), (1, 0))
    assert m.same(mixed.part(last, (3, 2, 2), (0,)), three)
    with pytest.raises(ChemError, match="put together from parts in another order"):
        mixed.part(last, (2, 3, 2), (0,))


def test_parts_that_are_kept_in_another_order_are_remembered_in_that_order() -> None:
    m, mixed = use("matrices"), use("mixed_states")
    two, three, whole = two_and_three()
    swapped = mixed.part(whole, (2, 3), (1, 0))
    assert m.same(swapped, m.together(three, two))
    assert m.same(mixed.part(swapped, (3, 2), (1,)), two)
    with pytest.raises(ChemError, match="in another order"):
        mixed.part(swapped, (2, 3), (1,))


def test_matrices_on_parts_in_another_order_do_not_mix() -> None:
    m = use("matrices")
    *_, whole = two_and_three()
    other = m.together(m.identity(3), m.pauli_x)
    mixes: list[Callable[[], Any]] = [
        lambda: whole + other,
        lambda: whole - other,
        lambda: other @ whole,
    ]
    for combine in mixes:
        with pytest.raises(ChemError, match="in another order"):
            combine()
    # Nothing is known about how a plain matrix is made, so it fits everything.
    assert (m.identity(6) @ whole + m.identity(6)).shape == (6, 6)


def test_parts_have_at_least_one_state() -> None:
    m, mixed = use("matrices"), use("mixed_states")
    for sizes in ((-2, -3), (0, 6)):
        with pytest.raises(ChemError, match="at least one state"):
            mixed.part(m.identity(6) / 6, sizes, (0,))


def test_a_qubit_of_a_large_state_has_its_matched_pairs() -> None:
    entanglement = use("entanglement")
    (first, zero, zeros), (second, one, ones) = entanglement.matched_pairs(entanglement.cat(40), 39)
    assert first == second == exact("1/2")
    assert list(zero) == [(0,)] and list(zeros) == [(0,) * 39]
    assert list(one) == [(1,)] and list(ones) == [(1,) * 39]


def test_the_likelier_pair_comes_first() -> None:
    entanglement, third = use("entanglement"), use("matrices").root(exact("1/3"))
    pairs = entanglement.matched_pairs(
        {(0, 0): third, (1, 1): third * turn(exact("1/8")), (1, 0): third}, 0
    )
    assert pairs[0][0] > pairs[1][0]
    assert agrees(pairs[0][0] + pairs[1][0], 1)
    # The chances are (1 +- sqrt(1 - T)) / 2, and the tangle T is 4/9 here.
    assert agrees(pairs[0][0] - pairs[1][0], use("matrices").root(exact("5/9")))


def test_a_second_pair_that_an_error_hides_is_refused() -> None:
    """Whether the qubits share anything is open here, so no answer would be right."""
    entanglement = use("entanglement")
    little = Quantity.bounded(exact(0), (0,) * 7, exact("1e-12"))
    with pytest.raises(ChemError, match="may be zero or not, within the error of this state"):
        entanglement.matched_pairs({(0, 0): turn(0), (1, 1): turn(0) * little}, 0)


def test_matched_pairs_need_a_qubit_that_is_there_and_a_whole_state() -> None:
    entanglement = use("entanglement")
    with pytest.raises(ChemError, match="no part made of qubits"):
        entanglement.matched_pairs(entanglement.singlet, 2)
    with pytest.raises(ChemError, match="`place` must be a number, not True"):
        entanglement.matched_pairs(entanglement.singlet, True)
    with pytest.raises(ChemError, match="do not add up to 1"):
        entanglement.matched_pairs({(0, 0): turn(0), (1, 1): turn(0)}, 0)
