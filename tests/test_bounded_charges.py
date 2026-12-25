"""The charges of the second checker outside its polynomial primitives (ADR 129).

Exact numbers, matrices, tubes, runs and walks over atoms each charge the current budget before
they work: an operation on two numbers `_TERM` and the words of one times those of the other, a
visit of an atom `_TERM`, a pass over a formula `work._pass_work`. These tests hold each charge to
what it stands for, ask that a budget below it refuses before the work is done, and that the same
calls with no budget open do what they did before.
"""

import json
import random
import shutil
import subprocess
import sys
import time
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from conftest import add_normalized_construction
from test_bounded_work import _chain_lasts, _file, checked_alone, proved, written

from totum import certificates
from totum.certificates import (
    Tube,
    box_roots,
    check_linear_program_certificate,
    check_markov_certificate,
    check_spectral_certificate,
    crystallographic,
    exponentials,
    finite_states,
    laws,
    linear_programs,
    lyapunov,
    network_certificates,
    rank_certificates,
    spectral_certificates,
    work,
)
from totum.certificates.atom_reader import _read_atoms
from totum.certificates.atoms import Atom, _atoms_in, _in_order
from totum.certificates.core import Polynomial, Refused
from totum.certificates.driver import _Session
from totum.certificates.finite_states import _reaching
from totum.certificates.follows import _again, _carried
from totum.certificates.formulas import _TOO_MANY_TIMES
from totum.certificates.intervals import (
    _MOST_BITS,
    _TOO_MANY_BITS,
    _derivative,
    _exact_power,
    _exp_point,
    _interval_of,
    _interval_sum,
    _log_point,
    _rational_log_bounds,
    _scaled,
    _times_interval,
)
from totum.certificates.lets import _NUMBER_TOO_LARGE
from totum.certificates.placed import Placed
from totum.certificates.polynomials import _weight
from totum.certificates.rational import _determinant, _dot, _multiply_rational_matrices
from totum.certificates.rules_joined import _carried as _carried_by_links
from totum.certificates.rules_motion import _integral_over_cycle
from totum.certificates.same_for_all import _value_at
from totum.certificates.shapes import _AsWritten, _Keys
from totum.certificates.statements import Statement
from totum.certificates.steps import _STEP, Run
from totum.certificates.tubes import _product_work
from totum.certificates.work import (
    _CALL_TOO_MUCH,
    _DATA_TOO_MUCH,
    _KEPT_TOO_LARGE,
    _LAW_TOO_MUCH,
    _MOST_HELD,
    _TERM,
    _TOO_MUCH,
    _allowance,
    _Budget,
    _bytes,
    _current,
    _file_too_much,
    _number_work,
    _opened,
    _pass_work,
    _statement_bytes,
    _TooMuchWork,
    _words,
    recording,
    unbounded,
)
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten


@contextmanager
def _nothing() -> Iterator[None]:
    """A block that asks nothing of what it raises: a call that does not raise passes."""
    yield


NUMBER = "a number is a whole number or a fraction a/b, with at most 4,300 digits in each"


def spent(call: Callable[..., Any], *arguments: Any) -> tuple[Any, int]:
    """What a call gives, and the units that it spends from a budget that never runs out."""
    budget = _Budget(10**18, _TOO_MUCH)
    with _opened(budget):
        found = call(*arguments)
    return found, budget.spent()


def refused_within(units: int, call: Callable[..., Any], *arguments: Any) -> str:
    """The words with which a call is refused by a budget of `units`."""
    with _opened(_Budget(units, _TOO_MUCH)), pytest.raises(_TooMuchWork) as refused:
        call(*arguments)
    return str(refused.value)


# --- Passes over a formula. --------------------------------------------------------------------


def test_a_pass_over_the_atoms_of_a_formula_is_charged_as_a_pass() -> None:
    a: Polynomial = {((0, 1), (2, 3)): Fraction(1), ((1, 1),): Fraction(-2), (): Fraction(5)}
    found, units = spent(_atoms_in, a)
    assert found == {0, 1, 2} and units == _pass_work(a) == 10 + (10 + 2) + (10 + 1) + 10
    assert spent(lambda: list(_in_order(a)))[1] == _pass_work(a)
    assert refused_within(_pass_work(a) - 1, _atoms_in, a) == _TOO_MUCH
    # With no budget open, nothing is spent and nothing is refused, as before.
    assert _atoms_in(a) == {0, 1, 2}


# --- Exact numbers in intervals. ---------------------------------------------------------------


def test_a_sum_and_a_product_of_intervals_are_charged_by_the_words_of_their_ends() -> None:
    big = Fraction(2**200 + 1, 3)
    a, b = (Fraction(1, 2), big), (Fraction(-1), Fraction(1))
    assert spent(_interval_sum, a, b) == (
        (Fraction(-1, 2), big + 1),
        _number_work(a[0], b[0]) + _number_work(a[1], b[1]),
    )
    found, units = spent(_times_interval, a, b)
    assert found == (-big, big)
    assert units == 10 * _TERM + 4 * _words(big) * 1
    assert spent(_scaled, a, Fraction(-3))[1] == 4 * _TERM + 2 * _words(big) * 1
    assert refused_within(units - 1, _times_interval, a, b) == _TOO_MUCH


def test_a_power_is_charged_by_the_words_that_it_will_have_after_its_bits_are_asked() -> None:
    three = Fraction(3, 7)
    found, units = spent(_exact_power, three, 1000)
    # The top and the bottom apart, each by its squares, of at most half the words of its power,
    # and its products with the part, one for each bit of the power.
    words = [1 + 1000 * part.bit_length() // 64 for part in (3, 7)]
    expected = 2 * _TERM + sum(w * w // 3 + w * 1 * (1000).bit_length() for w in words)
    assert found == three**1000 and units == expected
    # One over the cap is refused for its size, in its own words, before any of it is spent.
    with _opened(_Budget(1, _TOO_MUCH)), pytest.raises(Refused, match="131,072 bits"):
        _exact_power(Fraction(3), _MOST_BITS)
    assert str(_TOO_MANY_BITS).startswith("an exact bound would need more than 131,072 bits")
    assert refused_within(units - 1, _exact_power, three, 1000) == _TOO_MUCH


def test_a_formula_over_a_box_is_charged_for_each_power_product_and_sum() -> None:
    x = {((0, 2),): Fraction(1), ((0, 1),): Fraction(-3), (): Fraction(1, 7)}
    box = {0: (Fraction(-1, 3), Fraction(5, 2))}
    found, units = spent(_interval_of, x, box)
    assert found == _interval_of(x, box)

    # A pass over it. x^2: the power of each end, of one word each, and the most of the two, as
    # the box holds 0; it is not multiplied by 1, scaled by 1 or added to 0. -3 x: the power of
    # each end, its scale by -3, and its sum with x^2, end by end. 1/7: its sum, end by end.
    def raised(power: int) -> int:
        # Of each part, of one word: no square to speak of, and a product for each bit of power.
        return 2 * _TERM + 2 * power.bit_length()

    most = _number_work(Fraction(1, 9), Fraction(25, 4))
    sums = 2 * 2 * (_TERM + 1)
    assert units == _pass_work(x) + 2 * raised(2) + most + 2 * raised(1) + (4 * _TERM + 2) + sums
    # At an exact point, as at a witness, one number twice, each is made once.
    three = Fraction(3)
    found, once = spent(_interval_of, x, {0: (three, three)})
    assert found == (Fraction(1, 7), Fraction(1, 7))
    assert once == _pass_work(x) + raised(2) + raised(1) + 3 * (_TERM + 1)


def test_the_series_of_exp_and_log_are_charged_by_their_grid() -> None:
    _, small = spent(_exp_point, Fraction(1, 3), 2**96)
    _, large = spent(_exp_point, Fraction(1, 3), 2**2000)
    # More terms, each of more words: much more than in proportion to the grid's bits.
    assert large > 1000 * small
    assert refused_within(small - 1, _exp_point, Fraction(1, 3), 2**96) == _TOO_MUCH
    assert spent(_log_point, Fraction(7, 2), 2**96)[0] == _log_point(Fraction(7, 2), 2**96)
    assert refused_within(1_000_000, _log_point, Fraction(7, 2), 2**10_000) == _TOO_MUCH
    huge = Fraction(2**5000 + 3, 3**2000)
    assert refused_within(10_000, _rational_log_bounds, huge) == _TOO_MUCH
    assert spent(_rational_log_bounds, huge)[0] == _rational_log_bounds(huge)


def test_the_derivative_of_a_polynomial_charges_each_number_that_it_works_out() -> None:
    big = Fraction(2**300, 7)
    a: Polynomial = {((0, 3),): big, ((0, 1), (1, 1)): Fraction(2), ((1, 2),): Fraction(1)}
    found, units = spent(_derivative, a, 0)
    assert found == {((0, 2),): 3 * big, ((1, 1),): Fraction(2)}
    # The pass, and for each term with the atom: its number times its power, and the sum.
    assert units == (
        _pass_work(a)
        + _number_work(big, 3)
        + _number_work(0, 3 * big)
        + _number_work(Fraction(2), 1)
        + _number_work(0, Fraction(2))
    )


# --- Matrices and the certificates that stand alone. -------------------------------------------


def _determinant_as_before(rows: list[list[Fraction]]) -> Fraction:
    """The determinant by the elimination that `rational._determinant` makes, uncharged."""
    size, table, result = len(rows), [list(row) for row in rows], Fraction(1)
    for column in range(size):
        pivot = next((row for row in range(column, size) if table[row][column]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != column:
            table[column], table[pivot] = table[pivot], table[column]
            result = -result
        value = table[column][column]
        result *= value
        for row in range(column + 1, size):
            scale = table[row][column] / value
            for index in range(column + 1, size):
                table[row][index] -= scale * table[column][index]
    return result


def test_a_determinant_charges_each_row_before_it_is_worked_and_is_the_same_number() -> None:
    chooser = random.Random(129)
    for _ in range(200):
        size = chooser.randrange(1, 7)
        # Many zeros, so that rows and entries that nothing changes are passed over.
        rows = [
            [
                Fraction(0)
                if chooser.random() < 0.4
                else Fraction(chooser.randrange(-9, 10), chooser.randrange(1, 5))
                for _ in range(size)
            ]
            for _ in range(size)
        ]
        if chooser.random() < 0.2:
            rows[-1] = list(rows[0])
        found, units = spent(_determinant, rows)
        assert found == _determinant_as_before(rows)
        assert units >= _TERM * size
    rows = [
        [Fraction(chooser.getrandbits(400) + 1, chooser.getrandbits(300) + 1) for _ in range(12)]
        for _ in range(12)
    ]
    found, units = spent(_determinant, rows)
    assert found == _determinant_as_before(rows) and found != 0
    assert refused_within(units // 2, _determinant, rows) == _TOO_MUCH
    assert spent(_multiply_rational_matrices, rows, rows)[1] > 12**3 * _number_work(
        rows[0][0], rows[0][0]
    )
    # A matrix of three diagonals: each row below the pivot but one is zero there, and is passed
    # over, so its determinant costs as its rows, not as their cube.
    band = [
        [Fraction(2 if i == j else -1 if abs(i - j) == 1 else 0) for j in range(60)]
        for i in range(60)
    ]
    found, units = spent(_determinant, band)
    assert found == 61 and units < 60 * 60 * 3 * _TERM


def _reaching_as_before(rows: list[list[Fraction]], targets: set[int]) -> set[int]:
    """The states that reach a target, grown by a pass over every state until none is added."""
    reached = set(targets)
    while True:
        grown = {
            state
            for state, row in enumerate(rows)
            if state not in reached and any(p > 0 and t in reached for t, p in enumerate(row))
        }
        if not grown:
            return reached
        reached |= grown


def test_the_states_that_reach_a_target_are_found_by_one_search_back() -> None:
    chooser = random.Random(1290)
    for _ in range(300):
        size = chooser.randrange(1, 12)
        rows = [[Fraction(chooser.random() < 0.2) for _ in range(size)] for _ in range(size)]
        targets = set(chooser.sample(range(size), chooser.randrange(1, size + 1)))
        assert _reaching(rows, targets) == _reaching_as_before(rows, targets)
    # Three hundred states in a line, each into the next: once, and not once for each state.
    line = 300
    data = {
        "kind": "absorption",
        "transition": [
            ["1" if j == min(i + 1, line - 1) else "0" for j in range(line)] for i in range(line)
        ],
        "targets": [line - 1],
        "values": ["1"] * line,
    }
    began = time.process_time()
    assert check_markov_certificate(data)
    assert time.process_time() - began < 3


_CERTIFICATES = [
    (box_roots, "check_krawczyk_certificate", "_check_krawczyk_certificate"),
    (crystallographic, "check_crystallographic_certificate", "_check_crystallographic_certificate"),
    (exponentials, "check_exponential_certificate", "_check_exponential_certificate"),
    (exponentials, "check_linear_motion_certificate", "_check_linear_motion_certificate"),
    (finite_states, "check_markov_certificate", "_check_markov_certificate"),
    (finite_states, "check_state_certificate", "_check_state_graph"),
    (linear_programs, "check_linear_program_certificate", "_check_linear_program_certificate"),
    (lyapunov, "check_instability_certificate", "_check_instability_certificate"),
    (lyapunov, "check_routh_hurwitz_certificate", "_check_routh_hurwitz_certificate"),
    (lyapunov, "check_stability_certificate", "_check_stability_certificate"),
    (network_certificates, "check_network_certificate", "_ask"),
    (rank_certificates, "check_rank_certificate", "_check_rank_certificate"),
    (
        rank_certificates,
        "check_partial_derivative_certificate",
        "_check_partial_derivative_certificate",
    ),
    (spectral_certificates, "check_spectral_certificate", "_spectral_claim"),
]
"""Each public check of a certificate, and what it calls first, which these tests stand in for."""


@pytest.mark.parametrize(("module", "public", "inside"), _CERTIFICATES)
def test_each_certificate_check_takes_an_allowance_by_the_size_of_its_data(
    module: Any, public: str, inside: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen: list[Any] = []

    def look(*arguments: Any) -> None:
        seen.append(_current())
        raise Refused("seen")

    monkeypatch.setattr(module, inside, look)
    data = {"rows": [["1/2", "3"]], "kind": "x"}
    check = getattr(certificates, public)
    assert check is getattr(module, public)
    # The network's check refuses by raising; the others say False.
    raising = public == "check_network_certificate"
    outer = _Budget(1_000, _TOO_MUCH)
    for around in (_nothing(), _opened(outer), unbounded()):
        with around, pytest.raises(Refused) if raising else _nothing():
            assert check(data) is False
    first, inner, none = seen
    assert first is not None and first.allowance == _allowance(_bytes(data))
    assert first.why == _DATA_TOO_MUCH and first.parent is None
    # Inside a budget it spends from that one, and inside `unbounded()` from none.
    assert (inner, none) == (outer, None)


# --- What a run keeps, and what it walks. --------------------------------------------------------


X = [["1", [[0, 1]]]]
"""The first atom, as a polynomial in the file."""
X_SQUARED_PLUS_ONE = [["1", [[0, 2]]], ["1", []]]


def _numbers(atoms: list[Any], always: list[Any], proofs: list[Any]) -> dict[str, Any]:
    """A file of one claim about numbers, written by hand."""
    statement = {
        "rule": "numbers",
        "proofs": proofs,
        "given": [],
        "always": always,
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "atoms": atoms,
    }
    return add_normalized_construction(
        {
            "format": 2,
            "theorems": [{"name": "t", "file": "", "shows": [0]}],
            "statements": [statement],
        }
    )


def test_the_facts_of_a_run_are_kept_while_it_lasts_and_given_back_after() -> None:
    atoms = [Atom("unknown", "x")]
    budget = _Budget(10**12, _TOO_MUCH)
    with _opened(budget):
        run = Run(atoms, [])
        run.go([["given", ">", X_SQUARED_PLUS_ONE, True], ["square", 0]])
        kept = sum(_weight(of) for _, of in run.facts)
        # x^2 + 1, and its square x^4 + 2 x^2 + 1: a unit for each term and each factor.
        assert budget.kept == kept == (2 + 1) + (2 + 2 + 1)
        # A proof inside a proof: the facts of both are kept while both last.
        inside = run._between(0, {}, {(): Fraction(1)}, [])
        assert len(inside.facts) == 2
        assert budget.kept == kept + sum(_weight(of) for _, of in inside.facts)
        del inside
        assert budget.kept == kept
        # Facts that are set, rather than added, are kept as they are.
        run.facts = [(">", {((0, 1),): Fraction(1)})]
        assert budget.kept == 2
        del run
        assert budget.kept == 0


def test_a_run_that_keeps_too_much_is_refused_in_the_words_of_what_is_kept() -> None:
    budget = _Budget(10**12, _TOO_MUCH)
    budget.keep(_MOST_HELD - 5)
    with _opened(budget):
        run = Run([Atom("unknown", "x")], [])
        run.go([["given", ">", X_SQUARED_PLUS_ONE, True]])
        with pytest.raises(_TooMuchWork) as refused:
            run.go([["square", 0]])
    assert str(refused.value) == _KEPT_TOO_LARGE


def test_a_value_that_one_proof_shows_is_not_there_for_another_proof() -> None:
    """Each run begins with what has a value whatever is shown, and no other: an atom that one
    proof lets exist has no value in the next proof of the same statement."""
    atoms = [{"name": "x"}, {"inverse": X_SQUARED_PLUS_ONE}]
    over = [["1", [[0, 2], [1, 1]]], ["1", [[1, 1]]]]
    always = [[">", X_SQUARED_PLUS_ONE], [">", over]]
    first = ["sum", ">", X_SQUARED_PLUS_ONE, [["1", [], [X]], ["1", [], []]]]
    lets_it_exist = [first, ["exists", 1, 0], first]
    second = [["sum", ">", over, [["1", [], []]]]]
    shown = certificates.check(
        _numbers(atoms, always, [lets_it_exist, [first, ["exists", 1, 0], *second]])
    )
    assert not shown.problems
    refused = certificates.check(_numbers(atoms, always, [lets_it_exist, second]))
    assert refused.problems == ["t: it uses what may have no value"]


def test_a_number_of_a_sum_is_read_as_every_number_of_the_file() -> None:
    atoms = [{"name": "x"}]
    always = [[">=", X_SQUARED_PLUS_ONE]]
    for number in ("1e3", "0.5", "1_0", " 1"):
        proof = [["sum", ">=", X_SQUARED_PLUS_ONE, [[number, [], [X]], ["1", [], []]]]]
        assert certificates.check(_numbers(atoms, always, [proof])).problems == [f"t: {NUMBER}"]
    proof = [["sum", ">=", X_SQUARED_PLUS_ONE, [["1", [], [X]], ["2/2", [], []]]]]
    assert not certificates.check(_numbers(atoms, always, [proof])).problems


# --- Walks over the atoms of a statement. --------------------------------------------------------


def _chain(depth: int) -> list[Atom]:
    """x, and then each the sine of the one before: a chain of atoms each made of one."""
    atoms = [Atom("unknown", "x")]
    for n in range(depth):
        atoms.append(Atom("sin", of={((n, 1),): Fraction(1)}))
    return atoms


def test_a_key_charges_each_atom_that_it_works_out_whatever_was_worked_out_before() -> None:
    atoms = _chain(50)
    first = spent(_Keys(atoms).atom, 50)
    # The shapes are in the table now, and a new walk is charged as much: each statement pays for
    # its own atoms, so its charges do not depend on what was checked before it.
    again = spent(_Keys(atoms).atom, 50)
    assert first[0] is again[0] and first[1] == again[1] >= 51 * _TERM
    keys = _Keys(atoms)
    keys.atom(50)
    assert spent(keys.atom, 50)[1] == 0
    formula = {((0, 1), (50, 2)): Fraction(3), (): Fraction(-1)}
    assert spent(_Keys(atoms).formula, formula)[1] > first[1]


def test_numbers_of_terms_that_are_one_as_written_are_added_by_the_charged_sum() -> None:
    atoms = [Atom("unknown", "x"), Atom("unknown", "y")]
    written = _AsWritten(atoms, {0: "a", 1: "a"}, ())
    big = Fraction(2**500, 3)
    # x and y are both named a, so the two terms are one, with their numbers added.
    shape, units = spent(written.formula, {((0, 1),): big, ((1, 1),): Fraction(1)})
    assert shape is _AsWritten(atoms, {0: "a", 1: "a"}, ()).formula({((0, 1),): big + 1})
    assert units >= _number_work(big, 1) + _number_work(0, big)


def test_a_look_through_the_atoms_for_one_that_is_there_is_charged_for_each_atom() -> None:
    here = _chain(200)
    of = {((150, 1),): Fraction(1)}
    found, units = spent(_again, here, "sin", of)
    assert found == {((151, 1),): Fraction(1)}
    # Each atom is looked at, and each sine before the one that is found compared with it.
    assert units == _TERM * len(here) + 151 * (_TERM + 1)
    assert refused_within(_TERM * len(here), _again, here, "sin", of) == _TOO_MUCH


def test_what_carried_makes_again_is_kept_while_it_works_and_given_back_after() -> None:
    there = _chain(30)
    budget = _Budget(10**12, _TOO_MUCH)
    with _opened(budget):
        found = _carried(there, there, {((30, 1),): Fraction(1)}, {0: {((0, 1),): Fraction(1)}})
    assert found == {((30, 1),): Fraction(1)} and budget.kept == 0
    full = _Budget(10**12, _TOO_MUCH)
    full.keep(_MOST_HELD - 10)
    with _opened(full), pytest.raises(_TooMuchWork) as refused:
        _carried(there, there, {((30, 1),): Fraction(1)}, {0: {((0, 1),): Fraction(1)}})
    assert str(refused.value) == _KEPT_TOO_LARGE


# --- Rules about a motion. -----------------------------------------------------------------------


def _carried_as_before(s: Statement, followed: set[int]) -> bool:
    """`rules_joined._carried` by passes over all the rates until none is added, as it was."""
    carried = followed & s.rates.keys()
    if any(not _atoms_in(s.rates[atom]) <= s.rates.keys() | s.fixed for atom in carried):
        return False
    more = True
    while more:
        more = False
        for atom, rate in s.rates.items():
            if atom not in carried and _atoms_in(rate) <= carried | s.fixed:
                carried.add(atom)
                more = True
    return carried >= s.rates.keys()


def test_what_a_joined_carries_is_found_in_one_pass_and_is_what_passes_found() -> None:
    chooser = random.Random(12_900)
    for _ in range(2_000):
        size = chooser.randrange(1, 9)
        atoms = [Atom("unknown", f"x{n}") for n in range(size)] + [
            Atom("root", of={((0, 1),): Fraction(1)})
        ]
        moving = set(chooser.sample(range(size), chooser.randrange(0, size + 1)))
        fixed = set(range(size)) - moving if chooser.random() < 0.5 else set()
        rates: dict[int, Polynomial] = {}
        for atom in sorted(moving):
            leans = sorted(chooser.sample(range(size + 1), 2))
            rates[atom] = {tuple((part, 1) for part in leans): Fraction(1), (): Fraction(1)}
            if chooser.random() < 0.3:
                rates[atom] = {(): Fraction(2)}
        s = Statement("joined", atoms, [], [], [], [], [], rates, fixed)
        followed = set(chooser.sample(range(size + 1), chooser.randrange(0, size + 2)))
        assert _carried_by_links(s, set(followed)) == _carried_as_before(s, set(followed))
    # A chain of rates, each leaning on the next: one pass, and not one for each link of it.
    long = 2_000
    atoms = [Atom("unknown", f"x{n}") for n in range(long)]
    chain: dict[int, Polynomial] = {n: {((n + 1, 1),): Fraction(1)} for n in range(long - 1)}
    s = Statement("joined", atoms, [], [], [], [], [], chain, {long - 1})
    assert spent(_carried_by_links, s, set())[1] < 1_000 * long


def test_an_integral_over_a_cycle_adds_and_divides_its_numbers_charged() -> None:
    big = Fraction(2**300 + 1, 7)
    rate = {((0, 2), (1, 1)): big, ((1, 1),): Fraction(1), (): Fraction(3)}
    found, units = spent(_integral_over_cycle, rate, 0, 2)
    assert found == {((1, 1), (2, 3)): big / 3, ((1, 1), (2, 1)): Fraction(1), ((2, 1),): 3}
    assert units >= _pass_work(rate) + _number_work(big, 3) + _number_work(0, big / 3)


# --- Laws. ---------------------------------------------------------------------------------------


def _core_law(name: str, **more: Any) -> dict[str, Any]:
    """A law of the core, with a source and nothing to prove."""
    return {
        "name": name,
        "file": "",
        "standing": "core",
        "source": "a book",
        "atoms": [],
        "parameters": [],
        "range": [],
        "claim": None,
        "uses": [],
        "ranges": [],
        "proof": [],
        **more,
    }


def _with_laws(*laws: Any) -> dict[str, Any]:
    return {"format": 2, "theorems": [], "statements": [], "laws": list(laws)}


def test_each_law_is_checked_with_a_budget_of_its_own_and_recorded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seen: list[Any] = []

    def look(data: Any) -> Any:
        seen.append(_current())
        return _read_atoms(data)

    monkeypatch.setattr(laws, "_read_atoms", look)
    first, second = _core_law("first"), _core_law("second", source="another " * 50)
    whole = _Budget(10**12, _TOO_MUCH)
    with recording() as found, _opened(whole):
        checked = certificates.check(_with_laws(first, second))
    assert not checked.problems and checked.laws == [("first", "core"), ("second", "core")]
    assert [budget.why for budget in seen] == [_LAW_TOO_MUCH, _LAW_TOO_MUCH]
    assert [budget.allowance for budget in seen] == [
        _allowance(_statement_bytes(first)),
        _allowance(_statement_bytes(second)),
    ]
    assert all(budget.parent is whole for budget in seen)
    assert [(one.kind, one.number, one.allowance) for one in found] == [
        ("law", 0, seen[0].allowance),
        ("law", 1, seen[1].allowance),
    ]


def test_a_law_nested_deeper_than_a_statement_may_is_refused_as_it_is_read() -> None:
    deep: Any = []
    for _ in range(200):
        deep = [deep]
    checked = certificates.check(_with_laws(_core_law("deep", atoms=deep)))
    assert checked.problems == ["a statement nests at most 200 levels deep"]
    shallow: Any = []
    for _ in range(198):
        shallow = [shallow]
    assert certificates.check(_with_laws(_core_law("shallow", atoms=shallow))).problems != [
        "a statement nests at most 200 levels deep"
    ]


# --- Tubes. --------------------------------------------------------------------------------------


def _tube(terms: int, many: int, number: int = 3) -> Tube:
    """A tube of `terms` terms, each a power of one of s1 ... s_many, and time to its power."""
    found = {(0,) * (many + 1): 0}
    for n in range(terms):
        powers = [n % 3] + [0] * many
        powers[1 + n % many] = 1 + n // (3 * many)
        found[tuple(powers)] = number + n
    return Tube(found, 1, 2**40)


def test_a_product_of_tubes_charges_each_pair_of_terms_before_it_is_made() -> None:
    a, b = _tube(30, 4), _tube(40, 4)
    most = [10, 100, 4]
    found, units = spent(a.times, b, most)
    assert found == a.times(b, most)
    # Each pair of terms, its powers and its numbers.
    assert units >= (len(a.terms) - 1) * (len(b.terms) - 1) * (_TERM + 5)
    assert refused_within(units // 2, a.times, b, most) == _TOO_MUCH


def test_a_product_of_tubes_may_not_make_more_than_a_statement_may_hold() -> None:
    a, b = _tube(300, 4), _tube(300, 4)
    most = [10, 1000, 4]
    full = _Budget(10**12, _TOO_MUCH)
    full.keep(_MOST_HELD - 10_000)
    with _opened(full), pytest.raises(_TooMuchWork) as refused:
        a.times(b, most)
    assert str(refused.value) == _KEPT_TOO_LARGE
    assert len(a.times(b, most).terms) * 6 > 10_000


def test_a_public_method_of_a_tube_takes_an_allowance_of_its_own() -> None:
    huge = _tube(2_000, 4)
    with pytest.raises(_TooMuchWork) as refused:
        huge.times(huge, [10, 10**6, 4])
    assert str(refused.value) == _CALL_TOO_MUCH
    with unbounded():
        assert huge.size() == sum(map(abs, huge.terms.values()))


# --- Numbers the same for all, and the public methods of runs. ---------------------------------


def _value_as_before(s: Statement, formula: Polynomial, values: dict[int, Fraction]) -> Fraction:
    """`same_for_all._value_at` as it was: each atom worked out again for each way down to it, in
    calls."""

    def total(of: Polynomial) -> Fraction:
        found = Fraction(0)
        for monomial, number in of.items():
            term = number
            for atom, power in monomial:
                term *= value(atom) ** power
            found += term
        return found

    def value(atom: int) -> Fraction:
        one = s.atoms[atom]
        if one.kind in ("unknown", "whole"):
            if atom not in values:
                raise Refused("the witness gives no value to what a number is made of")
            return values[atom]
        below = total(one.of)
        if below == 0:
            raise Refused("a formula of a number has no value at the witness")
        return 1 / below

    return total(formula)


def _outcome(call: Callable[..., Any], *arguments: Any) -> Any:
    try:
        return call(*arguments)
    except Refused as refused:
        return str(refused)


def test_a_number_at_a_witness_works_each_atom_out_once_with_the_same_value() -> None:
    chooser = random.Random(121)
    for _ in range(300):
        atoms = [Atom("unknown", f"x{n}") for n in range(3)]
        for _ in range(chooser.randrange(1, 8)):
            parts = chooser.sample(range(len(atoms)), min(len(atoms), 2))
            of: Polynomial = {
                ((part, chooser.randrange(1, 3)),): Fraction(chooser.randrange(-2, 3))
                for part in parts
            }
            of[()] = Fraction(chooser.randrange(-2, 3))
            atoms.append(Atom("inverse", of=of))
        values = {n: Fraction(chooser.randrange(-3, 4)) for n in range(3) if chooser.random() < 0.9}
        s = Statement("numbers", atoms, [], [], [], [], [], {}, set())
        formula = {((len(atoms) - 1, 1),): Fraction(1), ((0, 1),): Fraction(2)}
        assert _outcome(_value_at, s, formula, values) == _outcome(
            _value_as_before, s, formula, values
        )
    # A chain of one over a formula of the one before, in which each is twice: as many ways down
    # to the first as 2 to the length, but each atom is worked out once, with no call in a call.
    atoms = [Atom("unknown", "x")]
    for n in range(4_095):
        twice: Polynomial = {((n, 1),): Fraction(0), ((n, 2),): Fraction(0), (): Fraction(1)}
        atoms.append(Atom("inverse", of=twice))
    s = Statement("numbers", atoms, [], [], [], [], [], {}, set())
    found, units = spent(_value_at, s, {((4_095, 1),): Fraction(1)}, {0: Fraction(1)})
    assert found == 1 and units < 4_096 * 1_000


def test_each_public_method_of_a_run_and_of_what_it_places_takes_an_allowance_of_its_own() -> None:
    methods: list[object] = [Run.__init__, Run.go, Run.last, Run.fact, Run.read, Run.same]
    methods += [Placed.__init__, Placed.put, Placed.ask_for, Placed.ask_for_premises]
    methods += [Placed.ask_for_bounds, Tube.plus, Tube.times, Tube.size, Tube.least, Tube.at]
    methods += [Tube.when, Tube.slope]
    for method in methods:
        assert hasattr(method, "__wrapped__"), method
    many = [Atom("unknown", f"x{n}") for n in range(600_000)]
    with pytest.raises(_TooMuchWork) as refused:
        Run(many, [])
    assert str(refused.value) == _CALL_TOO_MUCH


def test_a_product_of_tubes_may_have_a_tube_with_no_term() -> None:
    """The prover makes tubes of no term, and multiplies them: the charge asks either for the
    powers of a term."""
    other = _tube(3, 2)
    empty = Tube({}, 0, other.one)
    assert empty.times(other, [3, 3, 1]) == other.times(empty, [3, 3, 1]) == empty


def test_a_sum_of_products_passes_over_zeros_and_is_the_same_sum() -> None:
    chooser = random.Random(97)
    for _ in range(500):
        pairs = [
            (
                Fraction(chooser.randrange(-3, 4), chooser.randrange(1, 4)),
                Fraction(chooser.randrange(-2, 3)),
            )
            for _ in range(chooser.randrange(0, 12))
        ]
        found, units = spent(_dot, pairs)
        assert found == sum((x * y for x, y in pairs), Fraction())
        # Each product, and each sum, of a pair with no zero in it.
        total, charged = Fraction(), 0
        for x, y in pairs:
            if x and y:
                charged += _number_work(x, y) + _number_work(total, x * y)
                total += x * y
        assert units == charged


# --- Files that ask too much, each checked by the checker's folder alone, in a process of its own.


@pytest.fixture(scope="module")
def alone(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The checker's folder, copied where nothing else of Totum is."""
    folder = tmp_path_factory.mktemp("checker")
    shutil.copytree(
        Path(certificates.__file__).parent,
        folder / "certificates",
        ignore=shutil.ignore_patterns("__pycache__"),
    )
    return folder


_CERTIFICATE = """
import json, resource, sys, time
sys.path.insert(0, sys.argv[1])
import certificates
with open(sys.argv[2], encoding="utf-8") as source:
    data = json.load(source)
began = time.process_time()
taken = getattr(certificates, sys.argv[3])(data)
took = time.process_time() - began
# Linux keeps the parent's high-water mark in ru_maxrss across fork and exec, so a process
# started from a large test worker would report the worker's memory. VmHWM is this process's own.
try:
    with open("/proc/self/status", encoding="ascii") as status:
        peak = next(int(line.split()[1]) * 1024 for line in status if line.startswith("VmHWM:"))
except OSError:
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak *= 1 if sys.platform == "darwin" else 1024
print(json.dumps({"taken": taken, "seconds": took, "peak": peak}))
"""
"""Check one certificate with a public check of the checker's folder alone, with no budget open:
say whether it took it, its CPU time, and the most memory that the process held."""


def certificate_alone(
    alone: Path, check: str, data: Any, *, seconds: float = 2, megabytes: int = 100
) -> bool:
    """Whether the public check `check` of the checker alone takes a certificate, in a process of
    its own, which must do it within `seconds` of CPU and `megabytes`."""
    path = alone / "certificate.json"
    path.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    run = [sys.executable, "-I", "-c", _CERTIFICATE, str(alone), str(path), check]
    done = subprocess.run(run, capture_output=True, text=True, check=True, timeout=300)
    found = json.loads(done.stdout)
    assert found["seconds"] < seconds, found
    assert found["peak"] < megabytes * 2**20, found
    taken: bool = found["taken"]
    return taken


def _shown(statement: Any) -> Any:
    """A file of one statement, which a theorem `t` shows, with its literal construction."""
    data = {"format": 2, "theorems": [{"name": "t", "file": "", "shows": [0]}]}
    return add_normalized_construction({**data, "statements": [statement]})


def _given(atoms: list[Any], given: list[Any], proof: list[Any], witness: list[Any]) -> Any:
    """Given `given` > 0, that it is > 0 always, by `proof`, at `witness`."""
    return {
        "rule": "numbers",
        "proofs": [proof],
        "given": [[">", given]],
        "always": [[">", given]],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": witness,
        "atoms": atoms,
    }


def _fat(first: int, terms: int, factors: int) -> list[Any]:
    """y_1 z_1 ... z_k + ... + y_m z_1 ... z_k, of `terms` terms of `factors` + 1 factors each, in
    atoms numbered from `first`: its square has about half the square of its terms, each with
    twice its factors, so it is much to keep for few products."""
    zs = [[first + terms + j, 1] for j in range(factors)]
    return [["1", [[first + i, 1], *zs]] for i in range(terms)]


def _ones(first: int, count: int) -> list[Any]:
    return [[n, "1"] for n in range(first, first + count)]


def test_squares_kept_in_one_proof_are_refused_once_they_keep_too_much(alone: Path) -> None:
    """Three squares of a sum of 301 terms of 51 factors each, all kept as facts: each square
    weighs 2.3 million, which a statement may make, and what the proof keeps passes 4,500,000
    (ADR 129). Measured: 2.0 to 2.6 s and 360 MB, on a machine at a load of 28."""
    atoms = [{"name": f"y{i}"} for i in range(301)] + [{"name": f"z{j}"} for j in range(50)]
    fat = _fat(0, 301, 50)
    proof = [["given", ">", fat, True], ["square", 0], ["square", 0], ["square", 0]]
    statement = _given(atoms, fat, proof, _ones(0, 351))
    problems, _, _ = checked_alone(alone, _shown(statement), seconds=10, megabytes=600)
    assert problems == [f"t: {_KEPT_TOO_LARGE}"]


def test_squares_kept_in_proofs_inside_proofs_count_together(alone: Path) -> None:
    """A square kept in a proof, one in the proof of an increase inside it, and one in the proof
    of an increase inside that: three runs alive at once, none of which keeps too much alone.
    Measured: 2.3 to 2.5 s and 360 MB."""
    atoms = [{"name": "x"}, {"name": "w"}]
    atoms += [{"name": f"y{i}"} for i in range(246)] + [{"name": f"z{j}"} for j in range(50)]
    fat = _fat(2, 246, 50)
    one = [["1", []]]
    above = ["sum", ">", one, [["1", [], []]]]
    innermost = [["import", 2], ["square", 2]]
    inner = [
        ["import", 0],
        ["square", 2],
        above,
        ["increases", 1, [], one, [["1", [[1, 1]]]], 4, innermost],
    ]
    proof = [
        ["given", ">", fat, True],
        ["square", 0],
        above,
        ["increases", 0, [], one, [["1", [[0, 1]]]], 2, inner],
    ]
    statement = _given(atoms, fat, proof, _ones(2, 296))
    problems, _, _ = checked_alone(alone, _shown(statement), seconds=10, megabytes=600)
    assert problems == [f"t: {_KEPT_TOO_LARGE}"]


def test_a_square_of_the_square_of_a_long_sum_is_refused_before_it_is_made(alone: Path) -> None:
    """Given 1 + x_1 + ... + x_50 > 0, that 1 >= 0, by the square of its square: 1,326 terms
    times themselves, which a file of 4.5 KB may not spend."""
    atoms = [{"name": f"x{i}"} for i in range(50)]
    total = [["1", []], *(["1", [[i, 1]]] for i in range(50))]
    proof = [["given", ">", total, True], ["square", 0], ["square", 1]]
    statement = _given(atoms, total, proof, _ones(0, 50))
    statement["always"] = [[">=", [["1", []]]]]
    problems, _, _ = checked_alone(alone, _shown(statement), megabytes=100)
    assert problems == [f"t: {_TOO_MUCH}"]


@pytest.mark.parametrize("squarings", [24, 26])
def test_a_chain_of_squarings_in_a_construction_is_refused_before_its_numbers_grow(
    alone: Path, squarings: int
) -> None:
    """3 squared again and again in the construction of a claim 1 >= 0: 3^(2^k) has 1.58 2^k
    bits. Before each product was charged, 24 squarings in a file of 654 bytes took 7 to 11 s, and
    26 took 78 s and 144 MB, before the construction was found not to match."""
    one = [["1", []]]
    operations = [["number", "3"], *(["*", n, n] for n in range(squarings))]
    statement = {
        "rule": "numbers",
        "proofs": [[["sum", ">=", one, [["1", [], []]]]]],
        "given": [[">=", one]],
        "always": [[">=", one]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [["given", 0, operations], ["always", 0, [["normalized", one]]]],
        "witness": [],
        "atoms": [{"name": "x"}],
    }
    data = {"format": 2, "theorems": [{"name": "t", "file": "", "shows": [0]}]}
    problems, _, _ = checked_alone(alone, {**data, "statements": [statement]}, megabytes=100)
    assert problems == [f"t: {_TOO_MUCH}"]


def _hamiltonian(rows: int) -> Any:
    """The certificate of the ground energy of a dense Hamiltonian of `rows` complex rows: Q D Q,
    with D the diagonal 1, 2, ... and Q the reflection I - 2 v v^T / v^T v in v = (1, 2, ...), so
    that its energies are those of D, the roots of the product of x - 1, x - 2, .... Its check
    works out a determinant of twice its rows at each of many points."""
    v = [Fraction(n + 1) for n in range(rows)]
    square = sum(x * x for x in v)
    q = [[Fraction(i == j) - 2 * v[i] * v[j] / square for j in range(rows)] for i in range(rows)]
    real = [
        [str(sum(q[i][k] * (k + 1) * q[k][j] for k in range(rows))) for j in range(rows)]
        for i in range(rows)
    ]
    coefficients = [1]
    for root in range(1, rows + 1):
        pairs = zip([*coefficients, 0], [0, *coefficients], strict=True)
        coefficients = [a - root * b for a, b in pairs]
    return {
        "kind": "rayleigh_ritz",
        "real": real,
        "imaginary": [["0"] * rows for _ in range(rows)],
        "polynomial": [str(c) for c in coefficients],
    }


def test_a_hamiltonian_of_many_rows_is_refused_at_the_work_that_a_site_allows(alone: Path) -> None:
    """The work of a dense Hamiltonian grows as the fourth power of its rows: one of 24 rows takes
    seconds within the allowance of its bytes. A site that needs less sets `most_work` (ADR 129),
    and the file stops at it."""
    assert check_spectral_certificate(_hamiltonian(3))
    statement = {
        "rule": "finite_spectrum",
        "finite_spectrum": _hamiltonian(24),
        "given": [],
        "always": [],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "atoms": [],
        "construction": [],
    }
    data = {"format": 2, "theorems": [{"name": "t", "file": "", "shows": [0]}]}
    problems, _, _ = checked_alone(
        alone, {**data, "statements": [statement]}, megabytes=100, how="5000000"
    )
    assert problems == [f"t: {_file_too_much(5_000_000)}"]


def test_a_markov_chain_of_300_states_in_a_line_is_checked_at_once(alone: Path) -> None:
    """Which states reach a target is one search back from the targets: a pass over every state
    again and again took 6.4 s for these 300."""
    line = 300
    data = {
        "kind": "absorption",
        "transition": [
            ["1" if j == min(i + 1, line - 1) else "0" for j in range(line)] for i in range(line)
        ],
        "targets": [line - 1],
        "values": ["1"] * line,
    }
    assert certificate_alone(alone, "check_markov_certificate", data)


_ASSUMED_OF_A_NUMBER = """
    x, t = unknown("x"), unknown("t")
    k, C = unknown("k"), unknown("C")
    tick = [(x, k), (t, 1)]
    near = ending("it is near", says(always=[x <= C]))


    @theorem
    def it():
        with given(k > 0, C > 0), stated("one number, for every such motion"):
            return same_for_all([C], of=[k], show=lambda: goes(
                tick, [x == 0, t == 0], [near], throughout=[x <= 1],
                assuming=[says(once=[t >= exp(k)])]))
"""


def test_the_claims_of_numbers_the_same_for_all_share_one_table_of_what_atoms_name(
    alone: Path,
) -> None:
    """`same_for_all` asks of each claim that is taken for true of the motion what it names: a
    number, a field, what moves. Each question made a table of its own of what the atoms name, and
    walked again every atom below the claim: 100 claims over e of e of ... of k, 2,000 atoms deep,
    took 5.1 s and spent 78 million units. One table for the statement walks each atom once."""
    data = written(proved(_ASSUMED_OF_A_NUMBER))
    statement = _assumed_over_a_chain(data, 2000, own=False)
    [assumed] = statement["inner"]["assuming"]
    assumed["says"] *= 100
    assert checked_alone(alone, data, megabytes=100) == ([], 0, 1)


def test_what_a_table_of_what_atoms_name_holds_counts_against_what_a_statement_keeps(
    alone: Path,
) -> None:
    """A chain of 4,000 atoms, each e of the one before and an unknown of its own, names the square
    of its length: a table of what each atom names held 8 million names, and 485 MB, for 262 KB.
    What a table holds counts against what a statement may keep, and this one is refused there."""
    data = written(proved(_ASSUMED_OF_A_NUMBER))
    _assumed_over_a_chain(data, 4000, own=True)
    problems, _, _ = checked_alone(alone, data, megabytes=400)
    assert problems == [f"it: {_KEPT_TOO_LARGE}"]


def test_statements_refused_while_they_keep_something_give_all_of_it_back() -> None:
    """A file's session keeps why each statement was refused, and each refusal kept the frames of
    the check that raised it: the run with its facts, the table of what atoms name, and their
    weight against the statement's budget, for as long as the session lasted. A refused statement
    now keeps nothing of its check, and is refused in the same words."""
    atoms = [{"name": f"y{i}"} for i in range(5)] + [{"name": f"z{j}"} for j in range(3)]
    fat = _fat(0, 5, 3)
    # The run keeps the given and its square as facts, and is refused at the next step.
    proof = [["given", ">", fat, True], ["square", 0], ["square", 9]]
    [facts] = _shown(_given(atoms, fat, proof, _ones(0, 8)))["statements"]
    data = written(proved(_ASSUMED_OF_A_NUMBER))
    named = _assumed_over_a_chain(data, 30, own=True)
    # What is taken for true says that C, a number, is past the top of the chain, and names nothing
    # that moves: refused once the table has walked the chain.
    c = next(n for n, one in enumerate(named["atoms"]) if one.get("name") == "C")
    [assumed] = named["inner"]["assuming"]
    top = len(named["atoms"]) - 1
    assumed["says"][0]["goal"] = [[">=", [["1", [[c, 1]]], ["-1", [[top, 1]]]]]]
    session = _Session()
    for statement in (facts, named, facts, named):
        session.add(json.loads(json.dumps(statement)))
    moves = (
        "what is taken for true at every moment, at first, or at an event names a number and "
        "nothing that moves: say it in `given`, where it is claimed and shown"
    )
    assert [str(why) for why in session.refused] == ["there is no such fact", moves] * 2
    assert session.stages == ["rule"] * 4
    assert [budget.kept for budget in session.budgets if budget is not None] == [0] * 4


def test_statements_refused_one_after_another_for_what_they_keep_hold_no_more_than_one(
    alone: Path,
) -> None:
    """Four statements, each the chain of 4,000 atoms above, in one file checked with no cap on the
    file, so that each is checked after the one before it is refused: each refusal kept its table
    of 4.5 million names, and the four held 906 MB at once, where one holds 250 MB."""
    data = written(proved(_ASSUMED_OF_A_NUMBER))
    _assumed_over_a_chain(data, 4000, own=True)
    data["statements"] *= 4
    data["theorems"] = [{"name": f"it{n}", "file": "", "shows": [n]} for n in range(4)]
    problems, _, _ = checked_alone(alone, data, seconds=4, megabytes=400)
    assert problems == [f"it{n}: {_KEPT_TOO_LARGE}" for n in range(4)]


def _assumed_over_a_chain(data: Any, length: int, *, own: bool) -> Any:
    """The statement of `_ASSUMED_OF_A_NUMBER`, made to assume that t is past the top of a chain of
    `length` atoms, each e of the one before, and of an unknown of its own, fixed, if `own`."""
    [number] = data["theorems"][0]["shows"]
    statement = data["statements"][number]
    atoms = statement["atoms"]
    t = next(n for n, one in enumerate(atoms) if one.get("name") == "t")
    top = next(n for n, one in enumerate(atoms) if "exp" in one)
    for n in range(length):
        power = [["1", [[top, 1]]]]
        if own:
            atoms.append({"name": f"u{n}"})
            statement["inner"]["fixed"].append(len(atoms) - 1)
            power.append(["1", [[len(atoms) - 1, 1]]])
        atoms.append({"exp": power})
        top = len(atoms) - 1
    [assumed] = statement["inner"]["assuming"]
    assumed["says"][0]["goal"] = [[">=", [["1", [[t, 1]]], ["-1", [[top, 1]]]]]]
    return statement


_PI_ABOVE_ZERO = """
    x = unknown("x")


    @theorem
    def it():
        with given(x >= 0):
            return show(pi_angle + x > 0)
"""


def test_a_step_is_spent_before_it_is_taken_whatever_it_makes() -> None:
    """`pi_positive` makes nothing that a primitive charges, so each step spends its own."""
    atoms = [Atom("unknown", "x"), Atom("pi")]
    with _opened(_Budget(10**9, _TOO_MUCH)):
        run = Run(atoms, [])
        _, units = spent(run.go, [["pi_positive", 1]] * 3)
    assert units == 3 * _STEP
    with _opened(_Budget(10**9, _TOO_MUCH)):
        run = Run(atoms, [])
        assert refused_within(_STEP - 1, run.go, [["pi_positive", 1]]) == _TOO_MUCH
        assert not run.facts


def test_many_steps_that_make_nothing_are_refused_at_the_work_that_a_site_allows(
    alone: Path,
) -> None:
    """A step of `pi_positive` takes about 3.8 µs and spent nothing, so a site's `most_work` did
    not stop a file of them: a million, 44 KB of gzip, took 19 s and 650 MB to check, and spent
    1,743 units. Each step spends `_STEP` now, as honest steps spend about 3 units a µs."""
    data = written(proved(_PI_ABOVE_ZERO))
    [statement] = data["statements"]
    pi = next(n for n, one in enumerate(statement["atoms"]) if "pi" in one)
    [proof] = statement["proofs"]
    # Before its last step, which adds up facts before them, so the proof is still a proof.
    proof[-1:] = [["pi_positive", pi]] * 100_000 + proof[-1:]
    assert checked_alone(alone, data) == ([], 1, 0)
    refused = [f"it: {_file_too_much(500_000)}"]
    assert checked_alone(alone, data, how="data 500000") == (refused, 0, 0)


def _product_work_by_pairs(ours: Any, theirs: Any, most: list[int], width: int) -> int:
    """The work of a product of tubes, by each pair of groups of their terms."""
    work = 0
    for (power, degree), (some, size) in ours.items():
        for (later, more), (others, wide) in theirs.items():
            if power + later > most[0] or degree + more > most[1]:
                work += _TERM + _words(size) * _words(wide)
            else:
                work += len(some) * len(others) * (_TERM + width + _words(size) * _words(wide))
    return work


def test_the_work_of_a_product_of_tubes_is_the_same_by_sums_as_by_pairs() -> None:
    chooser = random.Random(53)
    for _ in range(300):
        most = [chooser.randrange(0, 6), chooser.randrange(0, 4), 1]
        tubes = []
        for _ in range(2):
            terms: dict[tuple[int, ...], int] = {}
            for _ in range(chooser.randrange(0, 40)):
                powers = (chooser.randrange(0, 8), chooser.randrange(0, 3), chooser.randrange(0, 2))
                terms[powers] = chooser.choice([-1, 1]) * chooser.randrange(
                    1, 2 ** chooser.randrange(1, 200)
                )
            tubes.append(Tube(terms, 0, 2**10))
        ours, theirs = tubes[0]._sorted(most), tubes[1]._sorted(most)
        width = 4
        found, units = spent(_product_work, ours, theirs, most, width)
        assert found == _product_work_by_pairs(ours, theirs, most, width)
        # The sums cost 10 for each power of time and degree, when there are more pairs.
        cells = (most[0] + 1) * (most[1] + 1)
        assert units == (_TERM * cells if len(ours) * len(theirs) > cells else 0)


def test_the_prover_refuses_first_a_proof_that_keeps_more_than_a_statement_may(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With room for 30 terms and factors, what the run of this proof keeps is too much, for the
    checker and for the prover as it writes the statement; with room for 40, it is not, for both."""
    result = proved(
        """
        x, y = unknown("x"), unknown("y")

        @theorem
        def squares():
            return show((x + y) ** 2 + (x - y) ** 2 >= 0)
        """
    )
    data = written(result)
    monkeypatch.setattr(work, "_MOST_HELD", 30)
    assert certificates.check(data).problems == [f"squares: {_KEPT_TOO_LARGE}"]
    with pytest.raises(NotWritten) as refused:
        Book().add(result.theorems[0])
    assert str(refused.value) == _KEPT_TOO_LARGE
    monkeypatch.setattr(work, "_MOST_HELD", 40)
    assert not certificates.check(data).problems
    Book().add(result.theorems[0])


def test_a_wave_that_a_definition_makes_of_more_than_1000_times_an_angle_is_refused_at_once() -> (
    None
):
    """sin(n a), with sin(a) and cos(a) in the list and no atom of its own, is made by the addition
    law n - 1 times, each larger: at 10^9 times it would never end. As at an end of a motion, it is
    refused past 1,000 times, in words that say what to write instead, and made at 50 times."""
    a: Polynomial = {((0, 1),): Fraction(1)}
    here = [Atom("unknown", "a"), Atom("sin", of=a), Atom("cos", of=a)]
    began = time.process_time()
    for times in (1001, 2000, 10**9):
        with pytest.raises(Refused) as refused:
            _again(here, "sin", {((0, 1),): Fraction(times)})
        assert str(refused.value) == _TOO_MANY_TIMES
    assert time.process_time() - began < 0.5
    fifty = _again(here, "sin", {((0, 1),): Fraction(50)})
    assert fifty and all(atom in (1, 2) for monomial in fifty for atom, _ in monomial)


def test_a_lasts_of_a_long_chain_with_a_large_allowance_is_refused_for_what_it_keeps(
    alone: Path,
) -> None:
    """That one over 1 plus the one before and its square, 18 times, stays above zero, with 30
    unknowns of 1,000 characters that nothing uses: they give it an allowance of about 320 million
    units, and its change, with what the memos of the change keep, passes what a statement may keep.
    The chain alone took 15 s and 1.6 GB before its work was charged."""
    statement = _chain_lasts(18)
    statement["atoms"] += [{"name": f"p{n}" + "q" * 990} for n in range(30)]
    problems, _, _ = checked_alone(alone, _file(statement), seconds=10, megabytes=600)
    assert problems == [f"t: {_KEPT_TOO_LARGE}"]


def test_a_number_that_a_rule_works_out_is_printed_only_within_the_cap_on_printed_numbers() -> None:
    """The maximum of a linear program is worked out, and may have twice the digits of what the
    file wrote: 10^4000 times 10^4000 went to `str`, past the interpreter's limit on digits, which
    refused the file in its own words. It is refused in the words of the cap on printed numbers."""
    big = "1" + "0" * 4000
    program = {
        "kind": "optimum",
        "objective": [big],
        "constraints": [[["1"], big]],
        "primal": [big],
        "dual": [big],
    }
    assert check_linear_program_certificate(program)
    statement = {
        "rule": "linear_program",
        "linear_program": program,
        "given": [],
        "always": [],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "atoms": [],
        "construction": [],
    }
    data = {"format": 2, "theorems": [{"name": "t", "file": "", "shows": [0]}]}
    assert certificates.check({**data, "statements": [statement]}).problems == [
        f"t: {_NUMBER_TOO_LARGE}"
    ]
    # What the file wrote is printed as before.
    program["constraints"], program["primal"], program["dual"] = [[["1"], "1"]], ["1"], [big]
    statement["linear_program"] = program
    assert not certificates.check({**data, "statements": [statement]}).problems


def test_the_prover_refuses_first_a_law_that_asks_for_more_than_its_size_allows(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The book checks each law that it writes as the file will have it, with the check of one law
    alone, through the checker's own session: with an allowance of 10 units, the checker refuses
    the law, and the prover refuses to write it, in the same words; with the full one, both take
    it."""
    result = proved(
        """
        x = unknown("x")

        def positive(value):
            '''The value is positive.'''
            return value > 0

        @law(when=positive, over=(x,), source="A positive number has a positive square")
        def positive_square(value):
            '''The square is positive.'''
            return value**2 > 0
        """
    )
    [square] = result.laws
    book = Book()
    book.add_law(square)
    data = book.data()
    assert len(data["laws"]) == 1 and not certificates.check(data).problems
    monkeypatch.setattr(work, "_BASE", 10)
    monkeypatch.setattr(work, "_PER_BYTE", 0)
    assert certificates.check(data).problems == [_LAW_TOO_MUCH]
    with pytest.raises(NotWritten) as refused:
        Book().add_law(square)
    assert str(refused.value) == _LAW_TOO_MUCH
