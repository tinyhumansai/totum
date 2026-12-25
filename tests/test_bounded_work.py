"""The work that the second checker may do for each statement, and what it may keep (ADR 129).

`certificates/work.py` holds the unit and the budgets: a statement may spend 5,000,000 units and
10,000 for each byte that it writes, each spend is taken from every budget that the current one is a
part of, a public call with no budget open takes a fresh allowance of its own, and the prover's
calls, inside `unbounded()`, spend nothing. These tests hold the budgets, the size of a statement,
and the charges of the primitives to what ADR 129 says.
"""

import gc
import gzip
import json
import random
import shutil
import subprocess
import sys
import threading
import weakref
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates import Tube, driver, read, report, stream, work
from totum.certificates.atoms import Atom
from totum.certificates.core import Polynomial, Refused
from totum.certificates.formulas import _CLEARING_A_ROOT
from totum.certificates.frees import _Frees
from totum.certificates.intervals import _MOST_BITS, _exact, _exact_power
from totum.certificates.polynomials import _power, _times
from totum.certificates.stream import _too_unpacked
from totum.certificates.words import in_words
from totum.certificates.work import (
    _BASE,
    _CALL_TOO_MUCH,
    _DATA_TOO_MUCH,
    _KEPT_TOO_LARGE,
    _MOST_HELD,
    _OUTER,
    _PER_BYTE,
    _PLAIN,
    _TOO_LARGE,
    _TOO_MUCH,
    Spent,
    _add_numbers,
    _add_work,
    _allowance,
    _Budget,
    _budget_for,
    _bytes,
    _current,
    _divide_numbers,
    _file_too_much,
    _keeping,
    _multiply_numbers,
    _one_term_power_work,
    _opened,
    _part_bytes,
    _pass_work,
    _record,
    _spend,
    _Spooled,
    _statement_bytes,
    _subtract_numbers,
    _times_work,
    _TooMuchWork,
    _walked,
    _within,
    _words,
    bounded,
    bounded_by_size,
    recording,
    unbounded,
)
from totum.checking.checker import Result, check_file, run
from totum.checking.checker import check as check_program
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten


def refused(action: Any, *arguments: Any) -> str:
    """What a refusal for work says."""
    with pytest.raises(_TooMuchWork) as caught:
        action(*arguments)
    return str(caught.value)


# --- Budgets. --------------------------------------------------------------------------------


def test_a_budget_takes_all_of_its_allowance_and_refuses_a_unit_more() -> None:
    budget = _Budget(10, "too much")
    budget.spend(10)
    assert budget.left == 0 and budget.spent() == 10
    assert refused(budget.spend, 1) == "too much"
    assert issubclass(_TooMuchWork, Refused)


def test_a_spend_is_taken_from_every_budget_that_one_is_a_part_of() -> None:
    whole = _Budget(100, "the whole")
    part = _Budget(1_000, "the part", parent=whole)
    part.spend(60)
    assert (part.left, whole.left) == (940, 40)
    assert part.room() == 40
    # The innermost that runs out speaks: here the whole, as the part has plenty left.
    assert refused(part.spend, 41) == "the whole"
    inner = _Budget(5, "the inner part", parent=whole)
    assert refused(inner.spend, 6) == "the inner part"


def test_a_budget_keeps_the_index_of_atoms_of_derivatives_in_the_start() -> None:
    """The index of ADR 125 moves here unchanged: the first atom of each kind and formula."""
    atoms = [
        Atom("unknown", "x"),
        Atom("sin", of={((0, 1),): Fraction(1)}),
        Atom("sin", of={((0, 1),): Fraction(1)}),
    ]
    budget = _Budget(1, "too large", atoms)
    assert budget.atoms == tuple(atoms)
    assert budget.first[("sin", frozenset({((0, 1),): Fraction(1)}.items()))] == 1
    assert _Budget(1, "too large").atoms is None


def test_nothing_is_spent_with_no_budget_current_and_a_budget_spends_while_it_is_open() -> None:
    assert _current() is None
    _spend(10**12)
    budget = _Budget(100, "too much")
    with _opened(budget):
        assert _current() is budget
        _spend(30)
    assert budget.left == 70
    assert _current() is None


def test_a_budget_for_a_statement_is_sized_by_its_bytes_and_part_of_the_current_one() -> None:
    statement = {"rule": "numbers", "given": []}
    size = len(json.dumps(statement, separators=(",", ":")))
    alone = _budget_for(statement)
    assert alone.allowance == _BASE + _PER_BYTE * size == _allowance(size)
    assert alone.parent is None and alone.why == _TOO_MUCH
    whole = _Budget(10**9, _file_too_much(10**9))
    with _opened(whole):
        assert _budget_for(statement).parent is whole
    assert _file_too_much(40_000_000) == (
        "the file asks for more work than this check allows (40,000,000)"
    )


# --- Calls of the checker. -------------------------------------------------------------------


@bounded
def _work(units: int) -> int | None:
    """Spend some units, and say what is left of the budget that was current."""
    _spend(units)
    budget = _current()
    return None if budget is None else budget.left


def test_a_public_call_with_no_budget_open_takes_a_fresh_allowance_of_its_own() -> None:
    assert _work(_BASE) == 0
    # Each call has its own: the one before left nothing, and this one has all of it.
    assert _work(_BASE - 1) == 1
    assert refused(_work, _BASE + 1) == _CALL_TOO_MUCH
    assert _CALL_TOO_MUCH == (
        "the call asks for more work than one call of the checker allows: 5,000,000"
    )
    assert _current() is None


def test_a_public_call_inside_a_budget_spends_from_it_and_adds_no_allowance() -> None:
    budget = _Budget(100, "too much")
    with _opened(budget):
        assert _work(40) == 60
        assert refused(_work, 61) == "too much"


def test_the_prover_spends_nothing_inside_unbounded_but_a_budget_opened_there_is_real() -> None:
    with unbounded():
        assert _work(10 * _BASE) is None
        budget = _budget_for({})
        assert budget.parent is None
        with _opened(budget):
            assert refused(_spend, budget.allowance + 1) == _TOO_MUCH
        assert _work(10 * _BASE) is None
    assert refused(_work, _BASE + 1) == _CALL_TOO_MUCH


@unbounded()
def _searched(units: int) -> int | None:
    """What a function of the prover that is marked unbounded spends."""
    return _work(units)


def test_unbounded_is_a_decorator_too() -> None:
    assert _searched(10 * _BASE) is None
    assert _current() is None


@bounded_by_size
def _certificate(data: Any, units: int) -> int | None:
    """A public check of a certificate that spends some units."""
    return _work(units)


def test_a_certificate_check_is_allowed_by_the_size_of_its_data() -> None:
    data = {"rows": [["1/2", "3"], ["4", "5"]]}
    allowance = _BASE + _PER_BYTE * len(json.dumps(data, separators=(",", ":")))
    assert _certificate(data, allowance) == 0
    assert refused(_certificate, data, allowance + 1) == _DATA_TOO_MUCH
    with unbounded():
        assert _certificate(data, 10 * allowance) is None


def test_two_threads_keep_their_own_budgets() -> None:
    """Each thread spends from the budget that it opened, while the other spends from its own."""
    seen: dict[Any, Any] = {}
    gate = threading.Barrier(2)

    def run(name: str, units: int) -> None:
        seen[name, "before"] = _current()
        budget = _Budget(1_000, name)
        with _opened(budget):
            gate.wait()
            _spend(units)
            gate.wait()
            seen[name] = budget.left, _current() is budget

    threads = [threading.Thread(target=run, args=(n, u)) for n, u in (("a", 100), ("b", 7))]
    for one in threads:
        one.start()
    for one in threads:
        one.join()
    assert (seen["a"], seen["b"]) == ((900, True), (993, True))
    assert seen["a", "before"] is None and seen["b", "before"] is None
    assert _current() is None


# --- Caps of their own, and what is kept. ------------------------------------------------------


def test_a_refusal_inside_a_cap_says_the_caps_words_first() -> None:
    statement = _Budget(100, _TOO_MUCH)
    cap = _Budget(1_000, "derivatives in the start too large to check: the checker would ...")
    with _opened(statement), _within("derivatives in the start too large to check"):
        cap.spend(50)
        _spend(50)
        assert refused(_spend, 51) == (f"derivatives in the start too large to check; {_TOO_MUCH}")
    with _opened(_Budget(100, _TOO_MUCH)), _within("the names of this statement"):
        # The cap itself refuses with its own words alone.
        assert refused(cap.spend, 1_000) == cap.why
        with _within("a cap inside"):
            assert refused(_spend, 101).startswith("a cap inside; the statement asks")
    with _within("no budget"):
        _spend(10**12)


def test_what_a_statement_keeps_counts_against_it_and_is_given_back_after() -> None:
    budget = _Budget(10, _TOO_MUCH)
    with _opened(budget):
        with _keeping() as kept:
            kept.add(_MOST_HELD - 100)
            assert budget.held() == _MOST_HELD - 100
            assert budget.making() == 100
            kept.drop(50)
            assert budget.making() == 150
            assert refused(kept.add, 151) == _KEPT_TOO_LARGE
        assert budget.kept == 0 and budget.making() == _MOST_HELD
    with _keeping() as nothing:
        nothing.add(10 * _MOST_HELD)
    assert _KEPT_TOO_LARGE == "a proof keeps more than 4,500,000 terms and factors"


def test_a_formula_too_large_is_refused_in_the_words_of_what_is_too_large() -> None:
    budget = _Budget(10, _TOO_MUCH)
    assert refused(budget.too_large, _MOST_HELD + 1) == _TOO_LARGE
    assert _TOO_LARGE == "a formula would have more than 4,500,000 terms and factors"
    budget.keep(10)
    # Past what `making` allows beside 10 kept, a formula weighs more than what is kept.
    assert refused(budget.too_large, budget.making() + 1) == _TOO_LARGE
    with _opened(budget), _within("the start"):
        assert refused(budget.too_large, _MOST_HELD + 1) == f"the start; {_TOO_LARGE}"
    most = _Budget(10, _TOO_MUCH)
    most.keep(_MOST_HELD - 10)
    assert refused(most.too_large, most.making() + 1) == _KEPT_TOO_LARGE


def test_a_product_refused_beside_what_is_kept_says_which_of_the_two_is_the_more(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """What is kept narrows what a product may weigh as it is made. A product that weighs more than
    what is kept is what is too large, and says so, as with nothing kept; beside a proof that keeps
    most of the total, the refusal says that the proof keeps too much. The cap is 100 here, so that
    a product of 55 terms passes it."""
    monkeypatch.setattr(work, "_MOST_HELD", 100)
    many: Polynomial = {((atom, 1),): Fraction(1) for atom in range(10)}
    little = _Budget(10**9, _TOO_MUCH)
    little.keep(10)
    with _opened(little):
        assert refused(_times, many, many) == _TOO_LARGE
    most = _Budget(10**9, _TOO_MUCH)
    most.keep(95)
    with _opened(most):
        assert refused(_times, many, many) == _KEPT_TOO_LARGE


def test_the_kept_of_a_whole_counts_for_each_of_its_parts() -> None:
    whole = _Budget(100, "the whole")
    whole.keep(_MOST_HELD - 10)
    part = _Budget(100, "the part", parent=whole)
    assert part.making() == 10
    assert refused(part.keep, 11) == _KEPT_TOO_LARGE


def test_what_is_spent_is_recorded_only_while_it_is_recorded() -> None:
    budget = _Budget(100, _TOO_MUCH)
    budget.spend(30)
    _record("statement", 0, budget)
    with recording() as found:
        _record("statement", 3, budget)
        _record("law", 0, _Budget(5, _TOO_MUCH))
    _record("statement", 4, budget)
    assert found == [Spent("statement", 3, 30, 100), Spent("law", 0, 0, 5)]


def test_a_recording_inside_another_leaves_the_other_every_row_in_its_place() -> None:
    """As a test records what `totum --proofs` spent, and the command records its own check."""
    budget = _Budget(100, _TOO_MUCH)
    with recording() as outer:
        _record("statement", 0, budget)
        with recording() as inner:
            _record("statement", 1, budget)
        _record("statement", 2, budget)
    assert [one.number for one in inner] == [1]
    assert [one.number for one in outer] == [0, 1, 2]


# --- The units of the primitives. -------------------------------------------------------------


def test_the_words_of_a_number_are_its_top_and_its_bottom_in_64_bits() -> None:
    assert _words(0) == _words(1) == _words(Fraction(1, 3)) == 1
    assert _words(2**62 - 1) == 1 and _words(2**62) == 2 and _words(-(2**62)) == 2
    assert _words(Fraction(2**200 + 1, 3**100)) == 1 + (201 + 159) // 64


def test_the_charges_of_products_sums_passes_and_powers() -> None:
    one = Fraction(1)
    a: Polynomial = {((0, 1),): one, (): Fraction(2)}
    b: Polynomial = {((0, 1), (1, 2)): Fraction(2**70)}
    assert _pass_work(a) == 10 + (10 + 1) + (10 + 0)
    # 10, each term of each times the terms of the other, and the words of their numbers.
    assert _times_work(a, b) == 10 + 2 * (10 + 2) + 1 * (21) + (1 + 1) * 2
    # A merge costs the words of the one times those of the other; a scale past one word, each.
    assert _add_work(a, a) == 10 + 21 + 21 + 1 * 1 + 1 * 1
    assert _add_work(a, b) == 10 + 21 + 12 + 2 * 1
    big = Fraction(2**130)
    assert _add_work(a, b, big) == 10 + 21 + 12 + 2 + 3 * 2
    # x to the 1,000,000 of 3: at least 1,000,001 bits by ADR 98, made at once.
    words = 1 + (1_000_000 * 1 + 1 + 1) // 64
    assert _one_term_power_work(Fraction(3), 1, 1_000_000) == 20 + 1 + words * words
    assert _one_term_power_work(Fraction(-1), 2, 10**9) == 20 + 2 + 1


def test_an_operation_on_two_numbers_is_charged_before_it_is_made() -> None:
    budget = _Budget(10 + 1 + 10 + 1 + 10 + 1 + 10 + 1, _TOO_MUCH)
    with _opened(budget):
        assert _add_numbers(Fraction(1, 2), 3) == Fraction(7, 2)
        assert _subtract_numbers(Fraction(1, 2), 3) == Fraction(-5, 2)
        assert _multiply_numbers(Fraction(1, 2), 3) == Fraction(3, 2)
        assert _divide_numbers(1, 3) == Fraction(1, 3)
        assert budget.left == 0
        large = 2**6400
        assert refused(_multiply_numbers, large, large) == _TOO_MUCH


# --- The size of a statement. ---------------------------------------------------------------


def _compact(data: Any) -> int:
    return len(
        json.dumps(data, separators=(",", ":"), ensure_ascii=False).encode("utf-8", "surrogatepass")
    )


def _random_json(chooser: random.Random, depth: int = 0) -> Any:
    """Data as a proof file may hold it, with steps that cite and fields that name statements."""
    kind = chooser.randrange(12 if depth < 4 else 6)
    if kind == 0:
        return chooser.randrange(-(10 ** chooser.randrange(1, 30)), 10 ** chooser.randrange(1, 30))
    if kind == 1:
        return chooser.choice(["1/3", "é", 'a "quoted" \\ text', "\ud800", "use", "\n", ""])
    if kind == 2:
        return chooser.choice([True, False, None, 1.5, float("nan"), -0.0])
    if kind in (3, 4, 5):
        return chooser.randrange(0, 100_000)
    if kind == 6:
        word = chooser.choice(["use", "kept", "ends", "at_end", "sum", "given"])
        return [word, *(_random_json(chooser, depth + 1) for _ in range(chooser.randrange(9)))]
    if kind == 7:
        keys = ["statement", "theorem", "sides", "of", "back", "uses", "links", "proofs", "é"]
        return {
            chooser.choice(keys): _random_json(chooser, depth + 1)
            for _ in range(chooser.randrange(5))
        }
    return [_random_json(chooser, depth + 1) for _ in range(chooser.randrange(5))]


def test_the_bytes_of_data_are_those_of_its_compact_json_in_utf_8() -> None:
    chooser = random.Random(129)
    for _ in range(2_000):
        data = _random_json(chooser)
        assert _bytes(data) == _compact(data) == _walked(data, _PLAIN, False)


def test_the_size_of_a_statement_is_the_same_worked_out_from_its_text_or_part_by_part() -> None:
    chooser = random.Random(1290)
    for _ in range(2_000):
        data = {
            "rule": "numbers",
            "of": chooser.randrange(10**5),
            "uses": [_random_json(chooser) for _ in range(chooser.randrange(3))],
            "proofs": _random_json(chooser),
        }
        assert _statement_bytes(data) == _walked(data, _OUTER, True)
        assert _part_bytes(data["proofs"]) == _walked(data["proofs"], _PLAIN, True)


def _renumbered(data: Any, by: int) -> Any:
    """The same statement in a file whose statements are numbered `by` more."""
    if isinstance(data, dict):
        return {
            key: value + by
            if key in ("statement", "of", "back") and type(value) is int
            else [n + by if type(n) is int else n for n in value]
            if key == "sides"
            else _renumbered(value, by)
            for key, value in data.items()
        }
    if isinstance(data, list):
        places = {"use": (1,), "kept": (1,), "ends": (3, 6), "at_end": (3,)}
        at = places.get(data[0], ()) if data and type(data[0]) is str else ()
        return [
            item + by if index in at and type(item) is int else _renumbered(item, by)
            for index, item in enumerate(data)
        ]
    return data


def test_numbering_the_statements_of_a_file_again_changes_no_size() -> None:
    statement = {
        "rule": "refutes",
        "of": 3,
        "back": 4,
        "proofs": [
            ["use", 5, 0, [], [], []],
            ["kept", 6, 0, "start", [None], [], []],
            ["ends", 0, [], 7, [0], [], 8, [0], [], [], 1],
            ["at_end", 0, [], 9, [0], []],
            ["sum", ">=", [["1", []]], [["1", [0], []]]],
        ],
        "links": [{"statement": 10, "into": []}],
        "by": {"sides": [11, 12], "number": 13},
        "answer": {"side": "yes", "statement": 14},
    }
    size = _statement_bytes(statement)
    for by in (0, 90, 99_990, 10**9):
        moved = _renumbered(statement, by)
        assert moved != statement or by == 0
        assert _statement_bytes(moved) == size
    # A number that names no statement, as the atom of a split, counts as written.
    assert _statement_bytes({**statement, "by": {"sides": [11, 12], "number": 13_000}}) == size + 3
    # Each named statement counts for 6 bytes, whatever its digits.
    cited = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]
    assert size == _compact(statement) + 6 * len(cited) - sum(len(str(n)) for n in cited)


def test_a_law_counts_the_laws_and_the_theorems_that_it_uses_at_a_fixed_width() -> None:
    law = {"name": "f", "uses": [[0, []], [1, [], [], []], {"theorem": 2, "proof": []}]}
    moved = {"name": "f", "uses": [[500, []], [501, [], [], []], {"theorem": 502, "proof": []}]}
    assert _statement_bytes(law) == _statement_bytes(moved) == _compact(law) + 3 * 5


def test_spooled_steps_count_as_the_list_that_they_stand_for() -> None:
    steps = [["use", 12, 0, [], [], []], ["given", ">=", [["1", []]], True]]

    class Steps(_Spooled):
        size = 2 + sum(_part_bytes(step) for step in steps) + len(steps) - 1

    listed = {"rule": "reaches", "steps": steps}
    spooled = {"rule": "reaches", "steps": Steps()}
    assert _statement_bytes(spooled) == _statement_bytes(listed)
    assert _walked(spooled, _OUTER, True) == _statement_bytes(listed)


def test_a_long_whole_number_is_measured_whatever_python_allows_str_to_write() -> None:
    number = 10**5000 + 7
    limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(640)
    try:
        assert _bytes([number, -number, 10**700, 10**699 - 1]) == 5001 + 5002 + 701 + 699 + 5
    finally:
        sys.set_int_max_str_digits(limit)


def test_data_that_holds_itself_is_measured_and_holds_no_call() -> None:
    looped: list[Any] = [1, "x"]
    looped.append(looped)
    assert _bytes(looped) == len('[1,"x",null]')
    deep: list[Any] = []
    for _ in range(100_000):
        deep = [deep]
    assert _bytes(deep) == 200_002


def test_what_json_does_not_hold_counts_as_null() -> None:
    assert _bytes([object(), Fraction(1, 3), {2: 2, None: 3, True: 4}]) == len(
        '[null,null,{"2":2,"null":3,"true":4}]'
    )
    assert _bytes({(1, 2): 3}) == len('{"null":3}')


# --- The cap on exact numbers refuses for size. -----------------------------------------------

TOO_MANY_BITS = (
    "an exact bound would need more than 131,072 bits; "
    "write smaller numbers, lower powers, or formulas that nest less deep"
)


def test_the_cap_on_exact_numbers_is_a_refusal_for_size_in_its_own_words() -> None:
    """ADR 128's cap is asked where exact arithmetic makes a number, and refuses as the budget
    does, so that the prover refuses it first."""
    assert refused(_exact, Fraction(2**_MOST_BITS, 3)) == TOO_MANY_BITS
    assert refused(_exact_power, Fraction(3), 100_000_000) == TOO_MANY_BITS
    big = Tube({(0,): 2**70_000}, 0, 1)
    assert refused(big.times, big, (2, 4, 0)) == TOO_MANY_BITS


def test_a_power_of_one_term_to_the_first_is_the_product_that_it_was() -> None:
    """A power of 1 makes no number larger, so it is charged as the one product with 1 that it was,
    and a number past the cap on exact numbers, which only products make, comes back as it was.
    Its square is asked by its size first, and refused."""
    large: Polynomial = {((0, 1),): Fraction(3**90_000)}
    budget = _Budget(10**12, _TOO_MUCH)
    with _opened(budget):
        assert _power(large, 1) == large
        assert budget.spent() == _times_work({(): Fraction(1)}, large)
        assert refused(_power, large, 2) == TOO_MANY_BITS
    assert _power(large, 1) == large


def _numbers(given: list[Any], witness: list[Any], steps: list[Any] | None = None) -> Any:
    """Given each `given >= 0` at the witness, that 1 >= 0, as the sum of 1, or by `steps`."""
    always = [["1", []]]
    return {
        "rule": "numbers",
        "proofs": [steps or [["sum", ">=", always, [["1", [], []]]]]],
        "given": [[">=", one] for one in given],
        "always": [[">=", always]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [
            *(["given", n, [["normalized", one]]] for n, one in enumerate(given)),
            ["always", 0, [["normalized", always]]],
        ],
        "witness": witness,
        "atoms": [{"name": "x"}],
    }


def _chain(levels: int) -> Any:
    """Given c > 0 at x = 3, where c is one over 1 plus the square of the one before."""
    statement = _numbers([[["1", [[levels, 1]]]]], [[0, "3"]])
    for _ in range(levels):
        before = len(statement["atoms"]) - 1
        statement["atoms"].append({"inverse": [["1", []], ["1", [[before, 2]]]]})
    statement["given"][0][0] = ">"
    return statement


def test_a_statement_over_the_cap_on_exact_numbers_leaves_the_others_checked_as_before() -> None:
    """The words and the outcome of each statement are those of the checker before the cap was a
    refusal for size: two over the cap, one that uses one of them, and two that are taken."""
    power = [["1", [[0, 1000]]]]
    statements = [
        _numbers([power], [[0, str(10**4299 + 7)]]),
        _numbers([power], [[0, "3"]]),
        _chain(20),
        _numbers([], [], [["use", 0, 0, [], [], []]]),
        _chain(10),
    ]
    theorems = [{"name": f"t{n}", "file": "", "shows": [n]} for n in range(5)]
    data = {"format": 2, "theorems": theorems, "statements": statements}
    assert certificates.check(data).problems == [
        f"t0: {TOO_MANY_BITS}",
        f"t2: {TOO_MANY_BITS}",
        "t3: only a claim about every number or a checked row or start can be used at one moment",
    ]
    taken = {"format": 2, "theorems": [{"name": "t", "file": "", "shows": [0, 1]}]}
    assert not certificates.check({**taken, "statements": [statements[1], statements[4]]}).problems


# --- Hostile files, each checked by the checker's folder alone, in a process of its own. ------

_ALONE = """
import gzip, json, resource, sys, time
sys.path.insert(0, sys.argv[1])
import certificates
began = time.process_time()
if sys.argv[3].split()[0] == "data":
    most = int(sys.argv[3].split()[1]) if " " in sys.argv[3] else None
    with open(sys.argv[2], encoding="utf-8") as source:
        checked = certificates.check(json.load(source), most_work=most)
else:
    most = None if sys.argv[3] == "file" else int(sys.argv[3])
    checked = certificates.check_file(sys.argv[2], most_work=most)
took = time.process_time() - began
# Linux keeps the parent's high-water mark in ru_maxrss across fork and exec, so a process
# started from a large test worker would report the worker's memory. VmHWM is this process's own.
try:
    with open("/proc/self/status", encoding="ascii") as status:
        peak = next(int(line.split()[1]) * 1024 for line in status if line.startswith("VmHWM:"))
except OSError:
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak *= 1 if sys.platform == "darwin" else 1024
print(json.dumps({"problems": checked.problems, "theorems": len(checked.theorems),
                  "resting": len(checked.resting), "seconds": took, "peak": peak}))
"""
"""Check one file with the checker's folder alone, and say what it refused, how many theorems it
took and how many rest on what is open, its CPU time, and the most memory that the process held."""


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


def checked_alone(
    alone: Path, data: Any, *, seconds: float = 2, megabytes: int = 150, how: str = "data"
) -> tuple[list[str], int, int]:
    """What the checker alone refuses of a file, and how many theorems it takes and rests, in a
    process of its own, which must check it within `seconds` of CPU and `megabytes`. `how` is
    "data" for `check`, "data N" for `check` with `most_work` N, "file" for `check_file`, or a
    number for `check_file` with that `most_work`; a gzip file is written for `check_file` if
    `data` is bytes."""
    path = alone / ("hostile.json.gz" if isinstance(data, bytes) else "hostile.json")
    if isinstance(data, bytes):
        path.write_bytes(data)
    else:
        path.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    run = [sys.executable, "-I", "-c", _ALONE, str(alone), str(path), how]
    done = subprocess.run(run, capture_output=True, text=True, check=True, timeout=300)
    found = json.loads(done.stdout)
    assert found["seconds"] < seconds, found
    assert found["peak"] < megabytes * 2**20, found
    return found["problems"], found["theorems"], found["resting"]


def _file(*statements: Any) -> Any:
    """A file whose last statement a theorem `t` shows."""
    shows = [len(statements) - 1]
    return {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": shows}],
        "statements": list(statements),
    }


_C = f"{10**40 + 7}/{10**40 + 9}"
"""A number of 40 digits over 40 digits, whose powers are large numbers."""


def _given_only(atoms: list[Any], given: list[Any]) -> Any:
    """Given `given >= 0`, at a witness of 1 for the first two unknowns, that 1 >= 0, by a proof
    that takes the given and ends: `Run.same` asks whether the given is 1, and clears its atoms."""
    one = [["1", []]]
    return {
        "rule": "numbers",
        "proofs": [[["given", ">=", given, True]]],
        "given": [[">=", given]],
        "always": [[">=", one]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [
            ["given", 0, [["normalized", given]]],
            ["always", 0, [["normalized", one]]],
        ],
        "witness": [[0, "1"], [1, "1"]],
        "atoms": atoms,
    }


def _merges_in_sums(power: int, high: int) -> Any:
    """Given i^power + 1 + j + ... + j^high >= 0, with j = 1 / (1 + z) and i = 1 / (c y):
    clearing i gives each power of j the number c^power, and clearing j merges them in sums."""
    atoms: list[Any] = [{"name": "y"}, {"name": "z"}]
    atoms += [{"inverse": [["1", []], ["1", [[1, 1]]]]}, {"inverse": [[_C, [[0, 1]]]]}]
    given = [["1", []], *(["1", [[2, p]]] for p in range(1, high + 1)), ["1", [[3, power]]]]
    return _given_only(atoms, given)


def _merges_in_one_product(power: int, terms: int, below: int) -> Any:
    """Given i^power + 1 + z + ... + z^terms + j >= 0, with j = 1 / (1 + z + ... + z^below):
    clearing j makes one product whose pairs of large numbers merge `terms` times `below` times."""
    atoms: list[Any] = [{"name": "y"}, {"name": "z"}]
    atoms.append({"inverse": [["1", []], *(["1", [[1, s]]] for s in range(1, below + 1))]})
    atoms.append({"inverse": [[_C, [[0, 1]]]]})
    given = [["1", []], *(["1", [[1, r]]] for r in range(1, terms + 1))]
    return _given_only(atoms, [*given, ["1", [[2, 1]]], ["1", [[3, power]]]])


def _merges_in_products(power: int, high: int, terms: int) -> Any:
    """Given i^power + 1 + the sum of z^r j^p for p <= high and r < terms >= 0, with
    j = 1 / (1 + z): clearing j multiplies each part by (1 + z)^(high - p), and its large numbers
    merge inside that product."""
    atoms: list[Any] = [{"name": "y"}, {"name": "z"}]
    atoms += [{"inverse": [["1", []], ["1", [[1, 1]]]]}, {"inverse": [[_C, [[0, 1]]]]}]
    given: list[Any] = [["1", []]]
    for p in range(high + 1):
        for r in range(terms):
            powers = ([[1, r]] if r else []) + ([[2, p]] if p else [])
            if powers:
                given.append(["1", powers])
    return _given_only(atoms, [*given, ["1", [[3, power]]]])


@pytest.mark.parametrize(
    "statement",
    [
        _merges_in_sums(480, 60),
        _merges_in_sums(960, 45),
        _merges_in_sums(720, 80),
        _merges_in_sums(720, 100),
        _merges_in_one_product(960, 30, 30),
        _merges_in_one_product(960, 60, 60),
        _merges_in_products(960, 12, 12),
        _merges_in_products(960, 20, 20),
    ],
    ids=[
        "sums 480 60",
        "sums 960 45",
        "sums 720 80",
        "sums 720 100",
        "product 30 30",
        "product 60 60",
        "products 12 12",
        "products 20 20",
    ],
)
def test_sums_and_products_of_large_numbers_are_refused_as_their_numbers_grow(
    alone: Path, statement: Any
) -> None:
    """A sum of two numbers of many words is as much work as their product, as `Fraction` takes
    their gcd: each merge in a sum and in a product is charged by the words of the two (ADR 129).
    Before, these files of 2.6 to 26 KB took 12 to 48 s each, inside their allowance."""
    problems, _, _ = checked_alone(alone, _file(statement))
    assert problems == [f"t: {_TOO_MUCH}"]


def _squared(times: int) -> Any:
    """Given i^1000 > 0, i = 1 / (3 y), squared `times` times, and the last fact summed to 1 >= 0:
    `Run.same` clears i by 3 y to the power 1000 times 2 to the `times`."""
    given = [["1", [[1, 1000]]]]
    statement = _given_only([{"name": "y"}, {"inverse": [["3", [[0, 1]]]]}], given)
    statement["given"][0][0] = ">"
    steps = [["given", ">", given, True], *(["square", n] for n in range(times))]
    statement["proofs"] = [[*steps, ["sum", ">=", [["1", []]], [["1", [times], []]]]]]
    statement["witness"] = [[0, "1"]]
    return statement


@pytest.mark.parametrize("times", [10, 14, 17])
def test_a_number_squared_again_and_again_is_refused_by_its_size_before_it_is_made(
    alone: Path, times: int
) -> None:
    """3 y to the power 16,384,000 took 18.5 s in `Fraction`'s power alone, and to 131,072,000
    over two minutes. ADR 98's estimate of its bits is asked first, against the cap of ADR 128."""
    problems, _, _ = checked_alone(alone, _file(_squared(times)))
    assert problems == [f"t: {TOO_MANY_BITS}"]


def _product_of_one_over(count: int) -> Any:
    """Given the product of `count` atoms 1 / (1 + x + x^2) >= 0, at x = 1 each, that 1 >= 0."""
    atoms: list[Any] = []
    product = []
    for j in range(count):
        atoms.append({"name": f"x{j}"})
        atoms.append({"inverse": [["1", []], ["1", [[2 * j, 1]]], ["1", [[2 * j, 2]]]]})
        product.append([2 * j + 1, 1])
    statement = _given_only(atoms, [["1", product]])
    statement["witness"] = [[2 * j, "1"] for j in range(count)]
    return statement


def _chain_lasts(length: int) -> Any:
    """That c >= 0 lasts, along x' = 1 / x and s' = 1, where c is one over 1 plus the one before
    and its square, `length` times, from x: the change of c is worked out by its rule."""
    atoms = [{"name": "x"}, {"inverse": [["1", [[0, 1]]]]}, {"name": "s"}, {"name": "x1"}]
    before = 0
    for _ in range(length):
        atoms.append({"inverse": [["1", []], ["1", [[before, 1]]], ["1", [[before, 2]]]]})
        before = len(atoms) - 1
    claim = [">=", [["1", [[before, 1]]]]]
    return {
        "rule": "lasts",
        "rates": [[0, [["1", [[1, 1]]]]], [2, [["1", []]]]],
        "fixed": [3],
        "events": [],
        "given": [],
        "always": [claim],
        "start": [claim],
        "throughout": [],
        "goal": [],
        "proofs": [[]],
        "construction": [
            ["always", 0, [["normalized", claim[1]]]],
            ["start", 0, [["normalized", claim[1]]]],
        ],
        "witness": [],
        "atoms": atoms,
    }


def _root_of_squares(count: int, half: int) -> Any:
    """Given r^(2 half - 2) p u >= 0, where r is the root of p, the sum of `count` squares, that
    r^(2 half) u >= 0: `Run.same` clears the root by its square, as written."""
    atoms: list[Any] = [{"name": f"x{n}"} for n in range(count)] + [{"name": "u"}]
    p: list[Any] = [["1", [[n, 2]]] for n in range(count)]
    atoms.append({"root": p})
    r, u = count + 1, count
    fact = [[term[0], sorted([*term[1], [r, 2 * half - 2], [u, 1]])] for term in p]
    statement = _given_only(atoms, fact)
    goal = [["1", [[u, 1], [r, 2 * half]]]]
    statement["always"] = [[">=", goal]]
    statement["construction"][1] = ["always", 0, [["normalized", goal]]]
    statement["witness"] = [[n, "1"] for n in range(count)] + [[u, "1"]]
    return statement


@pytest.mark.parametrize(
    ("statement", "megabytes", "words"),
    [
        (_product_of_one_over(13), 300, _TOO_MUCH),
        (_product_of_one_over(16), 300, _TOO_MUCH),
        (_chain_lasts(16), 450, _TOO_MUCH),
        (_chain_lasts(18), 450, _TOO_MUCH),
        (_root_of_squares(12, 10), 200, f"{_CLEARING_A_ROOT}; {_TOO_MUCH}"),
        (_root_of_squares(21, 8), 200, f"{_CLEARING_A_ROOT}; {_TOO_MUCH}"),
    ],
    ids=["product 13", "product 16", "lasts 16", "lasts 18", "root 12 10", "root 21 8"],
)
def test_a_small_file_that_asks_for_much_work_is_refused_within_its_allowance(
    alone: Path, statement: Any, megabytes: int, words: str
) -> None:
    """Files of 1.4 to 3 KB that held the checker for 8 to 40 s and up to 2 GB, refused once they
    spend 5,000,000 units and 10,000 for each of their bytes: about 2.5 s on CPython. The last of
    the change's memory is bounded by its memos (ADR 129), for which "lasts 18" holds 390 MB."""
    problems, _, _ = checked_alone(alone, _file(statement), seconds=8, megabytes=megabytes)
    assert problems == [f"t: {words}"]


def test_a_product_too_large_to_hold_is_refused_as_its_terms_are_put_in(alone: Path) -> None:
    """With 20 unknowns of 1,000 characters that nothing uses, the product of 13 has an allowance
    of 200 million units, and grows past 4,500,000 in weight before it spends them: 590 MB."""
    statement = _product_of_one_over(13)
    statement["atoms"] += [{"name": f"p{n}" + "q" * 990} for n in range(20)]
    problems, _, _ = checked_alone(alone, _file(statement), seconds=12, megabytes=700)
    assert problems == [f"t: {_TOO_LARGE}"]


def test_a_statement_shown_by_many_theorems_is_printed_once(alone: Path) -> None:
    """2,000 theorems each show one open statement 50 times: its words, a ladder of 14 roots, were
    printed 100,000 times, past 40 s. Now once, and each theorem gets its own lines."""
    atoms: list[Any] = [{"name": "x"}, {"name": "y"}]
    for _ in range(14):
        a, b = len(atoms) - 1, len(atoms) - 2
        atoms.append({"root": [["1", []], ["1", [[b, 2]]], ["1", [[a, 2]]]]})
    top = [["1", [[len(atoms) - 1, 1]]]]
    statement = {
        "rule": "numbers",
        "open": "a note",
        "given": [],
        "always": [[">=", top]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [["always", 0, [["normalized", top]]]],
        "witness": [],
        "atoms": atoms,
    }
    theorems = [{"name": f"t{n}", "file": "", "shows": [0] * 50} for n in range(2000)]
    data = {"format": 2, "theorems": theorems, "statements": [statement]}
    assert checked_alone(alone, data) == ([], 0, 2000)


# --- A cap for the whole file, and what is read. -----------------------------------------------


def test_a_file_with_a_cap_on_its_work_stops_at_the_first_statement_refused(alone: Path) -> None:
    """Each refused statement spends its own allowance, so a file of many of them is bounded only
    by a cap for the whole file, which every statement spends from, and which ends the check."""
    data = _file(*([_merges_in_sums(480, 60)] * 5))
    data["theorems"] = [{"name": f"t{n}", "file": "", "shows": [n]} for n in range(5)]
    problems, _, _ = checked_alone(alone, data, seconds=4)
    assert problems == [f"t{n}: {_TOO_MUCH}" for n in range(5)]
    assert certificates.check(data, most_work=2_000_000).problems == [
        f"t0: {_file_too_much(2_000_000)}"
    ]
    # The cap only refuses more: an honest file under it is checked as without it.
    honest = _file(_numbers([], []))
    assert certificates.check(honest, most_work=2_000_000) == certificates.check(honest)
    # A statement over its own allowance stops the check too, in its own words.
    assert certificates.check(data, most_work=10**12).problems == [f"t0: {_TOO_MUCH}"]
    for wrong in (0, -1, True, 1.5, "1"):
        with pytest.raises(ValueError, match="most_work is a whole number"):
            certificates.check(honest, most_work=wrong)  # type: ignore[arg-type]


def test_a_cap_on_the_work_of_a_file_pays_for_what_check_file_reads(alone: Path) -> None:
    honest = _file(_numbers([], []))
    assert checked_alone(alone, honest, how="file") == ([], 1, 0)
    assert checked_alone(alone, honest, how="1000") == ([_file_too_much(1000)], 0, 0)
    assert checked_alone(alone, honest, how="10000000") == ([], 1, 0)


def test_a_compressed_file_that_unpacks_to_far_more_is_refused_as_it_unpacks(
    alone: Path, tmp_path: Path
) -> None:
    """20 MB of blanks fit in about 20 KB of gzip, and took 6.8 s to read. Without a cap on the
    work of the whole file, what a gzip file unpacks to is held to 1,000 times its size."""
    blanks = gzip.compress(b"{" + b" " * 20_000_000 + b"}", mtime=0)
    problems, _, _ = checked_alone(alone, blanks, how="file")
    assert problems == [f"cannot read proof file: {_too_unpacked(1000 * len(blanks))}"]
    path = tmp_path / "blanks.json.gz"
    path.write_bytes(blanks)
    with pytest.raises(ValueError, match="unpacks to at most 1,000 times its size"):
        read(path)
    # With a cap on its work, what is read is paid for instead.
    problems, _, _ = checked_alone(alone, blanks, how="40000000")
    assert problems == [_file_too_much(40_000_000)]
    honest = gzip.compress(json.dumps(_file(_numbers([], []))).encode(), mtime=0)
    path.write_bytes(honest)
    assert read(path) == _file(_numbers([], []))
    assert checked_alone(alone, honest, how="file") == ([], 1, 0)


# --- What a file is told, and what it is printed. -----------------------------------------------


def test_a_file_of_many_refused_statements_is_told_of_its_first_hundred() -> None:
    """Each problem names the theorem that shows its statement, of up to 1,000 characters, so the
    problems of 2,000 refused statements once made 2 MB of words, and of 260,000 260 MB."""
    name = "t" * 1000
    data = {
        "format": 2,
        "theorems": [{"name": name, "file": "", "shows": list(range(2000))}],
        "statements": [{"rule": "numbers"}] * 2000,
    }
    problems = certificates.check(data).problems
    assert len(problems) == 101
    assert problems[:100] == [f"{name}: it cannot be read: KeyError('atoms')"] * 100
    assert problems[100] == "and 1,900 more problems"


def _nested(levels: int) -> Any:
    """A list `levels` deep."""
    nested: Any = []
    for _ in range(levels - 1):
        nested = [nested]
    return nested


def test_a_statement_nested_too_deep_is_refused_in_the_same_words_by_check_and_check_file(
    alone: Path,
) -> None:
    """The stream of `check_file` reads past a statement nested deeper than 200 levels, so that it
    is refused with its theorem's name, as `check` refuses it, and the next is checked."""
    deep = _numbers([], [])
    deep["proofs"] = [_nested(205)]
    unread = {"rule": "numbers"}
    data = {
        "format": 2,
        "theorems": [
            {"name": "t0", "file": "", "shows": [0]},
            {"name": "t1", "file": "", "shows": [1]},
        ],
        "statements": [deep, unread],
    }
    words = [
        "t0: a statement nests at most 200 levels deep",
        "t1: it cannot be read: KeyError('atoms')",
    ]
    assert checked_alone(alone, data) == (words, 0, 0)
    assert checked_alone(alone, data, how="file") == (words, 0, 0)


def test_a_print_refused_for_work_leaves_no_theorem_beside_the_problem(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """As a refusal before printing leaves none (ADR 129), and so does a print refused for any
    other reason: no consumer sees the theorems printed before beside the problem."""
    data = {
        "format": 2,
        "theorems": [
            {"name": "t0", "file": "", "shows": [0]},
            {"name": "t1", "file": "", "shows": [1]},
        ],
        "statements": [_numbers([], []), _numbers([], [])],
    }
    printed = certificates.check(data)
    assert [name for name, _ in printed.theorems] == ["t0", "t1"]
    original = in_words
    for kind in (_TooMuchWork, Refused):
        calls: list[object] = []

        def refusing(
            statement: Any, kind: type[Refused] = kind, calls: list[object] = calls
        ) -> Any:
            calls.append(statement)
            if len(calls) == 2:
                raise kind("the words would ask for too much")
            return original(statement)

        monkeypatch.setattr(driver, "in_words", refusing)
        checked = certificates.check(data)
        assert checked.problems == ["t1: the words would ask for too much"]
        assert checked.theorems == [] and checked.resting == [] and checked.rests == []


def test_what_a_refused_print_kept_is_gone_once_the_check_returns(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The check of a file held why it was refused past the handler that caught it, and so the
    frames of the print that raised it, with what they kept, and the whole session of the file,
    until the garbage collector found the cycle that this made."""
    tables: list[weakref.ref[_Frees]] = []

    def refusing(statement: Any) -> Any:
        table = _Frees(statement.atoms)
        tables.append(weakref.ref(table))
        raise Refused("the words would ask for too much")

    monkeypatch.setattr(driver, "in_words", refusing)
    gc.disable()
    try:
        checked = certificates.check(_file(_numbers([], [])))
        kept = [table() is not None for table in tables]
    finally:
        gc.enable()
    assert checked.problems == ["t: the words would ask for too much"]
    assert kept == [False]


def test_the_refusal_of_a_law_that_its_caller_keeps_keeps_nothing_of_its_check(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The session gives the prover's book why a law is refused, for work or for another reason,
    and the book may keep it, as the cause of what it raises: it held the frames of the check of
    the law, with what they kept, for as long as it was kept."""
    tables: list[weakref.ref[_Frees]] = []

    def refusing(*_: object) -> None:
        table = _Frees([])
        tables.append(weakref.ref(table))
        kind = _TooMuchWork if len(tables) == 1 else Refused
        raise kind("the law would ask for too much")

    monkeypatch.setattr(driver, "_check_law", refusing)
    session = driver._Session()
    refusals = [session.law({}, []), session.law({}, [])]
    assert [(type(one), str(one)) for one in refusals] == [
        (_TooMuchWork, "the law would ask for too much"),
        (Refused, "the law would ask for too much"),
    ]
    assert [table() is not None for table in tables] == [False, False]


def test_a_check_inside_a_handler_leaves_the_frames_of_the_error_being_handled(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A check called while its caller handles an error raises its refusals with that error as
    their context. Dropping the frames of a kept refusal dropped those of the caller's error too,
    which the caller still holds, to log or to raise again: only what the check raised is its
    own."""

    def refusing(*_: object) -> None:
        raise Refused("the law would ask for too much")

    monkeypatch.setattr(driver, "_check_law", refusing)
    try:
        raise ValueError("the caller's own error")
    except ValueError as handled:
        caught, frames = handled, handled.__traceback__
        checked = certificates.check(_file({}))
        law = driver._Session().law({}, [])
    assert caught.__traceback__ is frames is not None
    assert checked.problems and law is not None
    assert law.__context__ is caught and law.__traceback__ is None


def test_each_statement_is_printed_once_and_each_theorem_gets_the_same_lines(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The lines are shared, and may not be changed, so that a statement shown often is not
    copied for each entry of `shows`."""
    calls: list[object] = []
    original = in_words

    def counted(statement: Any) -> list[str]:
        calls.append(statement)
        return original(statement)

    monkeypatch.setattr(driver, "in_words", counted)
    data = _file(_numbers([], []))
    data["theorems"] = [{"name": f"t{n}", "file": "", "shows": [0, 0]} for n in range(3)]
    checked = certificates.check(data)
    assert len(calls) == 1
    lines = [shown for _, shown in checked.theorems]
    assert all(one == lines[0] for one in lines)
    assert len({id(one) for theorem in lines for one in theorem}) == 1
    with pytest.raises(TypeError):
        lines[0][0].append("another line")


def test_what_each_statement_spends_is_reported_with_what_it_was_allowed(tmp_path: Path) -> None:
    """The same units under `check`, and under `check_file` of the plain and the gzip file, which
    spools the steps of a statement, and an allowance by each statement's bytes: whether it is
    taken or refused."""
    spooled = {**_numbers([], []), "steps": [["use", 12345, 0, [], [], []], [1, "é", None]]}
    statements = [_numbers([], []), _merges_in_sums(48, 6), _chain_lasts(3), spooled]
    data = {
        "format": 2,
        "theorems": [{"name": f"t{n}", "file": "", "shows": [n]} for n in range(4)],
        "statements": statements,
    }
    found = report(data)
    assert [(one.kind, one.number) for one in found] == [("statement", n) for n in range(4)]
    for one, statement in zip(found, statements, strict=True):
        assert one.allowance == _allowance(_statement_bytes(statement))
    assert found[1].units > found[0].units > 0
    problems = certificates.check(data).problems
    assert len(problems) == 3
    path = tmp_path / "proofs.json"
    path.write_text(json.dumps(data), encoding="utf-8")
    zipped = tmp_path / "proofs.json.gz"
    zipped.write_bytes(gzip.compress(path.read_bytes()))
    for file in (path, zipped):
        with recording() as spent:
            assert certificates.check_file(file).problems == problems
        assert spent == found


def test_a_refusal_for_size_that_stops_a_program_reads_as_the_refusal_that_it_is() -> None:
    """A program that asks the checker's tubes for a number past the cap on exact numbers is stopped
    by a `_TooMuchWork`, which its problem names by the public class that it is a kind of, as it
    read before the refusal had a type of its own: `Refused`."""
    source = dedent(
        """
        from totum import *
        from totum.certificates import Tube


        @main
        def grow():
            big = Tube({(0,): 2**70_000}, 0, 1)
            print(big.times(big, (2, 4, 0)))
        """
    )
    result = check_program(source, "grow.totum.py")
    assert not result.problems
    [problem] = run(result)
    assert problem.message == f"Refused: {TOO_MANY_BITS}"


# --- The prover refuses first, in the checker's words. --------------------------------------


def proved(program: str) -> Result:
    """A program that the prover takes."""
    result = check_program("from totum import *\n" + dedent(program), "program.totum.py")
    assert result.ok, result.problems
    return result


def written(result: Result) -> Any:
    """The file that the prover writes of a program's theorems, as `json` reads it back."""
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    return json.loads(json.dumps(book.data()))


def test_the_prover_refuses_first_a_witness_over_the_cap_on_exact_numbers() -> None:
    """The prover's own exact numbers allow 2,000,000 bits, so it took x = 3^200 for what is given,
    and the checker refused the file for x^1000, of 317,000 bits."""
    program = """
        x = unknown("x")

        @theorem
        def big():
            with given(x > 1, x**1000 > 0, example=[x == 3**{}]):
                return show(x + 1 > 0)
        """
    result = proved(program.format(200))
    with pytest.raises(NotWritten) as refused:
        Book().add(result.theorems[0])
    assert str(refused.value) == TOO_MANY_BITS
    assert not certificates.check(written(proved(program.format(60)))).problems


def test_the_prover_refuses_first_a_statement_nested_deeper_than_a_statement_may() -> None:
    book = Book()
    deep = _numbers([], [])
    deep["proofs"] = [_nested(205)]
    with pytest.raises(NotWritten, match=r"^a statement nests at most 200 levels deep$"):
        book._checked_as_written(deep)
    assert book._session.statements == []


def test_the_prover_refuses_first_what_asks_for_more_work_than_its_size_allows(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With an allowance of 10 units, a proof that a square is not below zero asks for more."""
    result = proved(
        """
        x = unknown("x")

        @theorem
        def square():
            return show(x**2 + 2 * x + 1 >= 0)
        """
    )
    data = written(result)
    monkeypatch.setattr(work, "_BASE", 10)
    monkeypatch.setattr(work, "_PER_BYTE", 0)
    assert certificates.check(data).problems == [f"square: {_TOO_MUCH}"]
    with pytest.raises(NotWritten) as refused:
        Book().add(result.theorems[0])
    assert str(refused.value) == _TOO_MUCH


@pytest.mark.parametrize(
    ("program", "name", "of"),
    [
        (
            """
            x, y = unknown("x"), unknown("y")
            A = let("A", x / 2 + y)

            @theorem
            def it():
                return repeats([(x, A)], [(x, 0)], keeps=[x <= 1], each=[2 * y <= 1], new=[y])
            """,
            "A",
            "y",
        ),
        (
            """
            n = unknown("n")

            @theorem
            def it():
                def invariant(i):
                    odd = let("odd", 2 * i.position + 1)
                    return [i.sum(odd) == n**2]
                return indexed(n, invariant)
            """,
            "odd",
            "n",
        ),
    ],
    ids=["what each step has anew", "the position of a sum over indices"],
)
def test_the_prover_refuses_a_name_over_what_only_the_rule_binds(
    program: str, name: str, of: str
) -> None:
    """What `repeats` has anew at each step, and the position of a sum over indices, are known only
    once its rule is checked. The prover now checks it before the names, as the checker does."""
    with pytest.raises(NotWritten) as refused:
        Book().add(proved(program).theorems[0])
    assert str(refused.value) == (
        f"the name {name!r} stands for a formula of {of}, which the words bind after its line; "
        "write it out where it is bound"
    )


def test_the_prover_prints_a_shown_same_for_all_as_the_checker_does() -> None:
    """What `same_for_all` witnesses is known once its rule is checked, and is not printed."""
    result = proved(
        """
        x, k, C, y = (unknown(n) for n in ("x", "k", "C", "y"))
        p = unknown("p", above=0)
        N = integer("N")
        F = field("F", "1", of=[y], order=1)
        P = let("P", p ** (2 * N))
        SMALL = everywhere([F(y)**2 <= P], at=[y], example=[(F, 0)])


        @theorem
        def one_band():
            with given(k > 0, p > 0, C > 0), SMALL:
                return same_for_all([(C, k**2)], of=[k], show=lambda: lasts(
                    [(x, -k * x + F(x))], [4 * P - C * x**2 > 0]))
        """
    )
    book = Book()
    assert book.add(result.theorems[0])
    data = json.loads(json.dumps(book.data()))
    [(_, [shown])] = certificates.check(data).theorems
    [number] = data["theorems"][0]["shows"]
    assert book._session.words(number) == shown
    assert not [line for line in shown if "-k**2 + C == 0" in line]


@pytest.mark.parametrize(
    "example", ["bouncing_ball", "a_spring_goes_round", "every_case", "sliding_puck"]
)
def test_the_prover_and_the_checker_spend_alike_on_each_statement(example: str) -> None:
    """Each statement's units depend on it and on what it reads alone (ADR 129): what the prover's
    session spent on it as it was written, and the checker's later, agree, and a book of one
    theorem, which numbers its statements again, gives each the same allowance."""
    result = check_file(Path(certificates.__file__).parents[3] / "examples" / f"{example}.totum.py")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    data = json.loads(json.dumps(book.data()))
    found = report(data)
    assert found
    assert [(one.units, one.allowance) for one in found] == [
        (budget.spent(), budget.allowance) for budget in book._session.budgets if budget is not None
    ]
    for theorem in result.theorems:
        alone_book = Book()
        assert alone_book.add(theorem)
        for shown, number in alone_book._numbers.items():
            assert alone_book._session.budgets[number].allowance == (  # type: ignore[union-attr]
                book._session.budgets[book._numbers[shown]].allowance  # type: ignore[union-attr]
            )


def test_a_long_session_of_the_prover_is_never_refused_for_its_own_work() -> None:
    """A page of the site checks program after program in one process: the prover's own calls of
    the checker spend no budget, however many there have been."""
    program = """
        x = unknown("x")

        @theorem
        def square():
            return show(x**2 + 2 * x + 1 >= 0)
        """
    for _ in range(100):
        result = proved(program)
        assert run(result) == []
        assert not certificates.check(written(result)).problems
    assert work._current() is None


_FOLLOWED = {
    "root": (
        "u, r = unknown('u'), unknown('r')\n@theorem\ndef it():\n"
        "    return root_between(u**3 + u - 2, by=u, start=0, end=2, rising_by=1, at=r)\n"
    ),
    "periodic_orbit": (
        "x, y = unknown('x'), unknown('y')\nradial = 1 - x**2 - y**2\n"
        "rates = [(x, -y + x * radial), (y, x + y * radial)]\n@theorem\ndef it():\n"
        "    return periodic_orbit(rates, section=y, level=0, "
        "interval=(-1001/1000, -999/1000), direction='decreasing', within=7, digits=6)\n"
    ),
    "emerges": (
        "x, th, u = unknown('x'), unknown('th'), unknown('u')\n@theorem\ndef it():\n"
        "    with given(x > 0):\n"
        "        rates = [(x, 1), (th, x * u), (u, -(th + 3 * u) / x)]\n"
        "    return emerges(rates, clock=x, series=[(th, 1 - x**2 / 6 + x**4 / 120),"
        " (u, -exact('1/3') + x**2 / 30)], until=exact('0.5'), goal=[th > exact('0.95885')])\n"
    ),
    "reaches": (
        "x, t = unknown('x'), unknown('t')\n@theorem\ndef it():\n"
        "    return reaches([(x, -x), (t, 1)], start=[x >= 1, x <= exact('1.1'), t == 0],"
        " goal=[x == exact('0.5'), t >= exact('0.69'), t <= exact('0.79')], within=1)\n"
    ),
    "handover": (
        "x, t = unknown('x'), unknown('t')\n@theorem\ndef first():\n"
        "    return reaches([(x, -x), (t, 1)], start=[x >= 1, x <= exact('1.1'), t == 0],"
        " goal=[x == exact('0.5'), t >= exact('0.69'), t <= exact('0.79')], within=1)\n"
        "@theorem\ndef second():\n"
        "    return reaches([(x, -2 * x), (t, 1)], start=[x == exact('0.5'), t >= exact('0.6'),"
        " t <= exact('0.8')], goal=[x == exact('0.25'), t >= exact('0.94'), t <= exact('1.15')],"
        " within=1)\n@theorem\ndef it():\n    return handed_over(first, second)\n"
    ),
    "encloses": (
        "x = unknown('x')\n@theorem\ndef it():\n"
        "    return encloses([(x, -x)], start=[x == 1], time=1, steps=8, goal=[x > exact('0.3')])\n"
    ),
}
"""A program for each motion or root that the library follows, writes with `Book.number`, and checks
at once with `certificates.check`, by the rule of the statement that it writes."""


@pytest.mark.parametrize(("rule", "program"), list(_FOLLOWED.items()), ids=list(_FOLLOWED))
def test_a_motion_that_the_library_checks_at_once_refuses_first_what_asks_too_much(
    rule: str, program: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The library writes such a statement alone and checks it at once, so the prover's session does
    not check it again as it is written. With 10 units for a statement of its rule, the check
    refuses it before anything is written, and the library says so in the checker's words."""
    real = _budget_for

    def tight(data: Any, why: str = _TOO_MUCH) -> _Budget:
        budget = real(data, why)
        if isinstance(data, dict) and data.get("rule") == rule:
            budget.left = budget.allowance = 10
        return budget

    monkeypatch.setattr(driver, "_budget_for", tight)
    checked: list[object] = []
    monkeypatch.setattr(Book, "_checked_as_written", lambda book, data: checked.append(data))
    result = check_program("from totum import *\n" + program, "program.totum.py")
    assert result.problems and _TOO_MUCH in result.problems[0].message
    assert checked == []


def test_a_statement_shown_again_and_again_by_one_theorem_is_printed_once_and_not_copied(
    alone: Path,
) -> None:
    """An open statement of 200 names, whose words are 201 lines, shown 400,000 times by one
    theorem: each entry of `shows` got a copy of every line, outside any budget, 778 MB for 825 KB.
    Each now gets the same lines, which may not be changed, and the theorem spends for each entry
    and for what they rest on from a budget of its own. The copies cost memory, not time: the file
    takes about 1 s of CPU here with them and without, so it has 8 s, as other large files do."""
    claims = [[">=", [["1", [[0, 1]]], [str(k + 1), []]]] for k in range(200)]
    statement = {
        "rule": "numbers",
        "open": "a note",
        "given": [],
        "always": claims,
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [["always", k, [["normalized", c[1]]]] for k, c in enumerate(claims)],
        "witness": [],
        "atoms": [{"name": "x"}],
        "let": [[f"A{k}", [["1", [[0, 1]]], [str(k + 1), []]]] for k in range(200)],
    }
    data = {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": [0] * 400_000}],
        "statements": [statement],
    }
    assert checked_alone(alone, data, seconds=8, megabytes=100) == ([], 0, 1)
    checked = certificates.check(
        {**data, "theorems": [{"name": "t", "file": "", "shows": [0] * 3}]}
    )
    [(_, shown, _)] = checked.resting
    assert shown[0] is shown[1] is shown[2] and len(shown[0]) == 201
    with pytest.raises(TypeError):
        shown[0].append("another line")


def test_a_compressed_file_unpacks_to_at_most_256_mib_however_small_it_is(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Past 1,000 times its size, what a gzip file unpacks to is held to 256 MiB, four times the
    largest honest proof file. Here the cap is made 1,000,000 bytes, below 1,000 times the size of
    5 MB of blanks in gzip, and the file is refused there, in its words."""
    assert stream._MOST_UNPACKED == 256 * 2**20
    assert "at most 268,435,456 bytes" in _too_unpacked(10)
    monkeypatch.setattr(stream, "_MOST_UNPACKED", 1_000_000)
    blanks = gzip.compress(b"{" + b" " * 5_000_000 + b"}", mtime=0)
    assert 1000 * len(blanks) > 1_000_000
    path = tmp_path / "blanks.json.gz"
    path.write_bytes(blanks)
    assert certificates.check_file(path).problems == [
        f"cannot read proof file: {_too_unpacked(1_000_000)}"
    ]


def _about_pi(*steps: Any) -> Any:
    """That pi is above zero, by these steps."""
    above = [["1", [[0, 1]]]]
    return {
        "rule": "numbers",
        "proofs": [list(steps)],
        "given": [],
        "always": [[">", above]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [["always", 0, [["atom", 0]]]],
        "witness": [],
        "atoms": [{"pi": []}],
    }


def test_many_bounds_on_pi_cost_what_their_bytes_cost(alone: Path) -> None:
    """The bounds are worked out once, and a step adds one fact of two terms."""
    data = _file(_about_pi(*[["pi_between", 0, "lower"]] * 20_000, ["pi_positive", 0]))
    assert checked_alone(alone, data, seconds=1, megabytes=100) == ([], 1, 0)


def test_a_product_of_many_bounds_on_pi_is_refused_for_its_work(alone: Path) -> None:
    """Each bound has numbers of 40 digits, and the product of 2,000 of them has numbers of tens
    of thousands: the budget refuses it before it is worked out."""
    product = ["sum", ">", [["1", [[0, 1]]]], [["1", [0, 1] * 1_000, []]]]
    steps = [["pi_between", 0, "lower"], ["pi_between", 0, "upper"], product]
    problems, _, _ = checked_alone(alone, _file(_about_pi(*steps)), megabytes=100)
    assert problems == [f"t: {_TOO_MUCH}"]
