"""What the second checker refuses as it reads a proof file, and what the prover refuses first.

A small hand-written file could ask the checker for minutes of work as it was read: a number with
an exponent, `"1e5000000"`, is ten to the power five million; a power of a million is a million
products; a `linear_program` with no row loops over a count that nothing bounds; JSON nested
deeper than Python nests calls ends in a `RecursionError`. ADR 127 puts caps on what is read, each
far above what any proof of the library holds. Each hostile file here is checked by the checker's
folder alone, in a process of its own, and is refused in its own words within 2 s of CPU and
100 MB. The prover refuses what the caps refuse before it writes it, in the same words.
"""

import inspect
import json
import random
import sys
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from checker_alone import check_alone

from totum import certificates
from totum.certificates import check_linear_program_certificate, check_spectral_certificate
from totum.certificates.atom_reader import _depths, _read_atoms
from totum.certificates.atoms import Atom, Jet
from totum.certificates.core import Refused, _ask_shallow, _read_number
from totum.certificates.polynomials import _number, _power, _times
from totum.checking.checker import check
from totum.errors import ChemError
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten, _data, _Table

Data = dict[str, Any]

NUMBER = "a number is a whole number or a fraction a/b, with at most 4,300 digits in each"
POWER = "a power in a formula is at most 1,000"
ORDER = "a field has order at most 32"
DEEP_ATOMS = "atoms nest at most 4,096 deep"
DEEP = "a statement nests at most 200 levels deep"
NAME = "a name has at most 1,000 characters"


def refusal(
    call: Callable[..., object], *arguments: Any, kind: type[Exception] = Refused, **keywords: Any
) -> str:
    """The words with which a call is refused."""
    with pytest.raises(kind) as refused:
        call(*arguments, **keywords)
    return str(refused.value)


def checked_alone(alone: Path, data: Data, *, stream: bool = False) -> list[str]:
    """What the checker alone refuses of a file, in a process of its own, which it refuses within
    2 s of CPU and 100 MB. With `stream`, the file is read as `check_file` reads it."""
    found = check_alone(alone, data, how="file" if stream else "data")
    problems: list[str] = found["problems"]
    return problems


def file_of(*statements: Data) -> Data:
    """A file whose last statement a theorem `t` shows."""
    return {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": [len(statements) - 1]}],
        "statements": list(statements),
    }


def normalized(field: str, index: int, polynomial: list[Any]) -> list[Any]:
    return [field, index, [["normalized", polynomial]]]


def numbers(atoms: list[Any], given: list[Any], witness: list[Any]) -> Data:
    """A claim about numbers, written by hand: given `given >= 0`, that 1 >= 0, as the sum of 1."""
    always = [["1", []]]
    return {
        "rule": "numbers",
        "proofs": [[["sum", ">=", always, [["1", [], []]]]]],
        "given": [[">=", given]],
        "always": [[">=", always]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [normalized("given", 0, given), normalized("always", 0, always)],
        "witness": witness,
        "atoms": atoms,
    }


def lasts(claim: list[Any]) -> Data:
    """`lasts` of a claim about x, with x' = 1 / x and a clock, and no proof, written by hand."""
    return {
        "rule": "lasts",
        "rates": [[0, [["1", [[1, 1]]]]], [2, [["1", []]]]],
        "fixed": [3],
        "proofs": [[]],
        "events": [],
        "given": [],
        "always": [[">=", claim]],
        "start": [[">=", claim]],
        "throughout": [],
        "goal": [],
        "construction": [normalized("always", 0, claim), normalized("start", 0, claim)],
        "witness": [],
        "atoms": [{"name": "x"}, {"inverse": [["1", [[0, 1]]]]}, {"name": "s"}, {"name": "x1"}],
    }


def explicit(rule: str, field: str, record: Data) -> Data:
    """A statement of a rule that writes its own words from one record, in `field`."""
    return {
        "rule": rule,
        field: record,
        "given": [],
        "always": [],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [],
        "witness": [],
        "atoms": [],
    }


# --- Numbers. --------------------------------------------------------------------------------


def test_a_number_with_an_exponent_is_refused_before_it_is_made(alone: Path) -> None:
    """`Fraction("1e5000000")` is ten to the power five million, and took seconds to make."""
    statement = numbers([{"name": "x"}], [["1e5000000", [[0, 2]]]], [[0, "1"]])
    assert checked_alone(alone, file_of(statement)) == [f"t: {NUMBER}"]


@pytest.mark.parametrize(
    "text", ["0.5", "1e3", "1E3", "1_000", " 1", "1 ", "+1", "\u0661", "1/-2", "", "1/2/3"]
)
def test_only_a_whole_number_or_a_fraction_is_a_number(text: str) -> None:
    """`Fraction` reads each of these, but for the last three; the prover writes none of them."""
    assert refusal(_read_number, text) == NUMBER
    why = "a witness value is not exact"
    assert refusal(_read_number, text, why) == why


def test_a_number_is_read_exactly() -> None:
    assert _read_number("-3/6") == Fraction(-1, 2)
    assert _read_number("007") == 7
    assert _read_number("-0") == 0
    assert _read_number(-12, integers=True) == -12
    for wrong in (12, True, 1.5, None, ["1"], "1/0", "1/00", "-5/000"):
        assert refusal(_read_number, wrong, "not exact") == "not exact"
    assert refusal(_read_number, True, "not exact", integers=True) == "not exact"


def test_a_part_of_a_number_has_at_most_4300_digits_whatever_python_allows() -> None:
    """Python reads at most 4,300 digits unless a program lifts its limit, and then it reads any
    number. The reader asks the cap of itself."""
    most = "9" * 4300
    assert _read_number(most) == int(most)
    assert _read_number(f"-1/{most}") == Fraction(-1, int(most))
    assert _read_number(10**4300 - 1, integers=True) == 10**4300 - 1
    before = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        for text in ("1" * 4301, f"1/{'1' * 4301}", f"-{'0' * 4301}"):
            assert refusal(_read_number, text, "not exact") == NUMBER
        assert refusal(_read_number, -(10**4300), integers=True) == NUMBER
    finally:
        sys.set_int_max_str_digits(before)


def test_a_reader_that_took_only_text_takes_no_json_number() -> None:
    """One reader for every number, which adds no form: a witness is still written as text."""
    program = "x = unknown('x')\n\n@theorem\ndef t():\n    with given(x > 1):\n"
    result = check(f"from totum import *\n{program}        return show(x**2 > 1)\n", "w.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert book.add(result.theorems[0])
    data = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    [(atom, value)] = data["statements"][0]["witness"]
    data["statements"][0]["witness"] = [[atom, int(value)]]
    assert certificates.check(data).problems == ["t: a witness value is not exact"]


# --- Powers. ---------------------------------------------------------------------------------


def test_a_power_of_a_one_over_atom_above_the_cap_is_refused_as_it_is_read(alone: Path) -> None:
    """Given (1 / (1 + x))^2000 >= 0, to show 1 >= 0: a file of 434 bytes, which held the checker
    for 9.5 s as `_vanishes` cleared the one over by 2,000 products."""
    atoms = [{"name": "x"}, {"inverse": [["1", []], ["1", [[0, 1]]]]}]
    for power in (2000, 20000):
        statement = numbers(atoms, [["1", [[1, power]]]], [[0, "1"]])
        assert checked_alone(alone, file_of(statement)) == [f"t: {POWER}"]


def test_the_change_of_a_high_power_is_refused_as_it_is_read(alone: Path) -> None:
    """`lasts` of x^3,000,000 >= 0 made x^2,999,999 one product at a time, for seconds."""
    for power in (300_000, 3_000_000):
        assert checked_alone(alone, file_of(lasts([["1", [[0, power]]]]))) == [f"t: {POWER}"]
    assert certificates.check(file_of(lasts([["1", [[0, 1000]]]]))).problems == [
        "t: a proof has no steps"
    ]


def test_the_witness_of_a_high_power_is_refused_as_it_is_read(alone: Path) -> None:
    """The witness of x^(10^8) >= 0 at x = 3 worked out 3 to that power, for minutes."""
    for power in (4_000_000, 10**8):
        statement = numbers([{"name": "x"}], [["1", [[0, power]]]], [[0, "3"]])
        assert checked_alone(alone, file_of(statement)) == [f"t: {POWER}"]


def test_a_high_power_of_a_wave_is_refused_as_it_is_read(alone: Path) -> None:
    """sin(x)^40000 is taken down to sines of multiples of x when its claim is settled."""
    atoms = [{"name": "x"}, {"sin": [["1", [[0, 1]]]]}, {"cos": [["1", [[0, 1]]]]}]
    statement = numbers(atoms, [["1", [[1, 40000]]]], [[0, "1"]])
    assert checked_alone(alone, file_of(statement)) == [f"t: {POWER}"]


def test_a_power_in_a_construction_is_held_to_the_same_cap() -> None:
    claim = [["1", [[0, 1000]]]]
    statement = numbers([{"name": "x"}], claim, [[0, "1"]])
    statement["construction"][0] = ["given", 0, [["atom", 0], ["^", 0, 1000]]]
    assert not certificates.check(file_of(statement)).problems
    statement["construction"][0] = ["given", 0, [["atom", 0], ["^", 0, 1001]]]
    assert certificates.check(file_of(statement)).problems == [f"t: {POWER}"]


def test_a_power_of_one_term_is_the_product_of_its_copies() -> None:
    """A polynomial of one term is raised at once, and gives what as many products gave, key and
    number alike, for any monomial, number and power."""
    numbers_ = random.Random(127)

    def by_products(a: dict[Any, Fraction], power: int) -> dict[Any, Fraction]:
        total = _number(1)
        for _ in range(power):
            total = _times(total, a)
        return total

    for _ in range(2000):
        atoms = numbers_.sample(range(6), numbers_.randint(0, 4))
        monomial = tuple(sorted((atom, numbers_.randint(1, 5)) for atom in atoms))
        number = Fraction(numbers_.randint(-9, 9), numbers_.randint(1, 9))
        power = numbers_.randint(0, 12)
        one = {monomial: number}
        assert _power(one, power) == by_products(one, power)
        assert list(_power(one, power)) == list(by_products(one, power))
    assert _power({((0, 1),): Fraction(0)}, 3) == {}
    assert _power({}, 0) == {(): 1}
    # Its number is asked first whether it would pass the cap on exact numbers (ADR 128): 2 to
    # the 100,000 has 100,001 bits, and 2 to the 1,000,000 a million, refused before it is made.
    assert _power({((0, 1),): Fraction(2)}, 10**5) == {((0, 10**5),): Fraction(2) ** 10**5}
    with pytest.raises(Refused, match="more than 131,072 bits"):
        _power({((0, 1),): Fraction(2)}, 10**6)


# --- Fields. ---------------------------------------------------------------------------------


def jet(order: int, index: int) -> Data:
    return {
        "jet": {
            "name": "F",
            "coordinates": [[0, [0] * 7]],
            "dimension": [0] * 7,
            "order": order,
            "arguments": [[[0] * 7, [["1", [[0, 1]]]]]],
            "index": [index],
            "result_dimension": [0] * 7,
        }
    }


def test_a_field_of_a_very_high_order_is_refused_as_it_is_read(alone: Path) -> None:
    """An order of 10^9 drove loops of a derivative for each count of the index."""
    for order, index in ((10**9, 10**9), (33, 1)):
        statement = numbers([{"name": "x"}, jet(order, index)], [["1", [[1, 2]]]], [[0, "1"]])
        assert checked_alone(alone, file_of(statement)) == [f"t: {ORDER}"]
    assert len(_read_atoms([{"name": "x"}, jet(32, 32)])) == 2


# --- Depth. ----------------------------------------------------------------------------------


def sines(depth: int) -> list[Data]:
    """x, sin(x), sin(sin(x)), ...: `depth` atoms, each made of the one before."""
    return [{"name": "x"}] + [{"sin": [["1", [[n, 1]]]]} for n in range(depth - 1)]


def test_atoms_may_nest_4096_deep_and_no_deeper(alone: Path) -> None:
    assert len(_read_atoms(sines(4096))) == 4096
    assert refusal(_read_atoms, sines(4097)) == DEEP_ATOMS
    statement = numbers(sines(4097), [["1", [[4096, 2]]]], [[0, "1"]])
    assert checked_alone(alone, file_of(statement)) == [f"t: {DEEP_ATOMS}"]


def test_the_depth_of_an_atom_counts_every_part_it_is_made_of() -> None:
    """A chain that goes through the ends of an integral, or through a jet's coordinate, is as
    deep as one through what an atom is of."""
    one, plain = Fraction(1), (0,) * 7
    integral = Atom("integral", of={((1, 1),): one}, by=0, at_to={0: {((2, 1),): one}})
    field = Jet(((4, plain),), plain, 1, (0,), plain)
    atoms = [Atom("unknown", "t"), Atom("sin", of={((0, 1),): one})]
    atoms += [Atom("cos", of={((1, 1),): one}), integral, Atom("unknown", "u")]
    atoms += [Atom("jet", "F", members=({(): one},), jet=field)]
    assert _depths(atoms) == [1, 2, 3, 4, 1, 2]


def nested(levels: int) -> list[Any]:
    """Lists in lists, `levels` deep, the outermost the first."""
    deep: list[Any] = []
    for _ in range(levels - 1):
        deep = [deep]
    return deep


def test_a_statement_may_nest_200_levels_deep_and_no_deeper(alone: Path) -> None:
    """The steps of a proof inside a step are checked by calls, one level after another, and the
    stream of a file reads a level by a call. So how deep a statement nests is asked first, by a
    walk with no call for a level: proofs (level 2), a proof (3), and lists in it."""
    statement = numbers([{"name": "x"}], [["1", [[0, 2]]]], [[0, "1"]])
    statement["proofs"] = [nested(198)]
    _ask_shallow(statement)
    problems = certificates.check(file_of(statement)).problems
    assert problems and DEEP not in problems[0]
    statement["proofs"] = [nested(199)]
    assert refusal(_ask_shallow, statement) == DEEP
    assert certificates.check(file_of(statement)).problems == [f"t: {DEEP}"]
    assert checked_alone(alone, file_of(statement)) == [f"t: {DEEP}"]
    # The stream of `check_file` reads past the statement, and it is refused in the same words.
    assert checked_alone(alone, file_of(statement), stream=True) == [f"t: {DEEP}"]


def test_a_statement_nested_far_deeper_than_python_nests_calls_is_refused(alone: Path) -> None:
    """2,000 levels made `RecursionError` in the stream, and in the steps of a proof; 100,000 are
    refused by the same walk, which keeps a list of its own."""
    statement = numbers([{"name": "x"}], [["1", [[0, 2]]]], [[0, "1"]])
    statement["proofs"] = [nested(2000)]
    assert checked_alone(alone, file_of(statement), stream=True) == [f"t: {DEEP}"]
    statement["proofs"] = [nested(100_000)]
    assert certificates.check(file_of(statement)).problems == [f"t: {DEEP}"]


def test_the_stream_holds_the_rest_of_a_file_to_as_many_levels(alone: Path) -> None:
    data = file_of(numbers([{"name": "x"}], [["1", [[0, 2]]]], [[0, "1"]]))
    data["theorems"][0]["shows"] = nested(201)
    assert checked_alone(alone, data, stream=True) == [
        "cannot read proof file: a proof file nests at most 202 levels deep"
    ]


ONE = [["1", []]]
SUM_ONE = ["sum", ">=", ONE, [["1", [], []]]]


def increases(levels: int) -> Data:
    """A claim about numbers, 1 >= 0, whose proof has `levels` increases of t, each inside the one
    before it. Each adds two levels: the step, and the steps of the proof inside it."""
    t = [["1", [[0, 1]]]]
    steps: list[Any] = [SUM_ONE]
    for _ in range(levels - 1):
        # Inside an increase the two facts about t come first, so the sum is the third fact.
        steps = [SUM_ONE, ["increases", 0, [], ONE, t, 2, steps], SUM_ONE]
    statement = numbers([{"name": "t"}], ONE, [])
    statement["given"], statement["construction"] = [], [normalized("always", 0, ONE)]
    statement["proofs"] = [[SUM_ONE, ["increases", 0, [], ONE, t, 0, steps], SUM_ONE]]
    return file_of(statement)


def asked_again(data: Data, times: int) -> Data:
    """A file whose method asks its first question `times` times, each on the side "yes" of the
    one before, with the answers as they were."""
    data = json.loads(json.dumps(data))
    method = data["statements"][-1]["method"]
    ask = method["tree"]
    assert "ask" in ask
    chain = ask["yes"]
    for _ in range(times):
        chain = {"ask": ask["ask"], "value": ask["value"], "yes": chain, "no": ask["no"]}
    method["tree"] = chain
    return data


def from_deep(frames: int, call: Callable[[], Any]) -> Any:
    """What `call` gives when it is made with `frames` Python frames below it, those of the test
    and of pytest among them."""
    below, frame = 0, inspect.currentframe()
    while frame is not None:
        below, frame = below + 1, frame.f_back

    def down(left: int) -> Any:
        return call() if left <= 0 else down(left - 1)

    return down(frames - below)


PUCK = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R = unknown("N"), unknown("R")
slide = [(x, w)]
gets_away = ending("it goes past every mark", says(once=[x > N], always=[x > N], for_each=[N]))
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])


@theorem
def it_gets_past():
    with given(w > 0):
        return happens(x > N, slide, counts_down=N + 1 - x, by=w)


@theorem
def and_stays_past():
    with given(w > 0):
        return lasts(slide, always=[x > N])


@theorem
def it_stays_behind():
    with given(w <= 0):
        return lasts(slide, always=[], never_falls=[x <= R])


away = answers(gets_away, [it_gets_past, and_stays_past])
near = answers(stays, [it_stays_behind], some=[(R, a)])


@theorem
def it():
    return tells(slide, start=[x == a], endings=[gets_away, stays], method=asks(w > 0, away, near))
"""
"""A body that slides at a steady speed: a method asks which way it goes, and tells how it ends."""


def levels(data: Any) -> int:
    """How many levels of lists and objects a part of a file has, the outermost being 1."""
    most, waiting = 0, [(data, 1)]
    while waiting:
        item, level = waiting.pop()
        if isinstance(item, dict | list):
            most = max(most, level)
            waiting += [
                (one, level + 1) for one in (item.values() if isinstance(item, dict) else item)
            ]
    return most


def test_a_statement_at_the_cap_is_checked_from_a_caller_400_frames_deep(tmp_path: Path) -> None:
    """The walks that follow how a statement nests still go one call for each level: the steps of
    a proof inside a step take 1.5 frames for each level of the statement, a method's questions
    and the stream 1. So a statement at the cap takes about 300 frames, and is checked within
    Python's 1,000 from a caller 400 deep, as on top of the prover's own stack (ADR 127)."""
    proofs = increases(96)
    assert levels(proofs["statements"][0]) == 199
    assert refusal(_ask_shallow, increases(97)["statements"][0]) == DEEP
    result = check("from totum import *\n" + PUCK, "puck.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    puck = json.loads(json.dumps(book.data()))
    times = 1 + 200 - levels(asked_again(puck, 1)["statements"][-1])
    method = asked_again(puck, times)
    assert levels(method["statements"][-1]) == 200
    assert refusal(_ask_shallow, asked_again(puck, times + 1)["statements"][-1]) == DEEP
    for data in (proofs, method):
        checked = from_deep(400, lambda: certificates.check(data))  # noqa: B023
        assert not checked.problems
        assert len(checked.theorems) == len(data["theorems"])
        path = tmp_path / "deep.json"
        path.write_text(json.dumps(data), encoding="utf-8")
        checked = from_deep(400, lambda: certificates.check_file(path))  # noqa: B023
        assert not checked.problems


# --- Names. ----------------------------------------------------------------------------------


def test_a_name_has_at_most_1000_characters(alone: Path) -> None:
    """A name is printed wherever its atom or its theorem is, and in what is wrong."""
    statement = numbers([{"name": "x" * 1000}], [["1", [[0, 2]]]], [[0, "1"]])
    assert not certificates.check(file_of(statement)).problems
    for long in ("x" * 1001, "x" * 70_000):
        statement["atoms"][0]["name"] = long
        assert checked_alone(alone, file_of(statement)) == [f"t: {NAME}"]
    statement["atoms"][0]["name"] = "x"
    data = file_of(statement)
    data["theorems"][0]["name"] = "t" * 1001
    assert certificates.check(data).problems == [NAME]
    for kind in ("whole", "box_root"):
        atom = {"whole": "k" * 1001} if kind == "whole" else {"box_root": ["r" * 1001, {}, 0]}
        statement["atoms"] = [{"name": "x"}, atom]
        assert certificates.check(file_of(statement)).problems == [f"t: {NAME}"]


def test_the_name_of_a_field_and_of_a_motion_is_held_to_it_too() -> None:
    statement = numbers([{"name": "x"}, jet(2, 0)], [["1", [[1, 2]]]], [[0, "1"]])
    statement["atoms"][1]["jet"]["name"] = "F" * 1001
    assert certificates.check(file_of(statement)).problems == [f"t: {NAME}"]
    statement = numbers([{"name": "x"}], [["1", [[0, 2]]]], [[0, "1"]])
    statement["follows"] = [{"name": "m" * 1001}]
    assert certificates.check(file_of(statement)).problems == [f"t: {NAME}"]


# --- Rows and sizes. -------------------------------------------------------------------------


def test_a_farkas_ray_with_no_row_is_refused_at_once(alone: Path) -> None:
    """A certificate of 200 bytes said 10^12 variables and no constraint, and the check summed
    an empty column for each."""
    record = {"kind": "infeasible", "variables": 10**12, "constraints": [], "ray": []}
    statement = explicit("linear_program", "linear_program", record)
    assert checked_alone(alone, file_of(statement)) == [
        "t: the Farkas ray does not contradict the bounds"
    ]
    assert not check_linear_program_certificate(record)
    record = {"kind": "infeasible", "variables": 2, "constraints": [[["1", "1"], "1"]], "ray": []}
    assert not check_linear_program_certificate(record)


def test_the_rows_of_a_production_program_are_counted_before_they_are_made(alone: Path) -> None:
    """2,000 reactions with bounds and a program with no row: the rows that the bounds give have a
    number for each reaction, 8 million numbers from a file of 45 KB."""
    reactions = 2000
    record = {
        "kind": "flux_bound",
        "species": ["A"],
        "matrix": [[0] * reactions],
        "formula": [],
        "medium": "broth",
        "unit": "mol/s",
        "reaction_bounds": [["0", "1"]] * reactions,
        "exchanges": [],
        "rows": [],
        "program": {
            "kind": "optimum",
            "constraints": [],
            "primal": ["0"] * reactions,
            "dual": [],
            "objective": ["0"] * reactions,
        },
    }
    assert checked_alone(alone, file_of(explicit("network_production", "production", record))) == [
        "t: LP rows or their reaction provenance differ from the stated network constraints"
    ]


def test_a_hamiltonian_has_at_most_32_rows(alone: Path) -> None:
    """The check works out a determinant for each row, of the matrix doubled for a complex one."""

    def ritz(size: int) -> Data:
        identity = [[str(int(i == j)) for j in range(size)] for i in range(size)]
        polynomial = [str(c) for c in _binomial_row(size)]
        return {
            "kind": "rayleigh_ritz",
            "real": identity,
            "imaginary": [],
            "polynomial": polynomial,
        }

    assert check_spectral_certificate(ritz(32))
    assert not check_spectral_certificate(ritz(33))
    statement = explicit("finite_spectrum", "finite_spectrum", ritz(100))
    assert checked_alone(alone, file_of(statement)) == ["t: a Hamiltonian has at most 32 rows"]


def _binomial_row(size: int) -> list[int]:
    """The coefficients of (x - 1)^size, highest power first: the polynomial of the identity."""
    row = [1]
    for _ in range(size):
        row = [a - b for a, b in zip([*row, 0], [0, *row], strict=True)]
    return row


# --- The prover refuses first. ---------------------------------------------------------------


def test_the_prover_writes_no_power_or_number_that_the_checker_refuses() -> None:
    assert refusal(_data, {((0, 1001),): Fraction(1)}, kind=NotWritten) == POWER
    assert refusal(_data, {((0, 1),): Fraction(1, 10**4300)}, kind=NotWritten) == NUMBER
    assert _data({((0, 1000),): Fraction(-(10**4300) + 1)})[0][1] == [[0, 1000]]
    program = "x = unknown('x')\n\n@theorem\ndef high():\n    return show(x**1002 + 1 > 0)\n"
    result = check("from totum import *\n" + program, "high.totum.py")
    assert result.ok, result.problems
    assert refusal(Book().add, result.theorems[0], kind=NotWritten) == POWER


def test_a_construction_with_a_higher_power_is_written_as_its_formula() -> None:
    """A claim built with `x**1001` that cancels has no construction that the checker reads: it is
    written as its polynomial, which the checker takes."""
    program = (
        "x = unknown('x')\n\n@theorem\ndef t():\n    return show(x**1001 - x**1001 + x**2 >= 0)\n"
    )
    result = check("from totum import *\n" + program, "cancels.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert book.add(result.theorems[0])
    data = json.loads(json.dumps(book.data()))
    assert data["statements"][0]["construction"] == [
        ["always", 0, [["normalized", [["1", [[0, 2]]]]]]]
    ]
    assert not certificates.check(data).problems


def test_the_prover_writes_no_atoms_that_the_checker_refuses() -> None:
    table = _Table()
    table.atoms.append(Atom("unknown", "x" * 1001))
    assert refusal(table.data, kind=NotWritten) == NAME
    table = _Table()
    table.atoms.append(Atom("unknown", "x"))
    for n in range(4096):
        table.atoms.append(Atom("sin", of={((n, 1),): Fraction(1)}))
    assert refusal(table.data, kind=NotWritten) == DEEP_ATOMS
    table.atoms.pop()
    assert len(table.data()) == 4096


@pytest.mark.parametrize(
    "program",
    [
        f'x = unknown("{"x" * 1001}")',
        'x = unknown("x")\nF = field("F", of=[x], order=33)',
        f'x = unknown("x")\nF = field("{"F" * 1001}", of=[x], order=1)',
        f"@theorem\ndef {'t' * 1001}():\n    return True",
        f'@law(always="it is so")\ndef {"law" * 334}(n):\n    "It is so."\n    return True',
        'y, v, s, u, h = (unknown(n) for n in ("y", "v", "s", "u", "h"))\n'
        f'm = follow("{"f" * 1001}", [(y, v), (v, -1), (s, 1)], of=[u, h],'
        " start=[(y, h), (v, u), (s, 0)], clock=s, until=-y >= 0)",
    ],
)
def test_the_prover_refuses_a_name_or_an_order_that_the_checker_refuses(program: str) -> None:
    result = check("from totum import *\n" + program + "\n", "named.totum.py")
    assert [problem.message for problem in result.problems] in ([NAME], [ORDER])


def test_the_prover_refuses_a_hamiltonian_that_the_checker_refuses() -> None:
    from totum.algebra.spectral import ground_energy_polynomial

    identity = [[int(i == j) for j in range(33)] for i in range(33)]
    assert refusal(ground_energy_polynomial, identity, kind=ChemError) == (
        "a Hamiltonian has at most 32 rows"
    )
