"""The size of the exact numbers that the second checker makes, and the work that a start asks.

Exact bounds grow as they are worked out. At a witness, `x^100000000` at 3 took over a minute, and
each one over 1 plus a square doubles the digits of the number before it: twenty in a row took 22 s.
ADR 128 refuses a number of more than 131,072 bits in its top or its bottom, wherever interval and
exact arithmetic of a check makes one to work with again, and asks a power by its size before it
is made. The proofs of the library make none above 3,564 bits. Each hostile file here is checked
by the checker's folder alone, in a process of its own, and is refused in its own words within
2 s of CPU and 100 MB.
"""

import json
import random
import shutil
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from totum import certificates, unknown
from totum.certificates import Tube, check_krawczyk_certificate
from totum.certificates.atoms import Atom
from totum.certificates.box_roots import _check_krawczyk_certificate
from totum.certificates.core import Claim, Interval, Polynomial, Refused, _ask
from totum.certificates.emerges import Emerged, _end_of_emergence
from totum.certificates.intervals import (
    _MOST_BITS,
    _exact,
    _exact_power,
    _fraction,
    _interval_of,
    _witness_pi,
)
from totum.certificates.lyapunov import _characteristic_coefficients, _hopf_lyapunov_sign_value
from totum.certificates.statements import Emergence
from totum.certificates.tubes import _check_start, _elementary_tube, _Gaps, _solves, _starts_at
from totum.certificates.witnesses import _check_witness
from totum.errors import ChemError
from totum.motions.hopf import hopf_at

Data = dict[str, Any]

NUMBER = "a number is a whole number or a fraction a/b, with at most 4,300 digits in each"

TOO_MANY_BITS = (
    "an exact bound would need more than 131,072 bits; "
    "write smaller numbers, lower powers, or formulas that nest less deep"
)

_RUN = """
import json, resource, sys, time
sys.path.insert(0, sys.argv[1])
import certificates
with open(sys.argv[2], encoding="utf-8") as source:
    data = json.load(source)
began = time.process_time()
checked = certificates.check(data)
took = time.process_time() - began
# Linux keeps the parent's high-water mark in ru_maxrss across fork and exec, so a process
# started from a large test worker would report the worker's memory. VmHWM is this process's own.
try:
    with open("/proc/self/status", encoding="ascii") as status:
        peak = next(int(line.split()[1]) * 1024 for line in status if line.startswith("VmHWM:"))
except OSError:
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak *= 1 if sys.platform == "darwin" else 1024
print(json.dumps({"problems": checked.problems, "theorems": len(checked.theorems), "seconds": took,
                  "peak": peak}))
"""
"""Check one file with the checker's folder alone, and say what it refused, how many theorems it
took, its CPU time, and the most memory that the process held."""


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


def checked_alone(alone: Path, data: Data) -> tuple[list[str], int]:
    """What the checker alone refuses of a file, and how many theorems it takes, in a process of
    its own, which checks it within 2 s of CPU and 100 MB."""
    path = alone / "file.json"
    path.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    run = [sys.executable, "-I", "-c", _RUN, str(alone), str(path)]
    done = subprocess.run(run, capture_output=True, text=True, check=True, timeout=120)
    found = json.loads(done.stdout)
    assert found["seconds"] < 2, found
    assert found["peak"] < 100 * 2**20, found
    problems: list[str] = found["problems"]
    return problems, found["theorems"]


def refusal(call: Any, *arguments: Any) -> str:
    """The words with which a call is refused."""
    with pytest.raises(Refused) as refused:
        call(*arguments)
    return str(refused.value)


def file_of(statement: Data) -> Data:
    return {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": [0]}],
        "statements": [statement],
    }


def normalized(field: str, index: int, polynomial: list[Any]) -> list[Any]:
    return [field, index, [["normalized", polynomial]]]


def numbers(atoms: list[Any], given: list[list[Any]], witness: list[Any]) -> Data:
    """A claim about numbers, written by hand: given each `given >= 0`, that 1 >= 0, as the sum of
    1. The givens are only worked out at the witness."""
    always = [["1", []]]
    return {
        "rule": "numbers",
        "proofs": [[["sum", ">=", always, [["1", [], []]]]]],
        "given": [[">=", one] for one in given],
        "always": [[">=", always]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [
            *(normalized("given", index, one) for index, one in enumerate(given)),
            normalized("always", 0, always),
        ],
        "witness": witness,
        "atoms": atoms,
    }


# --- The size of a number, and of a power. ----------------------------------------------------


def test_a_number_may_have_131072_bits_in_its_top_and_its_bottom() -> None:
    largest = Fraction(2**_MOST_BITS - 1, 2**_MOST_BITS - 3)
    assert _exact(largest) == largest
    assert refusal(_exact, Fraction(2**_MOST_BITS, 3)) == TOO_MANY_BITS
    assert refusal(_exact, Fraction(-1, 2**_MOST_BITS)) == TOO_MANY_BITS


def test_a_power_too_large_to_make_is_refused_before_it_is_made() -> None:
    """3^100000000 took over a minute. Its parts have at least p (k - 1) + 1 bits (ADR 98), so it is
    refused before any of it is made."""
    began = time.process_time()
    assert refusal(_exact_power, Fraction(3), 100_000_000) == TOO_MANY_BITS
    assert refusal(_exact_power, Fraction(1, 3), -100_000_000) == TOO_MANY_BITS
    assert time.process_time() - began < 0.1


def test_a_power_that_the_estimate_lets_through_is_asked_again_once_it_is_made() -> None:
    """3 has 2 bits, so the estimate of 3^p is p + 1 bits, and 3^p has about 1.58 p."""
    taken = next(p for p in range(82_690, 82_710) if (3 ** (p + 1)).bit_length() > _MOST_BITS)
    assert _exact_power(Fraction(3), taken) == 3**taken
    assert refusal(_exact_power, Fraction(3), taken + 1) == TOO_MANY_BITS


def test_a_power_of_0_1_or_minus_1_is_taken_at_any_size() -> None:
    assert _exact_power(Fraction(1), 10**12) == 1
    assert _exact_power(Fraction(-1), 10**12 + 1) == -1
    assert _exact_power(Fraction(0), 10**12) == 0


def test_a_power_without_a_cap_of_its_own_is_still_asked_by_its_size() -> None:
    box = {0: (Fraction(3), Fraction(3))}
    power = Fraction(3**100)
    assert _interval_of({((0, 100),): Fraction(1)}, box, most_power=None) == (power, power)
    assert refusal(_interval_of, {((0, 10**8),): Fraction(1)}, box) == (
        "a power is too high to be followed"
    )
    words = refusal(lambda: _interval_of({((0, 10**8),): Fraction(1)}, box, most_power=None))
    assert words == TOO_MANY_BITS


# --- Witnesses. -------------------------------------------------------------------------------


@pytest.mark.parametrize("power", [4_000_000, 100_000_000])
def test_the_witness_of_a_very_high_power_is_refused_at_once(power: int) -> None:
    """At x = 3, x^4000000 took 2 s to work out at the witness, and x^100000000 over a minute."""
    claim: Claim = (">=", {((0, power),): Fraction(1)})
    began = time.process_time()
    assert refusal(_check_witness, [Atom("unknown", "x")], [claim], {0: Fraction(3)}) == (
        TOO_MANY_BITS
    )
    assert time.process_time() - began < 0.1


def test_a_power_at_a_witness_of_many_digits_is_refused_before_it_is_made(alone: Path) -> None:
    """A power of 1,000 at a witness of 4,300 digits took 8.6 s, and ten of them 85 s."""
    big = str(10**4299 + 7)
    atoms = [{"name": f"x{n}"} for n in range(10)]
    given = [[["1", [[n, 1000]]]] for n in range(10)]
    statement = numbers(atoms, given, [[n, big] for n in range(10)])
    assert checked_alone(alone, file_of(statement)) == ([f"t: {TOO_MANY_BITS}"], 0)
    # The same power at 3 is worked out and the statement taken.
    statement = numbers([{"name": "x"}], [[["1", [[0, 1000]]]]], [[0, "3"]])
    assert checked_alone(alone, file_of(statement)) == ([], 1)


def chain(levels: int) -> Data:
    """Given c > 0 at x = 3, where c is one over 1 plus the square of the one before, `levels`
    times. Each level doubles the digits of the one before."""
    atoms: list[Any] = [{"name": "x"}]
    for _ in range(levels):
        atoms.append({"inverse": [["1", []], ["1", [[len(atoms) - 1, 2]]]]})
    statement = numbers(atoms, [[["1", [[levels, 1]]]]], [[0, "3"]])
    statement["given"][0][0] = ">"
    return file_of(statement)


@pytest.mark.parametrize("levels", [20, 24])
def test_atoms_that_double_their_digits_at_a_witness_are_refused_at_once(
    alone: Path, levels: int
) -> None:
    """Twenty took 22 s, and twenty-four over five minutes."""
    assert checked_alone(alone, chain(levels)) == ([f"t: {TOO_MANY_BITS}"], 0)


def test_a_short_chain_of_one_over_is_worked_out_exactly(alone: Path) -> None:
    assert checked_alone(alone, chain(10)) == ([], 1)


def test_pi_is_worked_out_once() -> None:
    low, high = _witness_pi()
    assert _witness_pi() is _witness_pi()
    assert Fraction(333, 106) < low < high < Fraction(355, 113)


def test_a_point_witness_of_a_power_too_large_is_refused() -> None:
    always = [["1", [[0, 1000]]], ["-2", []]]
    statement: Data = {
        "rule": "there_is",
        "given": [],
        "always": [[">", always]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [normalized("always", 0, always)],
        "witness": [[0, str(3**200)]],
        "atoms": [{"name": "x"}],
    }
    assert certificates.check(file_of(statement)).problems == [f"t: {TOO_MANY_BITS}"]
    statement["witness"] = [[0, "3"]]
    assert not certificates.check(file_of(statement)).problems


# --- What the other checks make. -------------------------------------------------------------


def test_the_end_of_an_emergence_is_held_to_the_cap() -> None:
    """What is left at the end is `until^(p + 1) / (p + 1)` times an interval."""
    images: dict[int, tuple[int | None, Interval]] = {1: (99, (Fraction(-1), Fraction(1)))}
    found = Emerged(images, {})

    def emergence(until: Fraction) -> Emergence:
        return Emergence(0, until, {1: {}}, {1: 1}, {1: (Fraction(-1), Fraction(1))}, {})

    assert _end_of_emergence(emergence(Fraction(1, 2)), found) == {
        1: (Fraction(-1, 100 * 2**100), Fraction(1, 100 * 2**100))
    }
    assert refusal(_end_of_emergence, emergence(Fraction(1, 3**1000)), found) == TOO_MANY_BITS


def still_in_boxes(times: list[str]) -> Data:
    """x' = 0 from 0, in boxes that hold only 0, a step of each of these times, said to take 1."""
    return {
        "rule": "encloses",
        "atoms": [{"name": "x"}],
        "rates": [[0, []]],
        "fixed": [],
        "start": [["==", [["1", [[0, 1]]]]]],
        "goal": [[">=", [["1", [[0, 1]]]]]],
        "time": "1",
        "steps": [{"time": time, "box": [["0", "0"]], "end": [["0", "0"]]} for time in times],
        "construction": [
            normalized("start", 0, [["1", [[0, 1]]]]),
            normalized("goal", 0, [["1", [[0, 1]]]]),
        ],
    }


def test_the_sum_of_the_times_of_many_steps_in_boxes_is_held_to_the_cap() -> None:
    """Steps whose times each have a bottom of their own of 14,000 bits: the bottom of their sum is
    about the product of all, and the tenth passes the cap."""
    one = still_in_boxes([f"1/{2**14_000 + 2 * n + 1}" for n in range(12)])
    assert certificates.check(file_of(one)).problems == [f"t: {TOO_MANY_BITS}"]
    one["steps"] = one["steps"][:3]
    assert certificates.check(file_of(one)).problems == [
        "t: the steps take another time than the one that is said"
    ]


def test_a_krawczyk_image_of_numbers_too_large_is_refused() -> None:
    """x^64 - 2 over a box with ends of 3,000 bits: its derivative there passes the cap."""
    low, high = Fraction(2**3000 - 1, 2**3000), Fraction(2**3000 + 1, 2**3000)
    system = {
        "polynomials": [[["1", [[0, 64]]], ["-2", []]]],
        "box": [[str(low), str(high)]],
        "preconditioner": [["1"]],
    }
    assert refusal(_check_krawczyk_certificate, system) == TOO_MANY_BITS
    assert not check_krawczyk_certificate(system)


def test_the_numbers_of_a_hopf_check_are_held_to_the_cap() -> None:
    """The first Lyapunov coefficient is made of products of products of what the rates are at
    the point. Here each is about 50,000 bits, and their products pass the cap."""
    a = c = Fraction(3**31_000)
    first: Polynomial = {((0, 3),): Fraction(1)}
    second: Polynomial = {((1, 3),): Fraction(1)}
    point = (Fraction(1), Fraction(1), Fraction(0))
    assert refusal(_hopf_lyapunov_sign_value, first, second, point, a, c, a * a) == TOO_MANY_BITS
    small = _hopf_lyapunov_sign_value(first, second, point, Fraction(1), Fraction(1), Fraction(1))
    assert small == 54


def test_the_characteristic_polynomial_of_a_matrix_is_held_to_the_cap() -> None:
    """Each power of the matrix has numbers about as many times larger as the power."""
    entry = Fraction(3**20_000 + 1, 3**20_000 - 1)
    matrix = [[entry if row == column else Fraction(0) for column in range(6)] for row in range(6)]
    assert refusal(_characteristic_coefficients, matrix) == TOO_MANY_BITS
    assert _characteristic_coefficients([[Fraction(2)]]) == [Fraction(-2)]


def test_a_product_of_tubes_is_held_to_the_cap() -> None:
    """A tube's numbers are whole numbers of a unit, and a product of products grows each time."""
    most = (2, 4, 0)
    big = Tube({(0,): 2**70_000}, 0, 1)
    assert big.times(Tube({(0,): 3}, 0, 1), most).terms == {(0,): 3 * 2**70_000}
    assert refusal(big.times, big, most) == TOO_MANY_BITS
    wide = Tube({(0,): 1}, 2**140_000, 1)
    assert refusal(wide.times, Tube({(0,): 1}, 0, 1), most) == TOO_MANY_BITS


def test_a_power_in_the_tube_of_e_is_held_to_the_cap() -> None:
    """The tail of e to a tube is its width to the power of one more than its degree. Here the tube
    goes from about -2^100000 to 0, as its square term is not below 0, and its width cubed passes
    the cap."""
    one = 2**20
    near = Tube({(0, 0): one // 2, (0, 1): 1}, 0, one)
    assert _elementary_tube("exp", near, (2, 2, 1)).one == one
    far_below = Tube({(0, 0): 0, (0, 2): -(2**100_000)}, 0, one)
    assert refusal(_elementary_tube, "exp", far_below, (2, 2, 1)) == TOO_MANY_BITS


# --- How the numbers of boxes, tubes and certificates are read. ------------------------------


def test_a_number_of_a_box_or_a_tube_is_read_as_every_number_of_a_file() -> None:
    """`intervals._fraction` reads the numbers of boxes, steps, tubes and the certificates. It keeps
    its words for a wrong form, and refuses a part of more than 4,300 digits as every reader of a
    file does, whatever Python allows (ADR 127)."""
    why = "a bound is not an exact number"
    assert _fraction("-3/4", why) == Fraction(-3, 4)
    assert _fraction("9" * 4300, why) == 10**4300 - 1
    for wrong in ("1e3", "0.5", "1_000", " 1", "+1", "\u0661\u0662", "1/0", "1/00", 3, None):
        assert refusal(_fraction, wrong, why) == why
    allowed = sys.get_int_max_str_digits()
    try:
        for digits in (0, allowed):
            sys.set_int_max_str_digits(digits)
            assert refusal(_fraction, "1" * 4301, why) == NUMBER
            assert refusal(_fraction, "1/" + "3" * 4301, why) == NUMBER
    finally:
        sys.set_int_max_str_digits(allowed)


def test_a_step_in_boxes_is_read_with_the_words_of_its_rule() -> None:
    """A time over 0 was read by `Fraction`, which failed, and the file could not be read."""
    assert certificates.check(file_of(still_in_boxes(["1/00"]))).problems == [
        "t: a time is not an exact number"
    ]
    assert certificates.check(file_of(still_in_boxes(["1/" + "3" * 4301]))).problems == [
        f"t: {NUMBER}"
    ]
    assert certificates.check(file_of(still_in_boxes(["1"]))).problems == []


# --- Where a motion in tubes starts. ----------------------------------------------------------


def start_chain(n: int) -> Data:
    """A motion in tubes of n unknowns, the last of which starts at 0 and each other where the next
    does. The check goes through the unknowns once for each link, as the last is known first."""
    start: list[Any] = [["==", [["1", [[n - 1, 1]]]]]]
    start += [["==", [["1", [[i, 1]]], ["-1", [[i + 1, 1]]]]] for i in range(n - 1)]
    goal = [["1", [[0, 1]]], ["1", []]]
    statement = {
        "rule": "reaches",
        "atoms": [{"name": f"x{i}"} for i in range(n)],
        "rates": [[0, []]],
        "fixed": list(range(1, n)),
        "start": start,
        "goal": [[">=", goal]],
        "many": 0,
        "most": [2, 1, 0],
        "bits": 20,
        # Each tube is wider than the one after it, as each is written in that one.
        "steps": [
            {"time": "1", "grow": [8] * n, "tubes": [[[[[0], 0]], 4 + n - i] for i in range(n)]}
        ],
        "construction": [
            *(normalized("start", index, of) for index, (_, of) in enumerate(start)),
            normalized("goal", 0, goal),
        ],
    }
    return file_of(statement)


def test_a_start_of_400_links_is_checked_in_well_under_two_seconds(alone: Path) -> None:
    """Each unknown was asked of every claim of the start, once for each link: 24 s for 400."""
    assert checked_alone(alone, start_chain(400)) == ([], 1)


def test_a_start_with_a_link_missing_is_refused_as_before(alone: Path) -> None:
    data = start_chain(40)
    del data["statements"][0]["start"][0]
    data["statements"][0]["construction"] = [
        normalized("start", index, of)
        for index, (_, of) in enumerate(data["statements"][0]["start"])
    ] + [normalized("goal", 0, data["statements"][0]["goal"][0][1])]
    assert checked_alone(alone, data) == (["t: nothing says where an unknown starts"], 0)


def _start_as_before(s: Any, tubes: list[Tube], close: _Gaps, most: tuple[int, ...]) -> None:
    """`tubes._check_start` as it was before the claims of each unknown were found once: each
    unknown asked of every claim, each time."""
    known = [*s.given, *s.start]
    beside = close.beside(tubes, most)
    taken: set[int] = set()
    settled: set[int] = set()
    waiting = list(range(len(s.atoms)))
    while waiting:
        left = []
        for atom in waiting:
            what, tube = s.atoms[atom], tubes[atom]
            _ask(what.kind in ("unknown", "root", "inverse", "exp", "log"), "a reach has no wave")
            if what.kind != "unknown":
                if not close.made_of(atom) <= settled:
                    left.append(atom)
                    continue
                _solves(what.kind, close.of[atom], tube, beside, most)
            elif not _starts_at(atom, known, tubes, settled, taken, most):
                left.append(atom)
                continue
            settled.add(atom)
        _ask(len(left) < len(waiting), "nothing says where an unknown starts")
        waiting = left


def _outcome(check: Any, *arguments: Any) -> str:
    try:
        check(*arguments)
    except Refused as error:
        return str(error)
    return "taken"


def _random_start(chance: random.Random) -> tuple[Any, list[Tube], _Gaps, tuple[int, ...]]:
    """A start of a few unknowns and derived atoms, with tubes for them. Half are links in a random
    order, each unknown where an earlier one is, plus a number, in a tube about as wide as it needs,
    so that many are settled pass after pass; the rest, and some claims of each, are at random."""
    one = 1 << 8
    plain = chance.randint(1, 6)
    atoms = [Atom("unknown", f"x{n}") for n in range(plain)]
    for _ in range(chance.randint(0, 2)):
        inside: Polynomial = {((chance.randrange(plain), 1),): Fraction(1)}
        atoms.append(Atom(chance.choice(["inverse", "root"]), of=inside))
    many = chance.randint(0, 2)
    nothing = (0,) * (many + 1)
    claims: list[Claim] = []
    middle = [Fraction(chance.randint(-6, 6), 2) for _ in atoms]
    off = [chance.randint(0, 3) for _ in atoms]
    if chance.random() < 0.5:
        order = list(range(plain))
        chance.shuffle(order)
        first: Polynomial = {((order[0], 1),): Fraction(1), (): -middle[order[0]]}
        claims.append(("==", first))
        for at, atom in enumerate(order[1:], 1):
            before = order[chance.randrange(at)]
            more = Fraction(chance.randint(-2, 2))
            middle[atom], off[atom] = middle[before] + more, off[before] + chance.randint(1, 2)
            link: Polynomial = {((atom, 1),): Fraction(1), ((before, 1),): Fraction(-1)}
            if more:
                link[()] = -more
            claims.append(("==", link))
    for _ in range(chance.randint(0, 2 * plain)):
        x, y = chance.randrange(plain), chance.randrange(plain)
        kind = chance.choice(["==", ">=", ">", "!="])
        of: Polynomial = {((x, 1),): Fraction(chance.choice([1, -1, 2]))}
        if chance.random() < 0.5 and y != x:
            of[((y, 1),)] = Fraction(chance.choice([1, -1]))
        number = Fraction(chance.randint(-3, 3), chance.randint(1, 2))
        if number:
            of[()] = number
        if chance.random() < 0.1:
            of[((x, 2),)] = Fraction(1)
        claims.append((kind, of))
    chance.shuffle(claims)
    cut = chance.randint(0, len(claims))
    tubes = []
    for n in range(len(atoms)):
        terms = {nothing: int(middle[n] * one)}
        if many and chance.random() < 0.3:
            at = chance.randint(1, many)
            terms[tuple(int(k == at) for k in range(many + 1))] = chance.randint(-2, 2) * one
        tubes.append(Tube(terms, off[n] * one, one))
    close = _Gaps([], [{} for _ in atoms], [atom.of for atom in atoms])
    start = SimpleNamespace(atoms=atoms, given=claims[:cut], start=claims[cut:])
    return start, tubes, close, (2, 2, many)


def test_a_start_is_checked_as_it_was_before_its_claims_were_found_once() -> None:
    """Random starts, tubes and derived atoms: the same outcome and the same first refusal."""
    chance = random.Random(128)
    outcomes: dict[str, int] = {}
    for _ in range(1000):
        start, tubes, close, most = _random_start(chance)
        before = _outcome(_start_as_before, start, tubes, close, most)
        assert _outcome(_check_start, start, tubes, close, most) == before
        outcomes[before] = outcomes.get(before, 0) + 1
    # Starts are taken, and refused in each way they can be, many times.
    assert outcomes["taken"] >= 100
    assert outcomes["nothing says where an unknown starts"] >= 100
    assert outcomes["a tube does not hold all of the start"] >= 20
    assert len(outcomes) >= 6, outcomes


# --- The prover. -------------------------------------------------------------------------------


def test_the_prover_refuses_a_hopf_point_whose_check_passes_the_cap() -> None:
    """`hopf_at` has the checker check what it writes, so it refuses this in the checker's words."""
    x, y, mu = unknown("x"), unknown("y"), unknown("mu")
    far = 3**9000  # 4,295 digits, and so 14,265 bits: its tenth power passes the cap.
    with pytest.raises(ChemError) as refused:
        hopf_at(
            [x**10 - y, mu * x],
            [x, y],
            mu,
            [far, 0, 0],
            kind="supercritical",
            crossing="increasing",
        )
    assert str(refused.value) == TOO_MANY_BITS
