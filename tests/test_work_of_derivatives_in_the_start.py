"""How much work the second checker does for derivatives in the start, and that it is bounded.

ADR 125 gives the check a budget: `_change` and `_vanishes` spend from it before each product and
each pass over a polynomial. Each file here was written by the prover, or by hand, and then changed
so that the check would work for long. Each is refused, or taken, within a few seconds, and is taken
or refused as it was before the budget, unless it is over the budget.
"""

import copy
import json
from fractions import Fraction
from math import comb
from textwrap import dedent
from typing import Any

import pytest
import reference_time
from reference_time import within_seconds

from totum import certificates
from totum.certificates import formulas
from totum.certificates.atom_reader import _read_atoms
from totum.certificates.atoms import Atom, Follow
from totum.certificates.core import Polynomial, Refused
from totum.certificates.formulas import _Budget, _change, _first_atom, _take_down_sines
from totum.certificates.polynomials import _add, _atom, _square_root, _times
from totum.certificates.statement_reader import _read_statement
from totum.checking.checker import check
from totum.prover.witness.book import Book

TOO_LARGE = (
    "derivatives in the start too large to check: the checker would work out more than 500,000 "
    "products of terms"
)


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "work.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def timed(data: dict[str, Any]) -> tuple[float, list[str]]:
    """How long the second checker takes for a file, in the CPU time of the reference machine, and
    what it refuses."""
    with reference_time.timed() as took:
        problems = certificates.check(data).problems
    return took.seconds, problems


def last(data: dict[str, Any]) -> dict[str, Any]:
    statement: dict[str, Any] = data["statements"][-1]
    return statement


def atom(statement: dict[str, Any], name: str) -> int:
    return next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == name)


def terms(found: list[tuple[int, dict[int, int]]]) -> list[Any]:
    """A polynomial as the file writes it, from (coefficient, {atom: power}) pairs."""
    return [[str(c), sorted([[a, n] for a, n in m.items() if n])] for c, m in found]


def root_of_21_terms(x: int, y: int) -> list[Any]:
    """1 + the sum of x^(2i) y^(2j) for 0 < i + j <= 5: 21 terms, and above 0 for every x, y."""
    return terms(
        [(1, {})] + [(1, {x: 2 * i, y: 2 * j}) for i in range(6) for j in range(6 - i) if i + j]
    )


def start_claim(statement: dict[str, Any], claim: list[Any]) -> None:
    """Add a claim at first, with its construction, as a file would."""
    statement["start"].append(claim)
    statement["construction"].append(
        ["start", len(statement["start"]) - 1, [["normalized", claim[1]]]]
    )


def by_hand(atoms: list[Any], rates: list[Any], in_start: Any, start: list[Any]) -> dict[str, Any]:
    """A `joined` with no links that shows `0 >= 0`, written by hand."""
    statement: dict[str, Any] = {
        "rule": "joined",
        "atoms": atoms,
        "rates": rates,
        "fixed": [],
        "at_once": False,
        "links": [],
        "proofs": [[["sum", ">=", [], []]]],
        "given": [],
        "always": [[">=", []]],
        "goal": [],
        "throughout": [],
        "start": [],
        "construction": [["always", 0, [["number", "0"]]]],
        "witness": [],
    }
    if in_start is not None:
        statement["in_start"] = in_start
    for claim in start:
        start_claim(statement, claim)
    return {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }


TWO = """
x, y, u, v = unknown("x"), unknown("y"), unknown("u"), unknown("v")
r = sqrt(1 + x**2 + y**2)
fly = tangent([(x, r), (y, 1 / r)], along=[(x, u), (y, v)], direction=[1, 0])

@theorem
def big():
    return joined([], fly, always=[u**2 + v**2 >= 0])
"""


# --- What the budget counts. -----------------------------------------------------------------


def test_a_rate_with_a_high_power_of_a_root_is_refused_quickly() -> None:
    """A file of under 2 KB whose written rate holds r^160 with r the root of 21 terms: `_vanishes`
    would expand p^80, for over a minute. The work it may do is counted, and it stops."""
    data = written(TWO)
    statement = last(data)
    x, y, u = atom(statement, "x"), atom(statement, "y"), atom(statement, "u")
    root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
    statement["atoms"][root] = {"root": root_of_21_terms(x, y)}
    statement["rates"] = [
        [n, rate + terms([(1, {root: 160})])] if n == u else [n, rate]
        for n, rate in statement["rates"]
    ]
    assert len(json.dumps(data)) < 2000
    took, problems = timed(data)
    assert problems[:1] == [f"big: {TOO_LARGE}"]
    assert took < 5


def test_a_rate_whose_one_derivative_is_a_large_product_is_refused_quickly() -> None:
    """x' = r times 1,891 terms, with r the root of 861 terms: one derivative multiplies them."""
    data = written(TWO)
    statement = last(data)
    x, y = atom(statement, "x"), atom(statement, "y")
    root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
    of: list[tuple[int, dict[int, int]]] = [(1, {})] + [
        (1, {x: 2 * i, y: 2 * j}) for i in range(41) for j in range(41 - i) if i + j
    ]
    statement["atoms"][root] = {"root": terms(of)}
    rate = [(1, {x: i, y: j, root: 1}) for i in range(61) for j in range(61 - i)]
    statement["rates"] = [[n, terms(rate)] if n == x else [n, of_] for n, of_ in statement["rates"]]
    took, problems = timed(data)
    assert problems[:1] == [f"big: {TOO_LARGE}"]
    assert took < 5


def test_a_claim_at_first_with_a_high_power_of_a_root_is_refused_quickly() -> None:
    """`r^160 u == 0` at first, r the root of 21 terms in a root of its own: to tell whether it
    starts u, the check asks whether r^160 is 1, which `_vanishes` would expand as p^80. Without a
    budget there, a file of 1.85 KB took 70 s at r^120 and was taken; the claim is now spent from
    the budget, as is every claim that the check reads as a start."""
    data = written(TWO)
    statement = last(data)
    x, y, u = atom(statement, "x"), atom(statement, "y"), atom(statement, "u")
    statement["atoms"].append({"root": root_of_21_terms(x, y)})
    root = len(statement["atoms"]) - 1
    took, problems = timed(data)
    assert problems == []
    start_claim(statement, ["==", terms([(1, {root: 160, u: 1})])])
    assert len(json.dumps(data)) < 2000
    took, problems = timed(data)
    assert problems == [f"big: {TOO_LARGE}"]
    assert took < 5


def test_the_one_start_of_a_moved_unknown_with_a_high_power_of_a_root_is_refused_quickly() -> None:
    """With a moved number, the one claim at first that names q is read as its start: written as
    r^160 (q - q0) == 0, whether r^160 is 1 is spent from the budget too."""
    data = written(
        """
        q, w, a, b = unknown("q"), unknown("w"), unknown("a"), unknown("b")
        L, q0 = unknown("L", above=0), unknown("q0")
        swing = tangent([(q, w), (w, -sin(q) / L)], along=[(q, a), (w, b)], moving=L)

        @theorem
        def it():
            return joined([], swing, always=[a**2 >= 0], start=[q == q0, w == 0])
        """
    )
    statement = last(data)
    q, q0, big = atom(statement, "q"), atom(statement, "q0"), atom(statement, "L")
    statement["atoms"].append({"root": root_of_21_terms(big, q0)})
    root = len(statement["atoms"]) - 1
    n = next(
        n
        for n, (_, of) in enumerate(statement["start"])
        if any(a == q for _, m in of for a, _ in m)
    )
    claim = ["==", terms([(1, {root: 160, q: 1}), (-1, {root: 160, q0: 1})])]
    statement["start"][n] = claim
    statement["construction"] = [
        one for one in statement["construction"] if one[:2] != ["start", n]
    ] + [["start", n, [["normalized", claim[1]]]]]
    took, problems = timed(data)
    assert problems == [f"it: {TOO_LARGE}"]
    assert took < 5


# --- What is linear now: the levels, the atoms that a change looks for, and the take-downs. ---


def chain(length: int, derivative: bool) -> dict[str, Any]:
    """x and u its derivative along 1, beside a chain o_j' = o_(j + 1), the last at the rate 1."""
    atoms = [{"name": "x"}, {"name": "u"}] + [{"name": f"o{j}"} for j in range(length)]
    rates: list[Any] = [[0, []]] + ([[1, []]] if derivative else [])
    rates += [[2 + j, terms([(1, {3 + j: 1})])] for j in range(length - 1)]
    rates += [[length + 1, terms([(1, {})])]]
    if not derivative:
        return by_hand(atoms, rates, None, [])
    in_start = {"moves": [{"along": [[0, terms([(1, {})])]]}], "blocks": [[[1], [[0, 1]]]]}
    return by_hand(atoms, rates, in_start, [["==", terms([(1, {1: 1}), (-1, {})])]])


def test_a_long_motion_with_one_derivative_is_checked_as_fast_as_without() -> None:
    """3,000 unknowns, 144 KB. Each atom was differentiated along each unknown that moves, which
    asked 9 million changes for nothing (14 s); only those that it is made of are asked now."""
    plain, _ = timed(chain(3000, False))
    took, problems = timed(chain(3000, True))
    assert problems == []
    assert took < 5
    assert plain < 5


def waves(depth: int, unused: int) -> dict[str, Any]:
    """x' = sin(sin(...sin(x))), `depth` deep, and u its derivative along 1, after `unused`
    unknowns that nothing names: each change of a wave looks for the other wave of its angle."""
    atoms: list[Any] = [{"name": "x"}, {"name": "u"}] + [{"name": f"d{j}"} for j in range(unused)]
    inner, cosines = 0, []
    for _ in range(depth):
        atoms += [{"sin": terms([(1, {inner: 1})])}, {"cos": terms([(1, {inner: 1})])}]
        inner = len(atoms) - 2
        cosines.append(len(atoms) - 1)
    rates = [[0, terms([(1, {inner: 1})])], [1, terms([(1, {**dict.fromkeys(cosines, 1), 1: 1})])]]
    in_start = {"moves": [{"along": [[0, terms([(1, {})])]]}], "blocks": [[[1], [[0, 1]]]]}
    return by_hand(atoms, rates, in_start, [["==", terms([(1, {1: 1}), (-1, {})])]])


def test_the_atoms_that_a_change_needs_are_found_without_a_pass_over_all_atoms() -> None:
    """300 waves nested in each other behind 8,000 unknowns that nothing names: each wave's change
    looked through all the atoms for the other wave, which the budget did not count."""
    took, problems = timed(waves(300, 8000))
    assert problems == []
    assert took < 10


def test_waves_nested_450_deep_print_or_are_too_large_to_check() -> None:
    """450 waves nested in each other, deeper than the words could print while each level was a
    call: with no derivative the statement is taken and its words print; with a derivative in the
    start the budget refuses it in its own words, and nothing breaks on the depth."""
    with_one = waves(450, 0)
    statement = with_one["statements"][0]
    plain = copy.deepcopy(with_one)
    del plain["statements"][0]["in_start"]
    plain["statements"][0]["start"], plain["statements"][0]["construction"] = (
        [],
        [one for one in statement["construction"] if one[0] != "start"],
    )
    # The work is bounded by the cap of 500,000 products; the CPU limit only catches a cost per
    # product gone wrong. Refusing takes about 4 s of CPU on a laptop and about 11 s on a shared CI
    # runner, so the limit leaves room for the slower machine.
    took, problems = timed(plain)
    assert problems == []
    assert took < 20
    took, problems = timed(with_one)
    assert problems == [f"it: {TOO_LARGE}"]
    assert took < 20


CURVE = """
q, w, t = unknown("q"), unknown("w"), unknown("t")
u1, z1, u2, z2 = unknown("u1"), unknown("z1"), unknown("u2"), unknown("z2")
swing = tangent([(q, w), (w, -sin(q)), (t, 1)], along=[(q, u1, u2), (w, z1, z2)], direction=[1, 0])

@theorem
def the_curve():
    return joined([], swing, always=[u2**2 + z2**2 >= 0], start=[t == 0])
"""


def test_a_long_rate_with_squared_sines_is_refused_quickly() -> None:
    """A written rate with 6,000 more terms and 10 squared sines: each take-down of a sine copied
    what it had built for each term, 6,000^2 / 2 steps, ten times over (17 s). It is built in place
    now; the rate is still not the derivative."""
    data = written(CURVE)
    statement = last(data)
    q, w = atom(statement, "q"), atom(statement, "w")
    u1, u2, z1 = atom(statement, "u1"), atom(statement, "u2"), atom(statement, "z1")
    extra = []
    for k in range(2, 12):
        statement["atoms"] += [{"sin": terms([(k, {q: 1})])}, {"cos": terms([(k, {q: 1})])}]
        extra.append((1, {len(statement["atoms"]) - 2: 2, u1: 1}))
    junk = [(1, {q: i % 97, w: i // 97, u2: 1}) for i in range(6000)]
    for one in statement["rates"]:
        if one[0] == z1:
            one[1] = one[1] + terms(junk + extra)
    took, problems = timed(data)
    assert problems == [
        "the_curve: the rate of a derivative in the start is not the derivative of the rates along "
        "it"
    ]
    assert took < 5


def test_the_index_of_the_atoms_finds_what_a_pass_over_them_finds() -> None:
    """The first atom of a kind made of exactly this, as a pass finds it; and the index of one list
    of atoms is not read for another."""
    x = _atom(0)
    atoms = [
        Atom("unknown", "x"),
        Atom("inverse", of=x),
        Atom("sin", of=x),
        Atom("inverse", of=x),
        Atom("cos", of=_add(x, x)),
    ]
    budget = _Budget(100, "too much", atoms)
    assert budget.atoms == tuple(atoms)
    own = budget.atoms
    for kind, of in (("inverse", x), ("sin", x), ("cos", _add(x, x)), ("cos", x), ("exp", x)):
        assert _first_atom(own, kind, of, budget) == _first_atom(atoms, kind, of, None)
    assert _first_atom(own, "inverse", x, budget) == 1
    other = [Atom("unknown", "x"), Atom("sin", of=x), Atom("inverse", of=x)]
    assert _first_atom(other, "inverse", x, budget) == 2


def test_the_index_is_never_read_for_atoms_that_changed_after_it_was_made() -> None:
    """The index is of a tuple of the atoms, which nothing can change in place. The list that it
    was made from may change after; for that list a pass finds the atom, as it finds it now."""
    x = _atom(0)
    atoms = [Atom("unknown", "x"), Atom("sin", of=x), Atom("inverse", of=x)]
    budget = _Budget(100, "too much", atoms)
    own = budget.atoms
    assert isinstance(own, tuple)
    atoms.insert(1, Atom("inverse", of=x))
    atoms[3] = Atom("cos", of=x)
    assert _first_atom(atoms, "inverse", x, budget) == 1
    assert _first_atom(atoms, "cos", x, budget) == 3
    assert _first_atom(own, "inverse", x, budget) == 2
    assert _first_atom(own, "cos", x, budget) is None
    assert own == (Atom("unknown", "x"), Atom("sin", of=x), Atom("inverse", of=x))


def taken_down_by_sums(a: Any, sine: int, cosine: int) -> Any:
    """`_take_down_sines` as it was before ADR 125: each term without a high sine added by a sum,
    which copied all that had been built so far."""
    total: dict[Any, Fraction] = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        power = powers.pop(sine, 0)
        if power < 2:
            total = _add(total, {monomial: number})
            continue
        for taken in range(power // 2 + 1):
            made = dict(powers)
            if power % 2:
                made[sine] = 1
            if taken:
                made[cosine] = made.get(cosine, 0) + 2 * taken
            key = tuple(sorted(made.items()))
            size = number * comb(power // 2, taken) * (-1) ** taken
            total[key] = total.get(key, Fraction(0)) + size
    return {monomial: number for monomial, number in total.items() if number}


def test_a_take_down_built_in_place_is_the_same_as_one_built_by_sums() -> None:
    """`_take_down_sines` puts 1 - cos^2 for each sin^2. Built in place, it is what it was, for
    terms with and without a high sine, and for terms that cancel on the way."""
    x, sine, cosine = 0, 1, 2
    found = {
        ((x, 1),): Fraction(3),
        ((x, 1), (sine, 2)): Fraction(-2),
        ((sine, 1),): Fraction(5),
        ((x, 1), (cosine, 2)): Fraction(-2),
        ((sine, 3), (cosine, 1)): Fraction(1, 2),
        ((sine, 4),): Fraction(7),
        ((cosine, 4),): Fraction(-7),
        (): Fraction(1),
    }
    assert all(list(monomial) == sorted(monomial) for monomial in found)
    assert _take_down_sines(found, sine, cosine) == taken_down_by_sums(found, sine, cosine)


def test_the_start_that_is_moved_is_kept_by_the_check_for_the_words() -> None:
    """The check reads the start of each tracked unknown once, and keeps it; the words print it,
    and do not read it again."""
    data = written(
        """
        q, w, a, b = unknown("q"), unknown("w"), unknown("a"), unknown("b")
        L, q0 = unknown("L", above=0), unknown("q0")
        swing = tangent([(q, w), (w, -sin(q) / L)], along=[(q, a), (w, b)], moving=L)

        @theorem
        def it():
            return joined([], swing, always=[a**2 >= 0], start=[q == q0, w == 0])
        """
    )
    statement = _read_statement(last(data))
    assert statement.in_start is not None
    q0 = next(n for n, one in enumerate(statement.atoms) if one.name == "q0")
    assert statement.in_start.moved_start == (_atom(q0), {})
    lines = {name: lines for name, [lines] in certificates.check(data).theorems}["it"]
    assert "after a start q = q0, w = 0 with L moved by h" in lines[-2]
    plain = _read_statement(last(written(TWO)))
    assert plain.in_start is not None and plain.in_start.moved_start is None


# --- Atoms that share parts. ------------------------------------------------------------------


def dag_of_roots(depth: int) -> dict[str, Any]:
    """q' = w, w' = -sin(q + D), a' = b, b' = -cos(q + D) a, with the derivative along (1, 0):
    D_k = sqrt((D + E)^2) and E_k = sqrt((D - E)^2) of the two before them, over two fixed
    numbers. Each root is a square, so each has a value, and the change of cos(q + D) asks for
    every one of them: by each way down to it, 2^depth times, if nothing is kept."""
    atoms: list[Any] = [{"name": n} for n in ("q", "w", "a", "b", "c1", "c2")]
    q, w, a, b, c1, c2 = range(6)
    left, right = c1, c2
    for _ in range(depth):
        n = len(atoms)
        atoms.append({"root": terms([(1, {left: 2}), (2, {left: 1, right: 1}), (1, {right: 2})])})
        atoms.append({"root": terms([(1, {left: 2}), (-2, {left: 1, right: 1}), (1, {right: 2})])})
        left, right = n, n + 1
    sine, cosine = len(atoms), len(atoms) + 1
    angle = terms([(1, {q: 1}), (1, {left: 1})])
    atoms += [{"sin": angle}, {"cos": angle}]
    rates = [
        [q, terms([(1, {w: 1})])],
        [w, terms([(-1, {sine: 1})])],
        [a, terms([(1, {b: 1})])],
        [b, terms([(-1, {a: 1, cosine: 1})])],
    ]
    in_start = {
        "moves": [{"along": [[q, terms([(1, {})])], [w, []]]}],
        "blocks": [[[1], [[q, a], [w, b]]]],
    }
    data = by_hand(
        atoms,
        rates,
        in_start,
        [["==", terms([(1, {a: 1}), (-1, {})])], ["==", terms([(1, {b: 1})])]],
    )
    last(data)["fixed"] = [c1, c2]
    return data


def test_a_dag_of_roots_of_squares_in_the_rates_is_read_at_once() -> None:
    """24 levels, under 5 KB. Each change of an atom is worked out once for each change that the
    check works out, and each root is read as a square once for the statement: with neither kept,
    18 levels took 25 s, nearly all in reading the same roots again."""
    data = dag_of_roots(24)
    assert len(json.dumps(data)) < 5000
    with within_seconds(2):
        statement = _read_statement(last(data))
        assert statement.in_start is not None


def one_root_under_waves(count: int, waves: int) -> dict[str, Any]:
    """w' = -sum_k sin(r + k) + q / r, k from 1 to `waves`, with r the root of
    (q + c_1 + ... + c_count)^2 written out, and the derivative along (1, 0), with its rate as
    `_change` works it out."""
    q, w, a, b = 0, 1, 2, 3
    atoms: list[Any] = [{"name": n} for n in ("q", "w", "a", "b")]
    atoms += [{"name": f"c{i}"} for i in range(count)]
    linear: Polynomial = {((q, 1),): Fraction(1)}
    linear |= {((4 + i, 1),): Fraction(1) for i in range(count)}
    square = _times(linear, linear)
    root = len(atoms)
    atoms += [{"root": [[str(c), [list(pair) for pair in m]] for m, c in sorted(square.items())]}]
    atoms += [{"inverse": terms([(1, {root: 1})])}]
    shared = []
    for k in range(1, waves + 1):
        shared.append(len(atoms))
        atoms += [
            {"sin": terms([(1, {root: 1}), (k, {})])},
            {"cos": terms([(1, {root: 1}), (k, {})])},
        ]
    rate: Polynomial = {((one, 1),): Fraction(-1) for one in shared}
    rate[((q, 1), (root + 1, 1))] = Fraction(1)
    read = _read_atoms(atoms)
    along = _change(read, rate, {q: _atom(a), w: _atom(b)}, set())
    to_file = [[str(c), [list(pair) for pair in m]] for m, c in sorted(along.items())]
    rate_to_file = [[str(c), [list(pair) for pair in m]] for m, c in sorted(rate.items())]
    rates = [[q, terms([(1, {w: 1})])], [w, rate_to_file], [a, terms([(1, {b: 1})])], [b, to_file]]
    in_start = {
        "moves": [{"along": [[q, terms([(1, {})])], [w, []]]}],
        "blocks": [[[1], [[q, a], [w, b]]]],
    }
    data = by_hand(
        atoms,
        rates,
        in_start,
        [["==", terms([(1, {a: 1}), (-1, {})])], ["==", terms([(1, {b: 1})])]],
    )
    last(data)["fixed"] = [4 + i for i in range(count)]
    return data


def test_a_root_that_many_waves_share_is_read_as_a_square_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """w' = -sum_k sin(r + k) + q / r, with r the root of (q + c_1 + ... + c_8)^2 written out, and
    the derivative along (1, 0): each cos(r + k) that the derivative needs asks of r, which was read
    as a square again each time, twice for each wave."""
    data = one_root_under_waves(8, 20)
    asked = []

    def counted(of: Any, spend: Any = None) -> Any:
        asked.append(of)
        return _square_root(of, spend)

    monkeypatch.setattr(formulas, "_square_root", counted)
    statement = _read_statement(last(data))
    assert statement.in_start is not None
    assert len(asked) == 1


def test_a_root_that_80_numbers_make_and_40_pairs_of_waves_share_is_read_once_in_the_check(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The file of the test above at a larger size: r the root of (q + c_1 + ... + c_80)^2, 3,321
    terms, under 40 pairs of waves, 241 KB. Each rule that asks of r keeps the statement's answer,
    so the whole check reads r as a square once. Reading the statement, with its derivative in the
    start, takes under a second; most of what is left is printing its words, two million letters
    long, twice, as what the theorem says and as the open statement that it rests on."""
    data = one_root_under_waves(80, 40)
    assert len(json.dumps(data)) > 240_000
    asked = []

    def counted(of: Any, spend: Any = None) -> Any:
        asked.append(of)
        return _square_root(of, spend)

    monkeypatch.setattr(formulas, "_square_root", counted)
    with within_seconds(1):
        statement = _read_statement(last(data))
    assert statement.in_start is not None and len(asked) == 1
    asked.clear()
    took, problems = timed(data)
    assert problems == []
    assert len(asked) == 1
    assert took < 10


@pytest.mark.parametrize("field", ["in_start", "tangent"])
def test_a_dag_of_roots_of_squares_with_a_name_is_refused_by_the_name_at_once(
    monkeypatch: pytest.MonkeyPatch, field: str
) -> None:
    """The DAG of 24 levels above, with a name that is a word of the lines, in the newer field of
    derivatives in the start and in the older one along a direction. The check of the derivative,
    which asks whether each atom has a value, comes before the names are read: it reads each of
    the 47 roots below the top once, and the file is refused by its name in under a second, with
    nothing printed. Read again for each way down to it, 16 levels took 8 s."""
    data = dag_of_roots(24)
    statement = last(data)
    q, w, a, b = 0, 1, 2, 3
    if field == "tangent":
        del statement["in_start"]
        statement["tangent"] = [[q, a, terms([(1, {})])], [w, b, []]]
    statement["let"] = [["so", terms([(1, {q: 1, w: 1})])]]
    asked = []

    def counted(of: Any, spend: Any = None) -> Any:
        asked.append(of)
        return _square_root(of, spend)

    monkeypatch.setattr(formulas, "_square_root", counted)
    took, problems = timed(data)
    assert problems == ["it: the name 'so' is a word of the printed text; choose another"]
    assert len(asked) == 2 * 24 - 1
    assert took < 1


def test_the_chain_rule_of_a_number_that_a_motion_defines_spends_from_the_budget() -> None:
    """F at the argument x, as x moves at the rate 1, changes by its derivative J in that argument:
    what that works out is spent from a budget when one is given, and refused past it. No check
    gives one today, as a derivative in the start refuses such a number in its rates."""
    key = ("a definition", ((0, 0, 3),))
    x: Polynomial = {((0, 1),): Fraction(1)}
    atoms = [
        Atom("unknown", name="x"),
        Atom("follow", members=(x,), follow=Follow(0, 0, key=key)),
        Atom("follow", members=(x,), follow=Follow(0, 0, 0, key=key)),
    ]
    rates: dict[int, Polynomial] = {0: {(): Fraction(1)}}
    # The rule itself spends: the change of its argument, and the product with J.
    alone = _Budget(1000, TOO_LARGE, atoms)
    assert formulas._follow_change(atoms, atoms[1], rates, set(), alone) == {((2, 1),): Fraction(1)}
    assert 0 < 1000 - alone.left < 100
    for cap in range(1000 - alone.left):
        with pytest.raises(Refused) as refusal:
            formulas._follow_change(atoms, atoms[1], rates, set(), _Budget(cap, TOO_LARGE, atoms))
        assert str(refusal.value) == TOO_LARGE
    # And so does `_change` of a formula that holds F, beyond what the rule spends.
    budget = _Budget(1000, TOO_LARGE, atoms)
    assert _change(atoms, {((1, 1),): Fraction(1)}, rates, set(), budget) == {
        ((2, 1),): Fraction(1)
    }
    assert 1000 - alone.left < 1000 - budget.left < 100
    for cap in range(1000 - budget.left):
        with pytest.raises(Refused) as refusal:
            _change(atoms, {((1, 1),): Fraction(1)}, rates, set(), _Budget(cap, TOO_LARGE, atoms))
        assert str(refusal.value) == TOO_LARGE
