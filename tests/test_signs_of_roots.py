"""The sign of a square root r of R: above zero where R is shown to be, found at once.

Suppose r is not above zero, so - r >= 0. A root is never below zero, so r times - r, which is - R,
is not below zero either, and with R > 0 that adds up to 0 > 0. The general search finds that proof
only in its last and widest round, among hundreds of other products, and with many facts given it
failed after seconds, even where R > 0 was given word for word (`search._root_above`). The second
checker reads the proof as it reads any other that supposes the opposite: it is not changed.
"""

import copy
import json
from collections.abc import Callable, Iterator
from textwrap import dedent
from typing import Any

import pytest
from reference_time import within_seconds

from totum import ChemError, certificates, cos, given, sqrt, unknown
from totum.checking.checker import check
from totum.checking.evidence import gather
from totum.prover import nothing_given
from totum.prover.core import search
from totum.prover.core.arithmetic import _written_out
from totum.prover.core.search import _is_not_zero, _sign
from totum.prover.core.unknowns import Unknown
from totum.prover.motions.follows import _built_where
from totum.prover.witness.book import Book

Data = Any

a, b = unknown("a"), unknown("b")


def root_of(radicand: Any) -> Unknown:
    """The root of an unknown, which is an unknown."""
    found = sqrt(radicand)
    assert isinstance(found, Unknown)
    return found


@pytest.fixture(autouse=True)
def _inside_a_claim(request: pytest.FixtureRequest) -> Iterator[None]:
    with gather("a test", request.function.__code__), nothing_given():
        yield


def test_a_root_is_above_zero_at_once_where_its_radicand_is_given_with_many_other_facts() -> None:
    """The start of a crossing map (formal goal c-165ac659147a) divides by sqrt(q2), with these
    nine facts given by its `where`. The search failed there after 18 to 29 seconds."""
    names = "ga p Xb Lz S0 u10 u20 ph0 x0 ep0 wS wu1 wu2 wph wx wep s"
    ga, p, xb, lz, s0, u10, u20, ph0, x0, ep0, ws, wu1, wu2, wph, wx, wep, s = (
        unknown(name) for name in names.split()
    )
    big_s = 1 + p**2 * (s0 + s * ws)
    u1, u2, ph, ep = u10 + s * wu1, u20 + s * wu2, ph0 + s * wph, ep0 + s * wep
    x = xb - p**2 * (x0 + s * wx)
    q2 = 1 - p**4 * (u1**2 + u2**2)
    f1, f2 = (big_s + x) ** 2 - lz**2, lz**2 - (big_s - x) ** 2
    facts = [1 + ga > 0, big_s > 0, q2 > 0, x > 0, f1 > 0, f2 > 0, ep > 0, 1 + ep * cos(ph) > 0]
    with given(*facts, 1 + p**2 * u2 > 0):
        root = root_of(q2)
        with within_seconds(3):
            assert _sign(root.top) == 1
            inverse = 1 / root
            assert isinstance(inverse, Unknown)
        # One over a root that is above zero is written over the root itself, not over its square.
        assert [key.signed for key in inverse.below] == [True]


SIGNS = [
    (lambda: a, [lambda: a > 0], 1, True),
    (lambda: 1 - a**2 - b**2, [lambda: 1 - a**2 - b**2 > 0], 1, True),
    (lambda: a**2 + b**2, [lambda: a != 0], 1, True),
    (lambda: a**2, [lambda: a > 0], 1, True),
    (lambda: a**2 + 1, [], 1, True),
    (lambda: a - b, [lambda: a > b], 1, True),
    (lambda: a * b, [lambda: a > 0, lambda: b > 0], 1, True),
    (lambda: a - b, [lambda: a - b >= 0, lambda: b > 0], 0, False),
    (lambda: a, [lambda: a >= 0], 0, False),
]
"""A radicand, what is given, and the sign of its root and whether it is not zero, as the search
found them before the root had a rule of its own."""


@pytest.mark.parametrize(("radicand", "facts", "sign", "not_zero"), SIGNS)
def test_the_sign_of_a_root_is_what_the_search_found_before(
    radicand: Callable[[], Any], facts: list[Callable[[], Any]], sign: int, not_zero: bool
) -> None:
    with given(*(fact() for fact in facts)):
        root = root_of(radicand())
        assert (_sign(root.top), _is_not_zero(root.top)) == (sign, not_zero)


def test_a_root_whose_radicand_may_be_zero_is_still_not_divided_by() -> None:
    with given(a - b >= 0, b > 0), pytest.raises(ChemError) as refused:
        _ = 1 / sqrt(a - b)
    assert str(refused.value) == (
        "division by sqrt(a - b), which could be zero; say when it is not, as in "
        "`with given(x > 0):`"
    )


def test_a_definition_asks_the_sign_of_a_radicand_once(monkeypatch: pytest.MonkeyPatch) -> None:
    """Inside a definition each answer is kept (`core/signs.py`). The sign of a root asks that of
    its radicand, and so does whether it is not zero: a search that found none is not made again."""
    searched: dict[frozenset[Any], int] = {}
    shown = search._shown

    def counted(goal: Any, *rest: Any, **named: Any) -> Any:
        key = frozenset(_written_out(goal).items())
        searched[key] = searched.get(key, 0) + 1
        return shown(goal, *rest, **named)

    monkeypatch.setattr(search, "_shown", counted)
    with _built_where([a - b >= 0, b > 0]):
        root = root_of(a - b)
        assert (_sign(root.top), _is_not_zero(root.top)) == (0, False)
    assert searched and max(searched.values()) == 1


PROGRAM = """
from totum import *
a, b = unknown("a"), unknown("b")

@theorem
def one_over_the_root_is_above_zero():
    with given(1 - a**2 - b**2 > 0):
        return show(1 / sqrt(1 - a**2 - b**2) > 0)
"""


def written() -> Data:
    """The proofs of PROGRAM, as another program would read them from a file."""
    result = check(dedent(PROGRAM), "roots.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def the_root_step(data: Data) -> tuple[list[Data], int]:
    """The steps of the one statement, and where the root's rule shows it above zero: it supposes
    the root is not (fact -1), and adds that times the root's own sign to the radicand."""
    [statement] = data["statements"]
    [steps] = statement["proofs"]
    [where] = [
        index
        for index, step in enumerate(steps)
        if step[0] == "absurd"
        and step[2] == [["1", [[2, 1]]]]
        and [len(part[1]) for part in step[3]] == [2, 1]
        and -1 in step[3][0][1]
    ]
    return steps, where


def test_the_second_checker_reads_that_a_root_is_above_zero() -> None:
    data = written()
    steps, where = the_root_step(data)
    [sign] = [one for one in steps[where][3][0][1] if one != -1]
    assert steps[sign][0] == "exists"  # That the root is not below zero, as each root is.
    assert certificates.check(data).problems == []


def weaker_radicand(steps: list[Data], where: int) -> None:
    weak = next(i for i, step in enumerate(steps) if step[0] == "sum" and step[1] == ">=")
    steps[where][3][1][1] = [weak]


def no_sign(steps: list[Data], where: int) -> None:
    steps[where][3][0][1] = [-1]


def sign_twice(steps: list[Data], where: int) -> None:
    [sign] = [one for one in steps[where][3][0][1] if one != -1]
    steps[where][3][0][1] = [sign, sign]


def not_below_zero_only(steps: list[Data], where: int) -> None:
    steps[where][1] = ">="


FORGED = [
    (weaker_radicand, "the parts do not add up to 0 > 0"),
    (no_sign, "the parts do not add up to 0 > 0"),
    (sign_twice, "the parts do not add up to 0 > 0"),
    (not_below_zero_only, "that may be zero"),
]


@pytest.mark.parametrize(("change", "message"), FORGED)
def test_a_changed_proof_that_a_root_is_above_zero_is_refused(
    change: Callable[[list[Data], int], None], message: str
) -> None:
    data = copy.deepcopy(written())
    steps, where = the_root_step(data)
    change(steps, where)
    assert certificates.check(data).problems == [f"one_over_the_root_is_above_zero: {message}"]
