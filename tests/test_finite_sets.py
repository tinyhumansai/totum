"""`least` and `greatest`: finitely many written-out numbers, one of them, and not above any."""

import json
import random
import re
from fractions import Fraction
from itertools import product
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checker import check, run
from totum.witness import Book

DOCS = Path(__file__).parent.parent / "docs"

HEAD = """
from totum import *
a, b, c, d = unknown("a"), unknown("b"), unknown("c"), unknown("d")
x, y = unknown("x", "J"), unknown("y", "J")
"""


def program(body: str) -> Any:
    """The result of checking a program that begins with the usual names."""
    return check(dedent(HEAD) + dedent(body), "sets.totum.py")


def problem(body: str) -> str:
    """Why a program is refused."""
    result = program(body)
    assert not result.ok, "it was accepted"
    return str(result.problems[0].message)


def written(body: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = program(body)
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        assert book.add(one)
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def by_hand(**parts: Any) -> dict[str, Any]:
    """A file with one statement about numbers, for proofs that the prover would never write."""
    theorem = {"name": "it", "file": "", "shows": [0]}
    return {"format": 1, "theorems": [theorem], "statements": [{"rule": "numbers", **parts}]}


def why(data: dict[str, Any]) -> str:
    """Why a file is refused."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


THREE = """
@theorem
def it():
    m = least(a, b, c)
    with given(d <= a, d <= b, d <= c):
        return show(d <= m)
"""


def the_least(statement: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    [(number, atom)] = [(n, one) for n, one in enumerate(statement["atoms"]) if "least" in one]
    return number, atom


# --- What is shown. ---


def test_the_least_is_below_every_member_and_is_one_of_them() -> None:
    data = written("""
        @theorem
        def it():
            m = least(a, b, c)
            return show(m <= a) and show(m <= b) and show(m <= c)

        @theorem
        def attained():
            m = least(a, b, c)
            return show((a - m) * (b - m) * (c - m) == 0)
        """)
    assert not certificates.check(data).problems


def test_a_number_below_every_member_is_below_the_least() -> None:
    assert not certificates.check(written(THREE)).problems


def test_a_number_below_each_of_many_members_is_below_the_least() -> None:
    names = [f"u{n}" for n in range(9)]
    data = written(f"""
        @theorem
        def it():
            {", ".join(names)} = (unknown(n) for n in {names!r})
            with given({", ".join(f"d <= {one}" for one in names)}):
                return show(d <= least({", ".join(names)}))
        """)
    assert not certificates.check(data).problems


def test_a_number_above_every_member_is_above_the_greatest() -> None:
    data = written("""
        @theorem
        def it():
            with given(c >= a, c >= b):
                return show(greatest(a, b) <= c)
        """)
    assert not certificates.check(data).problems


def test_the_least_and_the_greatest_of_two_add_up_to_the_two() -> None:
    data = written("""
        @theorem
        def it():
            return show(least(a, b) + greatest(a, b) == a + b)
        """)
    assert not certificates.check(data).problems


def test_the_least_is_below_the_greatest() -> None:
    data = written("""
        @theorem
        def it():
            return show(least(a, b, c) <= greatest(a, b, c))
        """)
    assert not certificates.check(data).problems


def test_the_least_of_numbers_that_are_all_above_a_bound_is_above_it() -> None:
    data = written("""
        @theorem
        def it():
            with given(a > 0, b > 1):
                return show(least(a, b + 1, a + b) > 0)
        """)
    assert not certificates.check(data).problems


def test_the_least_has_the_unit_of_its_members() -> None:
    data = written("""
        @theorem
        def it():
            return show(least(x, y, 2 * x) <= y)
        """)
    assert not certificates.check(data).problems


def test_the_order_and_repeats_of_the_members_do_not_matter() -> None:
    data = written("""
        @theorem
        def it():
            return show(least(a, b, b) == least(b, a)) and show(least([a]) == a)
        """)
    assert not certificates.check(data).problems


def test_the_least_of_a_list_is_the_least_of_its_members() -> None:
    data = written("""
        @theorem
        def it():
            return show(least([a, b, c]) == least(c, b, a))
        """)
    assert not certificates.check(data).problems


def test_a_root_of_the_least_is_taken_from_a_least_that_has_a_value() -> None:
    data = written("""
        @theorem
        def it():
            with given(a >= 0, b >= 0):
                return show(sqrt(least(a, b)) >= 0)
        """)
    assert not certificates.check(data).problems


def test_says_in_words_what_the_least_is() -> None:
    checked = certificates.check(written(THREE))
    assert not checked.problems
    [(_, [lines])] = checked.theorems
    assert any("least(a, b, c)" in line for line in lines)


def test_the_least_of_a_difference_in_a_given_is_taken() -> None:
    data = written("""
        @theorem
        def it():
            m = least(a - b, b - a)
            return show(m <= 0)
        """)
    assert not certificates.check(data).problems


# --- What the prover refuses. ---


@pytest.mark.parametrize(
    "claim",
    [
        "least(a, b) >= a",
        "least(a, b) == a",
        "least(a, b) >= b",
        "least(a, b) + 1 <= a",
        "greatest(a, b) <= a",
        "greatest(a, b) == b",
        "least(a, b, c) >= greatest(a, b, c)",
        "least(a, b) > 0",
        "least(a, b) <= a - 1",
        "least(a, b) * 2 <= a + b - 1",
        "least(a, b) != a",
    ],
)
def test_refuses_a_claim_that_is_false_for_the_least(claim: str) -> None:
    assert "does not hold in every case" in problem(f"""
        @theorem
        def it():
            return show({claim})
        """) or "cannot show" in problem(f"""
        @theorem
        def it():
            return show({claim})
        """)


def test_refuses_a_floor_that_is_only_under_some_members() -> None:
    assert program("""
        @theorem
        def it():
            with given(d <= a, d <= b):
                return show(d <= least(a, b, c))
        """).problems


def test_refuses_a_strict_floor_from_members_that_are_only_not_below_it() -> None:
    assert program("""
        @theorem
        def it():
            with given(d <= a, d <= b):
                return show(d < least(a, b))
        """).problems


def test_refuses_a_floor_that_is_the_wrong_way_for_the_greatest() -> None:
    assert program("""
        @theorem
        def it():
            with given(c >= a, c >= b):
                return show(c <= greatest(a, b))
        """).problems


def test_refuses_the_least_of_no_numbers() -> None:
    assert "a set has to have a member" in problem("""
        @theorem
        def it():
            return show(least() <= a)
        """)


def test_refuses_the_least_of_numbers_with_other_units() -> None:
    assert "one unit" in problem("""
        @theorem
        def it():
            return show(least(x, a) <= a)
        """)


def test_the_least_of_a_zero_and_a_number_with_a_unit_is_with_that_unit() -> None:
    assert program("""
        @theorem
        def it():
            return show(least(x, 0) <= x)
        """).ok


@pytest.mark.parametrize(
    "member", ["sqrt(a)", "1 / b", "least(a, b)", "integral(a * d, [(d, 1)], by=d, start=0, end=1)"]
)
def test_refuses_a_member_that_is_not_a_polynomial_in_unknowns(member: str) -> None:
    result = program(f"""
        @theorem
        def it():
            with given(a > 0, b > 0):
                return show(least({member}, c) <= c)
        """)
    assert not result.ok


def test_refuses_the_change_of_a_least() -> None:
    message = problem("""
        @theorem
        def it():
            m = least(a, b)
            return lasts([(a, 1), (b, 1)], always=[m > a - 1])
        """)
    assert "has no rate" in message


def test_refuses_to_give_a_least_a_rate() -> None:
    assert not program("""
        @theorem
        def it():
            m = least(a, b)
            return lasts([(m, 1)], always=[m >= m])
        """).ok


def test_refuses_to_put_another_formula_for_a_least() -> None:
    assert "cannot be put in for another name" in problem("""
        @theorem
        def inner():
            return show(least(a, b) <= a)

        @theorem
        def it():
            return show(least(c, d) <= c, using=[inner.where([(a, c), (b, d)])])
        """)


# --- What a second reader refuses. ---


def test_refuses_a_least_of_no_members() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    _, atom = the_least(statement)
    atom["least"] = []
    assert "at least one formula" in why(data)


def test_refuses_a_least_of_a_member_that_is_not_a_polynomial_in_unknowns() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    number, atom = the_least(statement)
    statement["atoms"].insert(number, {"root": [["1", [[0, 1]]]]})
    root = number
    atom["least"].append([["1", [[root, 1]]]])
    assert "only of polynomials in unknowns" in why(data)


def test_refuses_a_least_with_a_member_changed() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    _, atom = the_least(statement)
    atom["least"][0] = [["1", [[0, 1]]], ["1", []]]
    assert "a member is not shown" in why(data)


def test_refuses_a_least_with_a_member_dropped() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    _, atom = the_least(statement)
    del atom["least"][2]
    assert why(data)


def test_refuses_a_least_with_a_member_added() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    _, atom = the_least(statement)
    atom["least"].append([["5", []]])
    assert why(data)


def lower_step(statement: dict[str, Any]) -> list[Any]:
    [step] = [s for s in statement["proofs"][0] if s[0] == "lower"]
    found: list[Any] = step
    return found


def test_refuses_a_lower_bound_that_leaves_out_a_member() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    lower_step(statement)[4].pop()
    assert "each member needs a fact" in why(data)


def test_refuses_a_lower_bound_that_names_one_member_twice() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    step = lower_step(statement)
    step[4][2] = step[4][0]
    assert "a member is not shown" in why(data)


def test_refuses_a_lower_bound_for_another_rest() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    step = lower_step(statement)
    number, _ = the_least(statement)
    step[2] = [["1", [[number, 1]]], ["-1", []]]
    assert "a member is not shown" in why(data)


def test_refuses_a_lower_bound_whose_rest_is_made_of_the_least() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    step = lower_step(statement)
    number, _ = the_least(statement)
    step[2] = [["2", [[number, 1]]]]
    assert "made of the least" in why(data)


def test_refuses_a_lower_bound_that_is_not_for_a_least() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    lower_step(statement)[3] = 0
    assert "only a least has members" in why(data)


def test_refuses_a_strict_lower_bound_from_facts_that_are_not_strict() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    lower_step(statement)[1] = ">"
    assert "a member is not shown" in why(data)


def test_refuses_a_lower_bound_before_the_least_has_a_value() -> None:
    data = by_hand(
        atoms=[{"name": "a"}, {"least": [[["1", [[0, 1]]]]]}],
        given=[[">=", [["1", [[0, 1]]]]]],
        witness=[[0, "0"]],
        always=[[">=", [["1", [[1, 1]]]]]],
        proofs=[
            [["given", ">=", [["1", [[0, 1]]]], False], ["lower", ">=", [["1", [[1, 1]]]], 1, [0]]]
        ],
    )
    assert "what may have no value" in why(data)
    # With the step that gives the least a value, it is the same proof, and it is accepted.
    data["statements"][0]["proofs"][0].insert(1, ["least", 1, 0])
    assert not certificates.check(data).problems


def test_refuses_a_least_step_for_a_member_that_is_not_there() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    [step] = [s for s in statement["proofs"][0] if s[0] == "least"]
    step[2] = 9
    assert "no such member" in why(data)


def test_refuses_a_least_step_for_an_atom_that_is_not_a_least() -> None:
    data = written(THREE)
    [statement] = data["statements"]
    [step] = [s for s in statement["proofs"][0] if s[0] == "least"]
    step[1] = 0
    assert "only a least has this step" in why(data)


def test_refuses_a_least_in_a_proof_about_motion() -> None:
    data = written("""
        @theorem
        def it():
            return lasts([(a, 1)], always=[a > a - 1])
        """)
    [statement] = data["statements"]
    statement["atoms"].append({"least": [[["1", [[0, 1]]]], [["1", []]]]})
    assert "only for claims about numbers" in why(data)


def test_refuses_the_rate_of_a_least() -> None:
    atoms = [certificates.Atom("unknown", "a"), certificates.Atom("unknown", "b")]
    atoms.append(
        certificates.Atom("least", members=({((0, 1),): Fraction(1)}, {((1, 1),): Fraction(1)}))
    )
    with pytest.raises(certificates.Refused, match="has no rate"):
        certificates._change(atoms, {((2, 1),): Fraction(1)}, {0: {(): Fraction(1)}}, set())


def test_refuses_a_least_that_another_statement_uses_as_an_atom() -> None:
    data = written("""
        @theorem
        def inner():
            return show(least(a, b) <= a)

        @theorem
        def it():
            return show(least(a, b) <= a + 1, using=[inner])
        """)
    assert "a least is not put in for another value yet" in why(data).replace("an integral or ", "")


# --- A least inside the angle of a wave. ---


def _p(*terms: tuple[int | str, dict[int, int]]) -> list[Any]:
    """A formula as a file writes it, from numbers and the powers of atoms."""
    return [[str(n), [[a, p] for a, p in sorted(m.items())]] for n, m in terms]


def _a(atom: int, times: int = 1) -> list[Any]:
    """One atom, times a number."""
    return _p((times, {atom: 1}))


_ZERO: list[Any] = []

# x - sin(least(x, y)) >= 0 where x and y are not below zero, which is true. The atoms are x, y, t,
# m = least(x, y), sin t, cos t, and sin m.
_UNDER_A_SINE = {
    "rule": "numbers",
    "atoms": [
        {"name": "x"},
        {"name": "y"},
        {"name": "t"},
        {"least": [_a(0), _a(1)]},
        {"sin": _a(2)},
        {"cos": _a(2)},
        {"sin": _a(3)},
    ],
    "given": [[">=", _a(0)], [">=", _a(1)]],
    "witness": [[0, "0"], [1, "0"]],
    "always": [[">=", _p((1, {0: 1}), (-1, {6: 1}))]],
    "proofs": [
        [
            ["given", ">=", _a(0), True],
            ["given", ">=", _a(1), True],
            ["least", 3, 0],
            ["lower", ">=", _a(3), 3, [0, 1]],
            [
                "increases",
                2,
                _ZERO,
                _a(3),
                _p((1, {2: 1}), (-1, {4: 1})),
                3,
                [
                    [
                        "sum",
                        ">=",
                        _p((1, {}), (-1, {5: 1})),
                        [["1/2", [], [_p((1, {}), (-1, {5: 1}))]], ["1/2", [], [_a(4)]]],
                    ]
                ],
            ],
            ["sum", ">=", _p((1, {0: 1}), (-1, {6: 1})), [["1", [2], []], ["1", [4], []]]],
        ]
    ],
}


def _used(statement: dict[str, Any], **parts: Any) -> dict[str, Any]:
    """A file in which a second statement uses the first, and is the theorem."""
    second = {"rule": "numbers", **parts}
    theorem = {"name": "it", "file": "", "shows": [1]}
    return {"format": 1, "theorems": [theorem], "statements": [statement, second]}


def test_refuses_other_members_for_a_least_under_a_sine() -> None:
    """With 0 for x and for y, the sine would stay sin(least(x, y)), and -sin(1) >= 0 follow."""
    data = _used(
        _UNDER_A_SINE,
        atoms=[{"name": "x"}, {"name": "y"}, {"least": [_a(0), _a(1)]}, {"sin": _a(2)}],
        given=[],
        always=[[">=", _a(3, -1)]],
        proofs=[
            [
                ["least", 2, 0],
                ["sum", ">=", _ZERO, []],
                ["use", 0, 0, [_ZERO, _ZERO, None, None, None, None, _a(3)], [1, 1], []],
            ]
        ],
    )
    assert "an angle of a wave may stand only for itself" in why(data)


def test_a_least_under_a_sine_is_used_where_its_members_stand_for_themselves() -> None:
    data = _used(
        _UNDER_A_SINE,
        atoms=[{"name": "x"}, {"name": "y"}, {"least": [_a(0), _a(1)]}, {"sin": _a(2)}],
        given=[[">=", _a(0)], [">=", _a(1)]],
        witness=[[0, "0"], [1, "0"]],
        always=[[">=", _p((1, {0: 1}), (-1, {3: 1}))]],
        proofs=[
            [
                ["given", ">=", _a(0), True],
                ["given", ">=", _a(1), True],
                ["least", 2, 0],
                ["use", 0, 0, [_a(0), _a(1), None, None, None, None, _a(3)], [0, 1], []],
            ]
        ],
    )
    checked = certificates.check(data)
    assert not checked.problems
    assert checked.theorems == [
        ("it", [["given: x >= 0 and y >= 0", "so: x - sin(least(x, y)) >= 0"]])
    ]


def test_refuses_minus_one_from_a_least_under_a_sine() -> None:
    """A least m of x under a sine, with x put in for something else, gives -1 >= 0 from nothing.

    The first statement is true: sin(least(x)) <= x for x >= 0. The second puts 0 for x, and keeps
    sin(least(x)), to have 0 - sin m >= 0 where 0 < m <= 1. Then sin m >= m - m^2 / 2 > 0 is absurd.
    """
    atoms = [
        {"name": "x"},
        {"name": "t"},
        {"name": "u"},
        {"least": [_a(0)]},
        {"sin": _a(1)},
        {"cos": _a(1)},
        {"sin": _a(2)},
        {"cos": _a(2)},
        {"sin": _a(3)},
    ]
    one_less_cos = _p((1, {}), (-1, {5: 1}))
    first = {
        "rule": "numbers",
        "atoms": atoms,
        "given": [[">=", _a(0)]],
        "witness": [[0, "0"]],
        "always": [[">=", _p((1, {0: 1}), (-1, {8: 1}))]],
        "proofs": [
            [
                ["given", ">=", _a(0), True],
                ["least", 3, 0],
                ["lower", ">=", _a(3), 3, [0]],
                [
                    "increases",
                    1,
                    _ZERO,
                    _a(3),
                    _p((1, {1: 1}), (-1, {4: 1})),
                    2,
                    [
                        [
                            "sum",
                            ">=",
                            one_less_cos,
                            [["1/2", [], [one_less_cos]], ["1/2", [], [_a(4)]]],
                        ]
                    ],
                ],
                ["sum", ">=", _p((1, {0: 1}), (-1, {8: 1})), [["1", [1], []], ["1", [3], []]]],
            ]
        ],
    }
    one_less_cos_u = _p((1, {}), (-1, {6: 1}))
    sine_below = [
        "increases",
        2,
        _ZERO,
        _a(1),
        _p((1, {7: 1}), (1, {2: 1})),
        0,
        [
            [
                "sum",
                ">=",
                one_less_cos_u,
                [["1/2", [], [one_less_cos_u]], ["1/2", [], [_a(7)]]],
            ]
        ],
    ]
    second = {
        "rule": "numbers",
        "atoms": atoms,
        "given": [[">", _a(0)], [">=", _p((1, {}), (-1, {0: 1}))]],
        "witness": [[0, "1"]],
        "always": [[">=", _p((-1, {}))]],
        "proofs": [
            [
                ["given", ">", _a(0), True],
                ["given", ">=", _p((1, {}), (-1, {0: 1})), True],
                ["least", 3, 0],
                ["lower", ">", _a(3), 3, [0]],
                ["sum", ">=", _a(3), [["1", [3], []]]],
                [
                    "increases",
                    1,
                    _ZERO,
                    _a(3),
                    _p((1, {4: 1}), (-1, {1: 1}), ("1/2", {1: 2})),
                    4,
                    [sine_below],
                ],
                ["sum", ">=", _ZERO, []],
                ["use", 0, 0, [_ZERO, None, None, None, None, None, None, None, _a(8)], [6], []],
                ["sum", ">=", _p((1, {}), (-1, {3: 1})), [["1", [1], []], ["1", [2], []]]],
                [
                    "absurd",
                    ">=",
                    _p((-1, {})),
                    [["1", [5], []], ["1", [7], []], ["1/2", [3], []], ["1/2", [3, 8], []]],
                ],
            ]
        ],
    }
    half = _p(("1/2", {}))
    third = {
        "rule": "numbers",
        "atoms": [],
        "given": [],
        "always": [[">=", _p((-1, {}))]],
        "proofs": [
            [
                ["sum", ">", half, [["1/2", [], []]]],
                ["sum", ">=", half, [["1/2", [], []]]],
                ["use", 1, 0, [half] + [None] * 8, [0, 1], []],
            ]
        ],
    }
    theorem = {"name": "minus_one_is_not_below_zero", "file": "", "shows": [2]}
    data = {"format": 1, "theorems": [theorem], "statements": [first, second, third]}
    assert "an angle of a wave may stand only for itself" in why(data)


# --- Trying to fool it. ---

_NAMES = ("x", "y", "z")
_GRID = [Fraction(n) for n in (-3, -2, -1, 0, 1, 2, 3)] + [Fraction(1, 2)]


def _linear(chance: random.Random) -> tuple[dict[str, int], int]:
    return {n: chance.choice([-2, -1, 0, 0, 1, 2]) for n in _NAMES}, chance.choice([-1, 0, 1, 2])


def _text(one: tuple[dict[str, int], int]) -> str:
    terms, number = one
    parts = [f"{k} * {n}" for n, k in terms.items() if k]
    return " + ".join(parts + ([str(number)] if number or not parts else []))


def _value(one: tuple[dict[str, int], int], at: dict[str, Fraction]) -> Fraction:
    terms, number = one
    return sum((k * at[n] for n, k in terms.items()), Fraction(number))


def _plus(one: tuple[dict[str, int], int], other: tuple[dict[str, int], int], by: int) -> Any:
    """`one + by * other`, as one formula."""
    terms = {n: one[0][n] + by * other[0][n] for n in _NAMES}
    return terms, one[1] + by * other[1]


def test_every_claim_about_a_least_that_is_shown_is_true_and_checked_again() -> None:
    """Claims about the least and the greatest, some of them false, are tried on a grid.

    Each claim says that every member is at least `c` (or at most `c`), as the floor `f >= 0` that
    is given makes each member `c + k f + j`, with `j` below zero for one member of some. The
    least is then at least `c` if there is no such `j`. Each claim that is shown has to be true at
    every point of the grid where the floor holds, and its proof has to be checked again.
    """
    chance = random.Random(40)
    points = [dict(zip(_NAMES, one, strict=True)) for one in product(_GRID, repeat=3)]
    shown = refused = 0
    for _ in range(30):
        floor, level = _linear(chance), _linear(chance)
        word = chance.choice(["least", "greatest"])
        sign = 1 if word == "least" else -1
        members = []
        for _ in range(chance.choice([2, 3, 4])):
            gap = _plus(
                ({n: 0 for n in _NAMES}, chance.choice([0, 1, 2])), floor, chance.choice([0, 1, 2])
            )
            members.append(_plus(level, gap, sign))
        if chance.random() < 0.5:
            lowered = chance.randrange(len(members))
            members[lowered] = _plus(members[lowered], ({n: 0 for n in _NAMES}, 3), -sign)
        kind = chance.choice([">", ">="])
        formula = f"{word}({', '.join(map(_text, members))})"
        claim = f"{formula} - ({_text(level)}) {kind} 0"
        if word == "greatest":
            claim = f"({_text(level)}) - {formula} {kind} 0"
        source = (
            "from totum import *\n"
            "x, y, z = unknown('x'), unknown('y'), unknown('z')\n"
            f"@theorem\ndef it():\n    with given({_text(floor)} >= 0):\n"
            f"        return show({claim})\n"
        )
        result = check(source, "fuzz.totum.py")
        if not result.ok:
            refused += 1
            continue
        shown += 1
        for point in points:
            if _value(floor, point) < 0:
                continue
            values = [_value(one, point) for one in members]
            if word == "least":
                total = min(values) - _value(level, point)
            else:
                total = _value(level, point) - max(values)
            assert total > 0 if kind == ">" else total >= 0, (source, point)
        book = Book()
        for theorem in result.theorems:
            assert book.add(theorem)
        data = json.loads(json.dumps(book.data()))
        assert not certificates.check(data).problems, source
    assert shown >= 5
    assert refused >= 5


# --- What is around it. ---


def test_writes_down_a_proof_that_multiplies_the_negated_goal_by_three_given_facts() -> None:
    """A proof that is a product of the negated goal and given facts was found, and not written.

    The negated goal is a fact only in a proof that it is not so, and a product that has it in
    it is written as its factors. Before that, this was refused with "a fact does not say where
    it is from", though the prover had found it.
    """
    data = written("""
        @theorem
        def it():
            m = unknown("m")
            with given(m <= a, m <= b, m <= c, (a - m) * (b - m) * (c - m) == 0):
                with given(d <= a, d <= b, d <= c):
                    return show(d <= m)
        """)
    assert not certificates.check(data).problems


def test_the_programs_that_specify_finite_sets_pass() -> None:
    page = (DOCS / "specs/finite-sets.md").read_text(encoding="utf-8")
    sources = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    assert sources
    for source in sources:
        result = check(source)
        assert not result.problems, result.problems
        assert not run(result)
        book = Book()
        for one in result.theorems:
            assert book.add(one)
        assert not certificates.check(json.loads(json.dumps(book.data()))).problems


def test_the_product_of_gaps_is_not_built_for_a_least_of_many_members(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Above the member limit the product is skipped before it is built, not only left out."""
    from totum import prover

    names = [f"v{n}" for n in range(prover._ATTAINED + 6)]
    sizes: list[int] = []
    original = prover._multiply

    def counting(left: Any, right: Any) -> Any:
        made = original(left, right)
        sizes.append(len(made))
        return made

    monkeypatch.setattr(prover, "_multiply", counting)
    result = program(f"""
        @theorem
        def it():
            {", ".join(names)} = (unknown(n) for n in {names!r})
            return show(least({", ".join(names)}) <= {names[0]})
        """)
    assert result.ok
    # The product of all the gaps would have 2 ** len(names) terms.
    assert max(sizes, default=0) < 2 ** len(names)
