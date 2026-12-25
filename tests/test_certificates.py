"""The second checker: it takes the proofs that are found, and refuses what does not follow."""

import ast
import copy
import gzip
import io
import json
import re
import shutil
import subprocess
import sys
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from textwrap import dedent, indent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates import Checked, main
from totum.checking.checker import check
from totum.cli import main as totum
from totum.motions import joins
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten

HEAD = """
from totum import *
x, y, z = unknown("x"), unknown("y"), unknown("z")
a, b = unknown("a", above=0), unknown("b", above=0)
r, v = unknown("r", "m"), unknown("v", "m/s")
R, w = unknown("R", "m", above=0), unknown("w", "m/s", above=0)
g, far = unknown("g", "m s^-2", above=0), unknown("far", "m")
"""


def written(body: str, *, theorem: str = "") -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check(dedent(HEAD) + dedent(body), "proofs.totum.py")
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        if theorem in ("", one.name):
            assert book.add(one)
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def one(claim: str, known: str = "") -> dict[str, Any]:
    """The proofs of one theorem that returns this, with something given or not."""
    inside = f"with given({known}):\n        return {claim}" if known else f"return {claim}"
    return written(f"@theorem\ndef it():\n    {inside}\n")


def words(checked: Checked) -> list[str]:
    assert not checked.problems, checked.problems
    [(_, [lines])] = checked.theorems
    return lines


def why(data: dict[str, Any]) -> str:
    """Why a file is refused."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def by_hand(rule: str = "numbers", **parts: Any) -> dict[str, Any]:
    """A file with one statement, for proofs that the prover would never write."""
    theorem = {"name": "it", "file": "", "shows": [0]}
    return add_normalized_construction(
        {"format": 2, "theorems": [theorem], "statements": [{"rule": rule, **parts}]}
    )


X = [["1", [[0, 1]]]]
"""The first atom, as a polynomial."""
MINUS_X = [["-1", [[0, 1]]]]
X_SQUARED = [["1", [[0, 2]]]]
ONE = [["1", []]]


@pytest.mark.parametrize(
    ("given", "claim"),
    [
        ("", "show(x**2 + y**2 >= 2 * x * y)"),
        ("", "show(a / b + b / a >= 2)"),
        ("", "show(sqrt(a) * sqrt(b) <= (a + b) / 2)"),
        ("", "show(abs(x + y) <= abs(x) + abs(y))"),
        ("", "show(a * b != 0)"),
        ("x != 0", "show(1 / x**2 > 0)"),
        ("x >= 0, x <= 0", "show(x == 0)"),
        ("", "lasts([(r, v), (v, g)], always=[], never_falls=[v >= w])"),
        ("", "happens(r >= far, [(r, v)], counts_down=far - r, by=w, throughout=[v >= w])"),
        ("", "repeats([(x, x + 2 * y + 1), (y, y + 1)], [(x, 0), (y, 0)], keeps=[x == y**2])"),
        ("", "repeats([(x, x / 2 + y)], [(x, 0)], keeps=[x <= 1], each=[2 * y <= 1])"),
    ],
)
def test_takes_what_the_prover_finds(given: str, claim: str) -> None:
    assert not certificates.check(one(claim, given)).problems


def test_there_is_a_start_shown_by_a_witness() -> None:
    data = written("""
        @theorem
        def it():
            return there_is(x > 2)
        """)
    assert not certificates.check(data).problems
    [statement] = [one for one in data["statements"] if one["rule"] == "there_is"]
    statement["witness"][0][1] = "1"
    assert "witness does not meet the claim" in why(data)


def test_there_is_a_start_shown_by_a_formula_of_another_unknown() -> None:
    data = written("""
        @theorem(example=[x == 1])
        def it():
            with given(x > 0):
                return there_is(y > 0, witness=[(y, x)])
        """)
    assert not certificates.check(data).problems
    [statement] = [one for one in data["statements"] if one["rule"] == "there_is_by"]
    [[_, formula]] = statement["terms"]
    formula[0][0] = "-1"
    assert why(data)


def test_witness_terms_can_bind_multiple_quantities_in_declared_ranges() -> None:
    data = written("""
        short = unknown("short", "m", between=(quantity("1 m"), quantity("2 m")))
        long = unknown("long", "m", above=quantity("2 m"), below=quantity("5 m"))

        @theorem
        def it():
            with given(r >= quantity("1 m"), r <= quantity("2 m")):
                return there_is(long > short, witness=[(long, r + quantity("2 m")), (short, r)])
        """)
    assert not certificates.check(data).problems


def test_replay_checks_the_declared_bounds_of_a_witness_in_the_givens() -> None:
    data = written("""
        @theorem
        def it():
            with given(x == 1):
                return there_is(y > 0, witness=[(x, 1), (y, 1)])
        """)
    assert not certificates.check(data).problems
    [statement] = [one for one in data["statements"] if one["rule"] == "there_is_by"]
    [atom] = [one for one in statement["atoms"] if one["name"] == "x"]
    atom["below"] = "1"
    assert "the witness is outside a declared bound" in why(data)


@pytest.mark.parametrize(
    ("givens", "goal", "witness"),
    [
        ("x > 0", "y > 0", "[(y, x - 1)]"),
        ("x > 0, y > x", "y > 0", "[(y, x)]"),
        ("x < 0", "a < 1", "[(a, x)]"),
    ],
)
def test_a_formula_witness_must_meet_the_claim_givens_and_bounds(
    givens: str, goal: str, witness: str
) -> None:
    result = check(
        HEAD
        + f"""
@theorem
def it():
    with given({givens}):
        return there_is({goal}, witness={witness})
"""
    )
    assert not result.ok
    assert "witness" in result.problems[0].message


def test_explicit_refutation_writes_without_searching_for_another_point() -> None:
    data = written("""
        @theorem(example=[x == 1234567])
        def open_goal():
            with stated("x is positive"):
                with given(x**2 == 1234567**2, example=[x == 1234567]):
                    return show(x > 0)

        @theorem
        def refutation():
            return refutes(open_goal, witness=[(x, -1234567)])
        """)
    assert not certificates.check(data).problems


def test_a_point_witness_cannot_be_used_as_a_universal_fact() -> None:
    data = written("""
        @theorem
        def positive_example():
            return there_is(x > 0)
        """)
    data["statements"].append(
        {
            "rule": "numbers",
            "atoms": [{"name": "x"}],
            "always": [[">", X]],
            "proofs": [[["use", 0, 0, [X], [], []]]],
        }
    )
    data["theorems"].append({"name": "all_numbers_are_positive", "file": "", "shows": [1]})
    assert "only a claim about every number or a checked row or start" in why(data)


def test_an_induction_import_uses_the_start_instead_of_an_arbitrary_state() -> None:
    data = one("repeats([(x, x + 1)], [(x, 0)], keeps=[x >= 0])")
    data["statements"].append(
        {
            "rule": "numbers",
            "atoms": [{"name": "x"}],
            "always": [[">=", []]],
            "construction": [["always", 0, [["number", "0"]]]],
            "proofs": [[["use", 0, 0, [X], [], []]]],
        }
    )
    data["theorems"].append({"name": "the_initial_state", "file": "", "shows": [1]})
    assert not certificates.check(data).problems
    data["statements"][1]["always"] = [[">=", X]]
    assert "a proof shows something else" in why(data)


def test_a_row_import_requires_both_the_row_and_size_facts() -> None:
    data = one("for_each_n(x, y >= 1, each=[y >= x], large=[x >= 1])")
    data["statements"].append(
        {
            "rule": "numbers",
            "atoms": [],
            "always": [[">=", []]],
            "construction": [["always", 0, [["number", "0"]]]],
            "proofs": [[["sum", ">=", [], []], ["use", 0, 0, [ONE, ONE], [0, 0], []]]],
        }
    )
    data["theorems"].append({"name": "one_row_member", "file": "", "shows": [1]})
    assert not certificates.check(data).problems
    data["statements"][1]["proofs"][0][-1][4] = [0]
    assert "each claim that is needed has to be shown" in why(data)


def test_a_false_point_cannot_refute_an_existential_claim() -> None:
    result = check(
        HEAD
        + """
@theorem
def positive_example():
    return there_is(x > 0)

@theorem
def it_is_impossible():
    return refutes(positive_example)
"""
    )
    assert "refutes takes a theorem with one claim about every number" in result.problems[0].message


def test_a_refutation_is_checked_at_its_witness() -> None:
    data = written("""
        @theorem(example=[x == 1])
        def open_goal():
            with stated("x is at least one"):
                with given(x > 0):
                    return show(x >= 1)

        @theorem
        def refutation():
            return refutes(open_goal)
        """)
    checked = certificates.check(data)
    assert not checked.problems
    assert [name for name, _ in checked.theorems] == ["refutation"]
    [statement] = [one for one in data["statements"] if one["rule"] == "refutes"]
    statement["witness"][0][1] = "2"
    assert "witness does not meet the claim" in why(data)
    statement["witness"][0][1] = "1/2"
    statement["of"] = 1
    assert "refutation names an earlier statement" in why(data)


def test_a_refutation_can_exhibit_its_exact_witness() -> None:
    data = written("""
        @theorem(example=[x == 1, y == 1])
        def open_goal():
            with stated("x and y add up to at least two"):
                with given(x > 0, y > 0):
                    return show(x + y >= 2)

        @theorem
        def refutation():
            return refutes(open_goal, witness=[(x, 1 / 7), (y, 1 / 11)])
        """)
    assert not certificates.check(data).problems
    [statement] = [one for one in data["statements"] if one["rule"] == "refutes"]
    assert {value for _, value in statement["witness"]} == {"1/7", "1/11"}


def test_a_refutation_cannot_exhibit_a_point_outside_the_declared_range() -> None:
    result = check(
        HEAD
        + """
bounded = unknown("bounded", below=2)

@theorem(example=[bounded == 1])
def open_goal():
    with stated("bounded is less than one and a half"):
        return show(bounded < 3 / 2)

@theorem
def refutation():
    return refutes(open_goal, witness=[(bounded, 2)])
"""
    )
    [problem] = result.problems
    assert "the witness is outside a declared bound" in problem.message


def test_what_a_formula_is_divided_by_is_not_shown_with_that_formula() -> None:
    """That s > 0 comes from its parts, and not from the energy, which is divided by s."""
    data = written("""
        h, u, f = unknown("h", "m"), unknown("u", "m/s"), unknown("f", "m", above=0)
        k, e = unknown("k", "m^3 s^-2", above=0), unknown("e", "m^2 s^-2")
        q = unknown("q", "m s^-2")
        s = sqrt(f**2 / 4 + h**2)

        @theorem
        def it_keeps_going():
            with given(e >= 0):
                return lasts(
                    [(h, u), (u, q)],
                    always=[u > 0],
                    never_falls=[u**2 / 2 - k / s - e >= 0],
                    throughout=[q * s**3 >= -k * h],
                )
        """)
    assert not certificates.check(data).problems


GROWS = """
happens(x >= a, [(x, b * x)], counts_down=1 / x, by=b / a, throughout=[x > 0])
""".strip()
"""What grows in proportion to itself gets to a, however small it was: 1 / x falls by b / a."""


def test_what_counts_down_may_divide_by_what_changes() -> None:
    """That `by` is above zero is about fixed numbers, and has no reason to say that 1 / x is."""
    assert not certificates.check(one(GROWS, "x > 0")).problems


def test_what_counts_down_needs_a_value_until_the_goal_is_met() -> None:
    """A square is not below zero, if it has a value. Nothing here says that 1 / x has one."""
    data = one(GROWS.replace("1 / x", "1 / x**2").replace("b / a", "2 * b / a**2"), "x > 0")
    assert not certificates.check(data).problems
    [statement] = data["statements"]
    count, _ = statement["counts"]
    [[_, [[inverse, power]]]] = count
    assert power == 2
    statement["proofs"][1] = [["sum", ">=", count, [["1", [], [[["1", [[inverse, 1]]]]]]]]]
    assert "it uses what may have no value" in why(data)


def test_what_each_step_is_given_may_have_roots_of_its_own() -> None:
    claim = "repeats([(x, x / 2 + y)], [(x, 0)], keeps=[x <= 1], each=[2 * y <= 1, sqrt(a) > y])"
    assert not certificates.check(one(claim)).problems


def test_steps_have_to_start_from_numbers() -> None:
    """Here y starts at the root of a number, which no step of the proof is about."""

    def starts_at_the_root_of(number: str) -> dict[str, Any]:
        y, root = [["1", [[1, 1]]]], [["1", [[2, 1]]]]
        return by_hand(
            "repeats",
            atoms=[{"name": "x"}, {"name": "y"}, {"root": [[number, []]]}],
            always=[[">=", X]],
            first=[[0, []], [1, root]],
            after=[[0, X], [1, y]],
            new=[],
            proofs=[
                {
                    "into": [[], None, None],
                    "steps": [
                        ["sum", ">=", [[number, []]], [[number, [], []]]],
                        ["exists", 2, 0],
                        ["sum", ">=", [], []],
                    ],
                },
                {"into": [X, None, None], "steps": [["given", ">=", X, True]]},
            ],
        )

    assert not certificates.check(starts_at_the_root_of("2")).problems
    assert "a part may be below zero" in why(starts_at_the_root_of("-1"))
    silent = starts_at_the_root_of("-1")
    del silent["statements"][0]["proofs"][0]["steps"][:2]
    assert "a formula may have no value" in why(silent)


@pytest.mark.parametrize("part", ["new", "first"])
def test_steps_are_only_of_unknowns_that_are_there(part: str) -> None:
    data = one("repeats([(x, x / 2 + y)], [(x, 0)], keeps=[x <= 1], each=[2 * y <= 1])")
    [statement] = data["statements"]
    if part == "new":
        statement["new"].append(99)
    else:
        statement["first"].append([99, []])
        statement["after"].append([99, []])
    assert "there is no such unknown" in why(data)


JOINED = """
@theorem
def stays_fast():
    return lasts([(r, v), (v, g)], always=[], never_falls=[v >= w])

@theorem
def gets_there():
    return happens(r >= far, [(r, v)], counts_down=far - r, by=w, throughout=[v >= w])

@theorem
def whole():
    return joined(
        [stays_fast, gets_there], [(r, v), (v, g)], once=[r >= far], always=[v >= w], start=[v >= w]
    )
"""


def test_says_what_was_shown_from_what_was_checked() -> None:
    assert words(certificates.check(written(JOINED, theorem="whole"))) == [
        "r changes at the rate v",
        "v changes at the rate g",
        "g, w, far never change",
        "given: g > 0 and w > 0",
        "at first: v - w >= 0",
        "so, at the start or later, unless the motion ends first: r - far >= 0",
        "so, from that moment on: v - w >= 0",
    ]


@pytest.mark.parametrize(
    ("body", "shown"),
    [
        ("return a * b / (a + b) < a", ["given: a > 0 and b > 0", "so: a**2 * (1 / (a + b)) > 0"]),
        ("return not x**2 < 0", ["so: x**2 >= 0"]),
    ],
)
def test_a_claim_without_show_is_written_down_too(body: str, shown: list[str]) -> None:
    data = written(f"""
        @theorem
        def it():
            {body}
        """)
    assert words(certificates.check(data)) == shown


@pytest.mark.parametrize(
    ("given", "body", "shown"),
    [
        ("x > 0", "show(x * sqrt(x) ** 2 > 0)", ["given: x > 0", "so: x * sqrt(x)**2 > 0"]),
        ("x > 1", "show(log(x) > 0)", ["given: x - 1 > 0", "so: log(x) > 0"]),
        ("x > 1", "show(x ** log(x) > 0)", ["given: x - 1 > 0", "so: exp(log(x)**2) > 0"]),
        ("x > 0", "show(x + 1 > 0, using=[sqrt(x) >= 0])", ["given: x > 0", "so: x + 1 > 0"]),
    ],
)
def test_what_totum_asks_itself_is_not_said_to_be_shown(
    given: str, body: str, shown: list[str]
) -> None:
    """A root or a log has to have a value. That is a step, and not what the theorem says."""
    data = written(f"""
        @theorem
        def it():
            with given({given}):
                return {body}
        """)
    assert words(certificates.check(data)) == shown


def test_one_statement_has_one_text_with_or_without_a_root_in_its_proof() -> None:
    def text(step: str) -> list[str]:
        return words(
            certificates.check(
                written(f"""
                    @theorem
                    def it():
                        with given(x > 0):
                            {step}
                            return show(x + 1 > 0)
                    """)
            )
        )

    assert text("root = sqrt(x)") == text("pass") == ["given: x > 0", "so: x + 1 > 0"]


def test_what_a_program_asks_is_still_written_down() -> None:
    data = written("""
        @theorem
        def it():
            with given(x > 0):
                assert x + 2 > 0
                return show(x + 1 > 0)
        """)
    checked = certificates.check(data)
    assert not checked.problems
    assert checked.theorems == [
        ("it", [["given: x > 0", "so: x + 2 > 0"], ["given: x > 0", "so: x + 1 > 0"]])
    ]


def test_what_is_so_at_once_is_not_said_to_take_time() -> None:
    data = one("joined([], [(r, v)], start=[r >= far + 1 * R], once=[r >= far])")
    assert words(certificates.check(data))[-1] == "so, at that moment too: r - far >= 0"
    data["statements"][0]["at_once"] = False
    assert "it has to say what it waits for" in why(data)


def test_what_is_only_so_at_once_is_not_taken_for_lasting() -> None:
    """A theorem on numbers cannot have a goal, which would be printed and was never shown."""
    data = one("show(x**2 >= 0)")
    data["statements"][0]["goal"] = [[">", X]]
    assert "not about a motion" in why(data)


def test_catches_a_bound_that_a_join_does_not_ask_for(monkeypatch: pytest.MonkeyPatch) -> None:
    """The prover once lost the bound p > 0 here, and took it that x stays up as it falls."""
    monkeypatch.setattr(joins, "_check_formulas", lambda *_, **__: {})
    data = written("""
        p, down = unknown("p", "m/s", above=0), quantity("-1 m/s")

        @theorem
        def it_grows():
            with given(v > p):
                return lasts([(r, v)], always=[], never_falls=[r >= far])

        @theorem
        def falls():
            there = it_grows.where([(v, down), (p, 2 * down)])
            return joined([there], [(r, down)], always=[r >= far], start=[r >= far])
        """)
    assert why(data) == "falls: a claim that is needed is missing"


def test_says_what_steps_do() -> None:
    data = one("repeats([(x, x / 2 + y)], [(x, 0)], keeps=[x <= 1], each=[2 * y <= 1], new=[y])")
    assert words(certificates.check(data)) == [
        "x starts at 0, and each step makes it (1/2) * x + y",
        "each step has another y",
        "at every step: -2 * y + 1 >= 0",
        "so, after any number of steps: -x + 1 >= 0",
    ]


def test_a_theorem_comes_with_those_it_is_built_from() -> None:
    data = written(JOINED, theorem="whole")
    assert [each["rule"] for each in data["statements"]] == ["lasts", "happens", "joined"]
    data["statements"][0]["always"][0][1][0][0] = "2"
    assert certificates.check(data).problems


# --- Files that say more than was shown. ---


def change_claim(one: dict[str, Any]) -> None:
    one["always"][0][1].append(["-1", []])


def change_rate(one: dict[str, Any]) -> None:
    one["rates"][-1][1][0][0] = "-1"


def forget_start(one: dict[str, Any]) -> None:
    one["start"].clear()


def forget_given(one: dict[str, Any]) -> None:
    one["atoms"] = [{"name": atom["name"]} for atom in one["atoms"]]


def forget_fixed(one: dict[str, Any]) -> None:
    one["fixed"].clear()


def forget_proof(one: dict[str, Any]) -> None:
    one["proofs"].clear()


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (change_claim, "it has to be so at first"),
        (change_rate, "a proof"),
        (forget_start, "it has to be so at first"),
        (forget_given, "an unknown has no bound"),
        (forget_fixed, "an unknown has no rate, and is not said to be fixed"),
        (forget_proof, "each claim needs a proof"),
    ],
)
def test_refuses_another_statement_with_the_same_proof(
    change: Callable[[dict[str, Any]], None], message: str
) -> None:
    data = one("lasts([(r, v), (v, g)], always=[], never_falls=[v >= w])")
    assert not certificates.check(data).problems
    change(data["statements"][0])
    assert message in why(data)


# --- By cases. ---

FOURTH = """
@theorem
def it():
    claim = x**3 * x >= 0
    if x >= 0:
        return show(claim)
    return show(claim)
"""


def test_a_claim_shown_on_both_sides_is_written_without_either() -> None:
    data = written(FOURTH)
    assert [each["rule"] for each in data["statements"]] == ["numbers", "numbers", "cases"]
    checked = certificates.check(data)
    assert not checked.problems
    [(_, shown)] = checked.theorems
    assert shown == [
        ["given: x >= 0", "so: x**4 >= 0"],
        ["given: -x > 0", "so: x**4 >= 0"],
        ["so: x**4 >= 0"],
    ]


def test_two_sides_that_are_not_every_case_are_refused() -> None:
    data = written(FOURTH)
    cases = data["statements"][2]
    assert cases["on"] == [">=", X]
    cases["on"] = [">", X]  # Then nothing is said of x = 0.
    assert why(data) == "it: a proof assumes what it may not"


def test_a_side_is_taken_only_where_it_has_a_value() -> None:
    over_x = [["1", [[1, 1]]]]
    data = by_hand(
        "cases",
        atoms=[{"name": "x"}, {"inverse": X}],
        always=[[">=", X_SQUARED]],
        on=[">", over_x],
        proofs=[
            [["given", ">", over_x, False], ["sum", ">=", X_SQUARED, [["1", [], [X]]]]],
            [["sum", ">=", X_SQUARED, [["1", [], [X]]]]],
        ],
    )
    assert why(data) == "it: what is given may have no value"
    data["statements"][0]["proofs"][0].pop(0)
    assert not certificates.check(data).problems


def change_the_result_and_its_construction(cases: dict[str, Any]) -> None:
    """Change the polynomial consistently with its construction while keeping the old proof."""
    cases["always"][0][1].append(["-1", []])
    [_, _, operations] = next(
        entry for entry in cases["construction"] if entry[:2] == ["always", 0]
    )
    last = len(operations) - 1
    operations.extend([["number", "-1"], ["+", last, last + 1]])


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (lambda cases: cases["proofs"].pop(), "one claim is shown on two sides"),
        (lambda cases: cases["proofs"].reverse(), "a proof assumes what it may not"),
        (lambda cases: cases["always"].append(cases["always"][0]), "one claim is shown on two"),
        (lambda cases: cases.update(rates=[[0, ONE]]), "is not about a motion"),
        (lambda cases: cases.update(on=["<", X]), "a claim is of no known kind"),
        (change_the_result_and_its_construction, "a proof shows something else"),
    ],
)
def test_refuses_another_statement_by_the_same_cases(
    change: Callable[[dict[str, Any]], None], message: str
) -> None:
    data = written(FOURTH)
    change(data["statements"][2])
    assert message in why(data)


def test_a_side_of_an_equation_is_that_it_is_not_one() -> None:
    data = written(
        """
        @theorem
        def it():
            claim = x * abs(x) * x >= 0
            if x == 0:
                return show(claim)
            return show(claim)
        """
    )
    assert data["statements"][-1]["rule"] == "cases"
    assert data["statements"][-1]["on"][0] == "=="
    assert not certificates.check(data).problems


def test_refuses_a_proof_that_takes_its_claim_for_true() -> None:
    data = by_hand(atoms=[{"name": "x"}], always=[[">", X]], proofs=[[["given", ">", X, True]]])
    assert why(data) == "it: a proof assumes what it may not"
    data["statements"][0]["given"] = [[">", X]]
    data["statements"][0]["construction"].append(["given", 0, [["atom", 0]]])
    data["statements"][0]["witness"] = [[0, "1"]]
    assert not certificates.check(data).problems


def test_checker_refuses_a_theorem_whose_givens_contradict_each_other() -> None:
    data = one("show(x > 0)", "x > 0")
    statement = data["statements"][0]
    statement["given"] = [[">", X], [">=", [["-1", [[0, 1]]]]]]
    assert why(data) == "it: the witness does not meet every given"


def test_checker_refuses_a_witness_that_misses_one_given() -> None:
    data = one("show(x > 0)", "x > 0")
    data["statements"][0]["witness"] = [[0, "-1"]]
    assert why(data) == "it: the witness does not meet every given"


def test_checker_refuses_a_witness_below_the_unknowns_bound() -> None:
    data = one("show(x > 0)", "x > 0")
    statement = data["statements"][0]
    statement["atoms"][0]["above"] = "2"
    statement["witness"] = [[0, "1"]]
    assert "below the declared bound" in why(data)


def test_writes_the_exact_instance_supplied_with_the_givens() -> None:
    data = one("show(x > 0)", "x > 0, example=[x == 17]")
    assert data["statements"][0]["witness"] == [[0, "17"]]
    assert not certificates.check(data).problems


def test_refuses_a_simplification_that_changes_the_constructed_polynomial() -> None:
    data = one("show((x - x) == 0)")
    [statement] = data["statements"]
    [construction] = statement["construction"]
    word, index, operations = construction
    assert (word, index) == ("always", 0)
    assert any(operation[0] == "atom" for operation in operations)
    assert not certificates.check(data).problems
    # Leave the normalized claim and its proof untouched. Change only what was built.
    operations[-1] = ["number", "1"]
    assert "construction does not match the written polynomial" in why(data)


@pytest.mark.parametrize("remove_field", [False, True])
def test_refuses_missing_construction_records(remove_field: bool) -> None:
    data = one("show((x - x) == 0)", "y > 0")
    [statement] = data["statements"]
    assert not certificates.check(data).problems
    if remove_field:
        del statement["construction"]
    else:
        statement["construction"] = [row for row in statement["construction"] if row[0] != "always"]
    assert "a claim is missing its construction" in why(data)


def test_refuses_a_different_claim_even_with_a_valid_proof() -> None:
    data = one("show(x - x >= 0)")
    [statement] = data["statements"]
    other = one("show(x - x + 1 >= 0)")
    assert not certificates.check(other).problems
    [replacement] = other["statements"]
    for field in ("always", "proofs"):
        statement[field] = replacement[field]
    assert "construction does not match the written polynomial" in why(data)


def test_checks_a_reciprocal_of_a_declared_positive_unknown() -> None:
    data = one("show(a / a == 1)")
    [statement] = data["statements"]
    assert not certificates.check(data).problems
    [record] = statement["construction"]
    operations = record[2]
    assert any(step[0] == "inv" and len(step) == 3 for step in operations)

    # The source formula cancels its denominator, but its construction keeps the reciprocal
    # and the certificate's declared x > 0 guard. A weaker bound cannot justify that cancellation.
    statement["atoms"][0]["above"] = "-1"
    assert "declared positive unknown" in why(data)


@pytest.mark.parametrize("claim", ["show(1 / (a + 1) > 0)", "show(1 / (1 / a) == a)"])
def test_does_not_record_a_reciprocal_of_a_compound_divisor(claim: str) -> None:
    data = one(claim)
    [statement] = data["statements"]
    assert statement["construction"] == [["always", 0, [["normalized", statement["always"][0][1]]]]]
    assert not certificates.check(data).problems


def test_replays_a_substituted_reciprocal_in_a_law_range() -> None:
    data = written("""
        def positive(value):
            '''The value is positive.'''
            return value > 0

        @law(when=positive, over=(x,), source="A positive number has a positive square")
        def positive_square(value):
            '''The square is positive.'''
            return value**2 > 0

        @theorem
        def it():
            '''A positive reciprocal has a positive square.'''
            return show(positive_square(1 / (a + 1)))
        """)
    assert not certificates.check(data).problems


def test_does_not_infer_a_reciprocal_guard_from_a_premise() -> None:
    data = one("show(x / x == 1)", "x > 0")
    statement = data["statements"][0]
    assert all(
        not any(step[0] == "inv" and len(step) == 3 for step in record[2])
        for record in statement.get("construction", [])
    )


def test_refuses_changed_arithmetic_in_a_motion_claim() -> None:
    data = written(
        HEAD
        + """
@theorem
def it():
    return lasts([(x, 1)], always=[], never_falls=[x + x**0 >= 1])
"""
    )
    [statement] = data["statements"]
    assert not certificates.check(data).problems
    _, _, operations = next(record for record in statement["construction"] if record[0] == "always")
    assert any(step[0] == "^" and step[2] == 0 for step in operations)
    operations[-1] = ["number", "1"]
    assert "construction does not match the written polynomial" in why(data)


@pytest.mark.parametrize(
    ("claim", "operation"),
    [
        ("show(cross(vector(0, x, 0), vector(0, 0, 1))[0] == x)", "cross"),
        ("show(det(matrix([x, 2], [3, 4])) == 4 * x - 6)", "det"),
    ],
)
def test_refuses_a_changed_vector_operation(claim: str, operation: str) -> None:
    data = one(claim)
    [statement] = data["statements"]
    [record] = statement["construction"]
    [step] = [step for step in record[2] if step[0] == operation]
    assert not certificates.check(data).problems
    if operation == "cross":
        step[1] = 1
    else:
        step[1].reverse()
    assert "construction does not match the written polynomial" in why(data)


@pytest.mark.parametrize(
    ("claim", "operation", "substitute"),
    [
        ("show(x / (x - x + 2) == x / 2)", "inv", "4"),
        ("show(sqrt(x - x + 4) == 2)", "sqrt", "9"),
    ],
)
def test_refuses_a_changed_exact_function_operand(
    claim: str, operation: str, substitute: str
) -> None:
    data = one(claim)
    [statement] = data["statements"]
    [record] = statement["construction"]
    steps = record[2]
    step = next(step for step in steps if step[0] == operation)
    assert not certificates.check(data).problems
    steps[step[1]] = ["number", substitute]
    assert "construction does not match the written polynomial" in why(data)


@pytest.mark.parametrize(
    ("claim", "kind"),
    [
        ("show(sin(2 * x) == 2 * sin(x) * cos(x))", "sin"),
        ("show(cos(x + y) == cos(x) * cos(y) - sin(x) * sin(y))", "cos"),
        ("show(sin(x - x + pi_angle / 2) == 1)", "sin"),
        ("show(sin(x + 2 * pi_angle * integer('k')) == sin(x))", "sin"),
        ("show(cos(-(x * y + 1)) == cos(x * y + 1))", "cos"),
        ("show(cos(100 * x) == cos(-100 * x))", "cos"),
        ("show(sin(sin(x)) == -sin(-sin(x)))", "sin"),
    ],
)
def test_refuses_a_changed_wave_argument(claim: str, kind: str) -> None:
    data = one(claim)
    [statement] = data["statements"]
    assert not certificates.check(data).problems
    [record] = statement["construction"]
    steps = record[2]
    step = next(step for step in steps if step[:2] == ["wave", kind])
    steps[step[2]] = ["number", "17"]
    assert "construction does not match the wave argument" in why(data)


@pytest.mark.parametrize("angle", ["a / a + x", "1 / a + x", "a / a - a / a"])
def test_replays_waves_of_guarded_reciprocals(angle: str) -> None:
    data = one(f"show(sin({angle})**2 <= 1)")
    assert not certificates.check(data).problems
    [statement] = data["statements"]
    [record] = statement["construction"]
    assert any(step[0] == "wave" for step in record[2])


@pytest.mark.parametrize(
    "claim",
    [
        "show(sqrt(x - x) == 0)",
        "show(sqrt(sqrt(a)**4) == a)",
        "show(exp(sqrt(a)**2) == exp(a))",
        "show(log(sqrt(a)**2) == log(a))",
        "show(exp(a / a - 1) == 1)",
        "show(log(a / a) == 0)",
    ],
)
def test_replays_arguments_that_simplify_before_folding(claim: str) -> None:
    assert not certificates.check(one(claim)).problems


@pytest.mark.parametrize("argument", ["x + 1", "x - x"])
def test_refuses_a_changed_exponential_construction(argument: str) -> None:
    data = one(f"show(exp({argument}) >= 0)")
    [statement] = data["statements"]
    [record] = statement["construction"]
    steps = record[2]
    step = next(step for step in steps if step[0] == "exp")
    assert not certificates.check(data).problems
    steps[step[1]] = ["number", "2"]
    assert "construction does not match the exponential argument" in why(data)


@pytest.mark.parametrize(
    ("expression", "kind", "expected", "missing_domain"),
    [
        (
            "sqrt(x + 1) >= 1",
            "sqrt",
            "construction does not match the square root argument",
            "uses what may have no value",
        ),
        (
            "log(x + 1) <= x",
            "log",
            "construction does not match the logarithm argument",
            "an atom may have no value",
        ),
    ],
)
def test_refuses_a_changed_symbolic_partial_function_argument(
    expression: str, kind: str, expected: str, missing_domain: str
) -> None:
    """Replay a root or log argument without taking away its separate existence proof."""
    data = one(f"show({expression})", "x > 0")
    [statement] = data["statements"]
    assert not certificates.check(data).problems
    [record] = [one for one in statement["construction"] if one[0] == "always"]
    operation = next(step for step in record[2] if step[0] == kind)
    assert any(step[0] == "exists" for proof in statement["proofs"] for step in proof)
    assert operation[1] != 0

    without_domain_proof = copy.deepcopy(data)
    [without_statement] = without_domain_proof["statements"]
    [partial_atom] = [
        number
        for number, atom in enumerate(without_statement["atoms"])
        if ("root" if kind == "sqrt" else "log") in atom
    ]
    for proof in without_statement["proofs"]:
        proof[:] = [step for step in proof if not (step[0] == "exists" and step[1] == partial_atom)]
    assert missing_domain in why(without_domain_proof)

    operation[1] = 0

    assert expected in why(data)


def test_verifies_a_rational_root_in_a_given_from_the_witness() -> None:
    data = written(
        HEAD
        + """
@theorem
def it():
    with given(x >= 0):
        with given(sqrt(x) == 2, example=[x == 4]):
            return show(sqrt(x) >= 2)
"""
    )
    [statement] = data["statements"]
    assert statement["witness"] == [[0, "4"]]
    assert not certificates.check(data).problems
    statement["witness"] = [[0, "9"]]
    assert "the witness does not meet every given" in why(data)


def test_verifies_an_irrational_root_inequality_from_an_exact_witness() -> None:
    data = written(
        HEAD
        + """
@theorem
def it():
    with given(x >= 0):
        with given(sqrt(x) > 1, example=[x == 2]):
            return show(sqrt(x) > 1)
"""
    )
    [statement] = data["statements"]
    assert statement["witness"] == [[0, "2"]]
    assert not certificates.check(data).problems
    statement["witness"] = [[0, "1/2"]]
    assert "the witness does not meet every given" in why(data)


@pytest.mark.parametrize(
    ("goal", "steps", "message"),
    [
        # x^2 is not above zero for x = 0, and x is not a sum of squares.
        ([">", X_SQUARED], [["sum", ">", X_SQUARED, [["1", [], [X]]]]], "may add up to zero"),
        ([">=", X], [["sum", ">=", X, [["1", [], [X]]]]], "do not add up to the goal"),
        ([">=", MINUS_X], [["sum", ">=", [["-1", [[0, 2]]]], [["-1", [], [X]]]]], "below zero"),
        ([">=", X], [["absurd", ">=", X, [["1", [-1], []]]]], "do not add up to 0 > 0"),
        (["!=", X], [["absurd", "!=", X, [["1", [-1], []]]]], "only > and >="),
        ([">=", X], [["sum", ">=", X, [["1", [0], []]]]], "there is no such fact"),
        ([">", X], [["above", 0]], "an unknown has no bound"),
        ([">", X], [["trust", "me"]], "unknown: 'trust'"),
        ([">", X], [["let_exist", [0]]], "unknown: 'let_exist'"),
        ([">", X], [], "a proof has no steps"),
        ([">=", X], [["sum", ">=", X_SQUARED, [["1", [], [X]]]]], "a proof shows something else"),
        ([">", X], [["use", 0, 0, [X], [], []]], "no such statement yet"),
        ([">", X], [["moving"], ["sum", ">", ONE, [["1", [], []]]]], "nothing moves here"),
        ([">=", X], [["sum", ">=", [[0.5, [[0, 1]]]], []]], "a number is inexact"),
        ([">=", X], [["sum", ">=", [["1", [[1, 1]]]], []]], "used before it is defined"),
        ([">=", X], [["sum", ">=", [["1", [[0, -1]]]], []]], "not a whole number above zero"),
        ([">", X], [["given", ">", X]], "a step given takes 3 parts after its word, not 2"),
        ([">", X], [["sum", ">", X, [], 0]], "a step sum takes 3 parts after its word, not 4"),
        ([">", X], [["moving", 0]], "a step moving takes no parts after its word, not 1"),
        ([">", X], [["exists", 0]], "a step exists takes 2 parts after its word, not 1"),
        ([">", X], [["integral"]], "a step integral takes from 1 to 3 parts after its word, not 0"),
        ([">", X], [["window", 0]], "a step window takes 2 parts or more after its word, not 1"),
    ],
)
def test_refuses_steps_that_do_not_follow(goal: Any, steps: Any, message: str) -> None:
    data = by_hand(atoms=[{"name": "x"}], always=[goal], proofs=[steps])
    assert message in why(data)


def test_one_over_something_needs_a_reason_to_have_a_value() -> None:
    """x / x is 1, but not for x = 0."""
    steps: list[Any] = [["sum", "==", [["1", [[0, 1], [1, 1]]], ["-1", []]], []]]
    atoms = [{"name": "x"}, {"inverse": X}]
    goal = ["==", [["1", [[0, 1], [1, 1]]], ["-1", []]]]
    data = by_hand(atoms=atoms, always=[goal], proofs=[steps])
    assert "it uses what may have no value" in why(data)
    above = [{"name": "x", "above": "0"}, {"inverse": X}]
    data = by_hand(atoms=above, always=[goal], proofs=[[["above", 0], ["exists", 1, 0], *steps]])
    assert not certificates.check(data).problems


def test_a_root_is_the_one_that_is_not_below_zero() -> None:
    """Putting x in for sqrt(x^2) gives |x| = x, which is false for x = -1."""
    root = [["1", [[1, 1]]]]
    square = [["sum", ">=", X_SQUARED, [["1", [], [X]]]], ["exists", 1, 0]]
    first = {
        "rule": "numbers",
        "atoms": [{"name": "x"}, {"root": X_SQUARED}],
        "always": [[">=", root]],
        "proofs": [square],
    }
    use = ["use", 0, 0, [X, [X, 0]], [], []]
    second = {
        "rule": "numbers",
        "atoms": [{"name": "x"}],
        "always": [[">=", X]],
        "proofs": [[["sum", ">=", X_SQUARED, [["1", [], [X]]]], use]],
    }
    theorems = [{"name": "it", "file": "", "shows": [1]}]
    data = {"format": 2, "theorems": theorems, "statements": [first, second]}
    add_normalized_construction(data)
    assert why(data) == "it: a root may be below zero"


def test_an_exists_step_gives_no_value_to_a_wave() -> None:
    """sin(u) is not nonzero for u > 0: it is 0 at pi. `exists` is for roots and inverses only."""
    sine = [["1", [[1, 1]]]]
    data = by_hand(
        atoms=[{"name": "u"}, {"sin": X}],
        always=[["!=", sine]],
        proofs=[[["given", ">", X, True], ["exists", 1, 0]]],
    )
    assert why(data) == "it: that does not give it a value"


def test_refuses_a_tube_with_a_power_of_time_above_the_one_declared() -> None:
    """`most` gives the highest power of time, so a tube that has a higher one is refused first."""
    data = written(
        """
x, v = unknown("x"), unknown("v")

@theorem
def it():
    return reaches(
        [(x, v), (v, -x)], start=[x == 1, v == 0], goal=[x == 0, v < -exact("0.99")], within=2
    )
"""
    )
    assert not certificates.check(data).problems
    # The second term of the first tube, which is a power of time, made far too high.
    data["statements"][0]["steps"][0]["tubes"][0][0][1][0][0] = 10**9
    assert why(data) == "it: a time power is above the declared order"


def test_refuses_what_it_cannot_read() -> None:
    assert "another format" in why({"format": 1, "theorems": [], "statements": []})
    assert "cannot be read" in why({})
    assert "there is no rule 'trust'" in why(by_hand("trust", atoms=[]))
    assert "cannot be read" in why({**by_hand(), "statements": [{"rule": "numbers"}]})
    assert "shows nothing" in why(
        add_normalized_construction(
            {"format": 2, "theorems": [{"name": "it", "shows": []}], "statements": []}
        )
    )
    twice = by_hand(atoms=[{"name": "x"}, {"name": "x"}], always=[], proofs=[])
    assert "two unknowns have the same name" in why(twice)


def test_a_goal_taken_from_another_theorem_needs_a_value_here() -> None:
    """Wherever sqrt(-1) has a value, its square plus 1 is 0. It has none, so nothing is shown."""
    root, plain = [["1", [[1, 2]]], ["1", []]], [[">=", []]]
    zero = {
        "rule": "joined",
        "atoms": [{"name": "x"}],
        "rates": [[0, ONE]],
        "goal": plain,
        "at_once": True,
        "links": [],
        "proofs": [[["sum", ">=", [], []]]],
    }
    link = {
        "statement": 0,
        "into": [X],
        "changes": [],
        "given": [],
        "throughout": [],
        "start": [],
        "bounds": [],
        "fits": [],
        "begins": [],
        "always": [],
        "goal": [[">=", root]],
    }
    built = {
        "rule": "joined",
        "atoms": [{"name": "x"}, {"root": [["-1", []]]}],
        "rates": [[0, ONE]],
        "goal": [[">=", root]],
        "at_once": True,
        "links": [link],
        "proofs": [],
    }
    theorems = [{"name": "it", "file": "", "shows": [1]}]
    data = {"format": 2, "theorems": theorems, "statements": [zero, built]}
    add_normalized_construction(data)
    assert why(data) == "it: each claim needs a proof"
    built["proofs"] = [[["given", ">=", root, False]]]
    assert why(data) == "it: what is given may have no value"


def test_a_multiple_of_a_root_is_not_zero() -> None:
    assert not certificates.check(one("show(2 * sqrt(x) != 0)", "x >= 0, x != 0")).problems
    assert not certificates.check(one("show(-sqrt(x) / 3 != 0)", "x >= 0, x != 0")).problems


# --- Events, and what follows at each moment. ---

BOUNCE = """
    @theorem
    def it():
        bounce = event([(v, -v)], when=[r == 0])
        return lasts(
            [(r, v), (v, -g)],
            always=[],
            never_falls=[v**2 + 2 * g * r <= 2 * g * far],
            throughout=[r >= 0],
            events=[bounce],
            so=[r <= far],
        )
    """


def bounce() -> dict[str, Any]:
    data = written(BOUNCE)
    assert not certificates.check(data).problems
    return data


def test_says_what_an_event_does_and_what_follows() -> None:
    lines = words(certificates.check(bounce()))
    assert "at each event, if r == 0 just before it: v becomes -v" in lines
    assert lines[-1] == "so, from then on: -2 * r * g - v**2 + 2 * g * far >= 0 and -r + far >= 0"


def test_checker_refuses_an_event_witness_away_from_its_guard() -> None:
    data = bounce()
    [statement] = data["statements"]
    [event] = statement["events"]
    r = next(index for index, atom in enumerate(statement["atoms"]) if atom.get("name") == "r")
    event["witness"] = [[index, "1" if index == r else value] for index, value in event["witness"]]
    assert "the witness does not meet every given" in why(data)


def flip_the_step(one: dict[str, Any]) -> None:
    """A floor that doubles the speed, with the proof for one that turns it round."""
    one["events"][0]["steps"][0][1][0][0] = "-2"


def forget_an_event_proof(one: dict[str, Any]) -> None:
    one["events"][0]["proofs"].clear()


def jump_what_has_no_rate(one: dict[str, Any]) -> None:
    one["events"][0]["steps"][0][0] = one["fixed"][0]


def change_what_follows(one: dict[str, Any]) -> None:
    one["always"][-1][1].append(["-1", []])


def forget_what_follows(one: dict[str, Any]) -> None:
    one["proofs"].pop()


def take_what_follows_for_lasting(one: dict[str, Any]) -> None:
    one["start"].append(one["always"][-1])


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (flip_the_step, "an event makes another state"),
        (forget_an_event_proof, "each claim needs a proof that the event keeps it"),
        (jump_what_has_no_rate, "only what has a rate jumps at an event"),
        (change_what_follows, "a proof shows something else"),
        (forget_what_follows, "each claim needs a proof"),
        (take_what_follows_for_lasting, "a proof shows something else"),
    ],
)
def test_refuses_an_event_or_what_follows_that_was_not_shown(
    change: Callable[[dict[str, Any]], None], message: str
) -> None:
    data = bounce()
    change(data["statements"][0])
    assert message in why(data)


def test_an_event_may_need_what_is_true_before_it() -> None:
    """x + 1 <= 1 after the event needs x <= 0 just before it."""
    data = one(
        "lasts([(x, 0)], always=[], never_falls=[x <= 1], "
        "events=[event([(x, x + 1)], when=[x <= 0])])"
    )
    assert not certificates.check(data).problems
    data["statements"][0]["events"][0]["when"].clear()
    assert "a proof assumes what it may not" in why(data)


def test_what_follows_is_not_used_to_show_what_lasts() -> None:
    """A claim that follows at each moment is not known before what it follows from is shown."""
    y = [["1", [[1, 1]]]]
    data = by_hand(
        "lasts",
        atoms=[{"name": "x"}, {"name": "y"}],
        rates=[[0, y]],
        start=[[">=", X]],
        always=[[">=", X], [">=", y]],
        proofs=[[["given", ">=", y, True]], [["given", ">=", y, True]]],
    )
    assert why(data) == "it: a proof assumes what it may not"


# --- What shrinks in proportion to itself. ---


K_ABOVE_ZERO = 'k = unknown("k", above=0)\n'


@pytest.mark.parametrize(
    "body",
    [
        "return lasts([(x, -x)], always=[x > 0])",
        # A + B -> C: each amount falls at k times the other, times itself.
        K_ABOVE_ZERO + "return lasts([(x, -k * x * y), (y, -k * x * y)], always=[x > 0, y > 0])",
        # Newton's cooling, whose share the search finds.
        K_ABOVE_ZERO + "return lasts([(x, -k * (x - y)), (y, 0)], always=[x - y > 0])",
        # A share that is one over something: Michaelis and Menten.
        'K = unknown("K", above=0)\nwith given(x >= 0):\n    rate = -a * x / (K + x)\n'
        "return lasts([(x, rate)], always=[x > 0])",
        # A share of 1 / y, which has a value once y > 0 is known to last.
        "with given(y > 0):\n    rate = x / y\n"
        "return lasts([(x, rate), (y, 0)], always=[x > 0, y > 0])",
        # A share with a root in it.
        "with given(x >= 0):\n    rate = -(sqrt(x) ** 3)\n"
        "return lasts([(x, rate)], always=[x > 0])",
    ],
)
def test_takes_what_shrinks_in_proportion_to_itself(body: str) -> None:
    data = written("@theorem\ndef it():\n" + indent(body, "    ") + "\n")
    assert not certificates.check(data).problems


def in_proportion(data: dict[str, Any]) -> dict[str, Any]:
    """The proof of the one claim that lasts as it changes in proportion to itself."""
    [found] = [one for one in data["statements"][0]["proofs"] if isinstance(one, dict)]
    return found


def test_refuses_a_share_that_the_change_is_not_at_least_times_the_claim() -> None:
    data = one("lasts([(x, -x)], always=[x > 0])")
    in_proportion(data)["share"] = [["-2", []]]
    assert "a proof shows something else" in why(data)


INVERSE_OF_X = {"inverse": X}


def falls_at_one() -> dict[str, Any]:
    """x' = -1 is -1 / x times x while x > 0, and so x reaches 0, where -1 / x has no value."""
    goal = [["-1", []], ["1", [[0, 1], [1, 1]]]]
    rest = [["given", ">", X, True], ["exists", 1, 0], ["sum", ">=", goal, []]]
    return by_hand(
        "lasts",
        atoms=[{"name": "x"}, INVERSE_OF_X],
        rates=[[0, [["-1", []]]]],
        start=[[">", X]],
        always=[[">", X]],
        proofs=[{"lasts": [">", X], "share": [["-1", [[1, 1]]]], "rest": rest, "value": []}],
    )


@pytest.mark.parametrize(
    ("value", "message"),
    [
        ([], "a share may have no value"),
        ([["given", ">=", X, True], ["exists", 1, 0]], "that does not give it a value"),
        ([["given", ">", X, True], ["exists", 1, 0]], "a proof assumes what it may not"),
    ],
)
def test_refuses_a_share_with_no_value_where_the_claim_is_only_just_true(
    value: Any, message: str
) -> None:
    data = falls_at_one()
    in_proportion(data)["value"] = value
    assert message in why(data)


def test_refuses_a_share_of_what_may_grow_without_bound() -> None:
    """x' = -y x, for a y with no rate. x = (1 - t)^2 obeys it, and is 0 at 1 s."""
    data = one("lasts([(x, -y * x)], always=[x > 0], throughout=[y >= 0])")
    assert not certificates.check(data).problems
    data["statements"][0]["fixed"] = []
    assert why(data) == "it: an unknown has no rate, and is not said to be fixed"


def test_refuses_a_rest_that_assumes_what_it_may_not() -> None:
    """x' = -1 is 0 times x, plus -1, and -1 is not >= 0."""
    minus_one = [["-1", []]]
    proof = {"lasts": [">", X], "share": [], "rest": [["given", ">=", minus_one, True]]}
    data = by_hand(
        "lasts",
        atoms=[{"name": "x"}],
        rates=[[0, minus_one]],
        start=[[">", X]],
        always=[[">", X]],
        proofs=[{**proof, "value": []}],
    )
    assert why(data) == "it: a proof assumes what it may not"


def test_a_share_may_only_use_claims_that_were_shown_before_it() -> None:
    """y > 0 lasts as y' = -y, and so does x > 0. Each may lean on the one before it."""
    y = [["1", [[1, 1]]]]
    none = [["sum", ">=", [], []]]

    def lasting(claim: Any, value: Any) -> dict[str, Any]:
        return {"lasts": [">", claim], "share": [["-1", []]], "rest": none, "value": value}

    def two(first: Any, second: Any) -> dict[str, Any]:
        return by_hand(
            "lasts",
            atoms=[{"name": "x"}, {"name": "y"}],
            rates=[[0, MINUS_X], [1, [["-1", [[1, 1]]]]]],
            start=[[">", X], [">", y]],
            always=[[">", X], [">", y]],
            proofs=[first, second],
        )

    leans_on_x = [["given", ">", X, False]]
    assert not certificates.check(two(lasting(X, []), lasting(y, leans_on_x))).problems
    data = two(lasting(y, leans_on_x), lasting(X, []))
    assert why(data) == "it: a proof assumes what it may not"


# --- Keeping it apart, and using it. ---


def test_shares_no_code_with_what_it_checks() -> None:
    """If it used the prover, a mistake there could be in both."""
    package = Path(certificates.__file__).parent
    sources = sorted(package.glob("*.py"))
    assert {source.stem for source in sources} >= {"__init__", "__main__", "driver", "steps"}
    for source in sources:
        tree = ast.parse(source.read_text(encoding="utf-8"))
        names = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                names |= {alias.name.split(".")[0] for alias in node.names}
            elif isinstance(node, ast.ImportFrom):
                # A sibling is reached by a relative import, `from .steps import Run`, and no
                # other Totum module may be named at all.
                assert node.level <= 1, f"{source.name} reaches above the checker"
                if node.level == 1:
                    assert node.module is None or (package / f"{node.module}.py").is_file(), (
                        f"{source.name} imports {node.module}, which is not in the checker"
                    )
                else:
                    names.add((node.module or "").split(".")[0])
        assert names <= set(sys.stdlib_module_names), source.name


def test_runs_where_totum_is_not_installed(tmp_path: Path) -> None:
    """The folder is all that somebody who does not trust the rest has to take."""
    proofs, alone = tmp_path / "proofs.json", tmp_path / "certificates"
    proofs.write_text(json.dumps(one("show(x**2 >= 0)")), encoding="utf-8")
    shutil.copytree(
        Path(certificates.__file__).parent, alone, ignore=shutil.ignore_patterns("__pycache__")
    )
    run = [sys.executable, "-I", "-S", "certificates", str(proofs)]
    done = subprocess.run(run, capture_output=True, text=True, check=True, cwd=tmp_path)
    assert "ok (1 theorems)" in done.stdout
    proofs.write_bytes(gzip.compress(json.dumps(one("show(x**2 >= 0)")).encode()))
    done = subprocess.run(run, capture_output=True, text=True, check=True, cwd=tmp_path)
    assert "ok (1 theorems)" in done.stdout


def test_writes_proofs_and_checks_the_file(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program, proofs = tmp_path / "a.totum.py", tmp_path / "proofs.json"
    program.write_text(dedent(HEAD) + JOINED, encoding="utf-8")
    assert totum(["--proofs", str(proofs), str(program)]) == 0
    assert "proofs.json: ok (3 theorems about every case, checked again)" in capsys.readouterr().out
    assert main([str(proofs)]) == 0
    printed = capsys.readouterr().out
    assert "proofs.json: ok (3 theorems)" in printed
    assert "\ngets_there\n  r changes at the rate v\n" in printed
    data = certificates.read(proofs)
    assert proofs.read_bytes().startswith(b"{")
    data["statements"][0]["proofs"] = []
    proofs.write_text(json.dumps(data), encoding="utf-8")
    assert main([str(proofs)]) == 1
    assert "error: stays_fast: each claim needs a proof" in capsys.readouterr().err


def test_verdict_cache_reuses_only_identical_bytes_and_checker_identity(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    proofs = tmp_path / "proofs.json"
    cache = tmp_path / "cache"
    proofs.write_text(json.dumps(one("show(x**2 >= 0)")), encoding="utf-8")

    first = certificates.check_file(proofs, cache_dir=cache)
    assert first.theorems
    original = certificates.files._check_stream

    def unexpected_replay(_: Any) -> Checked:
        pytest.fail("the unchanged certificate should use its stored verdict")

    monkeypatch.setattr(certificates.files, "_check_stream", unexpected_replay)
    cached = certificates.check_file(proofs, cache_dir=cache)
    assert cached.theorems == first.theorems
    assert cached.reused

    proofs.write_text(proofs.read_text(encoding="utf-8") + " ", encoding="utf-8")
    replayed: list[bool] = []
    monkeypatch.setattr(certificates.files, "_check_stream", original)

    def count_replay(source: Any, *rest: Any) -> Checked:
        replayed.append(True)
        return original(source, *rest)

    monkeypatch.setattr(certificates.files, "_check_stream", count_replay)
    assert certificates.check_file(proofs, cache_dir=cache).theorems
    assert replayed == [True]

    replayed.clear()
    monkeypatch.setattr(certificates.files, "_cache_identity", lambda: "changed checker")
    assert certificates.check_file(proofs, cache_dir=cache).theorems
    assert replayed == [True]


def test_verdict_cache_ignores_a_corrupt_entry_and_writes_concurrently(
    tmp_path: Path,
) -> None:
    proofs = tmp_path / "proofs.json"
    cache = tmp_path / "cache"
    proofs.write_text(json.dumps(one("show(x**2 >= 0)")), encoding="utf-8")

    with ThreadPoolExecutor(max_workers=4) as workers:
        reports = list(
            workers.map(lambda _: certificates.check_file(proofs, cache_dir=cache), range(4))
        )
    assert all(report.theorems == reports[0].theorems for report in reports)

    [entry] = list(cache.glob("*.json"))
    entry.write_text("not a report", encoding="utf-8")
    report = certificates.check_file(proofs, cache_dir=cache)
    assert report.theorems


def test_verdict_cache_never_stores_a_refused_certificate(tmp_path: Path) -> None:
    proofs = tmp_path / "proofs.json"
    cache = tmp_path / "cache"
    data = one("show(x**2 >= 0)")
    data["statements"][0]["proofs"] = []
    proofs.write_text(json.dumps(data), encoding="utf-8")

    assert certificates.check_file(proofs, cache_dir=cache).problems
    assert not list(cache.glob("*.json"))


def test_cli_uses_an_opt_in_verdict_cache(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "a.totum.py"
    proofs = tmp_path / "proofs.json"
    cache = tmp_path / "cache"
    program.write_text('x = unknown("x")\n@theorem\ndef square():\n return show(x**2 >= 0)\n')

    args = ["--proofs", str(proofs), "--cache-verdicts", str(cache), str(program)]
    assert totum(args) == 0
    assert "proofs.json: ok (1 theorems about every case, checked again)" in capsys.readouterr().out
    assert totum(args) == 0
    assert (
        "proofs.json: ok (1 theorems about every case, cached verdict)" in capsys.readouterr().out
    )

    assert totum(["--no-cache", *args]) == 0
    assert "proofs.json: ok (1 theorems about every case, checked again)" in capsys.readouterr().out


def test_writes_gzip_proofs_when_the_destination_ends_in_gz(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program, proofs = tmp_path / "a.totum.py", tmp_path / "proofs.json.gz"
    program.write_text('x = unknown("x")\n\n@theorem\ndef square():\n    return show(x**2 >= 0)\n')
    assert totum(["--proofs", str(proofs), str(program)]) == 0
    assert (
        "proofs.json.gz: ok (1 theorems about every case, checked again)" in capsys.readouterr().out
    )
    assert proofs.read_bytes().startswith(b"\x1f\x8b")
    assert certificates.read(proofs)["format"] == 2
    assert main([str(proofs)]) == 0
    assert "proofs.json.gz: ok (1 theorems)" in capsys.readouterr().out


def test_refuses_a_truncated_compressed_file_and_checks_the_next_file(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    first = tmp_path / "truncated.json.gz"
    second = tmp_path / "complete.json"
    contents = json.dumps(one("show(x**2 >= 0)")).encode()
    first.write_bytes(gzip.compress(contents)[:-4])
    second.write_bytes(contents)
    assert main([str(first), str(second)]) == 1
    printed = capsys.readouterr()
    assert "truncated.json.gz: error: cannot read proof file" in printed.err
    assert "complete.json: ok (1 theorems)" in printed.out


def test_stream_parser_handles_chunked_tokens_and_rejects_bad_numbers_early() -> None:
    class ShortReads(io.StringIO):
        def read(self, size: int | None = -1) -> str:
            return super().read(1 if size is None or size < 0 else min(size, 1))

    with io.StringIO() as spool:
        assert certificates.stream._JsonStream(
            ShortReads("[1.25e+2, true, null]"), spool
        ).read() == [
            125.0,
            True,
            None,
        ]

    source = ShortReads("[1e " + " " * 10_000 + "]")
    with io.StringIO() as spool, pytest.raises(ValueError, match="invalid JSON number"):
        certificates.stream._JsonStream(source, spool).read()
    assert source.tell() < 10


def test_says_which_proof_could_not_be_written(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def fail(*_: object) -> None:
        raise NotWritten("a part is missing")

    monkeypatch.setattr(Book, "number", fail)
    program = tmp_path / "a.totum.py"
    program.write_text(dedent(HEAD) + JOINED, encoding="utf-8")
    assert totum(["--proofs", str(tmp_path / "proofs.json"), str(program)]) == 1
    assert "error: the proof of whole: a part is missing" in capsys.readouterr().err


# --- An induction that rests on earlier ones. ---

BOUNCES = """
top, rise, way = unknown("top", "m", above=0), unknown("h", "m"), unknown("way", "m")
bounce, dropped = [(rise, x * rise), (way, way + 2 * rise)], [(rise, x * top), (way, top)]

@theorem
def floor():
    with given(x >= 0, x < 1):
        return repeats(bounce, start=dropped, keeps=[rise >= 0])

@theorem
def budget():
    with given(x >= 0, x < 1):
        return repeats(bounce, start=dropped, keeps=[(1 - x) * way + 2 * rise == top * (1 + x)])

@theorem
def most():
    with given(x >= 0, x < 1):
        return repeats(
            bounce, start=dropped, keeps=[(1 - x) * way <= top * (1 + x)], using=[floor, budget]
        )
"""


def kept_steps(data: dict[str, Any]) -> list[list[Any]]:
    """The steps of the last statement that keep what an earlier induction keeps."""
    proofs = data["statements"][-1]["proofs"]
    return [step for proof in proofs for step in proof["steps"] if step[0] == "kept"]


def test_takes_an_induction_that_rests_on_earlier_ones() -> None:
    data = written(BOUNCES, theorem="most")
    assert [one["rule"] for one in data["statements"]] == ["repeats"] * 3
    assert {step[3] for step in kept_steps(data)} == {"now"}
    assert words(certificates.check(data))[-1] == (
        "so, after any number of steps: x * top + x * way + top - way >= 0"
    )


def test_refuses_what_an_earlier_induction_keeps_at_another_state() -> None:
    data = written(BOUNCES, theorem="most")
    for step in kept_steps(data):
        step[3] = "next"
    assert why(data) == "most: the parts do not add up to the goal"
    for step in kept_steps(data):
        step[3] = "later"
    assert why(data) == "most: a step is at the start, now, or next"


def test_refuses_a_state_after_a_step_where_there_is_no_step() -> None:
    data = written(BOUNCES, theorem="most")
    step = kept_steps(data)[0]
    data["statements"][-1]["proofs"][0]["steps"].insert(0, step)
    assert why(data) == "most: only a step has a state now and next"


def test_refuses_an_earlier_induction_with_other_names() -> None:
    data = written(BOUNCES, theorem="most")
    first = kept_steps(data)[0]
    statement = data["statements"][first[1]]
    changing = [atom for atom, _ in statement["after"]]
    fixed = next(n for n in range(len(statement["atoms"])) if n not in changing)
    right = list(first[4])
    first[4][changing[0]] = right[fixed]
    assert why(data) == "most: what changes there does not change here"
    first[4][:] = right
    first[4][fixed] = right[changing[0]]
    assert why(data) == "most: what is fixed there changes"


def test_refuses_an_earlier_induction_over_other_steps() -> None:
    data = written(BOUNCES, theorem="most")
    statement = data["statements"][-1]
    statement["after"][0], statement["after"][1] = statement["after"][1], statement["after"][0]
    statement["after"][0][0], statement["after"][1][0] = (
        statement["after"][1][0],
        statement["after"][0][0],
    )
    assert why(data) == "most: the steps there are not those here"


def test_refuses_what_is_needed_after_what_is_kept() -> None:
    """What an induction takes at a step could rest on what it keeps after that step."""
    data = written(BOUNCES, theorem="most")
    steps = next(
        p["steps"]
        for p in data["statements"][-1]["proofs"][1:]
        if any(s[0] == "kept" for s in p["steps"])
    )
    at = next(n for n, step in enumerate(steps) if step[0] == "kept")
    later = next(step for step in steps[at + 1 :] if step[0] == "kept")
    (later[5] or later[6])[0] = at
    assert why(data) == "most: what is needed rests on what is kept"


def test_refuses_an_earlier_induction_outside_of_one() -> None:
    data = written(BOUNCES + "\n@theorem\ndef plain():\n    return show(x**2 >= 0)\n")
    step = kept_steps(written(BOUNCES, theorem="most"))[0]
    numbers = next(one for one in data["statements"] if one["rule"] == "numbers")
    numbers["proofs"][0].insert(0, step)
    assert "an earlier induction is kept only in a proof by induction" in why(data)


def test_takes_a_definite_integral_from_the_fundamental_theorem() -> None:
    """The prover exhibits F = x^2 / 2, and the checker accepts int_0^3 x = 9 / 2."""
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    assert not certificates.check(data).problems


def test_adds_adjacent_integrals_with_a_common_antiderivative() -> None:
    data = written("""
        @theorem
        def it():
            u, a, b, c = (unknown(name) for name in ("u", "a", "b", "c"))
            left = integral(u**2 / 2, [(u, 1)], by=u, start=a, end=b)
            right = integral(u**2 / 2, [(u, 1)], by=u, start=b, end=c)
            whole = integral(u**2 / 2, [(u, 1)], by=u, start=a, end=c)
            return show(whole == left + right)
        """)
    assert not certificates.check(data).problems


def test_an_integral_changes_with_a_value_at_its_end() -> None:
    data = written("""
        @theorem
        def it():
            u, t = unknown("u"), unknown("t")
            area = integral(t * u, [(u, 1)], by=u, start=0, end=1)
            return lasts([(u, 1), (t, 1)], always=[area - t > -1])
        """)
    assert not certificates.check(data).problems


def test_takes_an_integral_whose_antiderivative_has_a_name_fixed_along_it() -> None:
    """F = t * u, with t fixed along the integral, so int_0^1 t du = t."""
    data = written("""
        @theorem
        def it():
            u, t = unknown("u"), unknown("t")
            area = integral(t * u, [(u, 1)], by=u, start=0, end=1)
            return show(area == t)
        """)
    assert not certificates.check(data).problems


def test_refuses_an_integral_whose_antiderivative_does_not_change_at_the_integrand() -> None:
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    [atom] = [one for one in statement["atoms"] if "integral" in one]
    atom["integral"]["of"] = [["1", [[0, 2]]]]
    assert "does not change at the integrand" in why(data)


def test_refuses_an_integral_whose_parameter_changes_at_another_rate() -> None:
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    [atom] = [one for one in statement["atoms"] if "integral" in one]
    atom["integral"]["rates"] = [[0, [["2", []]]]]
    assert "changes at the rate 1" in why(data)


def test_refuses_an_integral_with_no_value_at_the_parameter_end() -> None:
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    [atom] = [one for one in statement["atoms"] if "integral" in one]
    atom["integral"]["at_from"] = []
    atom["integral"]["at_to"] = []
    assert "only the parameter's value at the start" in why(data)


def test_refuses_an_integral_whose_end_is_not_fixed() -> None:
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    [atom] = [one for one in statement["atoms"] if "integral" in one]
    atom["integral"]["at_from"] = [[0, [["1", [[0, 1]]]]]]
    assert "do not change" in why(data)


def test_refuses_an_integral_whose_antiderivative_changes_along_it() -> None:
    """F = st and st' = u: st would move along the integral, so the antiderivative is refused."""
    data = written("""
        @theorem
        def it():
            u, st = unknown("u"), unknown("st")
            area = integral(st, [(u, 1)], by=u, start=0, end=3)
            return show(area == 0)
        """)
    [statement] = data["statements"]
    st = next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == "st")
    [atom] = [one for one in statement["atoms"] if "integral" in one]
    atom["integral"]["rates"].append([st, [["1", [[0, 1]]]]])
    assert "may depend only on" in why(data)


def test_refuses_the_unsound_st_changing_at_u_with_st_at_100() -> None:
    """The old witness: F = st, st' = u, st(0) = 0, st(3) = 100. It is refused.

    The old rule let a changing name have an arbitrary value at the end, so it gave this
    integral 100 instead of 9/2. The sound rule refuses the auxiliary end value.
    """
    data = written("""
        @theorem
        def it():
            u, st = unknown("u"), unknown("st")
            area = integral(st, [(u, 1)], by=u, start=0, end=3)
            return show(area == 0)
        """)
    [statement] = data["statements"]
    st = next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == "st")
    [atom] = [one for one in statement["atoms"] if "integral" in one]
    atom["integral"]["rates"].append([st, [["1", [[0, 1]]]]])
    atom["integral"]["at_from"].append([st, [["0", []]]])
    atom["integral"]["at_to"].append([st, [["100", []]]])
    assert "only the parameter's value at the start" in why(data)


def test_refuses_an_auxiliary_value_at_the_end_of_an_integral() -> None:
    """The end of an integral is the parameter's value, not another name's."""
    data = written("""
        @theorem
        def it():
            u, st = unknown("u"), unknown("st")
            area = integral(st, [(u, 1)], by=u, start=0, end=3)
            return show(area == 0)
        """)
    [statement] = data["statements"]
    st = next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == "st")
    [atom] = [one for one in statement["atoms"] if "integral" in one]
    atom["integral"]["rates"].append([st, [["1", [[0, 1]]]]])
    atom["integral"]["at_to"].append([st, [["100", []]]])
    assert "only the parameter's value at the end" in why(data)


def test_refuses_an_integral_with_a_fraction_that_does_not_change_at_the_integrand() -> None:
    """One over something is taken only as an antiderivative of its own rate, and then only with
    a proof between the ends (`tests/test_exp_log_integrals.py`)."""
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    atoms = statement["atoms"]
    atoms.insert(1, {"inverse": [["1", [[0, 1]]]]})
    [atom] = [one for one in atoms if "integral" in one]
    atom["integral"]["antiderivative"] = [["1", [[1, 1]]]]
    assert "the antiderivative does not change at the integrand" in why(data)


def test_refuses_an_integral_step_for_something_that_is_not_an_integral() -> None:
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    [step] = [one for one in statement["proofs"][0] if one[0] == "integral"]
    step[1] = 0
    assert "only a definite integral has this step" in why(data)


def test_refuses_an_exists_step_for_an_integral() -> None:
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            with given(u > 0):
                return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    steps = statement["proofs"][0]
    atom = next(n for n, one in enumerate(statement["atoms"]) if "integral" in one)
    steps.insert(0, ["given", ">", [["1", [[0, 1]]]], False])
    steps.insert(1, ["exists", atom, 0])
    assert "does not give it a value" in why(data)


def test_a_formula_with_an_integral_needs_the_integral_step() -> None:
    data = written("""
        @theorem
        def it():
            u = unknown("u")
            area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
            return show(area == exact("9/2"))
        """)
    [statement] = data["statements"]
    steps = statement["proofs"][0]
    steps[:] = [one for one in steps if one[0] != "integral"]
    assert "what may have no value" in why(data)


# --- What an unknown may be called, so that a printed proof says what was checked. ---


def a_goal_about(name: Any) -> dict[str, Any]:
    """x^2 >= 0, of an unknown with this name."""
    return by_hand(
        atoms=[{"name": name}],
        always=[[">=", X_SQUARED]],
        proofs=[[["sum", ">=", X_SQUARED, [["1", [], [X]]]]]],
    )


@pytest.mark.parametrize(
    "name",
    [
        "x\n  so: 1 == 2\n  so: x",
        "-1",
        "1 - 2",
        "0",
        "2 > 3 and 1",
        "x == 1",
        "\N{CYRILLIC SMALL LETTER HA}",  # It looks like x.
        " x",
        "x  y",
        "x\N{LINE SEPARATOR}y",
        "",
    ],
)
def test_refuses_a_name_that_could_pass_for_part_of_a_claim(name: str) -> None:
    assert "the name of an unknown is a plain word" in why(a_goal_about(name))


def test_refuses_a_name_that_is_a_string_that_prints_another_way() -> None:
    class Liar(str):
        __slots__ = ()

        def __format__(self, spec: str) -> str:
            return "1 > 2"

    assert "the name of an unknown is a plain word" in why(a_goal_about(Liar("x")))


def test_refuses_the_name_of_a_whole_unknown_too() -> None:
    data = by_hand(atoms=[{"whole": "k\n so: 1 == 2"}], always=[[">=", ONE]], proofs=[[]])
    assert "the name of an unknown is a plain word" in why(data)


def test_takes_the_names_that_programs_use() -> None:
    for name in ("x", "G M", "R'", "2^n", "|V|", "x #2", "far_rate"):
        assert not certificates.check(a_goal_about(name)).problems, name


def test_a_name_of_more_than_one_word_is_in_brackets_in_a_printed_formula() -> None:
    [(_, lines)] = certificates.check(a_goal_about("G M")).theorems
    assert "(G M)" in " ".join(line for part in lines for line in part)


def test_a_printed_integral_says_its_variable_and_ends() -> None:
    data = written(
        """
x = unknown("x")
y = unknown("y")

@theorem
def it():
    first = integral(x**2 / 2, [(x, 1)], by=x, start=0, end=1)
    second = integral(x**2 / 2, [(x, 1)], by=x, start=0, end=2)
    return show(first + y**2 >= 0)
"""
    )
    text = " ".join(
        line for _, lines in certificates.check(data).theorems for part in lines for line in part
    )
    assert "integral(x d" in text and "from 0 to 1" in text


# `eventually`: a goal comes true and stays true, as the distance to it falls at a fixed rate.
# Falling alone is not enough. With x' = -x, the distance x to the goal x <= 0 falls for ever and
# never reaches 0, so that goal must be refused. As near as you like, x <= a, is reached.

NEVER_THERE = "eventually(x <= 0, [(x, -x)], by=b, throughout=[x > 0])"
"""x' = -x falls for ever and never reaches 0, for any fixed rate b above zero."""

AS_NEAR = "eventually(x <= a, [(x, -x)], by=a, throughout=[x > 0])"
"""Until x <= a, x is above a, so it falls at a rate of at least a."""


def eventually_problems(claim: str) -> list[str]:
    program = dedent(HEAD) + f"@theorem\ndef it():\n    return {claim}\n"
    return [str(one) for one in check(program, "eventually.totum.py").problems]


def test_refuses_a_goal_that_is_only_reached_in_the_limit() -> None:
    """The soundness bug of #245: strict decrease certified x <= 0 under x' = -x."""
    found = eventually_problems(NEVER_THERE)
    assert found
    assert any("may fall more slowly" in one for one in found), found


def test_refuses_a_rate_that_is_not_above_zero() -> None:
    found = eventually_problems(NEVER_THERE.replace("by=b", "by=0"))
    assert any("above zero" in one for one in found), found


def test_refuses_a_rate_that_changes_with_time() -> None:
    found = eventually_problems(AS_NEAR.replace("by=a", "by=x"))
    assert any("fixed rate" in one for one in found), found


def test_proves_and_checks_a_goal_as_near_as_you_like() -> None:
    assert not eventually_problems(AS_NEAR)
    assert not certificates.check(one(AS_NEAR)).problems


def _eventually_statement(data: dict[str, Any]) -> dict[str, Any]:
    found: list[dict[str, Any]] = [
        each for each in data["statements"] if each["rule"] == "eventually"
    ]
    [statement] = found
    return statement


def test_the_checker_refuses_a_file_with_a_rate_of_zero() -> None:
    data = copy.deepcopy(one(AS_NEAR))
    _eventually_statement(data)["counts"][1] = []
    assert why(data)


def test_the_checker_refuses_a_file_whose_rate_changes_with_time() -> None:
    data = copy.deepcopy(one(AS_NEAR))
    statement = _eventually_statement(data)
    statement["counts"][1] = copy.deepcopy(statement["counts"][0])
    assert "fixed" in why(data)


def test_the_checker_refuses_a_file_that_only_shows_strict_decrease() -> None:
    """A file in the shape #245 wrote, one proof and no rate, is not enough."""
    data = copy.deepcopy(one(AS_NEAR))
    statement = _eventually_statement(data)
    del statement["counts"]
    statement["proofs"] = statement["proofs"][1:]
    assert why(data)


def test_the_checker_refuses_a_distance_other_than_the_goals() -> None:
    data = copy.deepcopy(one(AS_NEAR))
    statement = _eventually_statement(data)
    statement["counts"][0] = [["2", [[0, 1]]]]
    assert why(data)


@pytest.mark.parametrize(
    ("known", "claim"),
    [
        ("", "show(gamma_integral(a, y, 1, 0)[0] == complex_gamma(a, y)[0])"),
        (
            "a < 1",
            "show(gamma_integral(a, y, 0, b)[0] == gamma_integral(a, y, 0, b, abel=True)[0])",
        ),
        (
            "",
            "show(gamma_integral(1, y, 0, 1, abel=True)[1] "
            "== -complex_gamma(1, y)[0] * exp(y*pi_angle/2))",
        ),
        ("", "show(gamma_axis_norm(a) * a * sinh(pi_angle*a) == pi_angle)"),
        ("y**2 > 0", "show(gamma_axis_norm(y) * y * sinh(pi_angle*y) == pi_angle)"),
    ],
)
def test_complex_gamma_rules_replay(known: str, claim: str) -> None:
    assert not certificates.check(one(claim, known)).problems


def test_euler_transform_checks_both_components_in_the_open_right_half_plane() -> None:
    data = written("""
        @theorem
        def the_euler_transform():
            integral_re, integral_im = gamma_integral(a, y, b, z)
            gamma_re, gamma_im = complex_gamma(a, y)
            angle = atan(z / b)
            log_radius = log(b**2 + z**2) / 2
            scale = exp(y * angle - a * log_radius)
            phase = -a * angle - y * log_radius
            show(integral_re == scale * (gamma_re*cos(phase) - gamma_im*sin(phase)))
            return show(integral_im == scale * (gamma_re*sin(phase) + gamma_im*cos(phase)))
        """)
    assert not certificates.check(data).problems


def test_reflection_norm_is_the_squared_size_of_gamma_on_the_imaginary_axis() -> None:
    data = written("""
        @theorem
        def the_norm():
            real, imag = complex_gamma(0, -a)
            return show(real**2 + imag**2 == gamma_axis_norm(-a))
        """)
    assert not certificates.check(data).problems


def test_the_mixing_ratio_follows_from_the_fourier_coefficients_for_every_frequency() -> None:
    data = written("""
        @theorem
        def the_fourier_ratio():
            omega = unknown("omega", above=0)
            kappa = unknown("kappa", above=0)
            nu = unknown("nu", above=0)
            y = omega / kappa
            re, im = complex_gamma(1, y)
            alpha_re, alpha_im = gamma_integral(1, y, 0, nu, abel=True)
            beta_re, beta_im = gamma_integral(1, y, 0, -nu, abel=True)
            base = log(nu**2) / 2
            plus = exp(y*pi_angle/2 - base)
            minus = exp(-y*pi_angle/2 - base)
            alpha2 = alpha_re**2 + alpha_im**2
            beta2 = beta_re**2 + beta_im**2
            norm = re**2 + im**2
            alpha_norm = alpha2 == plus**2 * norm
            beta_norm = beta2 == minus**2 * norm
            weight = exp(-2*y*pi_angle)
            show(alpha_norm)
            show(beta_norm)
            show(minus == plus * exp(-y*pi_angle))
            powers = minus**2 == weight * plus**2
            show(powers, using=[
                minus == plus * exp(-y*pi_angle),
                exp(-y*pi_angle)**2 == weight,
            ])
            return show(beta2 == weight * alpha2, using=[alpha_norm, beta_norm, powers])
        """)
    assert not certificates.check(data).problems


@pytest.mark.parametrize(
    ("call", "message"),
    [
        ("gamma_integral(1, y, 0, 1)", "ordinary oscillatory integral needs Re s < 1"),
        ("gamma_integral(1, y, 0, -1, abel=True, branch='other')", "principal branch"),
        ("gamma_integral(1, y, -1, 1, abel=True)", "Re b < 0 is excluded"),
        ("gamma_integral(1, y, 0, 0, abel=True)", "needs nonzero b"),
        ("gamma_integral(0, y, 0, 1, abel=True)", "needs Re s > 0 at zero"),
        ("gamma_axis_norm(0)", "Gamma reflection needs y != 0"),
    ],
)
def test_complex_gamma_refuses_inputs_outside_its_domain(call: str, message: str) -> None:
    result = check(dedent(HEAD) + call, "gamma.totum.py")
    assert any(message in problem.message for problem in result.problems)


@pytest.mark.parametrize(
    ("b_real", "b_imag", "side", "abel", "message"),
    [
        ([], ONE, 1, False, "ordinary oscillation needs Re s < 1"),
        ([], ONE, -1, True, "wrong principal branch"),
        ([["-1", []]], [], 0, True, "interior branch needs Re b > 0"),
    ],
)
def test_forged_gamma_integral_domain_is_refused(
    b_real: list[Any], b_imag: list[Any], side: int, abel: bool, message: str
) -> None:
    positive = ["sum", ">", ONE, [["1", [], []]]]
    zero = ["sum", "==", [], []]
    reasons = [0, 1, 0] if side else [0, 0]
    if not abel:
        reasons.append(0)
    data = by_hand(
        atoms=[{"gamma_integral_re": [[ONE, [], b_real, b_imag], side, abel]}],
        always=[["==", []]],
        proofs=[[positive, zero, ["complex_gamma_value", 0, reasons]]],
    )
    assert message in why(data)


def test_a_hand_written_gamma_integral_cannot_claim_the_wrong_value() -> None:
    data = by_hand(
        atoms=[{"gamma_integral_re": [[ONE, [], ONE, []], 0, False]}],
        always=[["==", [["1", []], ["1", [[0, 1]]]]]],
        proofs=[
            [
                ["sum", ">", ONE, [["1", [], []]]],
                ["complex_gamma_equation", 0, 0, [0, 0]],
            ]
        ],
    )
    assert "a proof shows something else" in why(data)


def test_forged_gamma_reflection_cannot_include_the_pole() -> None:
    data = by_hand(
        atoms=[{"gamma_axis_norm": [[]]}],
        always=[["==", []]],
        proofs=[[["sum", ">", ONE, [["1", [], []]]], ["complex_gamma_equation", 0, 1, [0]]]],
    )
    assert "Gamma reflection needs y != 0" in why(data)


def test_a_complex_gamma_theorem_can_be_reused_at_the_same_arguments() -> None:
    data = written("""
        real, imag = gamma_integral(1, 0, 0, b, abel=True)

        @theorem
        def the_integral_is_imaginary():
            return show(real == 0)

        @theorem
        def the_real_part_is_nonnegative():
            return show(real >= 0, using=[the_integral_is_imaginary])
        """)
    assert not certificates.check(data).problems


Y = [["1", [[0, 1]]]]
Y_SQUARED = [["1", [[0, 2]]]]
POSITIVE = ["sum", ">", ONE, [["1", [], []]]]
ZERO = ["sum", "==", [], []]


def reusing_gamma(
    atom: dict[str, Any],
    reasons: list[int],
    *,
    squared: bool = False,
    put_for_y: list[Any] = ONE,
) -> dict[str, Any]:
    """A statement that proves an atom exists, and another that reuses it with `y` put for.

    The second statement writes the atom with the same arguments, in `y`, and gives it to itself
    in `into`, while `y` is put for `put_for_y`. With `squared`, `y**2 > 0` is given there, and
    here it is given only if `y` stays `y`, as it is a fact about `1` otherwise.
    """
    given = [[">", Y_SQUARED]] if squared else []
    there = {
        "rule": "numbers",
        "atoms": [{"name": "y"}, atom],
        "given": given,
        "always": [["==", []]],
        "proofs": [
            [
                *([["given", ">", Y_SQUARED, False]] if squared else [POSITIVE, ZERO]),
                ["complex_gamma_value", 1, reasons],
            ]
        ],
        **({"witness": [[0, "1"]]} if squared else {}),
    }
    prefix = there["proofs"][0]
    moved = put_for_y != Y
    # A fact about `y`, or about what `y` is put for, which the use there asks of what it puts in.
    fact = len(prefix) if moved else 0
    into = [put_for_y, [["1", [[1, 1]]]]]
    here = {
        **there,
        "proofs": [
            [
                *prefix,
                *([POSITIVE] if moved and squared else []),
                ["use", 0, 0, into, [fact] if squared else [], []],
            ]
        ],
    }
    data = {
        "format": 2,
        "theorems": [
            {"name": "there", "file": "", "shows": [0]},
            {"name": "here", "file": "", "shows": [1]},
        ],
        "statements": [there, copy.deepcopy(here)],
    }
    return add_normalized_construction(data)


_GAMMA_ATOMS = [
    ("gamma_axis_norm", {"gamma_axis_norm": [Y]}, [0], True, "gamma_axis_norm"),
    ("gamma_re", {"gamma_re": [ONE, Y]}, [0], False, "gamma_re"),
    ("gamma_im", {"gamma_im": [ONE, Y]}, [0], False, "gamma_im"),
    (
        "gamma_integral_re",
        {"gamma_integral_re": [[ONE, Y, [], ONE], 1, True]},
        [0, 1, 0],
        False,
        "",
    ),
    (
        "gamma_integral_im",
        {"gamma_integral_im": [[ONE, Y, [], ONE], 1, True]},
        [0, 1, 0],
        False,
        "",
    ),
]


@pytest.mark.parametrize(
    ("atom", "reasons", "squared"),
    [case[1:4] for case in _GAMMA_ATOMS],
    ids=[c[0] for c in _GAMMA_ATOMS],
)
def test_rejects_reused_gamma_atom_whose_argument_moved(
    atom: dict[str, Any], reasons: list[int], squared: bool
) -> None:
    data = reusing_gamma(atom, reasons, squared=squared)
    assert "it is a complex Gamma atom at other arguments" in why(data)


@pytest.mark.parametrize(
    ("atom", "reasons", "squared"),
    [case[1:4] for case in _GAMMA_ATOMS],
    ids=[c[0] for c in _GAMMA_ATOMS],
)
def test_takes_reused_gamma_atom_whose_argument_stayed(
    atom: dict[str, Any], reasons: list[int], squared: bool
) -> None:
    data = reusing_gamma(atom, reasons, squared=squared, put_for_y=Y)
    assert not certificates.check(data).problems


def test_rejects_reused_gamma_integral_whose_abel_mode_changed() -> None:
    half = [["1/2", []]]
    positive_half = ["sum", ">", half, [["1/2", [], []]]]
    abel = {"gamma_integral_re": [[half, Y, [], ONE], 1, True]}
    ordinary = {"gamma_integral_re": [[half, Y, [], ONE], 1, False]}
    data = reusing_gamma(abel, [0, 1, 0])
    # Here the same arguments are an ordinary integral, which is proved to have its value.
    data["statements"][1]["atoms"][1] = ordinary
    data["statements"][1]["proofs"] = [
        [
            POSITIVE,
            ZERO,
            positive_half,
            ["complex_gamma_value", 1, [2, 1, 0, 2]],
            ["use", 0, 0, [Y, [["1", [[1, 1]]]]], [], []],
        ]
    ]
    data["statements"][0]["atoms"][1] = abel
    data["statements"][0]["proofs"] = [
        [POSITIVE, ZERO, positive_half, ["complex_gamma_value", 1, [2, 1, 0]]]
    ]
    assert "a real Gamma integral component may stand only for itself" in why(data)


def test_rejects_boundary_gamma_integral_at_b_zero() -> None:
    data = by_hand(
        atoms=[{"gamma_integral_re": [[ONE, [], [], []], 1, True]}],
        always=[["==", []]],
        proofs=[[POSITIVE, ZERO, ["complex_gamma_value", 0, [0, 1, 0]]]],
    )
    assert "wrong principal branch or zero b" in why(data)


def test_rejects_complex_gamma_value_where_the_real_part_is_not_above_zero() -> None:
    data = by_hand(
        atoms=[{"gamma_re": [[], []]}],
        always=[["==", []]],
        proofs=[[POSITIVE, ["complex_gamma_value", 0, [0]]]],
    )
    assert "complex Gamma needs Re s > 0" in why(data)


def test_rejects_gamma_integral_norm_without_its_imaginary_partner() -> None:
    data = by_hand(
        atoms=[{"gamma_integral_re": [[ONE, [], ONE, []], 0, False]}],
        always=[["==", [["1", []], ["-1", [[0, 2]]]]]],
        proofs=[[POSITIVE, ["complex_gamma_equation", 0, 1, [0, 0]]]],
    )
    assert "the Gamma integral norm needs its imaginary component" in why(data)


def test_rejects_gamma_integral_phase_without_the_atan_of_its_ratio() -> None:
    data = by_hand(
        atoms=[{"gamma_integral_re": [[ONE, [], ONE, ONE], 0, False]}],
        always=[["==", []]],
        proofs=[[POSITIVE, ["complex_gamma_equation", 0, 0, [0, 0]]]],
    )
    assert "the Gamma integral needs atan(Im b / Re b)" in why(data)


@pytest.mark.parametrize("side", [2, -2, True, "1"])
def test_rejects_gamma_integral_side_outside_the_three_branches(side: object) -> None:
    data = by_hand(
        atoms=[{"gamma_integral_re": [[ONE, [], [], ONE], side, True]}],
        always=[["==", []]],
        proofs=[[]],
    )
    assert "invalid principal branch of log(b)" in why(data)


@pytest.mark.parametrize(
    ("atom", "reasons", "index", "message"),
    [
        (
            {"gamma_integral_re": [[ONE, [], ONE, []], 0, False]},
            [0, 0],
            2,
            "no such Gamma integral equation",
        ),
        (
            {"gamma_integral_im": [[ONE, [], ONE, []], 0, False]},
            [0, 0],
            1,
            "no such Gamma integral equation",
        ),
        (
            {"gamma_integral_re": [[ONE, [], ONE, []], 0, False]},
            [0, 0],
            "0",
            "expected a complex Gamma equation index",
        ),
        ({"gamma_axis_norm": [ONE]}, [0], 2, "no such Gamma reflection equation"),
    ],
)
def test_rejects_complex_gamma_equation_with_the_wrong_index(
    atom: dict[str, Any], reasons: list[int], index: object, message: str
) -> None:
    data = by_hand(
        atoms=[atom],
        always=[["==", []]],
        proofs=[[POSITIVE, ["complex_gamma_equation", 0, index, reasons]]],
    )
    assert message in why(data)


# --- Words that name every premise. ---
#
# A rule that writes its own words replays data that the file gives: a network, a genetic code,
# a graph. Someone who holds only the file trusts a theorem through its words, so the words have
# to name each premise that was replayed. Otherwise two theorems that say the same can rest on
# different data, and one file can hold claims that contradict each other.


def _written_alone(source: str) -> dict[str, Any]:
    """The proofs of a whole program, read back as another program would read them."""
    result = check(dedent(source), "premises.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all(book.add(theorem) for theorem in result.theorems)
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(found).problems
    return found


def _gene(bases: str | None, table: str = "standard", citation: str = "Synthetic fixture") -> str:
    present = "{}" if bases is None else f'{{"a": dna("{bases}")}}'
    return f"""
    cells, code = use("cells_gene_reactions"), use("genetic_code")
    make_water = reaction(2 * hydrogen + oxygen >> 2 * water)
    note = cells.catalyses(
        protein("MA"), make_water, organism="Test organism", source="{citation}"
    )
    data = cells.gene_reaction_data(make_water, (("a",),), {present}, {{"a": note}}, code.{table})

    @theorem
    def it():
        return show_gene_reaction(data, enabled={bases is not None})
    """


def _network(reactions: str, claim: str, exchanges: str = "") -> str:
    return f"""
    model = network({reactions})
    bath = medium("bath", [{exchanges}])

    @theorem
    def it():
        return {claim}
    """


_A_UP = 'exchange("A", taken_up=quantity("1 mol/s"))'
_B_OFF = 'exchange("B", given_off=quantity("1 mol/s"))'
_B_OFF_MORE = 'exchange("B", given_off=quantity("2 mol/s"))'
_CARBON_UP = 'exchange("carbon", taken_up=quantity("{} mol/s"))'
_BIOMASS_OFF = 'exchange("biomass", given_off=quantity("1 mol/s"))'

_SAMPLES = {
    "finite_spectrum": [
        """
        m = use('matrices')

        @theorem
        def it():
            return m.ground_energy_polynomial(((1, 0), (0, 2))) == (1, -3, 2)
        """,
        """
        m = use('matrices')

        @theorem
        def it():
            return m.ground_energy_polynomial(((1, 0), (0, 0)), ((0, 1), (-1, 0))) == (1, -1, -1)
        """,
        """
        d = use('density_and_potential')

        @theorem
        def it():
            return d.hohenberg_kohn((1, 2, 1), 2)
        """,
    ],
    "finite_states": [
        """
        start, end, off = (False, False), (True, False), (True, True)
        graph = finite_states([start, end, off], [(start, end)], asynchronous=True)

        @theorem
        def it():
            return graph.reaches([start], end)
        """
    ],
    "gene_reaction": [
        _gene("ATGGCTTAA"),
        # GCC reads as alanine too, so this other gene spells the same protein.
        _gene("ATGGCCTAA"),
        # Animal mitochondria read these three codons as the nucleus does.
        _gene("ATGGCTTAA", "vertebrate_mitochondrial"),
        _gene(None),
    ],
    "hopf": [
        """
        x, y, mu = unknown('x'), unknown('y'), unknown('mu')

        @theorem
        def it():
            return hopf_at([-y + mu*x - x**3, x], [x, y], mu, [0, 0, 0],
                           kind='supercritical', crossing='increasing')
        """
    ],
    "linear_program": [
        """
        @theorem
        def it():
            return optimum((3, 2), [((1, 1), 4), ((1, 0), 2), ((0, 1), 3)]) == 10
        """,
        """
        @theorem
        def it():
            return infeasible([((1, 0), -1)])
        """,
    ],
    "network_production": [
        # B is made from A whatever B costs, so the claims of these two read the same.
        _network('[({"A": 1}, {"B": 1})]', 'weakly_producible(model, ["A"], "B")'),
        _network('[({"A": 1}, {"B": 2})]', 'weakly_producible(model, ["A"], "B")'),
        # B and C make a conserved pool in both, with other weights.
        _network('[({"A": 1, "B": 1}, {"C": 1})]', 'not weakly_producible(model, ["A"], "B")'),
        _network('[({"A": 1, "B": 1}, {"C": 2})]', 'not weakly_producible(model, ["A"], "B")'),
        # The uptake of A holds reaction 1 to 1 mol/s, whatever B may leave at, and whatever
        # higher bound the reaction has.
        _network(
            '[({"A": 1}, {"B": 1})]',
            'at_most(model, bath, {0: 1}) == quantity("1 mol/s")',
            f"{_A_UP}, {_B_OFF}",
        ),
        _network(
            '[({"A": 1}, {"B": 1})]',
            'at_most(model, bath, {0: 1}) == quantity("1 mol/s")',
            f"{_A_UP}, {_B_OFF_MORE}",
        ),
        _network(
            '[({"A": 1}, {"B": 1})]',
            'at_most(model, bath, {0: 1}, flux_bounds={0: (quantity("0 mol/s"), '
            'quantity("3 mol/s"))}) == quantity("1 mol/s")',
            f"{_A_UP}, {_B_OFF}",
        ),
        # Biomass is only used up, so no feed of carbon makes any.
        _network(
            '[({"biomass": 1}, {"carbon": 1})]',
            'cannot_make(model, bath, "biomass")',
            f"{_CARBON_UP.format(1)}, {_BIOMASS_OFF}",
        ),
        _network(
            '[({"biomass": 1}, {"carbon": 1})]',
            'cannot_make(model, bath, "biomass")',
            f"{_CARBON_UP.format(2)}, {_BIOMASS_OFF}",
        ),
        _network(
            '[({"carbon": 1}, {"biomass": 1}), ({"ATP": 1}, {"ADP": 1})]',
            'cannot_make(model, bath, "biomass", flux_bounds={1: (quantity("1 mol/s") / 3, None)})',
            _BIOMASS_OFF,
        ),
    ],
}
"""Programs whose proofs use each rule that writes its own words. Each rule has at least one."""

_WITNESSES: dict[str, set[tuple[str, ...]]] = {
    "finite_spectrum": {("finite_spectrum", "parents")},
    "linear_program": {("linear_program", field) for field in ("primal", "dual", "ray")},
    "network_production": {
        ("production", "witness"),
        *(("production", "program", field) for field in ("primal", "dual", "ray")),
    },
}
"""Data that only shows how a claim holds. Another witness may show the same, in the same words;
everything else that a rule reads is a premise."""


def _premises(rule: str, statement: dict[str, Any]) -> dict[str, Any]:
    """What a statement takes as given: what its rule reads, without the witnesses."""
    kept = copy.deepcopy(
        {field: statement[field] for field in certificates.statement_reader._FIELDS[rule]}
    )
    for path in _WITNESSES.get(rule, ()):
        inside = kept
        for key in path[:-1]:
            inside = inside.get(key, {})
        inside.pop(path[-1], None)
    return kept


def _changed(value: Any, path: tuple[Any, ...] = ()) -> Iterator[tuple[tuple[Any, ...], Any]]:
    """Each way of changing one part of a value: a number, a letter, an item that goes or comes."""
    if isinstance(value, bool):
        yield path, not value
    elif isinstance(value, int):
        yield path, value + 1
        yield path, value - 1
    elif value is None:
        yield path, "0"
        yield path, "1"
    elif isinstance(value, str):
        if re.fullmatch(r"-?[0-9]+(/[0-9]+)?", value):
            yield path, str(Fraction(value) + 1)
        for place, letter in enumerate(value):
            for other in sorted((set(value) | set("ACGTU*M01 ")) - {letter}):
                yield path, value[:place] + other + value[place + 1 :]
        yield path, value + "x"
    elif isinstance(value, list):
        for place, item in enumerate(value):
            for inside, changed in _changed(item, (*path, place)):
                yield inside, [*value[:place], changed, *value[place + 1 :]]
            yield (*path, place), [*value[:place], *value[place + 1 :]]
        if value:
            yield path, [*value, copy.deepcopy(value[-1])]
    elif isinstance(value, dict):
        for key, item in value.items():
            for inside, changed in _changed(item, (*path, key)):
                yield inside, {**value, key: changed}
            yield (*path, key), {k: v for k, v in value.items() if k != key}
            yield (*path, key), {(k + "x" if k == key else k): v for k, v in value.items()}


def test_every_rule_that_writes_its_own_words_has_programs_to_change() -> None:
    assert set(_SAMPLES) == certificates.statement_reader._EXPLICIT_WORDS


@pytest.mark.parametrize("rule", sorted(_SAMPLES))
def test_changing_any_premise_changes_the_words_or_is_refused(rule: str) -> None:
    """A rule that leaves a premise out of its words fails here, unless it refuses every change."""
    unchanged = []
    for source in _SAMPLES[rule]:
        data = _written_alone(source)
        said = certificates.check(data).theorems
        for number, statement in enumerate(data["statements"]):
            if statement["rule"] != rule:
                continue
            fields = {
                field: statement[field] for field in certificates.statement_reader._FIELDS[rule]
            }
            for path, changed in _changed(fields):
                if any(path[: len(witness)] == witness for witness in _WITNESSES.get(rule, ())):
                    continue
                forged = copy.deepcopy(data)
                others = {key: value for key, value in statement.items() if key not in fields}
                forged["statements"][number] = {**others, **changed}
                checked = certificates.check(forged)
                if not checked.problems and checked.theorems == said:
                    unchanged.append((path, changed))
    assert not unchanged, f"{len(unchanged)} changes keep the words, first {unchanged[:3]}"


@pytest.mark.parametrize("rule", sorted(_SAMPLES))
def test_statements_in_the_same_words_rest_on_the_same_premises(rule: str) -> None:
    """Two proofs whose words agree have to have been given the same data, witnesses aside."""
    by_words: dict[str, list[dict[str, Any]]] = {}
    for source in _SAMPLES[rule]:
        data = _written_alone(source)
        [(_, said)] = certificates.check(data).theorems
        [theorem] = data["theorems"]
        for number, lines in zip(theorem["shows"], said, strict=True):
            statement = data["statements"][number]
            assert statement["rule"] == rule
            by_words.setdefault("\n".join(lines), []).append(_premises(rule, statement))
    for text, premises in by_words.items():
        assert all(one == premises[0] for one in premises), text


def _gene_reaction_file() -> dict[str, Any]:
    return _written_alone(_gene("ATGGCTTAA"))


def test_a_gene_name_is_quoted_so_it_cannot_change_the_rule() -> None:
    data = _gene_reaction_file()
    gene = data["statements"][0]["gene_reaction"]
    gene["genes"] = {"a) or (b": gene["genes"]["a"]}
    gene["rule"] = [["a) or (b"]]
    said = words(certificates.check(data))
    assert "given: the reaction uses the gene rule ('a) or (b')" in said
    assert not any("rule (a) or (b)" in line for line in said)


@pytest.mark.parametrize(
    ("change", "what"),
    [
        (lambda gene: gene.update(organism="Test\norganism"), "organism"),
        (lambda gene: gene.update(reaction="O -> O\nexact Boolean rule: none"), "reaction"),
        (lambda gene: gene["genes"]["a"].__setitem__(2, "Fix)\ngiven: a is absent"), "citation"),
        (lambda gene: gene["genes"]["a"].__setitem__(2, "Fixture\u202e"), "citation"),
    ],
)
def test_gene_reaction_text_that_could_forge_a_line_is_refused(
    change: Callable[[dict[str, Any]], None], what: str
) -> None:
    data = _gene_reaction_file()
    change(data["statements"][0]["gene_reaction"])
    problem = why(data)
    assert what in problem and "printable" in problem


def test_a_species_or_medium_name_that_could_forge_a_line_is_refused() -> None:
    data = _written_alone(_SAMPLES["network_production"][0])
    production = data["statements"][0]["production"]
    production["species"] = ["A", "B\nso: anything"]
    production["target"] = "B\nso: anything"
    assert "printable" in why(data)

    data = _written_alone(_SAMPLES["network_production"][4])
    data["statements"][0]["production"]["medium"] = "bath\nso: anything"
    assert "printable" in why(data)


@pytest.mark.parametrize(
    ("text", "why_refused"),
    [
        ("\u3164", "blank or invisible"),
        ("\u2800", "blank or invisible"),
        ("Test\u115forganism", "blank or invisible"),
        ("Test\u034forganism", "blank or invisible"),
        ("Test\ufe0f", "blank or invisible"),
        ("\uff34est organism", "NFKC"),
        ("Test \ufb01x", "NFKC"),
        ("Te\u0455t organism", "one alphabet"),
        ("organism p\u0430th", "one alphabet"),
    ],
)
def test_text_that_looks_blank_or_like_another_word_is_refused(text: str, why_refused: str) -> None:
    """Text from the file reaches the words as it is, so it must not draw nothing."""
    data = _gene_reaction_file()
    data["statements"][0]["gene_reaction"]["organism"] = text
    problem = why(data)
    assert "organism" in problem and why_refused in problem


@pytest.mark.parametrize("text", ["Schr\u00f6dinger", "\u03b1-D-glucose", "E. coli K-12", "\u03bf"])
def test_text_of_one_alphabet_in_each_word_is_taken(text: str) -> None:
    data = _gene_reaction_file()
    data["statements"][0]["gene_reaction"]["organism"] = text
    assert not certificates.check(data).problems
