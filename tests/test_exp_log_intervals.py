"""e to a power and the natural log in the mean value step, `increases`.

The step takes any formula with a rate. These tests hold that to e and log: the bounds that no
named step gives, each named law of ADR 36 from the step alone, and what is still refused.
"""

import json
from copy import deepcopy
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checker import check
from totum.witness import Book

HEAD = """
from totum import *
u, a, b = unknown("u"), unknown("a"), unknown("b")
"""

LAWS = {"exp_zero", "exp_add", "exp_log", "log_exp", "exp_mono", "log_mono", "exp_bound"}
LAWS |= {"log_bound"}


def results(body: str) -> Any:
    return check(dedent(HEAD) + dedent(body), "exp_log_intervals.totum.py")


def written(body: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = results(body)
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        assert book.add(one)
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def accepted(body: str) -> dict[str, Any]:
    """The prover shows it, writes it down, and the second checker accepts the file."""
    data = written(body)
    problems = certificates.check(data).problems
    assert not problems, problems
    return data


def refused_by_prover(body: str) -> None:
    result = results(body)
    assert not result.ok, "it was shown"


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return str(problems[0])


def steps_in(node: Any) -> set[str]:
    """The word of every step of a file, also of the proofs inside `increases`."""
    found: set[str] = set()
    if isinstance(node, dict):
        for one in node.values():
            found |= steps_in(one)
    elif isinstance(node, list):
        if node and isinstance(node[0], str) and node[0] in certificates._STEPS:
            found.add(node[0])
        for one in node:
            found |= steps_in(one)
    return found


# --- Bounds that no named step gives. ---


def test_e_is_above_its_taylor_polynomial_of_the_second_degree() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 0):
                return show(increases(exp(u) - 1 - u - u**2 / 2, by=u, start=0, end=b))
        """)


def test_a_log_is_below_its_tangent_at_any_point_on_the_right() -> None:
    accepted("""
        @theorem
        def it():
            with given(b > 0, a >= b):
                with given(u >= b, u <= a):
                    f = log(b) + u / b - 1 - log(u)
                return show(increases(f, by=u, start=b, end=a))
        """)


def test_a_log_is_below_its_tangent_at_any_point_on_the_left() -> None:
    accepted("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(u >= a, u <= b):
                    f = log(u) - u / b
                return show(increases(f, by=u, start=a, end=b))
        """)


def test_e_times_one_less_the_power_is_not_above_one() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 0, b <= 1):
                return show(increases(1 - exp(u) * (1 - u), by=u, start=0, end=b))
        """)


def test_e_times_one_less_the_power_is_not_above_one_below_zero_too() -> None:
    """The rate of `e^u (1 - u)` is `-u e^u`, which is not below zero to the left of zero."""
    accepted("""
        @theorem
        def it():
            with given(b <= 0):
                return show(increases(exp(u) * (1 - u), by=u, start=b, end=0))
        """)


def test_a_log_is_above_one_less_one_over_the_number() -> None:
    accepted("""
        @theorem
        def right():
            with given(a >= 1):
                with given(u >= 1, u <= a):
                    f = log(u) - 1 + 1 / u
                return show(increases(f, by=u, start=1, end=a))

        @theorem
        def left():
            with given(a > 0, a <= 1):
                with given(u >= a, u <= 1):
                    f = log(u) - 1 + 1 / u
                return show(increases(-f, by=u, start=a, end=1))
        """)


def test_e_is_convex() -> None:
    """Half of `e^a + e^b` is not below e to the half of `a + b`."""
    accepted("""
        @theorem
        def it():
            with given(b >= a):
                f = (exp(a) + exp(u)) / 2 - exp((a + u) / 2)
                return show(increases(f, by=u, start=a, end=b))
        """)


def test_a_taylor_bound_for_e() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 0):
                return show(all(taylor_bound(exp(u), by=u, at=0, end=b, order=2, bound=exp(b))))
        """)


def test_e_climbs_along_the_segment_between_two_powers() -> None:
    """`exp(a) <= exp(b)` for `a <= b`, with e of a formula that moves along the segment."""
    data = accepted("""
        @theorem
        def it():
            with given(b >= a):
                x, t = unknown("x"), unknown("t")
                f = along_segment(exp(x), [x], [a], [b], by=t)
                return show(increases(f, by=t, start=0, end=1))
        """)
    assert not steps_in(data) & LAWS


def test_the_claim_is_used_by_show() -> None:
    """The tangent at `b` is a claim like any other, so `show` takes it in `using`."""
    accepted("""
        @theorem
        def it():
            with given(b > 0, a >= b):
                with given(u >= b, u <= a):
                    f = log(b) + u / b - 1 - log(u)
                tangent = increases(f, by=u, start=b, end=a)
                return show(2 * log(a) <= 2 * log(b) + 2 * a / b - 2, using=[tangent])
        """)


# --- The named laws of ADR 36, from the step alone. ---


FROM_THE_STEP = {
    "e to a power is not below one, to the right of zero": """
        with given(b >= 0):
            return show(increases(exp(u), by=u, start=0, end=b))
        """,
    "e to a sum, times e to the opposite, is e to the rest": """
        with given(a >= 0):
            return show(
                all(mean_value(exp(u + b) * exp(-u), by=u, start=0, end=a, lower=0, upper=0))
            )
        """,
    "e to a power climbs": """
        with given(b >= a):
            return show(increases(exp(u), by=u, start=a, end=b))
        """,
    "the log of a product": """
        with given(b > 0, a >= 1):
            with given(u >= 1, u <= a):
                f = log(u * b) - log(u)
            return show(all(mean_value(f, by=u, start=1, end=a, lower=0, upper=0)))
        """,
    "a log climbs": """
        with given(a > 0, b >= a):
            with given(u >= a, u <= b):
                f = log(u)
            return show(increases(f, by=u, start=a, end=b))
        """,
    "the log of e to a power is the power": """
        with given(a >= 0):
            return show(all(mean_value(log(exp(u)) - u, by=u, start=0, end=a, lower=0, upper=0)))
        """,
    "e to the log of a number is that number": """
        with given(a >= 1):
            with given(u >= 1, u <= a):
                f = exp(log(u)) / u
            return show(all(mean_value(f, by=u, start=1, end=a, lower=0, upper=0)))
        """,
}


@pytest.mark.parametrize("law", FROM_THE_STEP)
def test_a_named_law_follows_from_the_step_alone(law: str) -> None:
    """The file that is accepted has no step that says a law of e or log: the rate is enough."""
    body = "@theorem\ndef it():" + dedent(FROM_THE_STEP[law]).replace("\n", "\n    ")
    data = accepted(body)
    assert "increases" in steps_in(data)
    assert not steps_in(data) & LAWS, steps_in(data) & LAWS


# --- What the prover refuses. ---


def test_refuses_e_above_a_line_that_is_too_steep() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(b >= 0):
                return show(increases(exp(u) - 1 - 2 * u, by=u, start=0, end=b))
        """)


def test_refuses_e_that_falls() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return increases(-exp(u), by=u, start=0, end=1)
        """)


def test_refuses_a_log_between_ends_that_have_zero_between_them() -> None:
    """The log was written for a `u` above zero. Between -1 and 1 it has no value everywhere."""
    refused_by_prover("""
        @theorem
        def it():
            with given(u > 0):
                f = log(u)
            return increases(f, by=u, start=-1, end=1)
        """)


def test_refuses_a_log_that_has_values_at_both_ends_and_none_between() -> None:
    """The log of `u^2` is 0 at -1 and at 1, and has no value at 0. Its rate is `2 / u`."""
    refused_by_prover("""
        @theorem
        def it():
            with given(u > 0):
                f = log(u**2) - 2 * u
            return increases(-f, by=u, start=-1, end=1)
        """)


def test_refuses_a_log_at_an_end_where_it_has_no_value() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(u > 0):
                f = log(u)
            return increases(f, by=u, start=0, end=1)
        """)


def test_a_theorem_with_e_is_put_in_for_another_name() -> None:
    """It was refused before ADR 72, as the second checker had no rule for it. Now `where` may
    put e to a power for it, and the second checker accepts the file."""
    accepted("""
        @theorem
        def first():
            return show(exp(a) > 0)

        @theorem
        def it():
            return show(exp(b) > 0, using=[first.where([(a, b)])])
        """)


# --- The second checker, with a file that was changed. ---


E_CLIMBS = """
    @theorem
    def it():
        return increases(exp(u), by=u, start=0, end=1)
    """

LOG_CLIMBS = """
    @theorem
    def it():
        with given(u >= 1, u <= 2):
            f = log(u)
        return increases(f, by=u, start=1, end=2)
    """


def the_statement(data: dict[str, Any]) -> dict[str, Any]:
    """The statement of the claim. Writing a log shows first that it has a value, as another one."""
    found: dict[str, Any] = next(
        one for one in data["statements"] if "increases" in steps_in(one["proofs"])
    )
    return found


def the_step(data: dict[str, Any]) -> list[Any]:
    [steps] = the_statement(data)["proofs"]
    found: list[Any] = next(one for one in steps if one[0] == "increases")
    return found


def test_the_second_checker_takes_e_to_the_power_zero_at_an_end_as_one() -> None:
    data = accepted(E_CLIMBS)
    atoms = the_statement(data)["atoms"]
    assert {"exp": [["1", []]]} in atoms and {"exp": []} not in atoms


ONE_IS_ABOVE_ZERO = ["sum", ">", [["1", []]], [["1", [], []]]]
"""A step that adds one fact, to put where another was, so that the facts keep their numbers."""


def test_the_second_checker_refuses_e_that_is_not_given_a_value_inside() -> None:
    data = accepted(E_CLIMBS)
    inside = the_step(data)[6]
    found = [n for n, one in enumerate(inside) if one[0] == "exp"]
    assert found
    for n in found:
        inside[n] = ONE_IS_ABOVE_ZERO
    assert "value" in why(data)


def test_the_second_checker_refuses_a_log_that_is_not_given_a_value_inside() -> None:
    data = accepted(LOG_CLIMBS)
    inside = the_step(data)[6]
    logs = {n for n, one in enumerate(the_statement(data)["atoms"]) if "log" in one}
    found = [n for n, one in enumerate(inside) if one[0] == "exists" and one[1] in logs]
    assert found
    for n in found:
        inside[n] = ONE_IS_ABOVE_ZERO
    assert "may have no value inside" in why(data)


def test_the_second_checker_refuses_e_at_an_end_that_is_not_in_the_list() -> None:
    """e at the end `b` is the atom of e to `b`. Make that atom e to something else."""
    data = accepted("""
        @theorem
        def it():
            with given(b >= a):
                return show(increases(exp(u), by=u, start=a, end=b))
        """)
    atoms = the_statement(data)["atoms"]
    names = [one.get("name") for one in atoms]
    e_to_b = atoms.index({"exp": [["1", [[names.index("b"), 1]]]]})
    atoms[e_to_b] = {"exp": [["2", [[names.index("b"), 1]]]]}
    assert why(data)


def test_the_second_checker_refuses_a_log_shown_from_a_fact_about_the_runner() -> None:
    """With u > 0 given for the one runner, log(u) from -1 to 1 would be taken for true."""
    u_, one_over, log_u = [["1", [[0, 1]]]], [["1", [[1, 1]]]], [["1", [[2, 1]]]]
    atoms: list[Any] = [{"name": "u"}, {"inverse": u_}, {"log": u_}]
    inside = [
        ["import", 0],
        ["nonzero", u_, [["1", []]], 2],
        ["exists", 1, 3],
        ["exists", 2, 2],
        ["sum", ">=", one_over, [["1", [], [3, 4]]]],
    ]
    outside = [
        ["given", ">", u_, False],
        ["sum", ">=", [["2", []]], [["2", [], []]]],
        ["nonzero", u_, [["1", []]], 0],
        ["exists", 1, 2],
        ["exists", 2, 0],
        ["increases", 0, [["-1", []]], [["1", []]], log_u, 1, inside],
    ]
    statement = {
        "rule": "numbers",
        "proofs": [outside],
        "given": [[">", u_]],
        "witness": [[0, "1"]],
        "always": [[">=", [["0", []]]]],
        "start": [],
        "throughout": [],
        "goal": [],
        "atoms": atoms,
    }
    theorem = {"name": "it", "file": "", "shows": [0]}
    data = {"format": 1, "theorems": [theorem], "statements": [statement]}
    assert "about the runner" in why(data)


def test_a_file_for_e_that_was_changed_in_one_place_is_never_a_false_claim() -> None:
    """Change each number of a file for e from 0 to 1 by one. What is accepted is true."""
    data = accepted("""
        @theorem
        def it():
            return increases(exp(u) - u, by=u, start=0, end=1)
        """)
    assert E_TO_ONE in the_statement(data)["atoms"]

    def places(node: Any, path: list[Any]) -> list[list[Any]]:
        found = []
        if isinstance(node, list | dict):
            for key, one in node.items() if isinstance(node, dict) else enumerate(node):
                found += places(one, [*path, key])
        elif (isinstance(node, int) and not isinstance(node, bool)) or (
            isinstance(node, str) and node.lstrip("-").isdigit()
        ):
            found.append(path)
        return found

    def at_least(polynomial: Any, atoms: Any) -> Fraction | None:
        """A number that the formula is not below, if it is a number plus a multiple of e."""
        total = Fraction(0)
        for number, powers in polynomial:
            if not powers:
                total += Fraction(number)
            elif len(powers) == 1 and powers[0][1] == 1 and atoms[powers[0][0]] == E_TO_ONE:
                # e is between 2.7 and 2.8.
                times = Fraction(number)
                total += times * (Fraction(27, 10) if times >= 0 else Fraction(28, 10))
            else:
                return None
        return total

    tried = accepted_changes = 0
    for path in places(data["statements"], []):
        for change in (1, -1, 5):
            changed = deepcopy(data)
            target: Any = changed["statements"]
            for key in path[:-1]:
                target = target[key]
            old = target[path[-1]]
            target[path[-1]] = old + change if isinstance(old, int) else str(int(old) + change)
            tried += 1
            if certificates.check(changed).problems:
                continue
            accepted_changes += 1
            now = changed["statements"][0]
            for kind, polynomial in now["always"]:
                least = at_least(polynomial, now["atoms"])
                if least is not None:
                    assert least >= 0 if kind == ">=" else least > 0 if kind == ">" else True
    assert tried > 50 and accepted_changes > 0


E_TO_ONE = {"exp": [["1", []]]}
