"""A polynomial that does not fall on an interval: the mean value theorem and Taylor bounds."""

import json
import math
import random
from copy import deepcopy
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book

HEAD = """
from totum import *
u, v = unknown("u"), unknown("v")
a, b, m = unknown("a"), unknown("b"), unknown("m")
"""


def results(body: str) -> Any:
    return check(dedent(HEAD) + dedent(body), "intervals.totum.py")


def written(body: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = results(body)
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        assert book.add(one)
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def accepted(body: str) -> None:
    """The prover shows it, writes it down, and the second checker accepts the file."""
    problems = certificates.check(written(body)).problems
    assert not problems, problems


def refused_by_prover(body: str) -> None:
    result = results(body)
    assert not result.ok, "it was shown"


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return str(problems[0])


CUBE = """
    @theorem
    def it():
        return increases(u**3, by=u, start=0, end=2)
    """


# --- What is shown. ---


def test_a_cube_does_not_fall_between_0_and_2() -> None:
    accepted(CUBE)


def test_strictly_increasing_from_a_positive_rate() -> None:
    accepted("""
        @theorem
        def it():
            return increases(u, by=u, start=0, end=2, strict=True)
        """)


def test_strict_increase_requires_a_strict_rate_and_interval() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return increases(u**2, by=u, start=0, end=2, strict=True)
        """)


def test_an_interval_may_have_unknown_ends_that_are_in_order() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= a, a >= 0):
                return show(increases(u**3, by=u, start=a, end=b))
        """)


def test_the_mean_value_inequality_for_a_cube() -> None:
    """3 a^2 <= (u^3)' <= 3 b^2 for u from a to b, so both bounds on the change follow."""
    accepted("""
        @theorem
        def it():
            with given(a >= 0, b >= a):
                return all(mean_value(u**3, by=u, start=a, end=b, lower=3 * a**2, upper=3 * b**2))
        """)


def test_the_mean_value_inequality_with_a_name_in_the_function() -> None:
    accepted("""
        @theorem
        def it():
            with given(m >= 1, b >= 0):
                return all(mean_value(u**2 + m * u, by=u, start=0, end=b, lower=m))
        """)


@pytest.mark.parametrize("order", [0, 1, 2, 3])
def test_a_taylor_bound_for_a_quartic(order: int) -> None:
    """u^4 has the fourth derivative 24, so the bound 24 holds for order 3, and 24 b above."""
    bound = {0: "4 * b**3", 1: "12 * b**2", 2: "24 * b", 3: "24"}[order]
    accepted(f"""
        @theorem
        def it():
            with given(b >= 0):
                return all(taylor_bound(u**4, by=u, at=0, end=b, order={order}, bound={bound}))
        """)


def test_taylor_bound_finds_its_own_m() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 0):
                return all(taylor_bound(u**4, by=u, at=0, end=b, order=2))
        """)


def test_a_taylor_bound_at_a_point_that_is_not_zero() -> None:
    accepted("""
        @theorem
        def it():
            with given(a >= 0, b >= a):
                return all(taylor_bound(u**3, by=u, at=a, end=b, order=1, bound=6 * b))
        """)


def test_a_taylor_bound_is_the_remainder_that_is_known() -> None:
    """For order 1 and u^3 at 0, the remainder is b^3 and the bound 6 b gives 3 b^3."""
    accepted("""
        @theorem
        def it():
            with given(b >= 0):
                assert all(taylor_bound(u**3, by=u, at=0, end=b, order=1, bound=6 * b))
                return show(3 * b**3 - b**3 >= 0)
        """)


def test_the_claims_can_be_used_by_show() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 0):
                return show(b**3 >= 0, using=[increases(u**3, by=u, start=0, end=b)])
        """)


# --- What is refused by the prover. ---


def test_refuses_a_cube_that_falls() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return increases(-(u**3), by=u, start=0, end=2)
        """)


def test_refuses_a_square_that_falls_before_it_rises() -> None:
    """u^2 falls on [-2, 0]. The rate 2 u is not below zero only for u >= 0."""
    refused_by_prover("""
        @theorem
        def it():
            return increases(u**2, by=u, start=-2, end=1)
        """)


def test_refuses_to_use_what_is_given_of_the_runner() -> None:
    """With `u >= 0` given, the rate 2 u of u^2 would be shown not below zero from -2 to 1.

    But u runs over the interval, so what is given of u is of no use, and the claim 1 >= 4 would
    be taken for true.
    """
    refused_by_prover("""
        @theorem
        def it():
            with given(u >= 0):
                return show(increases(u**2, by=u, start=-2, end=1))
        """)


def test_refuses_ends_that_are_not_in_order() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return increases(u**3, by=u, start=2, end=0)
        """)


def test_refuses_ends_that_may_not_be_in_order() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return increases(u**3, by=u, start=a, end=b)
        """)


def test_refuses_a_lower_bound_that_is_too_high() -> None:
    """3 b^2 is above the derivative 3 u^2 for u below b."""
    refused_by_prover("""
        @theorem
        def it():
            with given(a >= 0, b >= a):
                return all(mean_value(u**3, by=u, start=a, end=b, lower=3 * b**2))
        """)


def test_refuses_an_upper_bound_that_is_too_low() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(a >= 0, b >= a):
                return all(mean_value(u**3, by=u, start=a, end=b, upper=3 * a**2))
        """)


def test_refuses_a_taylor_bound_that_is_too_small() -> None:
    """The third derivative of u^3 is 6, so the bound 5 is false."""
    refused_by_prover("""
        @theorem
        def it():
            with given(b >= 0):
                return all(taylor_bound(u**3, by=u, at=0, end=b, order=2, bound=5))
        """)


def test_refuses_a_taylor_bound_for_a_point_above_the_end() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(b >= 0):
                return all(taylor_bound(u**3, by=u, at=b, end=0, order=2, bound=6))
        """)


def test_refuses_a_bound_that_is_about_the_runner() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return all(mean_value(u**3, by=u, start=0, end=2, lower=u))
        """)


def test_refuses_ends_that_are_about_the_runner() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return increases(u**3, by=u, start=0, end=u)
        """)


def test_refuses_a_runner_with_a_bound() -> None:
    refused_by_prover("""
        @theorem
        def it():
            w = unknown("w", above=0)
            return increases(w**3, by=w, start=0, end=2)
        """)


def test_refuses_a_runner_that_is_a_wave() -> None:
    refused_by_prover("""
        @theorem
        def it():
            u = unknown("u")
            return increases(u**2, by=sin(u), start=0, end=1)
        """)


def test_refuses_a_runner_that_is_a_whole_number() -> None:
    refused_by_prover("""
        @theorem
        def it():
            k = integer("k")
            return increases(k**2, by=k, start=0, end=1)
        """)


def test_refuses_a_function_that_is_not_a_polynomial() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(u > 0):
                return increases(1 / u, by=u, start=1, end=2)
        """)


# --- What the second checker refuses, in a file that was changed. ---


def cube() -> tuple[dict[str, Any], list[Any]]:
    data = written(CUBE)
    [statement] = data["statements"]
    [steps] = statement["proofs"]
    return data, steps


def test_the_second_checker_refuses_ends_that_are_swapped() -> None:
    """The step says the change from 2 to 0, while the fact says 0 is below 2."""
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    step[2], step[3] = step[3], step[2]
    assert "another thing" in why(data)


def test_the_second_checker_refuses_a_fact_that_the_ends_are_in_order_that_is_false() -> None:
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    step[5] = 0  # The fact 0 says that 2 is not below 0, which is not the one needed.
    steps[0] = ["sum", ">=", [["-2", []]], [["2", [], []]]]
    assert why(data)


def test_the_second_checker_refuses_a_rate_that_is_another_one() -> None:
    """The proof inside shows 3 u^2 >= 0, but the polynomial is now u^4, with rate 4 u^3."""
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    step[4] = [["1", [[0, 4]]]]
    assert "another rate" in why(data)


def test_the_second_checker_refuses_to_make_a_nonstrict_increase_strict() -> None:
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    step.append(True)
    assert why(data)


def test_the_second_checker_refuses_a_polynomial_that_has_a_least_in_it() -> None:
    """A least has no rate. (A root has one, where it is shown not to be zero: see below.)"""
    data, steps = cube()
    [statement] = data["statements"]
    statement["atoms"].append({"least": [[["1", [[0, 1]]]]]})
    step = next(one for one in steps if one[0] == "increases")
    step[4] = [["1", [[1, 1]]]]
    assert "only of a polynomial in unknowns" in why(data)


def test_the_second_checker_refuses_a_runner_with_a_bound() -> None:
    data, _ = cube()
    [statement] = data["statements"]
    statement["atoms"][0]["above"] = "0"
    assert "bound" in why(data)


def test_the_second_checker_refuses_a_runner_that_is_not_an_unknown() -> None:
    data, steps = cube()
    [statement] = data["statements"]
    statement["atoms"].append({"root": [["1", [[0, 2]]]]})
    step = next(one for one in steps if one[0] == "increases")
    step[1] = 1
    assert "only over an unknown" in why(data)


def test_the_second_checker_refuses_an_end_that_is_about_the_runner() -> None:
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    step[3] = [["1", [[0, 1]]]]
    assert "may not be about the unknown that runs" in why(data)


def test_the_second_checker_refuses_an_end_that_is_about_the_runner_inside_a_root() -> None:
    data, steps = cube()
    [statement] = data["statements"]
    statement["atoms"].append({"root": [["1", [[0, 2]]]]})
    step = next(one for one in steps if one[0] == "increases")
    step[3] = [["1", [[1, 1]]]]
    assert why(data)


def test_the_second_checker_refuses_an_import_outside_an_increase() -> None:
    data, steps = cube()
    steps.insert(0, ["import", 0])
    assert "only the proof of an increase takes this" in why(data)


def test_the_second_checker_refuses_an_import_of_a_fact_that_is_not_there() -> None:
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    step[6].insert(0, ["import", 99])
    assert "no such fact outside" in why(data)


def test_the_second_checker_refuses_a_given_inside() -> None:
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    step[6].insert(0, ["given", ">=", [["1", [[0, 1]]]], True])
    assert why(data)


def false_square() -> dict[str, Any]:
    """u^2 from -2 to 1, with `u >= 0` given. The proof inside would take that for the runner."""
    ends = [["-2", []]], [["1", []]]
    inside = [["import", 0], ["sum", ">=", [["2", [[0, 1]]]], [["2", [2], []]]]]
    return add_normalized_construction(
        {
            "format": 2,
            "theorems": [{"name": "it", "file": "", "shows": [0]}],
            "statements": [
                {
                    "rule": "numbers",
                    "proofs": [
                        [
                            ["given", ">=", [["1", [[0, 1]]]], False],
                            ["sum", ">=", [["3", []]], [["3", [], []]]],
                            ["increases", 0, ends[0], ends[1], [["1", [[0, 2]]]], 1, inside],
                        ]
                    ],
                    "given": [[">=", [["1", [[0, 1]]]]]],
                    "always": [[">=", [["-3", []]]]],
                    "start": [],
                    "throughout": [],
                    "goal": [],
                    "atoms": [{"name": "u"}],
                }
            ],
        }
    )


def test_the_second_checker_refuses_a_rate_shown_from_what_is_given_of_the_runner() -> None:
    """The false claim that 1 - 4 >= 0, from u >= 0 taken for the runner, is refused.

    The given has a witness, as every given must, so the file is refused for the claim itself."""
    data = false_square()
    data["statements"][0]["witness"] = [[0, "1"]]
    assert "about the runner" in why(data)


def test_the_second_checker_accepts_the_same_claim_when_it_is_true() -> None:
    """The same shape of file, for u^2 from 0 to 1, with the facts of the runner, is accepted."""
    data = false_square()
    [statement] = data["statements"]
    [steps] = statement["proofs"]
    step = steps[2]
    step[2] = []
    step[6] = [["sum", ">=", [["2", [[0, 1]]]], [["2", [0], []]]]]
    statement["always"] = [[">=", [["1", []]]]]
    statement["given"] = []
    statement["construction"] = [["always", 0, [["number", "1"]]]]
    steps[:] = [["sum", ">=", [["1", []]], [["1", [], []]]], steps[2]]
    steps[1][5] = 0
    steps[0] = ["sum", ">=", [["1", []]], [["1", [], []]]]
    assert not certificates.check(data).problems


def test_the_second_checker_refuses_a_proof_of_the_rate_that_is_not_complete() -> None:
    data, steps = cube()
    step = next(one for one in steps if one[0] == "increases")
    del step[6][1:]
    assert why(data)


def test_a_file_that_was_changed_in_one_place_is_never_a_false_claim() -> None:
    """Change each number of the cube file by one, in turn. A change that is accepted is true.

    The claim is a number, as the cube has no unknowns outside the proof, so it can be read off.
    """
    data, _ = cube()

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
            [(kind, polynomial)] = changed["statements"][0]["always"]
            if all(not powers for _, powers in polynomial):
                value = sum(Fraction(number) for number, _ in polynomial)
                assert (value >= 0) if kind == ">=" else (value > 0) if kind == ">" else True
    assert tried > 50 and accepted_changes > 0


# --- Waves, roots, and division, with a proof that each has a value between the ends. ---


def test_a_wave_does_not_fall_where_its_rate_is_not_below_zero() -> None:
    accepted("""
        @theorem
        def it():
            return increases(u + sin(u), by=u, start=0, end=2)
        """)


def test_a_chord_bound_for_the_sine_from_the_mean_value_theorem() -> None:
    """|sin b - sin a| <= b - a, as |cos| <= 1."""
    accepted("""
        @theorem
        def it():
            with given(b >= a):
                return show(all(mean_value(sin(u), by=u, start=a, end=b, lower=-1, upper=1)))
        """)


def test_a_taylor_bound_for_the_sine() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 0):
                return show(all(taylor_bound(sin(u), by=u, at=0, end=b, order=3, bound=1)))
        """)


def test_a_wave_at_an_exact_angle_as_an_end() -> None:
    """The ends are exact: sin(pi / 2) is 1, and it is the checker that rebuilds that value."""
    accepted("""
        @theorem
        def it():
            with given(pi_angle > 0):
                return show(increases(sin(u) + 2 * u, by=u, start=0, end=pi_angle / 2))
        """)


def test_one_over_the_runner_does_not_rise_where_it_is_above_zero_between_the_ends() -> None:
    accepted("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(u >= a, u <= b):
                    f = 1 / u
                return show(increases(-f, by=u, start=a, end=b))
        """)


def test_a_quotient_has_the_taylor_bound_that_its_derivatives_give() -> None:
    accepted("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(u >= a, u <= b):
                    f = 1 / u
                return show(all(taylor_bound(f, by=u, at=a, end=b, order=1, bound=2 / a**3)))
        """)


def test_a_root_of_what_is_above_zero_between_the_ends() -> None:
    accepted("""
        @theorem
        def it():
            with given(a >= 0, b >= a):
                with given(u >= a, u <= b):
                    f = (u**2 + 1).square_root()
                return show(increases(f, by=u, start=a, end=b))
        """)


def test_a_bound_on_the_rate_may_be_a_quotient() -> None:
    accepted("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(u >= a, u <= b):
                    f = 1 / u
                return show(all(mean_value(f, by=u, start=a, end=b, lower=-1 / a**2, upper=0)))
        """)


def test_a_function_of_two_unknowns_along_the_segment_between_two_points() -> None:
    """x y from (0, 0) to (p, q) with p, q >= 0: F(t) = t^2 p q, which does not fall."""
    accepted("""
        @theorem
        def it():
            x, y, p, q, t = (unknown(n) for n in ("x", "y", "p", "q", "t"))
            with given(p >= 0, q >= 0):
                F = along_segment(x * y, [x, y], [0, 0], [p, q], by=t)
                return show(increases(F, by=t, start=0, end=1))
        """)


def test_the_segment_gives_the_mean_value_inequality_for_a_quotient() -> None:
    """f = 1 / (x + 1) along a segment: f(1) - f(0) <= 0, if x only grows, from 0 to p."""
    accepted("""
        @theorem
        def it():
            x, p, t = (unknown(n) for n in ("x", "p", "t"))
            with given(p >= 0):
                with given(x >= 0):
                    f = 1 / (x + 1)
                F = along_segment(f, [x], [0], [p], by=t)
                return show(all(mean_value(F, by=t, start=0, end=1, upper=0)))
        """)


# --- What is refused: a value that the proof does not show, between the ends. ---


def test_refuses_one_over_the_runner_where_the_runner_may_be_zero() -> None:
    """1 / u is built for u > 0, but the ends -1 and 1 are not."""
    refused_by_prover("""
        @theorem
        def it():
            with given(u > 0):
                f = 1 / u
            return increases(-f, by=u, start=-1, end=1)
        """)


def test_refuses_one_over_the_runner_where_it_is_zero_at_one_end() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(u > 0):
                f = 1 / u
            return increases(-f, by=u, start=0, end=1)
        """)


def test_refuses_a_root_of_what_may_be_below_zero_between_the_ends() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(u >= 0):
                f = u.square_root()
            return increases(f, by=u, start=-1, end=1)
        """)


def test_refuses_a_root_at_zero_where_its_rate_has_no_value() -> None:
    """sqrt(u) is not differentiable at 0, and it is refused there, though it does not fall."""
    refused_by_prover("""
        @theorem
        def it():
            with given(u >= 0):
                f = u.square_root()
            return increases(f, by=u, start=0, end=1)
        """)


def test_refuses_a_quotient_that_falls() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(u >= a, u <= b):
                    f = 1 / u
                return show(increases(f, by=u, start=a, end=b))
        """)


def test_refuses_a_wave_that_falls() -> None:
    refused_by_prover("""
        @theorem
        def it():
            return increases(sin(u), by=u, start=0, end=4)
        """)


def test_refuses_a_chord_bound_that_is_too_small() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(b >= a):
                return show(all(mean_value(sin(u), by=u, start=a, end=b, upper=exact("1/2"))))
        """)


def test_refuses_a_taylor_bound_on_a_quotient_that_is_too_small() -> None:
    """f'' = 2 / u^3 is above 1 / a^3, for u near a."""
    refused_by_prover("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(u >= a, u <= b):
                    f = 1 / u
                return show(all(taylor_bound(f, by=u, at=a, end=b, order=1, bound=1 / a**3)))
        """)


def test_refuses_a_segment_whose_points_are_about_the_parameter() -> None:
    refused_by_prover("""
        @theorem
        def it():
            x, t = unknown("x"), unknown("t")
            return increases(along_segment(x, [x], [t], [1], by=t), by=t, start=0, end=1)
        """)


# --- The second checker, with a file that was changed. ---


def reciprocal() -> tuple[dict[str, Any], list[Any]]:
    """1 / u from a to b, with a > 0 given, and the steps of the claim."""
    data = written("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(u >= a, u <= b):
                    f = 1 / u
                return show(increases(-f, by=u, start=a, end=b))
        """)
    [statement] = data["statements"]
    [steps] = statement["proofs"]
    return data, steps


def test_the_second_checker_accepts_the_reciprocal_it_was_given() -> None:
    data, _ = reciprocal()
    assert not certificates.check(data).problems


def test_the_second_checker_refuses_a_reciprocal_that_is_not_shown_to_have_a_value_inside() -> None:
    """Take away the step that says that one over the runner has a value, from the proof inside."""
    data, steps = reciprocal()
    step = next(one for one in steps if one[0] == "increases")
    inside = step[6]
    found = next(i for i, one in enumerate(inside) if one[0] == "exists")
    del inside[found]
    assert why(data)


def test_the_second_checker_refuses_a_reciprocal_at_an_end_that_has_no_value() -> None:
    """The step that makes one over `a` have a value, outside, is taken away."""
    data, steps = reciprocal()
    [statement] = data["statements"]
    atoms = statement["atoms"]
    one_over_a = next(i for i, atom in enumerate(atoms) if atom == {"inverse": [["1", [[0, 1]]]]})
    found = next(i for i, one in enumerate(steps) if one[0] == "exists" and one[1] == one_over_a)
    steps[found] = ["sum", ">", [["1", []]], [["1", [], []]]]
    assert why(data)


def test_the_second_checker_refuses_an_end_atom_that_is_not_in_the_list() -> None:
    """The end `a` gives one over `a`. Make that atom one over something else."""
    data, _ = reciprocal()
    [statement] = data["statements"]
    atoms = statement["atoms"]
    one_over_a = next(i for i, atom in enumerate(atoms) if atom == {"inverse": [["1", [[0, 1]]]]})
    atoms[one_over_a] = {"inverse": [["1", [[0, 1]]], ["1", []]]}
    assert why(data)


def test_the_second_checker_refuses_a_reciprocal_shown_from_a_fact_about_the_runner() -> None:
    """With u > 0 given for the one runner, 1 / u from -1 to 1 would be taken for true."""
    atoms: list[Any] = [{"name": "u"}, {"inverse": [["1", [[0, 1]]]]}]
    inside = [
        ["import", 0],
        ["nonzero", [["1", [[0, 1]]]], [["1", []]], 2],
        ["exists", 1, 3],
        ["sum", ">=", [["1", [[1, 2]]]], [["1", [], []]]],
    ]
    data: dict[str, Any] = {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [
            {
                "rule": "numbers",
                "proofs": [
                    [
                        ["given", ">", [["1", [[0, 1]]]], False],
                        ["sum", ">=", [["2", []]], [["2", [], []]]],
                        ["nonzero", [["1", [[0, 1]]]], [["1", []]], 0],
                        ["exists", 1, 2],
                        [
                            "increases",
                            0,
                            [["-1", []]],
                            [["1", []]],
                            [["-1", [[1, 1]]]],
                            1,
                            inside,
                        ],
                    ]
                ],
                "given": [[">", [["1", [[0, 1]]]]]],
                "always": [[">=", [["-2", []]]]],
                "start": [],
                "throughout": [],
                "goal": [],
                "atoms": atoms,
            }
        ],
    }
    add_normalized_construction(data)
    data["statements"][0]["witness"] = [[0, "1"]]
    assert "about the runner" in why(data)


def test_the_second_checker_refuses_a_root_that_is_not_shown_to_be_above_zero_inside() -> None:
    """Take away the steps that say that the root, and one over it, have a value inside."""
    data = written("""
        @theorem
        def it():
            with given(a >= 0, b >= a):
                with given(u >= a, u <= b):
                    f = (u**2 + 1).square_root()
                return show(increases(f, by=u, start=a, end=b))
        """)
    [statement] = data["statements"]
    [steps] = statement["proofs"]
    step = next(one for one in steps if one[0] == "increases")
    inside = step[6]
    kept = [one for one in inside if one[0] != "exists"]
    assert len(kept) < len(inside)
    step[6] = kept
    assert why(data)


def test_a_file_for_a_quotient_that_was_changed_in_one_place_is_never_a_false_claim() -> None:
    """Change each number of a file for 1 / u from 1 to 2 by one. What is accepted is true."""
    body = """
        @theorem
        def it():
            with given(u >= 1, u <= 2):
                f = 1 / u
            return increases(-f, by=u, start=1, end=2)
        """
    data = written(body)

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
            for kind, polynomial in changed["statements"][0]["always"]:
                if all(not powers for _, powers in polynomial):
                    value = sum(Fraction(number) for number, _ in polynomial)
                    assert (value >= 0) if kind == ">=" else (value > 0) if kind == ">" else True
    assert tried > 50 and accepted_changes > 0


def test_a_taylor_bound_with_a_help_that_is_a_function_of_the_runner() -> None:
    """f = sqrt(u^2 + 1) has f'' = (u^2 + 1)^(-3/2), at most 1: the help is shown for a runner."""
    accepted("""
        @theorem
        def it():
            with given(b >= 0):
                f = (u**2 + 1).square_root()
                helps = [lambda x: (x**2 + 1).square_root() >= 1]
                return show(all(taylor_bound(f, by=u, at=0, end=b, order=1, bound=1, using=helps)))
        """)


def test_refuses_a_taylor_bound_with_a_help_for_the_runner_that_is_not_so() -> None:
    refused_by_prover("""
        @theorem
        def it():
            with given(b >= 0):
                f = (u**2 + 1).square_root()
                helps = [lambda x: (x**2 + 1).square_root() >= 2]
                return show(all(taylor_bound(f, by=u, at=0, end=b, order=1, bound=1, using=helps)))
        """)


def test_refuses_a_taylor_bound_for_a_root_that_is_too_small() -> None:
    """f''(0) is 1, so the bound 1/2 is refused."""
    refused_by_prover("""
        @theorem
        def it():
            with given(b >= 0):
                f = (u**2 + 1).square_root()
                helps = [lambda x: (x**2 + 1).square_root() >= 1]
                half = exact("1/2")
                claims = taylor_bound(f, by=u, at=0, end=b, order=1, bound=half, using=helps)
                return show(all(claims))
        """)


def test_the_sine_lies_above_its_chord_on_a_quarter_turn() -> None:
    """Jordan's inequality, sin e >= 2 e / pi for e in [0, pi / 2], from Taylor bounds.

    It rests on 3 < pi < 16/5, which is given: the exact pi has the values of its waves and no
    value of its own. For e up to 13/10 the Taylor bound of the sine at 0 is enough. Above that the
    chord minus the sine falls toward pi / 2, where it is 0, as the cosine is below 2 / pi there.
    """
    accepted("""
        @theorem
        def it():
            e, w = unknown("e"), unknown("w")
            pi = pi_angle
            with given(pi > 3, pi < exact("16/5"), e >= 0, 2 * e <= pi):
                if e <= exact("13/10"):
                    low = taylor_bound(sin(u), by=u, at=0, end=e, order=4, bound=1)
                    s1 = sin(e) >= e - e**3 / 6 - e**5 / 120
                    s2 = e - e**3 / 6 - e**5 / 120 >= 2 * e / 3
                    s3 = 2 * e / 3 >= 2 * e / pi
                    return show(sin(e) >= 2 * e / pi, using=[*low, s1, s2, s3])
                cosine = taylor_bound(cos(w), by=w, at=0, end=u, order=4, bound=1)
                bound = 1 - u**2 / 2 + u**4 / 24 + u**5 / 120 <= exact("3/5")
                chord = 2 * u / pi - sin(u)
                return show(increases(chord, by=u, start=e, end=pi / 2, using=[*cosine, bound]))
        """)


def test_refuses_the_sine_chord_even_with_the_bounds_on_pi() -> None:
    """It needs 3 < pi < 16/5 beside the waves, which no search puts together by itself."""
    refused_by_prover("""
        @theorem
        def it():
            e = unknown("e")
            with given(e >= 0, 2 * e <= pi_angle, pi_angle > 0):
                return show(sin(e) >= 2 * e / pi_angle)
        """)


def test_a_wave_at_an_end_that_is_a_sum_of_angles_is_taken() -> None:
    """The second checker has the addition law at an end now, so the prover claims what the file
    shows. This test pinned the refusal while the checker had no such law."""
    accepted("""
        @theorem
        def it():
            p, q = angle("p"), angle("q")
            with given(p >= 1, q >= 1):
                return show(increases(sin(u) + 2 * u, by=u, start=0, end=p + q))
        """)


def test_an_end_that_is_a_sum_is_still_refused_by_the_prover_for_a_division() -> None:
    """One over something at an end is still one atom of that end, so a sum there is refused."""
    result = results("""
        @theorem
        def it():
            p, q = unknown("p"), unknown("q")
            with given(p >= 1, q >= 1):
                return show(increases(u - 1 / (u**2 + 1), by=u, start=0, end=p + q))
        """)
    assert not result.ok
    assert "for a formula that divides, has to be one term" in str(result.problems[0])


def test_one_over_a_zero_constant_at_an_end_is_refused_not_a_crash() -> None:
    """A forged formula with a zero that is written as a term must be refused cleanly."""
    atoms = [
        certificates.Atom("unknown", "u"),
        certificates.Atom("inverse", "i", of={((0, 1),): Fraction(1)}),
    ]
    with pytest.raises(certificates.Refused):
        certificates.formulas._at(atoms, {((1, 1),): Fraction(1)}, 0, {(): Fraction(0)})


@pytest.mark.parametrize(
    ("formula", "start", "end"),
    [
        ("sin(u) + 2 * u", "0", "2 * a"),
        ("sin(u) + 2 * u", "0", "3 * a / 2"),
        ("sin(u) + 2 * u", "-a", "a"),
        ("2 * u - cos(u)", "-a", "2 * a"),
        ("2 * u - cos(u)", "0", "3 * a"),
        ("sin(u) + 2 * u", "0", "a + b"),
        ("sin(u) + 2 * u", "-b", "2 * a + b / 3"),
        ("sin(u) + 2 * u", "0", "a + 2"),
        ("sin(u) + 2 * u", "0", "a + pi_angle / 2"),
        ("sin(2 * u) + 4 * u", "-a", "a + b"),
    ],
)
def test_an_end_that_is_the_opposite_a_multiple_or_a_sum_is_taken_for_a_wave(
    formula: str, start: str, end: str
) -> None:
    """The prover writes `sin(2 a)` with the waves of `a`. The second checker makes the wave of
    an end by the same laws from the waves in the list, so the file shows what the prover claims."""
    accepted(f"""
        @theorem
        def it():
            with given(a >= 0, b >= 0, pi_angle > 0):
                return show(increases({formula}, by=u, start={start}, end={end}))
        """)


@pytest.mark.parametrize(
    "claim",
    [
        "mean_value(sin(u), by=u, start=-a, end=a, lower=-1, upper=1)",
        "mean_value(sin(u), by=u, start=a, end=a + b, lower=-1, upper=1)",
        "taylor_bound(sin(u), by=u, at=0, end=2 * a, order=3, bound=1)",
        "taylor_bound(cos(u), by=u, at=-a, end=a, order=2, bound=1)",
    ],
)
def test_a_chord_and_a_taylor_bound_take_such_ends_too(claim: str) -> None:
    accepted(f"""
        @theorem
        def it():
            with given(a >= 0, b >= 0):
                return show(all({claim}))
        """)


def test_an_end_whose_wave_is_one_wave_is_taken() -> None:
    """A number, a name, and one part of a name. What counts is the angle of the wave at the end,
    so half of the runner may end at twice a name, and twice the runner at a name."""
    for formula, end in (
        ("sin(u) + 2 * u", "2"),
        ("sin(u) + 2 * u", "a"),
        ("sin(u) + 2 * u", "a / 2"),
        ("2 * sin(u / 2) + 2 * u", "2 * a"),
        ("sin(2 * u) + 4 * u", "a"),
    ):
        accepted(f"""
            @theorem
            def it():
                with given(a >= 0):
                    return show(increases({formula}, by=u, start=0, end={end}))
            """)


def _waves_of(*angles: dict[Any, Fraction]) -> list[certificates.Atom]:
    """Three unknowns, `u`, `a` and `b`, the two waves of `u`, and the two waves of each angle."""
    atoms = [certificates.Atom("unknown", name) for name in ("u", "a", "b")]
    for of in ({((0, 1),): Fraction(1)}, *angles):
        atoms += [certificates.Atom("sin", of=of), certificates.Atom("cos", of=of)]
    return atoms


_U, _A, _B = ((n, 1) for n in range(3))
_SIN_U: dict[Any, Fraction] = {((3, 1),): Fraction(1)}
_COS_U: dict[Any, Fraction] = {((4, 1),): Fraction(1)}


def test_the_checker_makes_a_wave_at_an_end_by_the_laws_of_waves() -> None:
    """With s, c for the waves of `a` (atoms 5, 6) and t, d for those of `b` (atoms 7, 8)."""
    atoms = _waves_of({(_A,): Fraction(1)}, {(_B,): Fraction(1)})
    s, c, t, d = (((n, 1),) for n in (5, 6, 7, 8))
    at = certificates.formulas._at
    # The opposite angle turns the sine and keeps the cosine.
    assert at(atoms, _SIN_U, 0, {(_A,): Fraction(-1)}) == {s: -1}
    assert at(atoms, _COS_U, 0, {(_A,): Fraction(-1)}) == {c: 1}
    # A double angle, with each sine squared written as one less the cosine squared.
    assert at(atoms, _SIN_U, 0, {(_A,): Fraction(2)}) == {(*s, *c): 2}
    assert at(atoms, _COS_U, 0, {(_A,): Fraction(2)}) == {((6, 2),): 2, (): -1}
    assert at(atoms, _COS_U, 0, {(_A,): Fraction(-3)}) == {((6, 3),): 4, c: -3}
    # A sum, and a difference.
    assert at(atoms, _SIN_U, 0, {(_A,): Fraction(1), (_B,): Fraction(1)}) == {
        (*s, *d): 1,
        (*c, *t): 1,
    }
    assert at(atoms, _COS_U, 0, {(_A,): Fraction(1), (_B,): Fraction(-1)}) == {
        (*c, *d): 1,
        (*s, *t): 1,
    }


def test_the_checker_takes_the_atom_of_a_part_of_an_angle() -> None:
    """`3 a / 2` is three times `a / 2`, and not a multiple of `a`."""
    half = _waves_of({(_A,): Fraction(1, 2)})
    assert certificates.formulas._at(half, _SIN_U, 0, {(_A,): Fraction(3, 2)}) == {
        ((5, 1), (6, 2)): 4,
        ((5, 1),): -1,
    }
    whole = _waves_of({(_A,): Fraction(1)})
    with pytest.raises(certificates.Refused, match="an atom at an end is not in the list"):
        certificates.formulas._at(whole, _SIN_U, 0, {(_A,): Fraction(3, 2)})
    # With both in the list, the one that takes the fewest steps is used, as the prover does.
    both = _waves_of({(_A,): Fraction(1, 2)}, {(_A,): Fraction(1)})
    assert certificates.formulas._at(both, _SIN_U, 0, {(_A,): Fraction(2)}) == {((7, 1), (8, 1)): 2}
    # An atom of the angle itself comes before any law, as it always did.
    own = _waves_of({(_A,): Fraction(1)}, {(_A,): Fraction(2)})
    assert certificates.formulas._at(own, _SIN_U, 0, {(_A,): Fraction(2)}) == {((7, 1),): 1}


def test_the_checker_asks_for_each_wave_that_a_law_needs() -> None:
    atoms = _waves_of({(_A,): Fraction(1)})
    refused = pytest.raises(certificates.Refused, match="an atom at an end is not in the list")
    without_cosine = [one for n, one in enumerate(atoms) if n != 6]
    # The sine of the opposite angle needs the sine alone. A double angle needs both.
    assert certificates.formulas._at(without_cosine, _SIN_U, 0, {(_A,): Fraction(-1)}) == {
        ((5, 1),): -1
    }
    with refused:
        certificates.formulas._at(without_cosine, _SIN_U, 0, {(_A,): Fraction(2)})
    # So does a sum, of every angle in it: `b` has no waves here.
    with refused:
        certificates.formulas._at(atoms, _SIN_U, 0, {(_A,): Fraction(1), (_B,): Fraction(1)})
    # A root of the angle is no wave of it, and neither is a wave of another angle.
    rooted = [*atoms[:5], certificates.Atom("root", of={(_A,): Fraction(1)}), atoms[6]]
    with refused:
        certificates.formulas._at(rooted, _SIN_U, 0, {(_A,): Fraction(2)})
    with refused:
        certificates.formulas._at(atoms, _SIN_U, 0, {(_B,): Fraction(2)})
    with refused:
        certificates.formulas._at(atoms, _SIN_U, 0, {(_A, _B): Fraction(2)})


def test_a_term_of_an_end_with_zero_in_front_adds_nothing() -> None:
    """A file may write `0 a`. The sine of that is 0, and not the sine of `a`."""
    atoms = _waves_of({(_A,): Fraction(1)}, {(_B,): Fraction(1)})
    zero_a: dict[Any, Fraction] = {(_A,): Fraction(0), (_B,): Fraction(2)}
    assert certificates.formulas._at(atoms, _SIN_U, 0, zero_a) == {((7, 1), (8, 1)): 2}
    only_zero: dict[Any, Fraction] = {(_A,): Fraction(0)}
    assert certificates.formulas._at(atoms, _SIN_U, 0, only_zero) == {}
    assert certificates.formulas._at(atoms, _COS_U, 0, only_zero) == {(): 1}
    # The law itself does not rely on whoever calls it to have left such a term out.
    assert certificates.formulas._wave_by_laws(atoms, "sin", zero_a) == {((7, 1), (8, 1)): 2}
    assert certificates.formulas._wave_by_laws(atoms, "cos", only_zero) == {(): 1}


def test_random_ends_give_the_waves_that_floats_give() -> None:
    """Whatever the checker makes of a wave at an end has the value of that wave, for 300 ends."""
    draw = random.Random(51)
    parts: list[dict[Any, Fraction]] = [
        {(_A,): Fraction(1, 2)},
        {(_B,): Fraction(1, 3)},
        {(_A, _B): Fraction(1)},
        {(): Fraction(2)},
        {(): Fraction(-1, 2)},
    ]
    atoms = _waves_of(*parts)
    for _ in range(300):
        a, b = draw.uniform(-3, 3), draw.uniform(-3, 3)
        end: dict[Any, Fraction] = {}
        angle = 0.0
        for monomial, size in (((_A,), a), ((_B,), b), ((_A, _B), a * b)):
            unit = next(of[monomial] for of in parts if monomial in of)
            count = draw.randint(-4, 4)
            if count and draw.random() < 0.7:
                end[monomial] = count * unit
                angle += float(count * unit) * size
        number = draw.choice([None, Fraction(2), Fraction(-1, 2)])
        if number is not None:
            end[()] = number
            angle += float(number)
        if not end or end in parts:
            continue
        values = {0: 0.0, 1: a, 2: b}
        for n, one in enumerate(atoms):
            if one.kind in ("sin", "cos"):
                at = sum(
                    float(share) * math.prod(values[x] ** power for x, power in monomial)
                    for monomial, share in one.of.items()
                )
                values[n] = math.sin(at) if one.kind == "sin" else math.cos(at)
        for wave, real in ((_SIN_U, math.sin), (_COS_U, math.cos)):
            made = certificates.formulas._at(atoms, wave, 0, end)
            total = sum(
                float(share) * math.prod(values[x] ** power for x, power in monomial)
                for monomial, share in made.items()
            )
            assert abs(total - real(angle)) < 1e-9, (end, made)


def test_a_written_end_that_was_changed_is_refused() -> None:
    data = written("""
        @theorem
        def it():
            with given(a >= 0):
                return show(increases(sin(u) + 2 * u, by=u, start=-a, end=2 * a))
        """)
    assert not certificates.check(data).problems
    text = json.dumps(data)
    step = next(
        step
        for proofs in data["statements"][0]["proofs"]
        for step in proofs
        if step[0] == "increases"
    )
    assert step[3] == [["2", [[0, 1]]]], text[:400]
    # At three times the angle the wave is another one, and the goal is no longer what is shown.
    step[3] = [["3", [[0, 1]]]]
    assert certificates.check(data).problems


def test_a_taylor_bound_uses_a_help_whose_proof_needs_theorems_at_the_end_and_the_runner() -> None:
    """A help that is a function shows what it returns with theorems, as `show(..., using=[...])`.

    That search alone does not find the proof, so the claim has to be asked of the runner inside
    each order, and of the end where the top claim is, and not from the claim as it was written.
    The distance from a point of a segment is at least s times the distance of its start, so the
    root has a value there, and the second derivative of the distance is at most r^2 / (s d).
    """
    accepted("""
        from fractions import Fraction

        x = unknown("x")
        y = unknown("y")
        r = unknown("r")
        s = unknown("s")
        t = unknown("t")
        u = unknown("u")
        v = unknown("v")
        dist = sqrt(x ** 2 + y ** 2)
        dist2 = x ** 2 + y ** 2

        A1, A2, B1, B2 = unknown("A1"), unknown("A2"), unknown("B1"), unknown("B2")
        A, D, E = unknown("A"), unknown("D"), unknown("E")


        @theorem
        def reverse_triangle_2d():
            return show(
                sqrt((A1 + B1) ** 2 + (A2 + B2) ** 2)
                >= sqrt(A1 ** 2 + A2 ** 2) - sqrt(B1 ** 2 + B2 ** 2)
            )


        @theorem
        def bound_by_scaled_root():
            with given(D >= 0, E >= 0, A ** 2 <= D ** 2 * E):
                return show(A <= D * sqrt(E))


        @theorem
        def tr_root_eq():
            with given(t >= 0, r >= 0):
                return show(sqrt((t * r) ** 2 + 0 ** 2) == t * r)


        @theorem
        def dist_minus_tr_bound():
            with given(
                dist > 0, t >= 0, r >= 0, example=[x == 2, y == 0, t == Fraction(1, 2), r == 1]
            ):
                rt = reverse_triangle_2d.where([(A1, x), (A2, y), (B1, t * r), (B2, 0)])
                eq = tr_root_eq
                return show(sqrt((x + t * r) ** 2 + y ** 2) >= dist - t * r, using=[rt, eq])


        @theorem
        def r_le_scaled_dist():
            with given(
                s < 1, r >= 0, r ** 2 <= (1 - s) ** 2 * dist2,
                example=[x == 2, y == 0, r == 1, s == Fraction(1, 2)],
            ):
                bound = bound_by_scaled_root.where([(A, r), (D, 1 - s), (E, dist2)])
                return show(r <= (1 - s) * dist, using=[bound])


        @theorem
        def segment_stays_beyond_sR():
            # |Y + t h| >= s|Y| for 0 <= t <= 1, s = 1-theta, |h| <= theta|Y|: the lemma the `using`
            # hint below needs, substituting taylor_bound's runner in for `t`.
            with given(
                dist > 0, s > 0, s < 1, r >= 0, r ** 2 <= (1 - s) ** 2 * dist2, t >= 0, t <= 1,
                example=[x == 2, y == 0, r == 1, s == Fraction(1, 2), t == Fraction(1, 2)],
            ):
                far = dist_minus_tr_bound
                close = r_le_scaled_dist
                return show(sqrt((x + t * r) ** 2 + y ** 2) >= s * dist, using=[far, close, t])



        @theorem
        def distance_second_derivative():
            def seg(w):
                placed = segment_stays_beyond_sR.where([(t, w)])
                claim = sqrt((x + w * r) ** 2 + y ** 2) >= s * dist
                show(claim, using=[placed])
                return claim

            with given(
                dist > 0, s > 0, s < 1, r >= 0, r ** 2 <= (1 - s) ** 2 * dist2,
                example=[x == 2, y == 0, r == 1, s == Fraction(1, 2)],
            ):
                f = sqrt((x + t * r) ** 2 + y ** 2)
                bound = r ** 2 / (s * dist)
                claims = taylor_bound(f, by=t, at=0, end=1, order=1, bound=bound, using=[seg])
                return show(claims[0])
    """)


def test_refuses_a_taylor_bound_whose_help_only_took_its_claim_for_true() -> None:
    """A help that shows its claim inside `with given(it)` has not shown it where it is used."""
    refused_by_prover("""
        @theorem
        def it():
            with given(b >= 0):
                f = (u**2 + 1).square_root()

                def help(x):
                    claim = x**2 + 1 >= 2
                    with given(claim):
                        show(claim)
                    return claim

                return show(all(taylor_bound(f, by=u, at=0, end=b, order=1, bound=1, using=[help])))
        """)


PI_GIVEN = """
    @theorem
    def it():
        e = unknown("e")
        pi = pi_angle
        with given(pi > 3, pi < exact("16/5"), e > exact("13/10"), 2 * e <= pi):
            return show(e < exact("8/5"))
    """


def test_a_witness_is_found_for_a_given_that_bounds_an_unknown_by_pi() -> None:
    """e lies above 13/10 and below pi / 2, and only pi bounds it from above. The witness is
    drawn between the two, with pi taken at a number that its own givens allow."""
    accepted(PI_GIVEN)


def test_the_second_checker_judges_a_witness_against_the_digits_of_pi() -> None:
    """e = 8/5 has 2 e = 16/5 above pi, which the digits of pi show and 3 < pi < 4 does not."""
    data = written(PI_GIVEN)
    [statement] = data["statements"]
    [[atom, _]] = statement["witness"]
    statement["witness"] = [[atom, "8/5"]]
    assert why(data) == "it: the witness does not meet every given"
    statement["witness"] = [[atom, "3/2"]]
    assert not certificates.check(data).problems
