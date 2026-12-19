"""e to a power, logs, division, and roots in a definite integral.

An integral of e to a power has its value at once, as e has a value and a rate at every number. One
with a log, a division, or a root has its value only by a proof for each point between its ends.
These tests hold both: what is shown and checked again, what stays refused, and proof files that
were changed by hand.
"""

import json
from copy import deepcopy
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checker import check
from totum.witness import Book

HEAD = """
from totum import *
x, a, b, k = unknown("x"), unknown("a"), unknown("b"), unknown("k")
"""


def results(body: str) -> Any:
    return check(dedent(HEAD) + dedent(body), "exp_log_integrals.totum.py")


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


def refusal(body: str) -> str:
    """What the prover says of a program that it does not take."""
    result = results(body)
    assert not result.ok, "it was shown"
    return str(result.problems[0].message)


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return str(problems[0])


def atoms_of(data: dict[str, Any]) -> list[dict[str, Any]]:
    """The atoms of the last statement of a file, which is the one that a test is about."""
    found: list[dict[str, Any]] = data["statements"][-1]["atoms"]
    return found


def the_integral(data: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    """The one integral of a file: its number among the atoms, and what is written of it."""
    [(number, one)] = [(n, one) for n, one in enumerate(atoms_of(data)) if "integral" in one]
    found: dict[str, Any] = one["integral"]
    return number, found


def the_atom(data: dict[str, Any], kind: str, of: Any) -> int:
    """The number of the atom of this kind and of this formula."""
    [number] = [n for n, one in enumerate(atoms_of(data)) if one.get(kind) == of]
    return number


def unknown_named(data: dict[str, Any], name: str) -> int:
    return the_atom(data, "name", name)


E_TO_THE_MINUS_X = """
    @theorem
    def it():
        return show(integral(-exp(-x), [(x, 1)], by=x, start=0, end=b) == 1 - exp(-b))
    """


# --- e to a power: a value with no condition. ---


def test_the_integral_of_e_to_the_minus_x_needs_nothing_given() -> None:
    accepted(E_TO_THE_MINUS_X)


def test_an_integral_of_e_with_its_ends_turned_has_the_other_sign() -> None:
    accepted("""
        @theorem
        def it():
            return show(integral(-exp(-x), [(x, 1)], by=x, start=b, end=0) == exp(-b) - 1)
        """)


def test_what_has_decayed_by_a_time_at_any_rate() -> None:
    """The integral of `k e^(-k x)` from 0 to `b`, with `k` fixed along it."""
    accepted("""
        @theorem
        def it():
            return show(integral(-exp(-k * x), [(x, 1)], by=x, start=0, end=b) == 1 - exp(-k * b))
        """)


def test_an_integral_of_e_between_two_unknown_ends() -> None:
    accepted("""
        @theorem
        def it():
            return show(integral(exp(x), [(x, 1)], by=x, start=a, end=b) == exp(b) - exp(a))
        """)


def test_e_to_e_is_taken_and_made_again_at_both_ends() -> None:
    accepted("""
        @theorem
        def it():
            area = integral(exp(exp(x)), [(x, 1)], by=x, start=a, end=b)
            return show(area == exp(exp(b)) - exp(exp(a)))
        """)


def test_e_to_a_fixed_power_is_a_number_along_the_integral() -> None:
    accepted("""
        @theorem
        def it():
            area = integral(exp(k) * x**2 / 2, [(x, 1)], by=x, start=0, end=b)
            return show(area == exp(k) * b**2 / 2)
        """)


def test_an_integral_of_e_over_no_distance_is_zero() -> None:
    """The e at each end is written though the two cancel, as the second checker makes both."""
    accepted("""
        @theorem
        def it():
            return show(integral(-exp(-x), [(x, 1)], by=x, start=a, end=a) == 0)
        """)


def test_an_integral_of_e_moves_with_its_end() -> None:
    """Its value holds for every end, so in a motion it changes as its value does."""
    accepted("""
        @theorem
        def it():
            area = integral(-exp(-x), [(x, 1)], by=x, start=0, end=b)
            return show(change(area, [(b, 1)]) == exp(-b))
        """)


def test_an_integral_of_e_has_a_number_for_an_assertion() -> None:
    result = results("""
        assert integral(-exp(-x), [(x, 1)], by=x, start=0, end=0) == 0
        """)
    assert result.ok, result.problems


def test_a_wrong_value_of_an_integral_of_e_is_not_shown() -> None:
    assert "exp" in refusal("""
        @theorem
        def it():
            return show(integral(-exp(-x), [(x, 1)], by=x, start=0, end=b) == 1 + exp(-b))
        """)


def test_an_integral_of_e_has_only_the_rate_of_its_parameter() -> None:
    assert "exactly one rate" in refusal("""
        area = integral(-exp(-x), [(x, 1), (k, 0)], by=x, start=0, end=b)
        """)


@pytest.mark.parametrize(
    ("call", "message"),
    [
        (
            "integral(x**2 / 2, [(x, 1)], by=x, start=0, end=exp(k))",
            "the start and end of an integral have to be polynomials in unknowns",
        ),
        (
            "integral(-exp(-x), [(x, 1)], by=x, start=0, end=exact_log(2))",
            "the start and end of an integral have to be polynomials in unknowns",
        ),
        (
            "by_parts(x, exp(-x), [(x, 1)], by=x, start=0, end=b)",
            "u and v are polynomials in unknowns, sin(t), and cos(t) of the parameter",
        ),
    ],
)
def test_what_an_integral_of_e_still_does_not_take(call: str, message: str) -> None:
    assert message in refusal(f"area = {call}")


def test_the_second_checker_refuses_another_integrand_for_e() -> None:
    data = accepted(E_TO_THE_MINUS_X)
    _, one = the_integral(data)
    one["of"] = [["2", powers] for _, powers in one["of"]]
    assert "the antiderivative does not change at the integrand" in why(data)


def test_the_second_checker_refuses_another_antiderivative_for_e() -> None:
    data = accepted(E_TO_THE_MINUS_X)
    _, one = the_integral(data)
    one["antiderivative"] = [["1", powers] for _, powers in one["antiderivative"]]
    assert "the antiderivative does not change at the integrand" in why(data)


def test_the_second_checker_refuses_e_of_another_power_at_the_end() -> None:
    """The e at the end has to be the atom of that very power, and not one that looks like it."""
    data = accepted(E_TO_THE_MINUS_X)
    end = unknown_named(data, "b")
    at_end = the_atom(data, "exp", [["-1", [[end, 1]]]])
    atoms_of(data)[at_end]["exp"] = [["1", [[end, 1]]]]
    assert "an atom at an end is not in the list of atoms" in why(data)


def test_the_second_checker_refuses_a_second_rate_beside_e() -> None:
    data = accepted("""
        @theorem
        def it():
            return show(integral(-exp(-k * x), [(x, 1)], by=x, start=0, end=b) == 1 - exp(-k * b))
        """)
    _, one = the_integral(data)
    one["rates"].append([unknown_named(data, "k"), [["1", []]]])
    assert "has exactly the rate of its parameter" in why(data)


def test_the_second_checker_refuses_an_end_that_is_e_to_a_power() -> None:
    data = accepted(E_TO_THE_MINUS_X)
    end = unknown_named(data, "b")
    at_end = the_atom(data, "exp", [["-1", [[end, 1]]]])
    _, one = the_integral(data)
    one["at_to"] = [[one["by"], [["1", [[at_end, 1]]]]]]
    assert "the ends of an integral are polynomials in unknowns" in why(data)


def test_a_changed_end_gives_another_value_and_not_the_old_one() -> None:
    """With the start moved from 0 to `b`, the value is zero, so the old claim is not shown."""
    data = accepted(E_TO_THE_MINUS_X)
    end = unknown_named(data, "b")
    _, one = the_integral(data)
    one["at_from"] = [[one["by"], [["1", [[end, 1]]]]]]
    assert why(deepcopy(data))


# --- A log, a division, a root: a value by a proof between the ends. ---

ONE_OVER_X = """
    @theorem
    def it():
        with given(b >= 1):
            with given(x >= 1, x <= b):
                F = log(x)
            return show(integral(F, [(x, 1)], by=x, start=1, end=b) == log(b))
    """


def test_the_integral_of_one_over_x_is_a_log() -> None:
    accepted(ONE_OVER_X)


def test_the_integral_of_a_log() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 1):
                with given(x >= 1, x <= b):
                    F = x * log(x) - x
                area = integral(F, [(x, 1)], by=x, start=1, end=b)
                return show(area == b * log(b) - b + 1)
        """)


def test_the_integral_of_one_over_a_square_between_two_unknown_ends() -> None:
    accepted("""
        @theorem
        def it():
            with given(a > 0, b >= a):
                with given(x >= a, x <= b):
                    F = -1 / x
                return show(integral(F, [(x, 1)], by=x, start=a, end=b) == 1 / a - 1 / b)
        """)


def test_the_integral_of_one_over_a_root() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 1):
                with given(x >= 1, x <= b):
                    F = 2 * sqrt(x)
                return show(integral(F, [(x, 1)], by=x, start=1, end=b) == 2 * sqrt(b) - 2)
        """)


def test_an_integral_of_one_over_x_with_its_ends_turned() -> None:
    """The end is below the start. That order is shown, and the value has the other sign."""
    accepted("""
        @theorem
        def it():
            with given(b > 0, b <= 1):
                with given(x >= b, x <= 1):
                    F = log(x)
                return show(integral(F, [(x, 1)], by=x, start=1, end=b) == log(b))
        """)


def test_e_over_a_fixed_rate_is_an_integral_that_divides() -> None:
    accepted("""
        @theorem
        def it():
            with given(k > 0, b >= 0):
                F = -exp(-k * x) / k
                area = integral(F, [(x, 1)], by=x, start=0, end=b)
                return show(area == (1 - exp(-k * b)) / k)
        """)


def test_the_exact_log_of_a_number_in_an_antiderivative_is_a_log_as_any_other() -> None:
    accepted("""
        @theorem
        def it():
            with given(b >= 1):
                with given(x >= 1, x <= b):
                    F = log(x) / exact_log(2)
                area = integral(F, [(x, 1)], by=x, start=1, end=b)
                return show(area == log(b) / exact_log(2))
        """)


ONE_OVER_A_SQUARE = """
    @theorem
    def it():
        with given(a > 0, b >= a):
            with given(x >= a, x <= b):
                F = -1 / x
            return show(integral(F, [(x, 1)], by=x, start=a, end=b) == 1 / a - 1 / b)
    """


def test_a_wrong_value_of_an_integral_with_a_log_is_not_shown() -> None:
    assert "log" in refusal("""
        @theorem
        def it():
            with given(b >= 1):
                with given(x >= 1, x <= b):
                    F = log(x)
                return show(integral(F, [(x, 1)], by=x, start=1, end=b) == log(b) + 1)
        """)


def test_an_integral_across_a_pole_is_refused() -> None:
    """`-1 / x` is -1 at 1 and 1 at -1, but `1 / x**2` has no integral from -1 to 1."""
    message = refusal("""
        @theorem
        def it():
            with given(x != 0):
                F = -1 / x
            return show(integral(F, [(x, 1)], by=x, start=-1, end=1) == -2)
        """)
    assert "a value at every point between its ends" in message


@pytest.mark.parametrize("antiderivative", ["x * log(x) - x", "2 * sqrt(x)"])
def test_an_integral_from_where_a_log_or_the_rate_of_a_root_ends_is_refused(
    antiderivative: str,
) -> None:
    """Both are true, but a log has no value at zero, and a root has no rate there."""
    message = refusal(f"""
        @theorem
        def it():
            with given(x > 0):
                F = {antiderivative}
            with given(b >= 0):
                return show(integral(F, [(x, 1)], by=x, start=0, end=b) >= 0)
        """)
    assert "a value at every point between its ends" in message


def test_the_parameter_of_an_integral_with_a_log_has_no_bound() -> None:
    """A bound says where one number is, and nothing of the points between the ends."""
    message = refusal("""
        p = unknown("p", above=0)

        @theorem
        def it():
            with given(b >= 1):
                return show(integral(log(p), [(p, 1)], by=p, start=1, end=b) == log(b))
        """)
    assert "p is above a bound, so it cannot run between the ends" in message


def test_an_integral_with_a_log_needs_the_order_of_its_ends() -> None:
    message = refusal("""
        @theorem
        def it():
            with given(x > 0):
                F = log(x)
            with given(a > 0, b > 0):
                return show(integral(F, [(x, 1)], by=x, start=a, end=b) == log(b) - log(a))
        """)
    assert "needs the order of its ends" in message


def test_an_integral_with_a_log_has_its_value_only_where_its_ends_are_in_order() -> None:
    """It was made where `b >= 1`. With only `b > 0` given, nothing is known of it."""
    assert "integral" in refusal("""
        @theorem
        def it():
            with given(b >= 1):
                with given(x >= 1, x <= b):
                    F = log(x)
                area = integral(F, [(x, 1)], by=x, start=1, end=b)
            with given(b > 0):
                return show(area == log(b))
        """)


def test_an_integral_with_a_log_does_not_move_with_its_end() -> None:
    message = refusal("""
        @theorem
        def it():
            with given(b >= 1):
                with given(x >= 1, x <= b):
                    F = log(x)
                area = integral(F, [(x, 1)], by=x, start=1, end=b)
                return show(change(area, [(b, 1)]) == 1 / b)
        """)
    assert "depends on b, which changes here" in message


def test_an_integral_with_a_log_has_no_number_for_an_example() -> None:
    """A claim that is not shown is tried with numbers, and this integral has none to try."""
    message = refusal("""
        @theorem
        def it():
            with given(b >= 1):
                with given(x >= 1, x <= b):
                    F = log(x)
                return show(integral(F, [(x, 1)], by=x, start=1, end=b) == 0)
        """)
    assert "integral" in message


def test_an_integral_that_divides_has_ends_of_one_term() -> None:
    message = refusal("""
        @theorem
        def it():
            with given(a > 0, b >= 0):
                with given(x > 0):
                    F = -1 / x
                return show(integral(F, [(x, 1)], by=x, start=a, end=a + b) >= 0)
        """)
    assert "an end of an integral that divides has to be one term" in message


def the_step(data: dict[str, Any]) -> list[Any]:
    """The `integral` step of the one proof of a file."""
    [proof] = data["statements"][-1]["proofs"]
    [step] = [step for step in proof if step[0] == "integral"]
    found: list[Any] = step
    return found


def test_the_second_checker_asks_for_the_proof_between_the_ends() -> None:
    data = accepted(ONE_OVER_X)
    step = the_step(data)
    assert isinstance(step[3], list) and step[3], "the proof inside is written"
    del step[2:]
    assert "needs the order of its ends and a proof between them" in why(data)


def test_the_second_checker_refuses_an_order_of_other_formulas() -> None:
    """Fact 3 says that `b` is above zero, which is not the order of 1 and `b`."""
    data = accepted(ONE_OVER_X)
    the_step(data)[2] = 3
    assert "what is shown of the ends is another thing" in why(data)


def test_the_second_checker_refuses_a_proof_between_the_ends_that_shows_nothing() -> None:
    data = accepted(ONE_OVER_X)
    the_step(data)[3] = []
    assert "may have no value between the ends" in why(data)


def test_the_second_checker_refuses_a_proof_that_leaves_one_over_x_without_a_value() -> None:
    """The step that gives `1 / x` its value is put out, with a step that changes no number."""
    data = accepted(ONE_OVER_X)
    inside = the_step(data)[3]
    over = the_atom(data, "inverse", [["1", [[unknown_named(data, "x"), 1]]]])
    [place] = [n for n, step in enumerate(inside) if step[:2] == ["exists", over]]
    inside[place] = deepcopy(inside[place - 1])
    assert "may have no value between the ends" in why(data)


def test_the_second_checker_refuses_what_is_taken_for_true_between_the_ends() -> None:
    data = accepted(ONE_OVER_X)
    parameter = unknown_named(data, "x")
    the_step(data)[3].append(["given", ">", [["1", [[parameter, 1]]]], False])
    assert "nothing is taken for true between the ends of an integral" in why(data)


def test_the_second_checker_refuses_a_bound_on_the_parameter() -> None:
    data = accepted(ONE_OVER_X)
    atoms_of(data)[unknown_named(data, "x")]["above"] = "0"
    assert "has no bound" in why(data)


def test_the_second_checker_refuses_a_log_at_the_end_with_no_value() -> None:
    """The step that gives `log(b)` its value is put out. The value of the integral is of it."""
    data = accepted(ONE_OVER_X)
    [proof] = data["statements"][-1]["proofs"]
    at_end = the_atom(data, "log", [["1", [[unknown_named(data, "b"), 1]]]])
    [place] = [n for n, step in enumerate(proof) if step[:2] == ["exists", at_end]]
    proof[place] = deepcopy(proof[place - 1])
    assert "the value of an integral may have no value" in why(data)


def test_the_second_checker_refuses_wider_ends_with_the_old_proof() -> None:
    """From -1 to 1 the value would be -2, of an integral that is not a number."""
    data = accepted(ONE_OVER_A_SQUARE)
    _, one = the_integral(data)
    one["at_from"] = [[one["by"], [["-1", []]]]]
    one["at_to"] = [[one["by"], [["1", []]]]]
    assert "what is shown of the ends is another thing" in why(data)


def test_the_second_checker_refuses_a_second_rate_beside_a_log() -> None:
    data = accepted(ONE_OVER_X)
    _, one = the_integral(data)
    one["rates"].append([unknown_named(data, "b"), []])
    assert "has exactly the rate of its parameter" in why(data)


def test_the_second_checker_refuses_another_integrand_beside_a_log() -> None:
    data = accepted(ONE_OVER_X)
    _, one = the_integral(data)
    one["of"] = [["2", powers] for _, powers in one["of"]]
    assert "the antiderivative does not change at the integrand" in why(data)


def test_a_polynomial_integral_has_no_proof_between_its_ends() -> None:
    data = accepted("""
        @theorem
        def it():
            return show(integral(x**3 / 3, [(x, 1)], by=x, start=0, end=b) == b**3 / 3)
        """)
    the_step(data).extend([None, []])
    assert "only an integral with a log, a root, or one over has a proof inside" in why(data)


# --- Files written by hand. ---

X, OVER_X, LOG_X, B, LOG_B, AREA = range(6)
ATOMS: list[dict[str, Any]] = [
    {"name": "x"},
    {"inverse": [["1", [[X, 1]]]]},
    {"log": [["1", [[X, 1]]]]},
    {"name": "b"},
    {"log": [["1", [[B, 1]]]]},
    {
        "integral": {
            "of": [["1", [[OVER_X, 1]]]],
            "by": X,
            "antiderivative": [["1", [[LOG_X, 1]]]],
            "rates": [[X, [["1", []]]]],
            "at_from": [[X, [["1", []]]]],
            "at_to": [[X, [["1", [[B, 1]]]]]],
        }
    },
]
"""The integral of `1 / x` from 1 to `b`, with `log(x)` shown as its antiderivative."""
THE_AREA = [["1", [[AREA, 1]]]]
THE_END = [["1", [[B, 1]]]]
LESS_THE_LOG = [["1", [[AREA, 1]]], ["-1", [[LOG_B, 1]]]]


def by_hand(
    atoms: list[dict[str, Any]], given: list[Any], always: list[Any], proof: list[Any]
) -> dict[str, Any]:
    """A file with one statement about numbers, as a proof writer other than ours could make."""
    statement = {
        "rule": "numbers",
        "proofs": [proof],
        "given": given,
        "always": always,
        "start": [],
        "throughout": [],
        "goal": [],
        "atoms": deepcopy(atoms),
    }
    return {
        "format": 1,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }


def test_a_witness_checks_an_integral_between_its_ends() -> None:
    data = by_hand(
        ATOMS,
        [[">", THE_AREA]],
        [[">", THE_AREA]],
        [["given", ">", THE_AREA, True]],
    )
    statement = data["statements"][0]
    statement["witness"] = [[X, "1"], [B, "2"]]
    assert not certificates.check(data).problems

    statement["witness"] = [[X, "1"], [B, "-1"]]
    assert "an inverse may divide by zero in a witness" in why(data)


def test_an_integral_with_a_log_is_not_its_value_until_its_step() -> None:
    """With the integral and `log(b)` both given a value, the two are still not known equal.

    Were the integral rewritten as its value, as one of a polynomial is, the difference would be
    zero with no step at all, for any `b` above zero.
    """
    run = certificates.Run(certificates._read_atoms(deepcopy(ATOMS)), [])
    run.go(
        [
            ["given", ">=", THE_AREA, True],
            ["given", ">", THE_END, True],
            ["exists", LOG_B, 1],
        ]
    )
    with pytest.raises(certificates.Refused, match="the parts do not add up to the goal"):
        run.go([["sum", "==", LESS_THE_LOG, []]])


def test_an_integral_with_a_log_that_is_given_gives_its_parts_no_value() -> None:
    """The integral of `1 / x` from -2 to -1 is a number, and the log of -1 is not."""
    run = certificates.Run(certificates._read_atoms(deepcopy(ATOMS)), [])
    run.go([["given", ">=", THE_AREA, True]])
    with pytest.raises(certificates.Refused, match="an atom may have no value"):
        run.go([["log_bound", LOG_B]])


def test_an_integral_with_a_log_is_not_used_before_its_step() -> None:
    data = by_hand(ATOMS, [], [["==", LESS_THE_LOG]], [["sum", "==", LESS_THE_LOG, []]])
    assert "it uses what may have no value" in why(data)


def test_an_integral_across_a_pole_written_by_hand_is_refused() -> None:
    """The antiderivative and the integrand fit, and both ends have a value. Only the points
    between them do not, and that is what the step asks for."""
    over, area = 1, 2
    atoms: list[dict[str, Any]] = [
        {"name": "x"},
        {"inverse": [["1", [[X, 1]]]]},
        {
            "integral": {
                "of": [["1", [[over, 2]]]],
                "by": X,
                "antiderivative": [["-1", [[over, 1]]]],
                "rates": [[X, [["1", []]]]],
                "at_from": [[X, [["-1", []]]]],
                "at_to": [[X, [["1", []]]]],
            }
        },
    ]
    claim = [["1", [[area, 1]]], ["2", []]]
    as_before = by_hand(atoms, [], [["==", claim]], [["integral", area]])
    assert "needs the order of its ends and a proof between them" in why(as_before)
    in_order = ["sum", ">", [["2", []]], [["2", [], []]]]
    with_nothing = by_hand(atoms, [], [["==", claim]], [in_order, ["integral", area, 0, []]])
    assert "may have no value between the ends" in why(with_nothing)


def test_an_integral_with_a_log_takes_no_wave_inside() -> None:
    sine, shifted, over, log_of, area = 1, 2, 3, 4, 5
    under = [["2", []], ["1", [[sine, 1]]]]
    atoms: list[dict[str, Any]] = [
        {"name": "x"},
        {"sin": [["1", [[X, 1]]]]},
        {"cos": [["1", [[X, 1]]]]},
        {"inverse": under},
        {"log": under},
        {
            "integral": {
                "of": [["1", [[shifted, 1], [over, 1]]]],
                "by": X,
                "antiderivative": [["1", [[log_of, 1]]]],
                "rates": [[X, [["1", []]]]],
                "at_from": [[X, []]],
                "at_to": [[X, [["1", []]]]],
            }
        },
    ]
    data = by_hand(atoms, [], [["==", [["1", [[area, 1]]]]]], [["integral", area]])
    assert "is only of unknowns, e to a power, logs, roots, and one over these" in why(data)


def test_an_integral_with_a_log_does_not_change_where_its_end_moves() -> None:
    """In a motion the rate of such an integral is not that of its value: it is refused."""
    atoms = certificates._read_atoms(deepcopy(ATOMS))
    area = certificates._atom(AREA)
    assert certificates._change(atoms, area, {X: certificates._number(1)}, set()) == {}
    with pytest.raises(certificates.Refused, match="depends on a name that changes"):
        certificates._change(atoms, area, {B: certificates._number(1)}, set())


def test_an_integral_with_a_log_depends_on_all_that_it_is_made_of() -> None:
    atoms = certificates._read_atoms(deepcopy(ATOMS))
    assert certificates._unknowns(atoms, certificates._atom(AREA)) == {X, B}


DECAY_TO_INFINITY = """
    @theorem
    def it():
        return show(integral(-exp(-x), [(x, 1)], by=x, start=0, end=None) == 1)
    """


def test_integral_to_infinity_of_exp_minus_t() -> None:
    checked = certificates.check(accepted(DECAY_TO_INFINITY))
    [(_, statements)] = checked.theorems
    assert any("to positive infinity" in line for statement in statements for line in statement)


def test_improper_integral_with_polynomial_and_wave_factors() -> None:
    accepted("""
        t = angle("t")
        F = 3 + exp(-2 * t + k) * (t**2 + cos(t))
        @theorem
        def it():
            return show(integral(F, [(t, 1)], by=t, start=0, end=None) == -exp(k))
        """)


def test_improper_integral_refuses_a_nondecaying_tail() -> None:
    assert "no decaying exponential tail" in refusal(
        DECAY_TO_INFINITY.replace("-exp(-x)", "exp(x)")
    )


def test_checker_refuses_a_forged_nondecaying_tail() -> None:
    data = accepted(DECAY_TO_INFINITY)
    exp = the_atom(data, "exp", [["-1", [[unknown_named(data, "x"), 1]]]])
    atoms_of(data)[exp]["exp"][0][0] = "1"
    _, integral = the_integral(data)
    integral["of"][0][0] = "-1"
    assert "no decaying exponential tail" in why(data)


def test_polynomial_change_of_variables_replays_both_derivatives() -> None:
    data = accepted("""
        original, changed = integral_substitution(x**2 / 2, by=x, via=(a, a**2), start=2, end=1)
        @theorem
        def it():
            return show(original == changed)
        """)
    [original, changed] = [atom["integral"] for atom in atoms_of(data) if "integral" in atom]
    assert original["of"][0][0] == "1"
    assert changed["of"][0][0] == "2"
    changed["of"][0][0] = "1"
    assert "does not change at the integrand" in why(data)


def test_an_integral_is_put_in_for_a_name() -> None:
    data = accepted("""
        area = integral(x * a, [(x, 1)], by=x, start=0, end=1)
        @theorem
        def first():
            with given(a >= 0):
                return show(area >= 0)

        @theorem
        def it():
            other_area = integral(x * b, [(x, 1)], by=x, start=0, end=1)
            with given(b >= 0):
                return show(other_area >= 0, using=[first.where([(a, other_area)])])
        """)
    [source, destination] = data["statements"]
    [step] = [step for proof in destination["proofs"] for step in proof if step[0] == "use"]
    area = next(i for i, atom in enumerate(source["atoms"]) if "integral" in atom)
    step[3][area] = [["42", []]]
    assert "an integral must stand for its checked endpoint value" in why(data)


def test_a_total_integral_can_be_in_a_theorems_hypothesis() -> None:
    accepted("""
        area = integral(x * a, [(x, 1)], by=x, start=0, end=1)

        @theorem
        def it():
            with given(area >= 0):
                return show(a >= 0)
        """)


def test_change_of_variables_composes_an_exponential_antiderivative() -> None:
    accepted("""
        original, changed = integral_substitution(exp(x), by=x, via=(a, a**2), start=-b, end=b)

        @theorem
        def it():
            return show(original == changed and changed == 0)
        """)


def test_change_of_variables_refuses_a_map_that_depends_on_the_old_parameter() -> None:
    assert "free of the old parameter" in refusal("""
        integral_substitution(x**2, by=x, via=(a, x + a), start=0, end=1)
        """)
