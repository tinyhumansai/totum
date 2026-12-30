"""A bound on partial derivatives claimed of a chosen field (ADR 159).

Inside `same_for_all`, `claimed_everywhere` may claim `partials_at_most(...)` of formulas of a
chosen field. Stated, it is said; shown, it is shown from the witness: each partial of the witness
in the range, at every point of `where`, from what is given of the lists alone, as an example of a
premise meets such a bound (ADR 147). These tests hold the words, what the prover writes, and each
way in which a file changed by hand could make the second checker print a false claim, with its
message. The examples are a spring's energy, a pendulum's torque and weak pushes.
"""

import copy
import json
import re
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates import report
from totum.checking.checker import check
from totum.prover.witness.book import Book

Data = dict[str, Any]

SHAPE_WORDS = (
    "a bound that is claimed of a chosen field needs a proof for each partial derivative of its "
    "witness in its range"
)
COUNT_WORDS = (
    "each partial derivative of the witness in the range of a bound that is claimed needs its "
    "proof, and B one more past the witness's degree"
)
POWER_WORDS = (
    "a bound claimed of a chosen field whose witness has a power of a number is not shown yet"
)
OTHER = "a proof shows something else"
ASSUMES = "a proof assumes what it may not"


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "shapes.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def said(data: Data) -> dict[str, list[str]]:
    """What the second checker prints for each theorem, shown or resting on what is stated."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    shown = [(name, lines) for name, [lines] in checked.theorems]
    resting = [(name, lines) for name, [lines], _ in checked.resting]
    return dict([*shown, *resting])


def why(data: Data) -> str:
    """Why the second checker refuses a file."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def refused(program: str) -> str:
    """Why the prover refuses a program."""
    result = check("from totum import *\n" + dedent(program), "shapes.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def statement_of(data: Data, name: str) -> Data:
    """The statement that a theorem shows."""
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    found: Data = data["statements"][theorem["shows"][-1]]
    return found


def atom(statement: Data, name: str) -> int:
    """The number of an unknown in the atoms of a statement."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


def bound_of(statement: Data) -> int:
    """The number of the one bound on partial derivatives of a statement."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if "partials" in one]
    return found


def term(value: object, *factors: tuple[int | str, int]) -> list[Any]:
    return [str(value), [list(one) for one in factors]]


# A spring's energy shape U = k q^2/2, with U, U' and U'' at most 1 in size on the band |y| < 1,
# for 0 < k < 1: at every such y, 1 -+ k y^2/2, 1 -+ k y and 1 -+ k are not below zero.
SHAPE = """
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=3)


@theorem
def an_energy_shape_bounded_on_the_band():
    with given(k > 0, 1 - k > 0):
        return same_for_all(
            [(U, k * q**2 / 2)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partials_at_most(U(y), of=[y], orders=(0, 2), bound=1)],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts(
                    [(x, v), (v, -k * x)], [], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
"""
NAME = "an_energy_shape_bounded_on_the_band"

SHAPE_SAYS = [
    "k never changes",
    "given: k > 0 and -k + 1 > 0",
    "there is a field U of (q) through order 3, made of k alone besides (q), defined at every "
    "point, with which at every point y with -y**2 + 1 > 0: U(y) and each of its partial "
    "derivatives in y through order 2 has a value, not above 1 and not below -1, and all that "
    "follows is so",
    "x changes at the rate v",
    "v changes at the rate -x * k",
    "E never changes",
    "at first: -(1/2) * v**2 + E - U(x) >= 0",
    "so, from then on: -(1/2) * v**2 + E - U(x) >= 0",
]

# A pendulum's restoring torque to the third power, T = k q - k q^3/6: on |q| <= 1, |T| <= 2 k
# and |T'| <= 2 k, a bound that is a number of the list.
PENDULUM = """
x, v, k, q, y = (unknown(n) for n in ("x", "v", "k", "q", "y"))
T = field("T", "1", of=[q], order=2)


@theorem
def a_torque_shape_is_bounded():
    with given(k > 0):
        return same_for_all(
            [(T, k * q - k * q**3 / 6)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partials_at_most(T(y), of=[y], orders=(0, 1), bound=2 * k)],
                at=[y],
                where=[1 - y**2 >= 0],
                show=lambda: lasts([(x, v), (v, -T(x))], always=[T(x) ** 2 + 1 > 0]),
            ),
        )
"""

# A weak push F = k q/2 of degree 1, bounded through order 3: past its degree each partial is 0,
# so the bound itself, 1 >= 0, is a goal too.
LINE = """
x, v, k, q, y = (unknown(n) for n in ("x", "v", "k", "q", "y"))
F = field("F", "1", of=[q], order=3)


@theorem
def a_weak_push_is_bounded_through_order_three():
    with given(k > 0, 1 - k > 0):
        return same_for_all(
            [(F, k * q / 2)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partials_at_most(F(y), of=[y], orders=(0, 3), bound=1)],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts([(x, v), (v, -x + F(x))], always=[F(x) ** 2 + 1 > 0]),
            ),
        )
"""

TWO = """
x, v, k, q, y = (unknown(n) for n in ("x", "v", "k", "q", "y"))
U = field("U", "1", of=[q], order=2)
V = field("V", "1", of=[q], order=2)


@theorem
def two_shapes_bounded_at_once():
    with given(k > 0, 1 - k > 0):
        return same_for_all(
            [(U, k * q**2 / 2), (V, k * q / 2)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partials_at_most([U(y), V(y)], of=[y], orders=(0, 1), bound=1)],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts([(x, v), (v, -x)], always=[U(x) ** 2 + V(x) ** 2 + 1 > 0]),
            ),
        )
"""

# Two formulas, from order 1 to 3, of a witness of degree 2: each formula gives both signs at
# orders 1 and 2, and then one goal past the degree, in the second checker's order (review J-S3).
ORDER = """
x, v, k, q, y = (unknown(n) for n in ("x", "v", "k", "q", "y"))
U = field("U", "1", of=[q], order=4)


@theorem
def a_shape_and_its_double_bounded_from_order_one():
    with given(k > 0, 1 - k > 0):
        return same_for_all(
            [(U, k * q**2 / 4)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partials_at_most([U(y), 2 * U(y)], of=[y], orders=(1, 3), bound=1)],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts([(x, v), (v, -x)], always=[U(x) ** 2 + 1 > 0]),
            ),
        )
"""

NUMBER = (
    SHAPE.replace('("x", "v", "E", "k", "q", "y")', '("x", "v", "E", "k", "q", "y", "B")')
    .replace("x, v, E, k, q, y =", "x, v, E, k, q, y, B =")
    .replace("[(U, k * q**2 / 2)]", "[(B, 1 + k), (U, k * q**2 / 2)]")
    .replace("bound=1)", "bound=B)")
    .replace("E - v**2 / 2 - U(x) >= 0", "E + B - v**2 / 2 - U(x) >= 0")
)

ONE_CHOICE = """
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=3)
spring = [(x, v), (v, -k * x)]


@theorem
def one_shape_for_two_claims():
    with given(k > 0, 1 - k > 0):
        return same_for_all(
            [(U, k * q**2 / 2)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partials_at_most(U(y), of=[y], orders=(0, 2), bound=1)],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: [
                    lasts(spring, [], never_falls=[E - v**2 / 2 - U(x) >= 0]),
                    lasts(spring, [], never_falls=[v**2 / 2 + U(x) - E >= 0]),
                ],
            ),
        )
"""

STATED = """
x, v, k, q, y, a, b, B = (unknown(n) for n in ("x", "v", "k", "q", "y", "a", "b", "B"))
U = field("U", "1", of=[q], order=3)


@theorem
def a_shape_with_a_bound_is_there():
    with stated("there are a shape U and a number B with U and its first two slopes at most B"):
        with given(k > 0, 1 - k > 0):
            return same_for_all(
                [B, U],
                of=[k],
                show=lambda: claimed_everywhere(
                    [partials_at_most(U(y), of=[y], orders=(0, 2), bound=B)],
                    at=[y],
                    where=[1 - y**2 > 0],
                    show=lambda: goes(
                        [(a, 0), (b, 0)],
                        [b > 0],
                        [ending("e", says(always=[U(a) ** 2 + B**2 >= 0]))],
                        example=[a == 1, b == 1, k == 1 / 2],
                    ),
                ),
            )
"""

# A shape halved N times, U = 2^-N q^2, claimed not below zero: no bound, so the prover writes
# it, and a file changed by hand makes the claim a bound (ADR 123's witness).
HALVED = """
x, v, q, y = (unknown(n) for n in ("x", "v", "q", "y"))
N = integer("N")
U = field("U", "1", of=[q], order=2)


@theorem
def a_halved_shape_is_not_below_zero():
    return same_for_all(
        [(U, 2 ** (-N) * q**2)],
        of=[N],
        show=lambda: claimed_everywhere(
            [U(y) >= 0],
            at=[y],
            show=lambda: lasts([(x, v), (v, -x)], always=[U(x) ** 2 + 1 > 0]),
        ),
    )
"""

# A push D taken for true around the choice, |D| <= 1 everywhere.
AROUND = """
x, v, E, k, q, y, z = (unknown(n) for n in ("x", "v", "E", "k", "q", "y", "z"))
U = field("U", "1", of=[q], order=3)
D = field("D", "1", of=[q], order=3)


@theorem
def a_pushed_shape_bounded_on_the_band():
    with given(k > 0, 1 - k > 0):
        with everywhere([D(z) ** 2 <= 1], at=[z], example=[(D, 0)]):
            return same_for_all(
                [(U, k * q**2 / 2)],
                of=[k],
                show=lambda: claimed_everywhere(
                    [partials_at_most(U(y), of=[y], orders=(0, 0), bound=2)],
                    at=[y],
                    where=[1 - y**2 > 0],
                    show=lambda: lasts([(x, v), (v, -k * x + D(x))], always=[U(x) ** 2 + 1 > 0]),
                ),
            )
"""


@pytest.fixture(scope="module")
def shape() -> Data:
    return written(SHAPE)


def partial_proofs(data: Data, name: str = NAME) -> list[Any]:
    """The proofs of the one claimed bound of a statement, in order."""
    [[claim]] = statement_of(data, name)["field_claimed"]
    found: list[Any] = claim["partials"]
    return found


# --- What is shown, and its words. ---


def test_a_spring_shape_is_shown_bounded_on_the_band_from_its_witness(shape: Data) -> None:
    """Its witness has degree 2, so orders 0 to 2 give six goals, and none past the degree."""
    assert said(shape)[NAME] == SHAPE_SAYS
    assert len(partial_proofs(shape)) == 6


def test_a_torque_shape_is_bounded_by_a_number_of_its_list() -> None:
    data = written(PENDULUM)
    assert said(data)["a_torque_shape_is_bounded"][2] == (
        "there is a field T of (q) through order 2, made of k alone besides (q), defined at every "
        "point, with which at every point y with -y**2 + 1 >= 0: T(y) and each of its partial "
        "derivatives in y through order 1 has a value, not above 2 * k and not below -2 * k, and "
        "all that follows is so"
    )
    assert len(partial_proofs(data, "a_torque_shape_is_bounded")) == 4


def test_a_shape_of_every_order_is_bounded_through_order_nine() -> None:
    """ADR 159 with ADR 160: the orders of the template's jets are asked by `_at_least`, so a
    chosen field of every order takes a bound through order 9. Its witness has degree 2: three
    orders of two signs, then B itself past the degree. Of order 3 the prover refuses it, and a
    file changed by hand to order 8 is refused, in the words of ADR 147."""
    every = SHAPE.replace("order=3", "order=None").replace("orders=(0, 2)", "orders=(0, 9)")
    data = written(every)
    assert said(data)[NAME][2] == (
        "there is a field U of (q) through every order, made of k alone besides (q), defined at "
        "every point, with which at every point y with -y**2 + 1 > 0: U(y) and each of its "
        "partial derivatives in y through order 9 has a value, not above 1 and not below -1, and "
        "all that follows is so"
    )
    assert len(partial_proofs(data)) == 7
    words = (
        "a bound on partial derivatives of order 9 of field U needs it of order 9: declare it so"
    )
    assert refused(SHAPE.replace("orders=(0, 2)", "orders=(0, 9)")) == words
    for one in statement_of(data, NAME)["atoms"]:
        if "jet" in one:
            one["jet"]["order"] = 8
    assert why(data) == f"{NAME}: {words}"


def test_past_the_witness_degree_the_bound_itself_is_a_goal() -> None:
    """Orders 0 to 3 of a witness of degree 1: two orders of two signs, then `1 >= 0`."""
    data = written(LINE)
    assert len(partial_proofs(data, "a_weak_push_is_bounded_through_order_three")) == 5
    assert said(data)["a_weak_push_is_bounded_through_order_three"][2].endswith(
        "with which at every point y with -y**2 + 1 > 0: F(y) and each of its partial derivatives "
        "in y through order 3 has a value, not above 1 and not below -1, and all that follows is so"
    )


def test_two_chosen_fields_in_one_template() -> None:
    assert said(written(TWO))["two_shapes_bounded_at_once"][2] == (
        "there are a field U of (q) through order 2, made of k alone besides (q), defined at "
        "every point, and a field V of (q) through order 2, made of k alone besides (q), defined "
        "at every point, with which at every point y with -y**2 + 1 > 0: each of U(y), V(y) and "
        "their partial derivatives in y through order 1 has a value, not above 1 and not below "
        "-1, and all that follows is so"
    )


def test_the_prover_writes_the_goals_in_the_second_checkers_order() -> None:
    """Two formulas from order 1 to 3 of a witness of degree 2: for each formula both signs at
    orders 1 and 2, then one goal past the degree (review J-S3). The second checker pairs the
    proofs with its own goals by place, so the file checks only if the orders are one."""
    data = written(ORDER)
    name = "a_shape_and_its_double_bounded_from_order_one"
    assert len(partial_proofs(data, name)) == 9
    assert said(data)[name][2].endswith(
        "each partial derivative of U(y) and 2 * U(y) in y of order 1 to 3 has a value, not above "
        "1 and not below -1, and all that follows is so"
    )


def test_a_chosen_number_in_the_bound_is_put_in_at_the_top() -> None:
    """B = 1 + k: each goal is worked out with the witness, then B's formula is put in."""
    assert said(written(NUMBER))[NAME][2] == (
        "there are a number B, made of k alone, and a field U of (q) through order 3, made of k "
        "alone besides (q), defined at every point, with which at every point y with -y**2 + 1 > "
        "0: U(y) and each of its partial derivatives in y through order 2 has a value, not above "
        "B and not below -B, and all that follows is so"
    )


def test_under_one_choice_the_claimed_bound_prints_once_and_is_shown_in_each() -> None:
    data = written(ONE_CHOICE)
    lines = said(data)["one_shape_for_two_claims"]
    assert lines[2] == SHAPE_SAYS[2].replace(
        "and all that follows is so", "and each of these 2 claims is so"
    )
    for claim in statement_of(data, "one_shape_for_two_claims")["inner"]:
        [[proofs]] = claim["field_claimed"]
        assert len(proofs["partials"]) == 6


def test_a_stated_bound_of_a_chosen_field_is_said() -> None:
    lines = said(written(STATED))["a_shape_with_a_bound_is_there"]
    assert lines[2] == (
        "there are a number B, made of k alone, and a field U of (q) through order 3, made of k "
        "alone besides (q), defined at every point, with which at every point y with -y**2 + 1 > "
        "0: U(y) and each of its partial derivatives in y through order 2 has a value, not above "
        "B and not below -B, and all that follows is so"
    )


def test_a_hypothesis_around_the_choice_is_not_in_what_is_claimed() -> None:
    assert said(written(AROUND))["a_pushed_shape_bounded_on_the_band"][2] == (
        "there is a field U of (q) through order 3, made of k alone besides (q), defined at every "
        "point, with which at every point y with -y**2 + 1 > 0: U(y) has a value, not above 2 and "
        "not below -2, and all that follows is so"
    )


# --- What the prover refuses, in its words. ---


def test_the_prover_refuses_a_witness_that_misses_the_bound() -> None:
    """|U'| = k |y| is not at most 1/2 at k and y near 1."""
    false = SHAPE.replace("orders=(0, 2), bound=1", "orders=(1, 1), bound=1 / 2")
    assert refused(false) == (
        "cannot show '1/2 - k y >= 0' here, and it is claimed at every point of what is chosen, "
        "from what is given of k alone"
    )


def test_the_prover_refuses_a_template_of_a_field_that_is_not_chosen() -> None:
    """Its names walk sees inside the template, as the second checker's does (ADR 159)."""
    assert refused(AROUND.replace("partials_at_most(U(y)", "partials_at_most(U(y) + D(y)")) == (
        "what is claimed at every point names field D, which `same_for_all` does not choose: take "
        "what is said of it for true around the word"
    )


def test_the_prover_refuses_a_chosen_number_in_the_members_of_a_bound() -> None:
    program = SHAPE.replace(
        '("x", "v", "E", "k", "q", "y")', '("x", "v", "E", "k", "q", "y", "B")'
    ).replace("x, v, E, k, q, y =", "x, v, E, k, q, y, B =")
    program = program.replace("[(U, k * q**2 / 2)]", "[(B, k), (U, k * q**2 / 2)]").replace(
        "partials_at_most(U(y), of=[y], orders=(0, 2), bound=1)",
        "partials_at_most(U(B) + y - y, of=[B], orders=(0, 0), bound=1)",
    )
    program = program.replace("E - v**2 / 2 - U(x) >= 0", "E + B - v**2 / 2 - U(x) >= 0")
    assert refused(program) == (
        "what is claimed at every point has a number that `same_for_all` chooses inside "
        "partials(B), so far: write each as a plain factor"
    )


def test_the_prover_refuses_a_witness_with_a_power_of_a_number() -> None:
    program = HALVED.replace(
        "[U(y) >= 0]", "[partials_at_most(U(y), of=[y], orders=(0, 0), bound=1)]"
    ).replace("at=[y],", "at=[y], where=[1 - y**2 > 0],")
    assert refused(program) == POWER_WORDS


def test_the_prover_refuses_more_than_ten_thousand_goals() -> None:
    """Orders 0 to 30 of a witness of degree 30 in three slots: 2 C(33, 3) = 10,912 goals."""
    program = """
    x, v, q1, q2, q3, y1, y2, y3 = (unknown(n) for n in ("x", "v", "q1", "q2", "q3", "y1", "y2",
                                                       "y3"))
    k = unknown("k")
    U = field("U", "1", of=[q1, q2, q3], order=32)


    @theorem
    def too_many_goals():
        with given(k > 0):
            return same_for_all(
                [(U, k * q1**30)],
                of=[k],
                show=lambda: claimed_everywhere(
                    [partials_at_most(U(y1, y2, y3), of=[y1, y2, y3], orders=(0, 30), bound=1)],
                    at=[y1, y2, y3],
                    show=lambda: lasts([(x, v), (v, -x)], always=[U(x, v, x) ** 2 + 1 > 0]),
                ),
            )
    """
    assert refused(program) == (
        "a bound that is claimed of a chosen field has 10,912 goals to show of the partial "
        "derivatives of its witness, more than 10,000 here: lower its orders or its witness's "
        "degree"
    )


# --- What the second checker refuses in a file changed by hand, each in its words. ---


def test_refuses_a_claimed_bound_with_one_proof_too_few_or_too_many(shape: Data) -> None:
    """J-F1, J-F2."""
    for more in (False, True):
        forged = copy.deepcopy(shape)
        proofs = partial_proofs(forged)
        if more:
            proofs.append(proofs[0])
        else:
            proofs.pop()
        assert why(forged) == f"{NAME}: {COUNT_WORDS}"


def test_refuses_a_claimed_bound_without_its_goal_past_the_degree() -> None:
    """J-F3: the proof of `1 >= 0` dropped, or put in the place of another goal."""
    name = "a_weak_push_is_bounded_through_order_three"
    data = written(LINE)
    forged = copy.deepcopy(data)
    partial_proofs(forged, name).pop()
    assert why(forged) == f"{name}: {COUNT_WORDS}"
    forged = copy.deepcopy(data)
    proofs = partial_proofs(forged, name)
    proofs[0] = proofs[-1]
    assert why(forged) == f"{name}: {OTHER}"


def test_refuses_a_proof_of_another_sign(shape: Data) -> None:
    """J-F4: the proofs of 1 - U >= 0 and 1 + U >= 0 swapped."""
    forged = copy.deepcopy(shape)
    proofs = partial_proofs(forged)
    proofs[0], proofs[1] = proofs[1], proofs[0]
    assert why(forged) == f"{NAME}: {OTHER}"


def test_refuses_proofs_of_two_formulas_swapped() -> None:
    """Review J-S3: the first proof of U' and the first of 2 U' swapped; each shows a goal of the
    bound, but not the one in its place."""
    name = "a_shape_and_its_double_bounded_from_order_one"
    forged = written(ORDER)
    proofs = partial_proofs(forged, name)
    proofs[0], proofs[4] = proofs[4], proofs[0]
    assert why(forged) == f"{name}: {OTHER}"


def test_refuses_a_proof_that_takes_a_given_of_the_rest() -> None:
    """J-F6: E > 0 is given, but not of the list k; a proof of a goal may not take it."""
    data = written(
        SHAPE.replace("with given(k > 0, 1 - k > 0):", "with given(k > 0, 1 - k > 0, E > 0):")
    )
    statement = statement_of(data, NAME)
    e = atom(statement, "E")
    # Before the last step, whose parts are facts before it, so the proof still ends at its goal.
    partial_proofs(data)[0].insert(-1, ["given", ">", [term(1, (e, 1))], False])
    assert why(data) == f"{NAME}: {ASSUMES}"


def test_refuses_a_proof_that_takes_the_formula_of_a_number() -> None:
    """J-F7: B == 1 + k is how B is chosen, which no proof of what is claimed takes (ADR 122)."""
    data = written(NUMBER)
    statement = statement_of(data, NAME)
    b, k = atom(statement, "B"), atom(statement, "k")
    formula = [term(1, (b, 1)), term(-1), term(-1, (k, 1))]
    partial_proofs(data)[0].insert(-1, ["given", "==", formula, False])
    assert why(data) == f"{NAME}: {ASSUMES}"


def test_refuses_proofs_of_the_wrong_shape(shape: Data) -> None:
    """J-F8: a list of steps for a bound, and a list of partials for a claim with none."""
    forged = copy.deepcopy(shape)
    [[claim]] = statement_of(forged, NAME)["field_claimed"]
    statement_of(forged, NAME)["field_claimed"] = [[claim["partials"][0]]]
    assert why(forged) == f"{NAME}: {SHAPE_WORDS}"
    forged = copy.deepcopy(shape)
    statement_of(forged, NAME)["field_claimed"] = [[{"partials": [], "goals": []}]]
    assert why(forged) == f"{NAME}: {SHAPE_WORDS}"
    halved = written(HALVED)
    name = "a_halved_shape_is_not_below_zero"
    [[steps]] = statement_of(halved, name)["field_claimed"]
    statement_of(halved, name)["field_claimed"] = [[{"partials": [steps]}]]
    assert why(halved) == f"{name}: a proof is a list of steps"


def rebound(statement: Data, more: list[Data]) -> None:
    """The claimed bound made again at the end of the atoms, with a slot of its own and its
    template's formula with more in it: each of `more` is an atom of the new slot, written with
    the slot as the atom "SLOT", and added to the formula. The claim is then of the new bound."""
    atoms = statement["atoms"]
    number = bound_of(statement)
    old = atoms[number]["partials"]
    [[[_, [[jet, _]]]]] = old["formulas"]
    slot = len(atoms)
    atoms.append({"name": "ys2"})
    at_slot = copy.deepcopy(atoms[jet])
    at_slot["jet"]["arguments"][0][1] = [term(1, (slot, 1))]
    atoms.append(at_slot)
    formula = [term(1, (slot + 1, 1))]
    for one in more:
        atoms.append(json.loads(json.dumps(one).replace('"SLOT"', str(slot))))
        formula.append(term(1, (len(atoms) - 1, 1)))
    atoms.append({"partials": {**copy.deepcopy(old), "slots": [slot], "formulas": [formula]}})
    for premise in statement["inner"]["everywhere"]:
        for claim in premise["claims"]:
            written = json.dumps(claim[1]).replace(f"[{number}, 1]", f"[{len(atoms) - 1}, 1]")
            claim[1] = json.loads(written)


def test_refuses_a_template_of_a_field_that_is_not_chosen() -> None:
    """J-F9: the template U(ys) + D(ys), D taken for true around the choice."""
    data = written(AROUND)
    name = "a_pushed_shape_bounded_on_the_band"
    statement = statement_of(data, name)
    d = next(one for one in statement["atoms"] if one.get("jet", {}).get("name") == "D")
    at_slot = copy.deepcopy(d)
    at_slot["jet"]["arguments"][0][1] = [term(1, ("SLOT", 1))]
    rebound(statement, [at_slot])
    assert why(data) == (
        f"{name}: a premise at every point names what is chosen and what is not in its list: what "
        "is claimed of a field or a number names its list alone, and a premise about them and "
        "another thing is not taken yet"
    )


def test_refuses_a_claimed_bound_past_the_order_of_its_field(shape: Data) -> None:
    """J-F10: orders 0 to 4 of U, of order 3."""
    forged = copy.deepcopy(shape)
    statement = statement_of(forged, NAME)
    statement["atoms"][bound_of(statement)]["partials"]["orders"] = [0, 4]
    assert why(forged) == (
        f"{NAME}: a bound on partial derivatives of order 4 of field U needs it of order 4: "
        "declare it so"
    )


def test_refuses_a_chosen_number_in_the_members_of_a_claimed_bound() -> None:
    """J-F11: the bound at B for B = 1 + k, which is put in at the top only."""
    data = written(NUMBER)
    statement = statement_of(data, NAME)
    statement["atoms"][bound_of(statement)]["partials"]["at"] = [
        [term(1, (atom(statement, "B"), 1))]
    ]
    assert why(data) == (
        f"{NAME}: what is claimed of the numbers has one inside a root, a division, or another "
        "atom, so far: write each as a plain factor"
    )


def test_refuses_a_claimed_bound_of_a_template_that_is_not_a_polynomial(shape: Data) -> None:
    """J-F12: U(ys) + exp(ys), whose partials the witness does not make a polynomial."""
    forged = copy.deepcopy(shape)
    rebound(statement_of(forged, NAME), [{"exp": [term(1, ("SLOT", 1))]}])
    assert why(forged) == (
        f"{NAME}: a bound on partial derivatives at every point is of a polynomial in its slots "
        "and in jets of fields at polynomials of its slots, so far"
    )


def test_refuses_a_claimed_bound_where_the_premise_holds(shape: Data) -> None:
    """J-F13: the bound moved from what is claimed into `where`."""
    forged = copy.deepcopy(shape)
    statement = statement_of(forged, NAME)
    [claimed] = [one for one in statement["inner"]["everywhere"] if one["where"]]
    claimed["where"].append(claimed["claims"][0])
    claimed["claims"] = [[">", [term(1)]]]
    assert why(forged) == (
        f"{NAME}: a bound on partial derivatives is only in a claim of show, or in a claim of what "
        "holds at every point, so far"
    )


def test_refuses_example_proofs_of_a_claimed_bound(shape: Data) -> None:
    """J-F14: the proofs of the bound given again as an example's."""
    forged = copy.deepcopy(shape)
    statement = statement_of(forged, NAME)
    place = next(n for n, one in enumerate(statement["inner"]["everywhere"]) if one["where"])
    statement["inner"]["examples_shown"][place] = copy.deepcopy(statement["field_claimed"][0])
    assert why(forged) == (
        f"{NAME}: what is claimed at every point has no proof that an example meets it: it is "
        "shown with the witness put in, or it is open"
    )


def test_under_one_choice_each_claim_checks_its_own_proofs() -> None:
    """J-F18: one proof dropped from the second claim's bound alone."""
    data = written(ONE_CHOICE)
    [[proofs]] = statement_of(data, "one_shape_for_two_claims")["inner"][1]["field_claimed"]
    proofs["partials"].pop()
    assert why(data) == f"one_shape_for_two_claims: {COUNT_WORDS}"


def halved_with_a_bound() -> tuple[Data, str]:
    """J-F19: the claim of the halved shape made |U(y)| <= 1, by the template U(ys) of order 0."""
    data = written(HALVED)
    name = "a_halved_shape_is_not_below_zero"
    statement = statement_of(data, name)
    atoms = statement["atoms"]
    y = atom(statement, "y")
    jet = next(copy.deepcopy(one) for one in atoms if "jet" in one)
    slot = len(atoms)
    jet["jet"]["arguments"][0][1] = [term(1, (slot, 1))]
    template = {
        "partials": {
            "slots": [slot],
            "of": [0],
            "orders": [0, 0],
            "formulas": [[term(1, (slot + 1, 1))]],
            "at": [[term(1, (y, 1))]],
        }
    }
    atoms += [{"name": "ys"}, jet, template]
    [claimed] = [one for one in statement["inner"]["everywhere"] if one["at"] == [y]]
    claimed["claims"] = [[">=", [term(1), term(-1, (slot + 2, 1))]]]
    return data, name


def test_refuses_a_claimed_bound_of_a_witness_with_a_power_of_a_number() -> None:
    """J-F19 (review J-S2): refused in words of its own, before the goals are listed."""
    data, name = halved_with_a_bound()
    statement_of(data, name)["field_claimed"] = [[{"partials": []}]]
    assert why(data) == f"{name}: {POWER_WORDS}"


def test_each_forged_file_meets_the_first_check_on_its_path() -> None:
    """Review J-S4: the count of the premises, of their claims, the shape, the witness's powers,
    then the count of the goals, in that order."""
    data, name = halved_with_a_bound()
    [[steps]] = statement_of(data, name)["field_claimed"]
    cases = [
        ([], "each premise that is claimed of a field needs its proofs"),
        ([[]], "each claim of a premise that is claimed of a field needs a proof"),
        ([[steps]], SHAPE_WORDS),
        ([[{"partials": [steps, steps, steps]}]], POWER_WORDS),
    ]
    for proofs, words in cases:
        forged = copy.deepcopy(data)
        statement_of(forged, name)["field_claimed"] = proofs
        assert why(forged) == f"{name}: {words}"


def test_a_stated_bound_has_no_proofs() -> None:
    data = written(STATED)
    statement = statement_of(data, "a_shape_with_a_bound_is_there")
    statement["field_claimed"] = [[{"partials": []}]]
    assert why(data).startswith("a_shape_with_a_bound_is_there: ")


def test_the_program_on_the_page_of_choices_prints_what_the_page_shows() -> None:
    page = (Path(__file__).parent.parent / "docs/specs/choices.md").read_text(encoding="utf-8")
    section = page.split("## A bound claimed of a chosen field")[1].split("\n## ")[0]
    [source] = re.findall(r"^```python totum\n(.*?)^```", section, re.M | re.S)
    [printed] = re.findall(r"^```text\n(.*?)^```", section, re.M | re.S)
    assert source.strip() == SHAPE.strip()
    assert said(written(source))[NAME] == printed.splitlines() == SHAPE_SAYS


@pytest.mark.parametrize(
    ("program", "units"),
    [
        (SHAPE, [38550]),
        (ORDER, [37471]),
        (NUMBER, [41819]),
        (ONE_CHOICE, [77757]),
        (HALVED, [13143]),
    ],
    ids=["spring", "two formulas", "a chosen bound", "one choice", "no bound"],
)
def test_the_work_of_a_claimed_bound_is_charged(program: str, units: list[int]) -> None:
    """The units of work of each statement (ADR 129): the look for a bound in a claimed claim is
    charged where it finds one, with the goals, which `_example_goals` spends before it lists them.
    A claimed premise with no bound spends what it did before ADR 159: 13,143 units on b46071e65.
    Each claimed premise with a `where` pays one more look, ADR 162's for a chosen name in it: 145
    units, so +145 for one such premise and +290 for two (one choice)."""
    assert [one.units for one in report(written(program))] == units
