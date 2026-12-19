"""Whole numbers, floors, and divisors in the second checker, with proofs written by hand.

The prover does not write these yet, so each file here is made by hand, and the checker has to
refuse every one that does not follow.
"""

from typing import Any

import pytest

from totum import certificates
from totum.certificates import Checked


def by_hand(rule: str = "numbers", **parts: Any) -> dict[str, Any]:
    """A file with one statement, for proofs that the prover would never write."""
    theorem = {"name": "it", "file": "", "shows": [0]}
    return {"format": 1, "theorems": [theorem], "statements": [{"rule": rule, **parts}]}


def why(data: dict[str, Any]) -> str:
    """Why a file is refused."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


N = [["1", [[0, 1]]]]
"""The first atom, as a polynomial."""
M = [["1", [[1, 1]]]]
F = [["1", [[1, 1]]]]
X = [["1", [[0, 1]]]]


def poly(*terms: tuple[str, list[list[int]]]) -> list[Any]:
    return [[number, powers] for number, powers in terms]


def ok(data: dict[str, Any]) -> Checked:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return checked


def with_given(data: dict[str, Any], *given: Any, witness: list[list[int | str]]) -> dict[str, Any]:
    data["statements"][0]["given"] = list(given)
    data["statements"][0]["witness"] = witness
    return data


WHOLE = [{"whole": "n"}]
N_MINUS_1 = poly(("1", [[0, 1]]), ("-1", []))


def test_a_whole_number_above_zero_is_not_below_one() -> None:
    steps = [["given", ">", N, False], ["whole", N, 0]]
    data = by_hand(atoms=WHOLE, always=[[">=", N_MINUS_1]], proofs=[steps])
    ok(with_given(data, [">", N], witness=[[0, "1"]]))


def test_sums_and_products_of_whole_numbers_are_whole() -> None:
    atoms = [{"whole": "n"}, {"whole": "m"}]
    shown = poly(("1", [[0, 2]]), ("2", [[0, 1], [1, 1]]))
    goal = poly(("1", [[0, 2]]), ("2", [[0, 1], [1, 1]]), ("-1", []))
    steps = [["given", ">", shown, False], ["whole", shown, 0]]
    # n^2 + 2 n m is above zero, so not below 1.
    data = by_hand(atoms=atoms, always=[[">=", goal]], proofs=[steps])
    ok(with_given(data, [">", shown], witness=[[0, "1"], [1, "0"]]))


@pytest.mark.parametrize(
    ("atoms", "formula", "witness", "message"),
    [
        # A real unknown above zero may be 1/2.
        ([{"name": "x"}], X, [[0, "1/2"]], "that may not be a whole number"),
        # Half a whole number is not whole: n = 1 gives 1/2.
        (WHOLE, poly(("1/2", [[0, 1]])), [[0, "1"]], "that may not be a whole number"),
        # A whole number plus a real unknown is not whole.
        (
            [{"whole": "n"}, {"name": "x"}],
            poly(("1", [[0, 1]]), ("1", [[1, 1]])),
            [[0, "0"], [1, "1/2"]],
            "may not be",
        ),
        # One over a whole number is not whole: n = 2 gives 1/2.
        (
            [{"whole": "n"}, {"inverse": N}],
            poly(("1", [[1, 1]])),
            [[0, "2"]],
            "may not be a whole number",
        ),
        # The root of a whole number is not whole: n = 2.
        (
            [{"whole": "n"}, {"root": N}],
            poly(("1", [[1, 1]])),
            [[0, "2"]],
            "may not be a whole number",
        ),
    ],
)
def test_what_may_not_be_whole_is_refused(
    atoms: Any, formula: Any, witness: list[list[int | str]], message: str
) -> None:
    steps = [["given", ">", formula, True], ["whole", formula, 0]]
    data = by_hand(atoms=atoms, always=[[">=", formula]], proofs=[steps])
    assert message in why(with_given(data, [">", formula], witness=witness))


def test_a_whole_number_is_only_not_below_one_from_above_zero() -> None:
    """n >= 0 does not give n >= 1: n = 0."""
    steps = [["given", ">=", N, False], ["whole", N, 0]]
    data = by_hand(atoms=WHOLE, always=[[">=", N_MINUS_1]], proofs=[steps])
    assert "shown above zero first" in why(with_given(data, [">=", N], witness=[[0, "0"]]))


def test_a_whole_number_above_zero_cannot_be_shown_for_another_formula() -> None:
    """n > 0 says nothing of n - 1 > 0, which would give n >= 2."""
    steps = [["given", ">", N, False], ["whole", N_MINUS_1, 0]]
    data = by_hand(atoms=WHOLE, always=[[">=", poly(("1", [[0, 1]]), ("-2", []))]], proofs=[steps])
    assert "shown above zero first" in why(with_given(data, [">", N], witness=[[0, "1"]]))


def test_a_whole_unknown_has_no_bound_and_a_name_of_its_own() -> None:
    data = by_hand(atoms=[{"whole": "n", "above": "0"}], always=[[">=", N]], proofs=[[]])
    assert "only a name" in why(data)
    data = by_hand(atoms=[{"name": "n"}, {"whole": "n"}], always=[[">=", N]], proofs=[[]])
    assert "same name" in why(data)


FLOOR = [{"name": "x"}, {"floor": X}]


def test_a_floor_is_not_above_its_formula_and_is_below_it_plus_one() -> None:
    below = poly(("1", [[0, 1]]), ("-1", [[1, 1]]))
    above = poly(("1", [[1, 1]]), ("1", []), ("-1", [[0, 1]]))
    data = by_hand(atoms=FLOOR, always=[[">=", below]], proofs=[[["floor", 1, "below"]]])
    ok(data)
    data = by_hand(atoms=FLOOR, always=[[">", above]], proofs=[[["floor", 1, "above"]]])
    ok(data)


def test_a_floor_is_below_one_where_the_formula_is_below_one() -> None:
    """x < 1 gives floor(x) <= 0, as floor(x) is whole and below 1."""
    one_less = poly(("1", []), ("-1", [[0, 1]]))
    f_one_less = poly(("1", []), ("-1", [[1, 1]]))
    steps = [
        ["given", ">", one_less, False],
        ["floor", 1, "below"],
        ["sum", ">", f_one_less, [["1", [0], []], ["1", [1], []]]],
        ["whole", f_one_less, 2],
    ]
    data = by_hand(atoms=FLOOR, always=[[">=", poly(("-1", [[1, 1]]))]], proofs=[steps])
    ok(with_given(data, [">", one_less], witness=[[0, "0"]]))


def test_a_floor_is_not_strictly_below_its_formula() -> None:
    """x = 1 gives floor(x) = x, so x - floor(x) > 0 is false."""
    below = poly(("1", [[0, 1]]), ("-1", [[1, 1]]))
    steps = [["floor", 1, "below"], ["sum", ">", below, [["1", [0], []]]]]
    data = by_hand(atoms=FLOOR, always=[[">", below]], proofs=[steps])
    assert "may add up to zero" in why(data)


def test_a_floor_is_not_below_its_formula_plus_one_with_room() -> None:
    """floor(x) = x - 1 is false: x = 1.5 gives 1."""
    wrong = poly(("1", [[1, 1]]), ("1", []), ("-1", [[0, 1]]))
    steps = [["floor", 1, "below"], ["sum", ">=", wrong, [["1", [0], []]]]]
    data = by_hand(atoms=FLOOR, always=[[">=", wrong]], proofs=[steps])
    assert "do not add up to the goal" in why(data)


def test_a_floor_needs_what_it_is_the_floor_of_to_have_a_value() -> None:
    atoms = [{"name": "x"}, {"inverse": X}, {"floor": M}]
    data = by_hand(atoms=atoms, always=[[">=", []]], proofs=[[["floor", 2, "below"]]])
    assert "may have no value" in why(data)


def test_only_a_floor_has_floor_steps() -> None:
    data = by_hand(atoms=FLOOR, always=[[">=", []]], proofs=[[["floor", 0, "below"]]])
    assert "only a floor has this step" in why(data)
    data = by_hand(atoms=FLOOR, always=[[">=", []]], proofs=[[["floor", 1, "beside"]]])
    assert "below or above" in why(data)


def test_a_floor_of_nothing_that_exists_yet_is_refused() -> None:
    atoms = [{"floor": poly(("1", [[0, 1]]))}]
    assert "used before it is defined" in why(by_hand(atoms=atoms, always=[], proofs=[]))


A = [["1", [[0, 1]]]]
AK = [["1", [[0, 1], [1, 1]]]]
K = [["1", [[1, 1]]]]
TWO = [{"whole": "a"}, {"whole": "k"}]
DIVIDES = [["given", ">", A, False], ["given", ">", AK, False], ["multiple", A, AK, K, 0, 1]]
AK_MINUS_A = poly(("1", [[0, 1], [1, 1]]), ("-1", [[0, 1]]))


def test_a_positive_divisor_is_not_above_its_positive_multiple() -> None:
    data = by_hand(atoms=TWO, always=[[">=", AK_MINUS_A]], proofs=[DIVIDES])
    ok(with_given(data, [">", A], [">", AK], witness=[[0, "1"], [1, "1"]]))


@pytest.mark.parametrize(
    ("atoms", "steps", "message"),
    [
        # The witness is not whole: a = 1, k = 1/2 would give b = 1/2 < a.
        ([{"whole": "a"}, {"name": "k"}], DIVIDES, "are whole numbers"),
        # The divisor is not whole.
        ([{"name": "a"}, {"whole": "k"}], DIVIDES, "are whole numbers"),
        # The witness does not make the multiple.
        (TWO, [*DIVIDES[:2], ["multiple", A, AK, A, 0, 1]], "does not make the multiple"),
        # The divisor is only shown not below zero: a = 0 divides only 0.
        (TWO, [["given", ">=", A, False], *DIVIDES[1:]], "above zero first"),
        # The multiple is only shown not below zero.
        (TWO, [DIVIDES[0], ["given", ">=", AK, False], DIVIDES[2]], "above zero first"),
        # The facts are about other formulas.
        (TWO, [*DIVIDES[:2], ["multiple", A, AK, K, 1, 0]], "another formula"),
    ],
)
def test_a_divisor_that_does_not_follow_is_refused(atoms: Any, steps: Any, message: str) -> None:
    data = by_hand(atoms=atoms, always=[[">=", AK_MINUS_A]], proofs=[steps])
    assert message in why(with_given(data, [">", A], [">", AK], witness=[[0, "1"], [1, "1"]]))


def test_a_divisor_shows_nothing_more_than_it_says() -> None:
    """a | a k gives a k - a >= 0, and not a k - a > 0: k = 1."""
    steps = [*DIVIDES, ["sum", ">", AK_MINUS_A, [["1", [2], []]]]]
    data = by_hand(atoms=TWO, always=[[">", AK_MINUS_A]], proofs=[steps])
    assert "may add up to zero" in why(
        with_given(data, [">", A], [">", AK], witness=[[0, "1"], [1, "1"]])
    )


def test_a_statement_about_whole_numbers_is_used_only_for_whole_numbers() -> None:
    first = {
        "rule": "numbers",
        "atoms": WHOLE,
        "given": [[">", N]],
        "witness": [[0, "1"]],
        "always": [[">=", N_MINUS_1]],
        "proofs": [[["given", ">", N, False], ["whole", N, 0]]],
    }
    two_m = poly(("2", [[1, 1]]))
    use_two_m = [["given", ">", two_m, False], ["use", 0, 0, [two_m], [0], []]]
    second = {
        "rule": "numbers",
        "atoms": [{"name": "x"}, {"whole": "m"}],
        "given": [[">", two_m]],
        "witness": [[1, "1"]],
        "always": [[">=", poly(("2", [[1, 1]]), ("-1", []))]],
        "proofs": [use_two_m],
    }
    data = {
        "format": 1,
        "theorems": [{"name": "it", "file": "", "shows": [0, 1]}],
        "statements": [first, second],
    }
    ok(data)
    # Put x, which may be 1/2, in for the whole number.
    other = dict(second, proofs=[[use_two_m[0], ["use", 0, 0, [X], [0], []]]])
    other["given"] = [[">", X]]
    other["witness"] = [[0, "1/2"]]
    other["always"] = [[">=", N_MINUS_1]]
    other["proofs"] = [[["given", ">", X, False], ["use", 0, 0, [X], [0], []]]]
    data["statements"] = [first, other]
    assert "only for a whole number" in why(data)


def test_a_floor_is_not_put_in_for_another_value() -> None:
    first = {
        "rule": "numbers",
        "atoms": FLOOR,
        "given": [],
        "always": [[">=", poly(("1", [[0, 1]]), ("-1", [[1, 1]]))]],
        "proofs": [[["floor", 1, "below"]]],
    }
    second = {
        "rule": "numbers",
        "atoms": [{"name": "y"}],
        "given": [],
        "always": [[">=", []]],
        "proofs": [[["use", 0, 0, [X, X], [], []]]],
    }
    data = {
        "format": 1,
        "theorems": [{"name": "it", "file": "", "shows": [1]}],
        "statements": [first, second],
    }
    assert "a floor is not put in" in why(data)


def test_whole_numbers_and_floors_are_not_in_a_motion() -> None:
    for atoms in (WHOLE, [{"name": "x"}, {"floor": X}]):
        data = by_hand("lasts", atoms=atoms, always=[], rates=[[0, ONE]], fixed=[], proofs=[])
        assert "only for what is about numbers" in why(data)


def test_what_a_whole_number_is_said_in_words() -> None:
    steps = [["given", ">", N, False], ["whole", N, 0]]
    data = by_hand(atoms=WHOLE, always=[[">=", N_MINUS_1]], proofs=[steps])
    [(_, [lines])] = ok(with_given(data, [">", N], witness=[[0, "1"]])).theorems
    assert lines == ["n is a whole number", "given: n > 0", "so: n - 1 >= 0"]


def test_a_floor_is_said_in_words() -> None:
    data = by_hand(
        atoms=FLOOR,
        always=[[">=", poly(("1", [[0, 1]]), ("-1", [[1, 1]]))]],
        proofs=[[["floor", 1, "below"]]],
    )
    [(_, [lines])] = ok(data).theorems
    assert lines == ["so: x - floor(x) >= 0"]


ONE = [["1", []]]


def test_a_claim_over_whole_numbers_never_reads_as_a_claim_over_every_number() -> None:
    steps = [["given", ">", N, False], ["whole", N, 0]]
    data = by_hand(atoms=WHOLE, always=[[">=", N_MINUS_1]], proofs=[steps])
    [(_, [lines])] = ok(with_given(data, [">", N], witness=[[0, "1"]])).theorems
    assert lines[0] == "n is a whole number"


def test_a_whole_number_that_a_whole_turn_counts_is_not_put_in_for_another() -> None:
    """The turn is fixed by its count, so the count may stand only for itself."""
    turn = [{"whole": "k"}, {"whole_turn": [["1", [[0, 1]]]]}]
    first = {
        "rule": "numbers",
        "atoms": turn,
        "given": [[">", N]],
        "witness": [[0, "1"]],
        "always": [[">=", N_MINUS_1]],
        "proofs": [[["given", ">", N, False], ["whole", N, 0]]],
    }
    m = poly(("1", [[2, 1]]))
    wave = poly(("1", [[1, 1]]))
    second = {
        "rule": "numbers",
        "atoms": [*turn, {"whole": "m"}],
        "given": [[">", m]],
        "witness": [[2, "1"]],
        "always": [[">=", poly(("1", [[2, 1]]), ("-1", []))]],
        "proofs": [[["given", ">", m, False], ["use", 0, 0, [m, wave], [0], []]]],
    }
    data = {
        "format": 1,
        "theorems": [{"name": "it", "file": "", "shows": [0, 1]}],
        "statements": [first, second],
    }
    assert "may stand only for itself" in why(data)
    # The same use with the count put in for itself is not refused for that.
    second["proofs"] = [[["given", ">", m, False], ["use", 0, 0, [N, wave], [0], []]]]
    assert "may stand only for itself" not in " ".join(certificates.check(data).problems)
