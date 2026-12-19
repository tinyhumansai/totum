"""Exact replay of supplied polynomial sum-of-squares decompositions."""

import json
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates, sos
from totum.checker import check
from totum.cli import main
from totum.polynomials import Polynomial
from totum.witness import Book

PROGRAM = """
from totum import *
x, y = unknown("x"), unknown("y")
"""


def checked(body: str) -> tuple[list[str], dict[str, Any] | None]:
    """Run a theorem and, if accepted, check its ordinary proof file independently."""
    result = check(dedent(PROGRAM) + dedent(body), "sos.totum.py")
    if not result.ok:
        return [problem.message for problem in result.problems], None
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    data = json.loads(json.dumps(book.data()))
    return certificates.check(data).problems, data


def test_an_offline_sos_decomposition_is_replayed_by_the_standard_checker() -> None:
    problems, data = checked(
        """
        @theorem
        def quartic_is_nonnegative():
            return show(
                x**4 + x**2 * y**2 + y**4 >= 0,
                sos=[(1, x**2), (1, x * y), (1, y**2)],
            )
        """
    )

    assert problems == []
    assert data is not None
    [statement] = data["statements"]
    [proof] = statement["proofs"]
    assert proof[0][0] == "sum"
    assert len(proof[0][3]) == 3


def test_a_wrong_supplied_sos_decomposition_is_refused() -> None:
    problems, data = checked(
        """
        @theorem
        def false_decomposition():
            return show(x**4 + y**4 >= 0, sos=[(1, x**2 + y**2)])
        """
    )

    assert data is None
    assert problems == ["the supplied `sos` squares do not add up to the claim"]


def test_the_independent_checker_rejects_a_changed_sos_weight() -> None:
    problems, data = checked(
        """
        @theorem
        def quartic_is_nonnegative():
            return show(x**4 + y**4 >= 0, sos=[(1, x**2), (1, y**2)])
        """
    )

    assert problems == []
    assert data is not None
    [proof] = data["statements"][0]["proofs"]
    proof[0][3][0][0] = "2"
    assert certificates.check(data).problems == [
        "quartic_is_nonnegative: the parts do not add up to the goal"
    ]


def test_sos_requires_positive_exact_weights() -> None:
    problems, _ = checked(
        """
        @theorem
        def negative_weight():
            return show(x**2 >= 0, sos=[(-1, x)])
        """
    )
    assert problems == ["each `sos` weight has to be a positive exact number"]


def test_sos_cannot_prove_a_strict_claim() -> None:
    problems, _ = checked(
        """
        @theorem
        def square_may_be_zero():
            return show(x**2 > 0, sos=[(1, x)])
        """
    )
    assert problems == ["`sos` proves only a polynomial claim of the kind >="]


def test_sos_cannot_certify_a_cancelled_root_outside_its_domain() -> None:
    problems, _ = checked(
        """
        @theorem
        def negative_root_may_be_undefined():
            with given(y >= 0):
                gap = sqrt(y)**2 - y + x**2
            return show(gap >= 0, sos=[(1, x)])
        """
    )
    assert problems == ["the `sos` claim must have a value in every case here"]


def test_sos_requires_each_square_to_have_the_claim_unit() -> None:
    result = check(
        dedent(PROGRAM)
        + 'z = unknown("z", "m")\n'
        + dedent(
            """
            @theorem
            def wrong_unit():
                return show(x**2 >= 0, sos=[(1, z)])
            """
        ),
        "sos.totum.py",
    )
    assert [problem.message for problem in result.problems] == [
        "an `sos` square has a different unit from the claim"
    ]


def test_sos_search_refuses_a_strict_claim_before_loading_the_solver() -> None:
    problems, _ = checked(
        """
        @theorem
        def square_may_be_zero():
            return show(x**2 > 0, sos=True)
        """
    )
    assert problems == ["`sos` proves only a polynomial claim of the kind >="]


QUARTIC = """
@theorem
def quartic_is_nonnegative():
    return show(x**4 + 2*x**3*y + 3*x**2*y**2 + 2*x*y**3 + y**4 >= 0, sos=True)
"""


def test_an_sos_found_outside_is_checked_by_the_stdlib_checker(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    # A recorded Clarabel candidate, in basis (x², xy, y²), for the quartic divided by 3.
    # In particular the middle diagonal trades off with the two corner entries.
    gram = [
        [0.33333333333333337, 0.3333333333333333, 0.11111236408859362],
        [0.3333333333333333, 0.7777752718228127, 0.3333333333333333],
        [0.11111236408859362, 0.3333333333333333, 0.33333333333333337],
    ]
    monkeypatch.setattr(sos, "_solve_gram", lambda *_: gram)
    problems, data = checked(QUARTIC)
    assert problems == []
    assert data is not None
    [proof] = data["statements"][0]["proofs"]
    assert proof[0][0] == "sum"

    program = tmp_path / "quartic.totum.py"
    program.write_text(PROGRAM + QUARTIC)
    assert main(["--certified", "--evidence", str(program)]) == 0
    assert "[certified]" in capsys.readouterr().out


def test_a_wrong_decomposition_from_outside_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    def wrong(goal: Polynomial, *_: object) -> list[tuple[Fraction, Polynomial]]:
        monomial = next(iter(goal))
        return [(Fraction(1), {monomial: Fraction(1)})]

    monkeypatch.setattr(sos, "find_squares", wrong)
    problems, data = checked(QUARTIC)
    assert data is None
    assert problems == ["the supplied `sos` squares do not add up to the claim"]


def test_an_indefinite_gram_candidate_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sos, "_solve_gram", lambda *_: [[1, 0], [0, 1]])
    problems, data = checked(
        """
        @theorem
        def false_quadratic():
            return show(x**2 - y**2 >= 0, sos=True)
        """
    )
    assert data is None
    assert problems == ["the optional solver found no exact sum of squares for the claim"]


def test_sos_search_explains_how_to_install_the_optional_solver(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def missing(name: str) -> None:
        raise ModuleNotFoundError(name=name)

    monkeypatch.setattr(sos, "import_module", missing)
    problems, data = checked(QUARTIC)
    assert data is None
    assert problems == ['install the optional solver with pip install "totum[sos]"']


def test_sos_search_checks_units_and_can_replay_a_zero_pivot(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def candidate(size: int, *_: object) -> list[list[float]]:
        assert size == 2
        return [[0.5, 0.5], [0.5, 0.5]]

    monkeypatch.setattr(sos, "_solve_gram", candidate)
    problems, data = checked(
        """
        a, b = unknown("a", "m"), unknown("b", "m")

        @theorem
        def squared_distance_is_nonnegative():
            return show(a**2 + 2*a*b + b**2 >= 0, sos=True)
        """
    )
    assert problems == []
    assert data is not None
    [proof] = data["statements"][0]["proofs"]
    assert len(proof[0][3]) == 1
