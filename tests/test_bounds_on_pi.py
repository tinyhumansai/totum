"""The step `pi_between`: rational bounds of the exact angle pi in a proof (ADR 135).

A file names no number: the checker works both bounds out itself, from Machin's formula. So a proof
rests on that enclosure, and it is held here against digits of pi and against a pi that the
arithmetic-geometric mean gives, with no arctangent in either. The prover offers the bounds only
in a second search, so what was shown without them is shown as before.
"""

import json
from collections.abc import Callable
from decimal import Decimal, localcontext
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates.intervals import _atan_bounds, _pi_bounds, _witness_pi
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

Data = dict[str, Any]

FIFTY_DIGITS = "3.14159265358979323846264338327950288419716939937510"
"""The first fifty decimals of pi, from any table of it. The next digits are 58."""


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "turn.totum.py")


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def shown(claim: str) -> str:
    return f"@theorem\ndef it():\n    return show({claim})\n"


# --- The enclosure. ---


def by_the_mean_of_two_means(digits: int) -> Decimal:
    """Pi by the arithmetic-geometric mean (Gauss and Legendre), with no arctangent."""
    with localcontext() as context:
        context.prec = digits + 10
        a, b = Decimal(1), 1 / Decimal(2).sqrt()
        t, p = Decimal(1) / 4, Decimal(1)
        for _ in range(12):
            a, b, before = (a + b) / 2, (a * b).sqrt(), a
            t -= p * (before - a) ** 2
            p *= 2
        return (a + b) ** 2 / (4 * t)


def test_the_bounds_hold_pi_between_them_by_digits_that_no_arctangent_gave() -> None:
    known = Fraction(FIFTY_DIGITS)
    step = Fraction(1, 10**50)
    low, high = _witness_pi()
    lower, upper = _pi_bounds()
    # Pi is between these digits and the same with one more in the last place.
    assert lower <= low < known < known + step < high <= upper
    other = Fraction(by_the_mean_of_two_means(100))
    assert abs(other - known) < step
    assert low + Fraction(1, 10**90) < other < high - Fraction(1, 10**90)


def test_the_bounds_are_close_and_their_numbers_are_short() -> None:
    lower, upper = _pi_bounds()
    assert 0 < upper - lower < Fraction(1, 2**113)
    assert all(2**128 % one.denominator == 0 for one in (lower, upper))
    assert _pi_bounds() is _pi_bounds()


@pytest.mark.parametrize("terms", [1, 2, 3, 23, 24, 25, 26])
def test_an_arctangent_is_between_its_ends_for_an_even_and_an_odd_number_of_terms(
    terms: int,
) -> None:
    """A lower end that took the last term to be negative would be above pi with 25 terms."""
    fifth, small = _atan_bounds(5, terms), _atan_bounds(239, terms)
    assert fifth[0] < fifth[1] and small[0] < small[1]
    assert 16 * fifth[0] - 4 * small[1] < Fraction(FIFTY_DIGITS) < 16 * fifth[1] - 4 * small[0]
    closest = _atan_bounds(5, 40)
    assert fifth[0] < closest[0] < closest[1] < fifth[1]


# --- What the prover shows with them. ---


@pytest.mark.parametrize(
    "claim",
    [
        "4 - pi_angle > 0",
        "pi_angle - 3 > 0",
        "22 - 7 * pi_angle > 0",
        "106 * pi_angle - 333 > 0",
        "pi_angle**2 < 10",
        "pi_angle != 3, using=[pi_angle - 3 > 0]",
    ],
)
def test_a_bound_of_pi_is_shown_and_checked(claim: str) -> None:
    data = written(shown(claim))
    assert not certificates.check(data).problems
    assert '"pi_between"' in json.dumps(data)


@pytest.mark.parametrize("claim", ["7 * pi_angle - 22 > 0", "3 - pi_angle >= 0", "pi_angle == 3"])
def test_a_false_bound_of_pi_is_refused(claim: str) -> None:
    assert not ran(shown(claim)).ok


def test_a_length_past_seven_is_past_a_whole_turn() -> None:
    data = written("""
        x = unknown("x")

        @theorem
        def it():
            with given(x >= 7):
                return show(x**2 - 2 * pi_angle * x > 0, using=[x - 2 * pi_angle > 0])
        """)
    [[words]] = [lines for _, lines in certificates.check(data).theorems]
    assert words == ["given: x - 7 >= 0", "so: -2 * x * pi + x**2 > 0"]


def test_each_side_is_written_once_in_a_proof() -> None:
    [statement] = written(shown("pi_angle**2 < 10"))["statements"]
    steps = [step for step in statement["proofs"][0] if step[0] == "pi_between"]
    assert sorted(side for _, _, side in steps) == ["lower", "upper"]


def test_what_is_shown_without_the_bounds_does_not_use_them() -> None:
    program = 'x = unknown("x")\n\n\n@theorem\ndef it():\n    with given(x >= 0):\n'
    for claim in ("pi_angle + x > 0", "(x + pi_angle) ** 2 >= pi_angle**2"):
        data = written(program + f"        return show({claim})\n")
        assert "pi_between" not in json.dumps(data)


def words_of(data: Data, name: str) -> list[list[str]]:
    return dict(certificates.check(data).theorems)[name]


def test_a_formula_that_an_answer_picks_is_picked_as_before() -> None:
    """The first run shows the claim with `x + 2`. The bounds would pick `x + 1`."""
    asked = "f = x + 1 if (4 - pi_angle > 0).holds() else x + 2"
    tried = """try:
            show(4 - pi_angle > 0)
            f = x + 1
        except ChemError:
            f = x + 2"""
    for choice in (asked, tried):
        data = written(
            'x = unknown("x")\n\n\n@theorem\ndef it():\n    with given(x >= 0):\n'
            f"        {choice}\n        return show(f > 0)\n"
        )
        assert words_of(data, "it") == [["given: x >= 0", "so: x + 2 > 0"]]
        assert "pi_between" not in json.dumps(data)


def test_a_choice_by_a_bound_of_pi_does_not_stop_a_motion_that_was_shown() -> None:
    data = written("""
        x = unknown("x")

        @theorem
        def it():
            try:
                show(x**2 + 4 - pi_angle > 0)
                f = x + 1
            except ChemError:
                f = x + 1
            return lasts([(x, x)], always=[f + x**2 > 0])
        """)
    assert "pi_between" not in json.dumps(data)


def test_a_motion_takes_the_same_statement_of_a_theorem_as_before() -> None:
    """At pi, the statement for `c > 3` fits only by the bounds, and would change what is said."""
    data = written("""
        x, c = unknown("x"), unknown("c")

        @theorem
        def two():
            with given(c > 3):
                eventually(x <= 0, [(x, -1)], by=1)
            with given(c > 0):
                lasts([(x, -1)], always=[c - x > 0])
            return True

        @theorem
        def it():
            return joined([two.where([(c, pi_angle)])], [(x, -1)],
                          start=[pi_angle - x > 0, x >= 1], always=[pi_angle - x > 0],
                          once=[2 * pi_angle - x > 0])
        """)
    [lines] = words_of(data, "it")
    assert "so, at that moment too: -x + 2 * pi > 0" in lines
    assert "pi_between" not in json.dumps(data)


def test_a_help_with_more_than_one_statement_is_used_as_before() -> None:
    """At pi, the statement for `x > 3` fits only by the bounds. It says the claim word for word,
    so a proof would be taken from it if it fit, and the file would have the bounds."""
    data = written("""
        x, y = unknown("x"), unknown("y")

        @theorem
        def sums():
            with given(x > 3):
                show(y**2 + 1 > 0)
            with given(x > 0):
                show(y**2 + 2 > 0)
            return True

        @theorem
        def it():
            return show(y**2 + 1 > 0, using=[sums.where([(x, pi_angle)])])
        """)
    assert words_of(data, "it") == [["so: y**2 + 1 > 0"]]
    assert "pi_between" not in json.dumps(data)


# --- The second run of a claim. ---


def test_a_claim_that_fails_in_both_runs_is_refused_in_the_words_of_the_first() -> None:
    """In the second run the first `show` holds, and the second is what fails."""
    [problem] = ran("""
        x = unknown("x")

        @theorem
        def it():
            show(4 - pi_angle > 0)
            return show(x > 0)
        """).problems
    assert problem.message.startswith("cannot show '4 - pi > 0' for every case")


def test_an_assert_has_a_second_run_too() -> None:
    assert ran("assert (4 - pi_angle > 0).holds()\n").ok
    assert not ran("assert (3 - pi_angle > 0).holds()\n").ok


@pytest.mark.parametrize("does", ["seen.append(1)", "print('here')"])
def test_a_claim_that_does_more_than_show_has_no_second_run(does: str) -> None:
    result = ran(f"""
        seen = []

        @theorem
        def it():
            {does}
            return show(4 - pi_angle > 0)
        """)
    [problem] = result.problems
    assert problem.message.startswith("cannot show '4 - pi > 0' for every case")


@pytest.mark.parametrize(
    ("outside", "inside"),
    [('x = unknown("x")\n', ""), ("", '    x = unknown("x")\n')],
    ids=["made_outside", "made_inside"],
)
def test_the_second_run_does_not_make_a_long_search_again(
    monkeypatch: pytest.MonkeyPatch, outside: str, inside: str
) -> None:
    """The claim is false at one place only, which no example is tried at. An unknown that the
    claim makes is the same one in its second run, so the search is the same too."""
    from totum.prover.core import search
    from totum.prover.core.state import _now

    made: list[tuple[object, ...]] = []
    again: list[bool] = []
    at_length = search._found_at_length

    def noted(*asked: Any) -> Any:
        made.append(search._asked(*asked[:4]))
        again.append(_now.pi_bounds)
        return at_length(*asked)

    monkeypatch.setattr(search, "_found_at_length", noted)
    result = ran(
        f"{outside}\n@theorem\ndef it():\n{inside}"
        '    return show(pi_angle * (x - exact("12345/7")) ** 2 > 0)\n'
    )
    assert not result.ok
    assert made
    assert len(made) == len(set(made))
    assert not any(again)


def test_a_rule_that_searches_for_itself_has_the_bounds_too() -> None:
    """Each needs a bound of pi, and the second checker takes the steps that give it."""
    data = written("""
        x = unknown("x")

        @theorem
        def it():
            return repeats([(x, x + pi_angle - 3)], start=[(x, 4 - pi_angle)], keeps=[x > 0])

        @theorem
        def in_proportion():
            return lasts([(x, x * (pi_angle - 3) + 4 - pi_angle)], always=[x > 0])
        """)
    checked = certificates.check(data)
    assert not checked.problems
    assert [name for name, _ in checked.theorems] == ["it", "in_proportion"]
    by_theorem = {one["name"]: one["shows"] for one in data["theorems"]}
    for name in ("it", "in_proportion"):
        statements = [data["statements"][n] for n in by_theorem[name]]
        assert '"pi_between"' in json.dumps(statements), name


# --- One whole turn inside a definition. ---


SWING = """
x, v, J, s, x1, v1, a, b = (unknown(n) for n in ("x", "v", "J", "s", "x1", "v1", "a", "b"))
E = x1**2 + v1**2
swing = follow(
    "swing",
    [(x, v), (v, -x), (J, v**2 / 2), (s, 1)],
    of=[x1, v1],
    start=[(x, x1), (v, v1), (J, 0), (s, 0)],
    clock=s,
    at_time=2 * pi_angle,
)
kept = [
    x**2 + v**2 - E >= 0,
    E - x**2 - v**2 >= 0,
    4 * J - x * v + x1 * v1 - E * s >= 0,
    x * v - x1 * v1 + E * s - 4 * J >= 0,
]


@theorem
def it_keeps_its_energy():
    return lasts(swing.motion, always=[], never_falls=kept)


@theorem
def after_one_period():
    return joined(
        [it_keeps_its_energy],
        swing.motion,
        once=[4 * J - x * v + x1 * v1 - E * s == 0, s - 2 * pi_angle == 0],
        start=swing.starts(),
        first=s - 2 * pi_angle >= 0,
    )


@theorem
def it_goes_on_past_one_period():
    return lasts_for(
        7,
        swing.motion,
        clock=s,
        box=[(x, -E - 1, E + 1), (v, -E - 1, E + 1), (J, -E, 2 * E)],
        always=[],
        never_falls=[s >= 0, *kept],
        at_end=[s - 2 * pi_angle >= 0],
        using=[(x - v) ** 2 >= 0, (x + v) ** 2 >= 0, (x1 - v1) ** 2 >= 0, (x1 + v1) ** 2 >= 0],
    )


@theorem
def the_kinetic_energy_added_up_over_one_period():
    A = (a, b)
    return show(
        4 * swing.end(J)(*A) - swing.end(x)(*A) * swing.end(v)(*A) + a * b
        - 2 * pi_angle * (a**2 + b**2) == 0,
        using=[ends(swing, at=[a, b], first=after_one_period, goes=it_goes_on_past_one_period)],
    )
"""


def test_a_motion_that_ends_after_a_turn_of_two_pi_has_its_numbers() -> None:
    data = written(SWING)
    checked = certificates.check(data)
    assert not checked.problems
    words = dict(checked.theorems)["the_kinetic_energy_added_up_over_one_period"][0]
    assert "it ends at the moment s is 2 * pi" in words[0]
    assert '"pi_between"' in json.dumps(data)


# --- Forged files. ---


def turned(change: Callable[[Data], None]) -> list[str]:
    """What is wrong with the proof of `x - 2 pi > 0` from `x >= 7` once it is changed."""
    data = written(
        'x = unknown("x")\n\n\n@theorem\ndef it():\n    with given(x >= 7):\n'
        "        return show(x - 2 * pi_angle > 0)\n"
    )
    assert not certificates.check(data).problems
    change(data["statements"][0])
    return certificates.check(data).problems


def steps_of(statement: Data) -> list[Any]:
    return [step for step in statement["proofs"][0] if step[0] == "pi_between"]


def test_the_step_is_refused_on_an_atom_that_is_not_pi() -> None:
    def change(statement: Data) -> None:
        for step in steps_of(statement):
            step[1] = next(n for n, one in enumerate(statement["atoms"]) if "name" in one)

    assert turned(change) == ["it: this step is only for an atom of the kind pi"]


@pytest.mark.parametrize("side", ["above", "", None, 0, True, ["lower"], "355/113"])
def test_the_step_is_refused_with_a_side_that_is_neither(side: Any) -> None:
    def change(statement: Data) -> None:
        steps_of(statement)[0][2] = side

    assert turned(change) == ["it: a bound on pi is lower or upper"]


@pytest.mark.parametrize("parts", [3, 1, 0])
def test_the_step_takes_an_atom_and_a_side_and_no_number(parts: int) -> None:
    """A number after the side, or a step with no side, is refused in the checker's words."""

    def change(statement: Data) -> None:
        step = steps_of(statement)[0]
        step[1:] = [*step[1:], "3"][:parts]

    assert turned(change) == [f"it: a step pi_between takes 2 parts after its word, not {parts}"]


def test_a_second_angle_is_refused() -> None:
    assert turned(lambda statement: statement["atoms"].append({"pi": []})) == [
        "it: there are two angles pi"
    ]


def test_an_angle_with_a_formula_is_refused() -> None:
    def change(statement: Data) -> None:
        next(one for one in statement["atoms"] if "pi" in one)["pi"] = [["1", []]]

    assert turned(change) == ["it: the angle pi is not a formula"]


def test_an_unknown_named_pi_beside_the_angle_is_refused() -> None:
    def change(statement: Data) -> None:
        next(one for one in statement["atoms"] if "name" in one)["name"] = "pi"

    assert turned(change) == ["an unknown is named pi, and so is the angle"]


def test_a_lower_bound_does_not_stand_for_an_upper_one() -> None:
    def change(statement: Data) -> None:
        for step in steps_of(statement):
            step[2] = {"lower": "upper", "upper": "lower"}[step[2]]

    [problem] = turned(change)
    assert "do not add up" in problem
