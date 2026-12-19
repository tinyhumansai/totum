"""Exact waves of a symbolic angle: the trig circle, with no error and no float."""

import dataclasses
import json
import math
import random
from collections.abc import Mapping
from fractions import Fraction
from typing import Any, cast

import pytest
from conftest import add_normalized_construction

from totum import (
    ChemError,
    agrees,
    angle,
    certificates,
    change,
    cos,
    given,
    integer,
    integral,
    pi,
    pi_angle,
    prover_core,
    show,
    sin,
    sqrt,
    unknown,
    whole_turn,
)
from totum.checker import check
from totum.evidence import gather, rest_on
from totum.prover import (
    Claim,
    Link,
    Proof,
    Shown,
    Unknown,
    _a_case,
    _adds_up,
    _bounds_of_harmonics,
    _by_bounds,
    _harmonics,
    _names,
    _now,
    _one_over,
    _refuse_wave_placement,
    _wave_angles_in,
    nothing_given,
)
from totum.witness import Book


def written(body: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + body, "waves.totum.py")
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        assert book.add(one)
    return cast(dict[str, Any], json.loads(json.dumps(book.data())))


def test_the_waves_at_a_symbolic_angle_are_exact() -> None:
    u = angle("u")
    assert show(sin(u) ** 2 + cos(u) ** 2 == 1)
    assert show(sin(u) ** 2 == 1 - cos(u) ** 2)
    # A claim about one wave still sees the circle, whichever wave it is about.
    assert show(sin(u) ** 2 <= 1)
    assert show(cos(u) ** 2 <= 1)
    assert show(sin(u) ** 2 >= 0)


def test_the_circle_holds_after_any_sum_of_angles() -> None:
    u, v = angle("u"), angle("v")
    assert show(sin(u + v) == sin(u) * cos(v) + cos(u) * sin(v))
    assert show(cos(u + v) == cos(u) * cos(v) - sin(u) * sin(v))
    assert show(sin(u + v) ** 2 + cos(u + v) ** 2 == 1)


def test_the_derivatives_are_the_circle_again() -> None:
    u = angle("u")
    sine, cosine = sin(u), cos(u)
    assert show(change(sine, [(u, 1)]) == cosine)
    assert show(change(cosine, [(u, 1)]) == -sine)
    assert show(change(sine**2 + cosine**2, [(u, 1)]) == 0)


def test_a_whole_turn_has_a_known_sine_and_cosine() -> None:
    k = integer("k")
    assert show(sin(whole_turn(k)) == 0)
    assert show(cos(whole_turn(k)) == 1)
    assert show(sin(whole_turn(0)) == 0)
    assert show(cos(whole_turn(-3)) == 1)
    u = angle("u")
    assert show(sin(u + whole_turn(k)) == sin(u))
    assert show(cos(u + whole_turn(k)) == cos(u))


def test_pi_times_a_whole_number_reaches_a_whole_turn() -> None:
    k = integer("k")
    assert show(sin(2 * pi_angle * k) == 0)
    assert show(cos(2 * pi_angle * k) == 1)
    assert show(sin(pi_angle * (2 * k + 1)) == 0)
    assert show(cos(pi_angle * (2 * k + 1)) == -1)
    u = angle("u")
    assert show(sin(u + 2 * pi_angle * k) == sin(u))
    assert show(cos(u + 2 * pi_angle * k) == cos(u))


def test_a_half_turn_of_pi_is_left_open_and_not_refuted() -> None:
    k = integer("k")
    # sin(pi k) is 0 for every whole k, but the model has no cosine for it, so it can only say
    # that it does not know. A nearby angle must not be used to say that the claim is false.
    with pytest.raises(ChemError, match="may still be true"):
        show(sin(pi_angle * k) == 0)


def test_the_exact_pi_is_not_the_inexact_one() -> None:
    assert sin(pi_angle) == 0
    assert cos(pi_angle) == -1
    assert sin(pi_angle / 2) == 1
    assert cos(pi_angle / 2) == 0
    assert sin(3 * pi_angle / 2) == -1
    assert agrees(sin(pi), 0)


def test_a_wave_of_a_number_still_carries_a_bound() -> None:
    found = sin(1)
    assert not isinstance(found, type(sin(pi_angle)))
    assert sin(0) == 0 and cos(0) == 1


def test_a_wave_is_recorded_as_resting_on_the_trig_circle() -> None:
    u = angle("u")
    with gather("symbolic") as evidence:
        assert show(sin(u) ** 2 + cos(u) ** 2 == 1)
    assert evidence.trig
    # The wave may have been made before the claim that uses it.
    s, c = sin(u), cos(u)
    with gather("built earlier") as evidence:
        assert show(s**2 + c**2 == 1)
    assert evidence.trig
    with gather("numeric") as evidence:
        assert agrees(sin(0), 0)
    assert not evidence.trig


def test_a_reused_proof_keeps_resting_on_the_trig_circle() -> None:
    u = angle("u")
    with gather("proof") as first:
        assert show(sin(u) ** 2 + cos(u) ** 2 == 1)
    assert first.trig
    with gather("reuse") as second:
        rest_on(first)
    assert second.trig
    with gather("plain") as third:
        rest_on(first.__class__("plain"))
    assert not third.trig


def test_an_integer_and_a_whole_turn_refuse_what_is_not_one() -> None:
    with pytest.raises(ChemError, match="whole number"):
        whole_turn(unknown("x"))
    with pytest.raises(ChemError, match="whole number"):
        whole_turn("3")
    with pytest.raises(ChemError, match="whole number"):
        whole_turn(True)
    length = unknown("x", "m")
    with pytest.raises(ChemError, match="no unit"):
        sin(length)


def test_a_wave_has_no_rate_of_its_own() -> None:
    u = angle("u")
    with pytest.raises(ChemError, match="rate of the angle"):
        change(sin(u), [(sin(u), 1)])


def test_the_written_proof_of_a_wave_is_checked_without_the_prover() -> None:
    data = written(
        """
u = angle("u")
s, c = sin(u), cos(u)

@theorem
def a_positive_sine_is_not_zero():
    with given(s > 0):
        return show(s != 0)
"""
    )
    assert not certificates.check(data).problems
    [statement] = data["statements"]
    assert statement["atoms"][1]["sin"] == [["1", [[0, 1]]]]
    # Take away what makes the sine positive, and the same proof no longer says it is not zero.
    statement["given"] = []
    statement["witness"] = []  # With no given, there is nothing for a witness to show.
    problems = certificates.check(data).problems
    assert problems
    assert "a proof assumes what it may not" in problems[0]


def test_a_circle_claim_about_one_wave_is_written_and_checked() -> None:
    data = written(
        """
u = angle("u")
c = cos(u)

@theorem
def a_cosine_is_bounded():
    return show(c**2 <= 1)
"""
    )
    assert not certificates.check(data).problems


def test_the_written_rate_of_a_wave_is_checked() -> None:
    data = written(
        """
u = angle("u")
s, c = sin(u), cos(u)

@theorem
def a_sine_that_rises():
    return lasts([(u, 1)], always=[], never_falls=[s >= 0], throughout=[c >= 0], example=[u == 0])
"""
    )
    assert not certificates.check(data).problems
    [statement] = data["statements"]
    # The rate of the sine needs the cosine, even though only the sine is claimed.
    assert sorted(kind for atom in statement["atoms"] for kind in atom) == ["cos", "name", "sin"]
    # A rate of -1 would make the sine fall while the cosine is not below zero.
    statement["rates"] = [[0, [["-1", []]]]]
    problems = certificates.check(data).problems
    assert problems
    assert "a proof shows something else" in problems[0]


def test_a_reach_refuses_a_wave() -> None:
    statement = certificates.Statement(
        rule="reaches",
        atoms=[
            certificates.Atom("unknown", "u"),
            certificates.Atom("sin", of={((0, 1),): Fraction(1)}),
        ],
        given=[],
        always=[],
        start=[],
        throughout=[],
        goal=[(">", {((1, 1),): Fraction(1)})],
        rates={0: {}},
        fixed=set(),
    )
    with pytest.raises(certificates.Refused, match="reach has no"):
        certificates._check_reaches(
            statement, {"many": 1, "most": [0, 0, 0], "bits": 0, "steps": []}, []
        )


def test_the_a15_ingredients_are_written_and_checked() -> None:
    data = written(
        """
u = angle("u")
s, c = sin(u), cos(u)
k = integer("k")

@theorem
def a15_ingredients():
    assert s**2 + c**2 == 1
    assert sin(whole_turn(k)) == 0
    assert cos(whole_turn(k)) == 1
    assert change(s, [(u, 1)]) == c
    assert change(c, [(u, 1)]) == -s
    return show(sin(u + whole_turn(k)) == s)
"""
    )
    assert not certificates.check(data).problems


def test_a_given_that_no_angle_meets_is_refused() -> None:
    base = 'from totum import *\nu = angle("u")\ns, c = sin(u), cos(u)\n'
    impossible_sine = """
@theorem
def impossible_sine():
    with given(s > 2):
        return show(s > 1)
"""
    impossible_circle = """
@theorem
def impossible_circle():
    with given(s == 0, c == 0):
        return show(s > 1)
"""
    for body in (impossible_sine, impossible_circle):
        result = check(base + body, "waves.totum.py")
        assert not result.ok
        assert "no case was found" in result.problems[0].message
    # An angle that does meet them is still a case.
    possible = """
@theorem
def possible():
    with given(s > 0):
        return show(s != 0)
"""
    assert check(base + possible, "waves.totum.py").ok


def test_a_false_wave_claim_is_refuted_by_an_angle() -> None:
    u = angle("u")
    with pytest.raises(ChemError, match=r"fails for u = 0"):
        show(sin(u) != 0)


def test_the_checker_refuses_a_wave_that_is_not_zero() -> None:
    def by_hand(atoms: list[Any], goal: list[Any]) -> dict[str, Any]:
        return add_normalized_construction(
            {
                "format": 2,
                "theorems": [{"name": "it", "file": "", "shows": [0]}],
                "statements": [
                    {
                        "rule": "numbers",
                        "atoms": atoms,
                        "given": [],
                        "always": [["==", goal]],
                        "proofs": [[["sum", "==", goal, []]]],
                        "start": [],
                        "throughout": [],
                        "goal": [],
                    }
                ],
            }
        )

    u = [{"name": "u"}]
    sine = [{"sin": [["1", [[0, 1]]]]}]
    cosine = [{"cos": [["1", [[0, 1]]]]}]
    problems = certificates.check(by_hand(u + sine, [["1", [[1, 1]]]])).problems
    assert problems
    assert "the parts do not add up to the goal" in problems[0]
    circle = [["1", [[1, 2]]], ["1", [[2, 2]]], ["-1", []]]
    assert not certificates.check(by_hand(u + sine + cosine, circle)).problems
    problems = certificates.check(
        by_hand(u + sine + cosine, [["1", [[1, 2]]], ["1", [[2, 2]]]])
    ).problems
    assert problems
    assert "the parts do not add up to the goal" in problems[0]


def test_the_checker_knows_a_whole_turn() -> None:
    atoms = [
        {"whole": "k"},
        {"whole_turn": [["1", [[0, 1]]]]},
        {"sin": [["1", [[1, 1]]]]},
        {"cos": [["1", [[1, 1]]]]},
    ]
    data = {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [
            {
                "rule": "numbers",
                "atoms": atoms,
                "given": [],
                "always": [["==", [["1", [[2, 1]]]]], ["==", [["1", [[3, 1]]], ["-1", []]]]],
                "proofs": [
                    [["sum", "==", [["1", [[2, 1]]]], []]],
                    [["sum", "==", [["1", [[3, 1]]], ["-1", []]], []]],
                ],
                "start": [],
                "throughout": [],
                "goal": [],
            }
        ],
    }
    add_normalized_construction(data)
    assert not certificates.check(data).problems


def test_a_wave_atom_cannot_stand_for_another_formula() -> None:
    """A theorem about sin(u) <= 1 must not become a theorem about any y <= 1."""
    result = check(
        "from totum import *\n"
        'u = angle("u")\n'
        "s = sin(u)\n"
        'y = unknown("y")\n'
        "\n"
        "@theorem\n"
        "def a_sine_is_at_most_one():\n"
        "    return show(s <= 1)\n"
        "\n"
        "@theorem\n"
        "def a_false_bound():\n"
        "    return show(y <= 1, using=[a_sine_is_at_most_one.where([(s, y)])])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "cannot put a formula in for sin(u)" in result.problems[0].message


def test_an_angle_of_a_used_wave_cannot_be_replaced() -> None:
    """Substituting an angle would change the wave, which the theorem was not shown of."""
    result = check(
        "from totum import *\n"
        'u, v = angle("u"), angle("v")\n'
        "\n"
        "@theorem\n"
        "def a_sine_is_at_most_one():\n"
        "    return show(sin(u) <= 1)\n"
        "\n"
        "@theorem\n"
        "def another_angle():\n"
        "    return show(sin(v) <= 1, using=[a_sine_is_at_most_one.where([(u, v)])])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


def test_the_checker_refuses_a_wave_put_in_for_another_formula() -> None:
    """A written proof cannot turn sin(u) <= 1 into u <= 1."""
    data = written(
        """
u = angle("u")
s = sin(u)

@theorem
def a_sine_is_at_most_one():
    return show(s <= 1)
"""
    )
    data["statements"].append(
        {
            "rule": "numbers",
            "atoms": [{"name": "u"}],
            "given": [],
            "always": [[">=", [["1", []], ["-1", [[0, 1]]]]]],
            "proofs": [[["use", 0, 0, [None, [["1", [[0, 1]]]], None], [], []]]],
            "start": [],
            "throughout": [],
            "goal": [],
        }
    )
    problems = certificates.check(data).problems
    assert problems
    assert "may stand only for itself" in problems[0]


def test_waves_of_different_fractions_stay_apart() -> None:
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    one = sin(x / (y**2 + 1))
    other = sin(x / (z**2 + 1))
    assert one.top != other.top
    with pytest.raises(ChemError):
        show(one == other)


def test_the_checker_keeps_different_angle_bottoms_apart() -> None:
    atoms = certificates._read_atoms(
        [
            {"name": "x"},
            {"name": "y"},
            {"name": "z"},
            {"inverse": [["1", [[1, 1]]]]},
            {"inverse": [["1", [[2, 1]]]]},
            {"sin": [["1", [[0, 1], [3, 1]]]]},
            {"sin": [["1", [[0, 1], [4, 1]]]]},
        ]
    )
    difference: certificates.Polynomial = {
        ((5, 1),): Fraction(1),
        ((6, 1),): Fraction(-1),
    }
    assert certificates._settle_waves(atoms, difference) == difference
    assert not certificates._vanishes(atoms, difference)


def test_an_integer_example_has_to_be_a_whole_number() -> None:
    result = check(
        "from totum import *\n"
        "from fractions import Fraction\n"
        'k = integer("k")\n'
        "\n"
        "@theorem\n"
        "def a_case():\n"
        "    return lasts([], always=[k > -100], example=[k == Fraction(1, 2)])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "not a whole number" in result.problems[0].message


def test_the_checker_refuses_a_wave_of_another_angle() -> None:
    """Having the same kind is not enough: a sine may stand only for the same sine."""
    data = written(
        """
u = angle("u")
s = sin(u)

@theorem
def a_sine_is_at_most_one():
    return show(s <= 1)
"""
    )
    data["statements"].append(
        {
            "rule": "numbers",
            "atoms": [{"name": "v"}, {"sin": [["1", [[0, 1]]]]}],
            "given": [],
            "always": [[">=", [["1", []], ["-1", [[1, 1]]]]]],
            "proofs": [[["use", 0, 0, [None, [["1", [[1, 1]]]], None], [], []]]],
            "start": [],
            "throughout": [],
            "goal": [],
        }
    )
    problems = certificates.check(data).problems
    assert problems
    assert "may stand only for itself" in problems[0]


@pytest.mark.parametrize("fixed", ["sin(u)", "pi_angle", "k", "whole_turn(k)"])
def test_no_fixed_atom_can_be_placed_by_a_formula(fixed: str) -> None:
    result = check(
        "from totum import *\n"
        'u = angle("u")\n'
        "s = sin(u)\n"
        'k = integer("k")\n'
        'y = unknown("y")\n'
        "\n"
        "@theorem\n"
        "def a_sine_is_at_most_one():\n"
        "    return show(s <= 1)\n"
        "\n"
        "@theorem\n"
        "def a_false_bound():\n"
        f"    return show(y <= 1, using=[a_sine_is_at_most_one.where([({fixed}, y)])])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "cannot put a formula in for" in result.problems[0].message


def _source_for_a_joined_exploit(rate: str) -> dict[str, Any]:
    """A valid statement that a sine stays above zero at a fixed or a rising angle."""
    return written(
        f"""
u = angle("u")
s, c = sin(u), cos(u)

@theorem
def source():
    return lasts([(u, {rate})], always=[], never_falls=[s >= 0], throughout=[c >= 0],
                 example=[u == 0])
"""
    )


def _into(data: dict[str, Any], **formulas: list[Any]) -> list[Any]:
    """What goes in for each atom of the source, by its kind, in the order of its atoms."""
    return [formulas[kind] for atom in data["statements"][0]["atoms"] for kind in atom]


def test_the_checker_refuses_a_joined_that_keeps_the_wave_of_a_ghost_angle() -> None:
    """The supplied forge_joined exploit: source angle u -> v, but sin(u) -> sin(u)."""
    data = _source_for_a_joined_exploit("1")
    sine = [["1", [[1, 1]]]]
    cosine = [["1", [[2, 1]]]]
    ghost = [["1", [[3, 1]]]]
    data["theorems"].append({"name": "forged", "file": "", "shows": [1]})
    data["statements"].append(
        {
            "rule": "joined",
            "atoms": [
                {"name": "u"},
                {"sin": [["1", [[0, 1]]]]},
                {"cos": [["1", [[0, 1]]]]},
                {"name": "v"},
            ],
            "rates": [[0, [["-1", [[2, 1]]]]], [3, [["1", []]]]],
            "fixed": [],
            "links": [
                {
                    "statement": 0,
                    "into": _into(data, name=ghost, sin=sine, cos=cosine),
                    "given": [],
                    "throughout": [],
                    "changes": [],
                    "bounds": [],
                    "fits": [["given", ">=", cosine, False]],
                    "start": [0],
                    "begins": [["given", ">=", sine, False]],
                    "goal": [],
                    "always": [[">=", sine]],
                }
            ],
            "proofs": [[["given", ">=", sine, False]]],
            "given": [],
            "always": [],
            "start": [[">=", sine]],
            "throughout": [[">=", cosine]],
            "goal": [],
            "at_once": False,
        }
    )
    problems = certificates.check(data).problems
    assert problems
    assert "angle of a wave" in problems[0]


def test_the_checker_refuses_a_crafted_joined_with_a_fixed_source_angle() -> None:
    """The supplied crafted2 exploit, in the same shape: u -> w, but sin(u) -> sin(u)."""
    data = _source_for_a_joined_exploit("0")
    sine = [["1", [[1, 1]]]]
    cosine = [["1", [[2, 1]]]]
    ghost = [["1", [[3, 1]]]]
    data["theorems"].append({"name": "crafted", "file": "", "shows": [1]})
    data["statements"].append(
        {
            "rule": "joined",
            "atoms": [
                {"name": "u"},
                {"sin": [["1", [[0, 1]]]]},
                {"cos": [["1", [[0, 1]]]]},
                {"name": "w"},
            ],
            "rates": [[0, []], [3, []]],
            "fixed": [],
            "links": [
                {
                    "statement": 0,
                    "into": _into(data, name=ghost, sin=sine, cos=cosine),
                    "given": [],
                    "throughout": [],
                    "changes": [],
                    "bounds": [],
                    "fits": [],
                    "start": [0],
                    "begins": [["given", ">=", sine, False]],
                    "goal": [],
                    "always": [[">=", sine]],
                }
            ],
            "proofs": [[["given", ">=", sine, False]]],
            "given": [],
            "always": [],
            "start": [[">=", sine]],
            "throughout": [],
            "goal": [[">=", sine]],
            "at_once": False,
        }
    )
    problems = certificates.check(data).problems
    assert problems
    assert "angle of a wave" in problems[0]


def test_the_prover_refuses_a_joined_wave_angle_placement() -> None:
    result = check(
        "from totum import *\n"
        'u, v = angle("u"), angle("v")\n'
        "s, c = sin(u), cos(u)\n"
        "\n"
        "@theorem\n"
        "def source():\n"
        "    return lasts([(u, 1)], always=[], never_falls=[s >= 0], throughout=[c >= 0],\n"
        "                 example=[u == 0])\n"
        "\n"
        "@theorem\n"
        "def forged():\n"
        "    return joined([source.where([(u, v)])], [(u, -c), (v, 1)],\n"
        "                  start=[s >= 0], throughout=[c >= 0], always=[s >= 0],\n"
        "                  example=[u == 0, v == 0])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


def test_repeated_integers_are_written_with_distinct_names() -> None:
    data = written(
        """
k1 = integer("k")
k2 = integer("k")

@theorem
def two_wholes():
    with given(k1 > 0, k2 > 0):
        return show(k1 + k2 > 0)
"""
    )
    names = [atom["whole"] for atom in data["statements"][0]["atoms"] if "whole" in atom]
    assert names == ["k", "k #2"]
    assert not certificates.check(data).problems


def test_a_claim_about_a_whole_turn_alone_has_a_case() -> None:
    result = check(
        "from totum import *\n"
        'k = integer("k")\n'
        "\n"
        "@theorem\n"
        "def a_whole_turn():\n"
        "    with given(whole_turn(k) > 0):\n"
        "        return show(whole_turn(k) > 0)\n",
        "waves.totum.py",
    )
    assert result.ok, result.problems
    data = written(
        """
k = integer("k")

@theorem
def a_whole_turn():
    with given(whole_turn(k) > 0):
        return show(whole_turn(k) > 0)
"""
    )
    assert not certificates.check(data).problems


def test_a_joined_theorem_refuses_to_replace_a_wave_angle() -> None:
    """The checker can only certify the wave that the angle it was written with gives."""
    result = check(
        "from totum import *\n"
        'u, v = angle("u"), angle("v")\n'
        "s, c = sin(u), cos(u)\n"
        "sv, cv = sin(v), cos(v)\n"
        "\n"
        "@theorem\n"
        "def source():\n"
        "    return lasts([(u, 1)], always=[], never_falls=[s >= 0], throughout=[c >= 0],\n"
        "                 example=[u == 0])\n"
        "\n"
        "@theorem\n"
        "def use_consistently():\n"
        "    return joined([source.where([(u, v)])], [(v, 1)],\n"
        "                  start=[sv >= 0], throughout=[cv >= 0], always=[sv >= 0],\n"
        "                  example=[v == 0])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


def test_a_repeat_refuses_to_replace_a_wave_angle() -> None:
    result = check(
        "from totum import *\n"
        'u = angle("u")\n'
        "s, c = sin(u), cos(u)\n"
        "p = pi_angle\n"
        "\n"
        "@theorem\n"
        "def circle_kept():\n"
        "    return repeats([(u, u + 2 * p)], start=[(u, 0)], keeps=[s >= 0, c >= 0])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


def test_an_event_refuses_to_replace_a_wave_angle() -> None:
    result = check(
        "from totum import *\n"
        'u = angle("u")\n'
        "s, c = sin(u), cos(u)\n"
        "p = pi_angle\n"
        "turn = event([(u, u + 2 * p)])\n"
        "\n"
        "@theorem\n"
        "def kept():\n"
        "    with given(s >= 0, c >= 0):\n"
        "        return lasts([(u, 0)], [], never_falls=[s >= 0, c >= 0], events=[turn],\n"
        "                     example=[u == 0])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


def test_a_repeat_refuses_to_place_a_wave_angle_at_the_start() -> None:
    """The checker reads the wave from the same angle, so even a start value is refused."""
    result = check(
        "from totum import *\n"
        'u = angle("u")\n'
        "s, c = sin(u), cos(u)\n"
        "\n"
        "@theorem\n"
        "def fixed_wave():\n"
        "    return repeats([(u, u)], start=[(u, 0)], keeps=[s >= 0, c >= 0])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "`start` cannot put a formula in for u" in result.problems[0].message


def _rate_only_source_and_identity() -> str:
    return (
        'u, v = angle("u"), angle("v")\n'
        "s, c = sin(u), cos(u)\n"
        "sv, cv = sin(v), cos(v)\n"
        'x = unknown("x")\n'
        "\n"
        "@theorem\n"
        "def source():\n"
        "    return lasts([(x, s), (u, 1)], always=[], never_falls=[x - x >= 0],\n"
        "                 example=[u == 0, x == 0])\n"
    )


def test_a_joined_theorem_refuses_a_wave_that_is_only_in_its_rates() -> None:
    result = check(
        "from totum import *\n" + _rate_only_source_and_identity() + "\n"
        "@theorem\n"
        "def uses():\n"
        "    return joined([source.where([(u, v)])], [(x, sv), (v, 1)],\n"
        "                  always=[x - x >= 0], example=[v == 0, x == 0])\n",
        "waves.totum.py",
    )
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


def test_a_joined_through_another_joined_refuses_a_rate_only_wave_angle() -> None:
    source = _rate_only_source_and_identity()
    inner = (
        "\n"
        "@theorem\n"
        "def inner():\n"
        "    return joined([source.where([(u, u)])], [(x, s), (u, 1)],\n"
        "                  always=[x - x >= 0], example=[u == 0, x == 0])\n"
    )
    identity = check("from totum import *\n" + source + inner, "waves.totum.py")
    assert identity.ok, identity.problems
    data = written(source + inner)
    assert not certificates.check(data).problems
    outer = (
        "\n"
        "@theorem\n"
        "def outer():\n"
        "    return joined([inner.where([(u, v)])], [(x, sv), (v, 1)],\n"
        "                  always=[x - x >= 0], example=[v == 0, x == 0])\n"
    )
    result = check("from totum import *\n" + source + inner + outer, "waves.totum.py")
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


_LINK_HEADER = (
    "from totum import *\n"
    'u, v = angle("u"), angle("v")\n'
    "s, c = sin(u), cos(u)\n"
    "sv, cv = sin(v), cos(v)\n"
    'x, y = unknown("x"), unknown("y")\n'
    'z = unknown("z", above=0)\n'
)

# Each source is about a number, without a wave in what it says. The wave comes only into the
# proof that the theorem fits, when its number is put in as sin(u) * sin(u).
_LINK_FIELDS = [
    (
        "start",
        "def source():\n"
        "    return joined([], [(x, 0)], start=[x >= 0], always=[x - x >= 0], example=[x == 1])\n",
        "(x, s * s)",
    ),
    (
        "given",
        "def source():\n"
        "    with given(y >= 0):\n"
        "        return joined([], [(x, 0)], start=[x - x >= 0], always=[x - x >= 0],\n"
        "                      example=[x == 0, y == 0])\n",
        "(y, s * s)",
    ),
    (
        "throughout",
        "def source():\n"
        "    return joined([], [(x, 0)], throughout=[x >= 0], always=[x - x >= 0],\n"
        "                  example=[x == 1])\n",
        "(x, s * s)",
    ),
    (
        "bounds",
        "def source():\n"
        "    return joined([], [(x, 0)], start=[x - x >= 0], always=[z - z >= 0],\n"
        "                  example=[x == 0, z == 1])\n",
        "(z, s * s)",
    ),
]


def _link_field_program(source: str, placed: str) -> tuple[str, str, str]:
    """The source, a theorem that fits it with a wave, and two that place the wave's angle."""
    base = _LINK_HEADER + "\n@theorem\n" + source
    middle = (
        "\n@theorem\n"
        "def middle():\n"
        f"    return joined([source.where([{placed}])], [(x, 0)], start=[x - x >= 0],\n"
        "                  always=[x - x >= 0], example=[x == 0])\n"
    )
    outer = (
        "\n@theorem\n"
        "def outer():\n"
        "    return joined([middle.where([(u, {other})])], [(x, 0)], start=[x - x >= 0],\n"
        "                  always=[x - x >= 0], example=[x == 0])\n"
    )
    return base, middle, outer


@pytest.mark.parametrize("field, source, placed", _LINK_FIELDS)
def test_a_joined_theorem_refuses_a_wave_only_in_a_link_proof(
    field: str, source: str, placed: str
) -> None:
    """The wave is in the proof that an earlier theorem fits, not in what it says."""
    base, middle, outer = _link_field_program(source, placed)
    fitted = check(base + middle, "waves.totum.py")
    assert fitted.ok, (field, fitted.problems)
    assert not certificates.check(written(base + middle)).problems

    identity = check(base + middle + outer.format(other="u"), "waves.totum.py")
    assert identity.ok, (field, identity.problems)
    assert not certificates.check(written(base + middle + outer.format(other="u"))).problems

    result = check(base + middle + outer.format(other="v"), "waves.totum.py")
    assert not result.ok
    assert "angle of a wave" in result.problems[0].message


@pytest.mark.parametrize("field", ["rates", "bounds", "given", "throughout", "start"])
def test_every_proof_field_of_a_link_is_read_for_wave_angles(field: str) -> None:
    """A future field of `Link` is read through its dataclass fields, not a list of names."""
    u, v = angle("u"), angle("v")
    wave = sin(u)
    number = next(iter(u.top))[0][0]
    proof = Proof(Claim(wave, ">="), ())
    fields: dict[str, object] = {
        "shown": Shown("joined", given=()),
        "by": {},
        "rates": {},
        "bounds": {},
        "given": (),
        "throughout": (),
        "start": (),
        "always": (),
        "goal": (),
    }
    fields[field] = {number: proof} if field in ("rates", "bounds") else (proof,)
    link = Link(**fields)  # type: ignore[arg-type]
    angles = _wave_angles_in(link)
    assert number in angles
    with pytest.raises(ChemError, match="angle of a wave"):
        _refuse_wave_placement({number: v}, angles, "where")


def test_a_raw_monomial_reads_a_wave_hidden_by_two_roots_and_an_inverse() -> None:
    """A root can hide a wave two deep, and a raw polynomial key still has to find it."""
    u = angle("u")
    wave = sin(u)
    number = next(iter(u.top))[0][0]
    first = cast(Unknown, sqrt(wave**2 + 1))
    second = cast(Unknown, sqrt(first))
    deeper = next(iter(second.top))[0][0]
    assert number in _wave_angles_in({((deeper, 1),): Fraction(1)})
    inverse = _one_over({((deeper, 1),): Fraction(1)}, None)
    assert number in _wave_angles_in({((inverse, 1),): Fraction(1)})


def _integral_atom(end: list[Any], antiderivative: list[Any] | None = None) -> dict[str, Any]:
    """An integral of u, over u from 0 to `end`, in the atoms of the tests below."""
    return {
        "integral": {
            "of": [["1", [[0, 1]]]],
            "by": 0,
            "antiderivative": antiderivative or [["1/2", [[0, 2]]]],
            "rates": [[0, [["1", []]]]],
            "at_from": [[0, []]],
            "at_to": [[0, end]],
        }
    }


def test_the_checker_keeps_waves_of_integrals_with_other_ends_apart() -> None:
    """sin(integral_0^1 u du) is not sin(integral_0^2 u du), though the integrand is the same."""
    atoms = certificates._read_atoms(
        [
            {"name": "u"},
            _integral_atom([["1", []]]),
            _integral_atom([["2", []]]),
            {"sin": [["1", [[1, 1]]]]},
            {"sin": [["1", [[2, 1]]]]},
        ]
    )
    assert certificates._atom_key(atoms, 1) != certificates._atom_key(atoms, 2)
    assert certificates._atom_key(atoms, 3) != certificates._atom_key(atoms, 4)


def test_an_angle_made_of_an_integral_holds_the_names_at_its_ends() -> None:
    """The angle integral_0^t u du is t^2 / 2, so t may not be replaced under its wave."""
    atoms = certificates._read_atoms(
        [
            {"name": "u"},
            {"name": "t"},
            _integral_atom([["1", [[1, 1]]]]),
            {"sin": [["1", [[2, 1]]]]},
        ]
    )
    assert 1 in certificates._wave_angle_atoms(atoms)


_WITHOUT_ATOMS = frozenset(
    {
        "kind",
        "name",
        "above",
        "below",
        "range",
        "wave",
        "opaque",
        "between",
        "box_root",
        "coordinate",
    }
)
"""The fields of an atom that hold no other atom."""

_X: certificates.Polynomial = {((0, 1),): Fraction(1)}

_HOLDING_X: dict[str, list[Any]] = {
    "of": [_X],
    "value": [_X],
    "antiderivative": [_X],
    "factor": [_X],
    "members": [(_X,)],
    "by": [0],
    "against": [0],
    **{ends: [{0: {}}, {1: _X}] for ends in ("rates", "at_from", "at_to")},
}
"""For each field that can hold another atom, ways in which it holds the unknown x, atom 0."""

_KINDS = (
    *("unknown", "whole", "floor", "root", "inverse", "exp", "log", "pi", "whole_turn"),
    *("sin", "cos", "integral", "open", "least"),
)


def test_each_field_of_an_atom_says_whether_it_holds_others() -> None:
    """A field added later has to be placed here, and so is tried by the test below."""
    named = {one.name for one in dataclasses.fields(certificates.Atom)}
    assert named == set(_HOLDING_X) | _WITHOUT_ATOMS


@pytest.mark.parametrize("kind", _KINDS)
@pytest.mark.parametrize(
    ("field", "value"),
    [
        pytest.param(field, value, id=f"{field}{n}")
        for field, values in _HOLDING_X.items()
        for n, value in enumerate(values)
    ],
)
def test_an_unknown_anywhere_in_an_angle_may_not_be_replaced(
    kind: str, field: str, value: Any
) -> None:
    """Whatever the kind of the atom in the angle, and wherever it keeps x, x is held."""
    atoms = [
        certificates.Atom("unknown", "x"),
        certificates.Atom("unknown", "y"),
        certificates.Atom(kind, **{field: value}),
        certificates.Atom("sin", of={((2, 1),): Fraction(1)}),
    ]
    assert 0 in certificates._wave_angle_atoms(atoms)


def test_a_theorem_with_a_wave_is_used_with_a_formula_for_a_name_outside_its_angle() -> None:
    data = written(
        """
u = angle("u")
a, c = unknown("a"), unknown("c")

@theorem
def inner():
    with given(a >= 0):
        return show(a + 1 - sin(u) >= 0)

@theorem
def it():
    with given(c * c >= 0):
        return show(c * c + 1 - sin(u) >= 0, using=[inner.where([(a, c * c)])])
"""
    )
    uses = [step for one in data["statements"] for proof in one["proofs"] for step in proof]
    assert any(step[0] == "use" for step in uses)
    assert not certificates.check(data).problems


@pytest.mark.parametrize("parameter", ["pi_angle", "k", "whole_turn(k)", "sin(v)"])
def test_an_integral_is_not_over_a_fixed_number_or_a_wave(parameter: str) -> None:
    u, v, k = unknown("u"), angle("v"), integer("k")
    choices: dict[str, Any] = {
        "pi_angle": pi_angle,
        "k": k,
        "whole_turn(k)": whole_turn(k),
        "sin(v)": sin(v),
    }
    fixed = choices[parameter]
    refused = r"has no rate|not of the wave|polynomial in unknowns|whole number, or exact angle"
    with pytest.raises(ChemError, match=refused):
        integral(fixed * u, [(u, 1), (fixed, 1)], by=fixed, start=0, end=1)
    with pytest.raises(ChemError, match=r"has no rate|not of the wave"):
        integral(u * u, [(u, 1), (fixed, 1)], by=fixed, start=0, end=1)


def test_an_integral_is_not_of_a_wave() -> None:
    u, v = unknown("u"), angle("v")
    with pytest.raises(ChemError, match=r"no root, fraction|polynomial in unknowns and sin"):
        integral(sin(v) * u, [(u, 1)], by=u, start=0, end=1)
    with pytest.raises(ChemError, match=r"whole number, or exact angle"):
        integral(u * pi_angle, [(u, 1)], by=u, start=0, end=1)


@pytest.mark.parametrize("wave", ["sin", "cos"])
def test_the_checker_refuses_an_exists_step_for_a_wave(wave: str) -> None:
    """An exists step for a wave would turn u > 0 into the false sin(u) != 0."""
    data = {
        "format": 2,
        "theorems": [{"name": "false", "file": "", "shows": [0]}],
        "statements": [
            {
                "rule": "numbers",
                "atoms": [{"name": "u"}, {wave: [["1", [[0, 1]]]]}],
                "given": [[">", [["1", [[0, 1]]]]]],
                "witness": [[0, "1/5"]],
                "always": [["!=", [["1", [[1, 1]]]]]],
                "proofs": [[["given", ">", [["1", [[0, 1]]]], False], ["exists", 1, 0]]],
                "start": [],
                "throughout": [],
                "goal": [],
            }
        ],
    }
    add_normalized_construction(data)
    problems = certificates.check(data).problems
    assert problems
    assert "does not give it a value" in problems[0]


# --- What the reviews of the exact waves found. ---


@pytest.mark.parametrize("angle_text", ["1 / u", "sqrt(u)"])
def test_a_wave_of_a_root_or_an_inverse_has_a_value_once_its_angle_has_one(angle_text: str) -> None:
    """The step that gives the root or inverse its value gives the wave one, so the proof reads."""
    data = written(
        f"""
u = unknown("u", above=0)

@theorem
def a_wave_of_what_has_a_value():
    return show(cos({angle_text})**2 <= 1)
"""
    )
    assert not certificates.check(data).problems


def test_a_wave_whose_angle_divides_by_what_is_not_known_to_be_nonzero_is_refused() -> None:
    """What the angle divides by was given in a block that has closed, so the wave has no value."""
    result = check(
        """from totum import *

@theorem
def outside():
    u = unknown("u")
    with given(u > 0):
        s = sin(1 / u)
    return show(s**2 <= 1)
""",
        "waves.totum.py",
    )
    assert not result.ok
    assert "divides by what could be zero" in result.problems[0].message
    inside = written(
        """
@theorem
def inside():
    u = unknown("u")
    with given(u > 0):
        s = sin(1 / u)
        return show(s**2 <= 1)
"""
    )
    assert not certificates.check(inside).problems


def test_a_long_sum_of_angles_is_one_angle_and_a_short_one_is_taken_apart() -> None:
    """The addition laws double the terms of a wave for each angle, so a long sum stays whole."""
    many = [angle(f"w{n}") for n in range(25)]
    total = many[0]
    for one in many[1:]:
        total = total + one
    assert len(sin(total).top) < 100  # With the laws it would have 2 ** 24 terms.
    assert show(sin(total) ** 2 + cos(total) ** 2 == 1)
    u, v, w = angle("a"), angle("b"), angle("c")
    assert len(sin(u + v + w).top) == 4
    assert show(sin(u + v + w) ** 2 + cos(u + v + w) ** 2 == 1)


def test_what_the_checker_compares_of_nested_waves_grows_by_one_step_for_each_wave() -> None:
    """A key was a string with another inside, and it grew by 4 for each wave in the angle."""
    atoms = [certificates.Atom("unknown", name="x")]
    for _ in range(40):
        atoms.append(certificates.Atom("sin", of={((len(atoms) - 1, 1),): Fraction(1)}))
    assert len(repr(certificates._atom_key(atoms, len(atoms) - 1))) < 10_000


def test_a_given_that_cannot_open_leaves_nothing_given() -> None:
    this = test_a_given_that_cannot_open_leaves_nothing_given
    k = integer("k")
    with gather("a test", this.__code__), nothing_given():
        with (
            pytest.raises(ChemError, match="not a whole number"),
            given(k > 0, example=[k == Fraction(1, 2)]),
        ):
            pass  # pragma: no cover
        assert not _now.given


def test_an_example_cannot_name_what_is_worked_out_from_other_numbers() -> None:
    this = test_an_example_cannot_name_what_is_worked_out_from_other_numbers
    u = angle("u")
    s = sin(u)
    with gather("a test", this.__code__), nothing_given():
        with (
            pytest.raises(ChemError, match="worked out from other numbers"),
            given(s > 0, example=[u == 1, s == -1]),
        ):
            pass  # pragma: no cover
        with given(s > 0, example=[u == 1]):
            assert show(s > 0)


_MOTION_WITH_A_WAVE = """
u, x = unknown("u"), unknown("x")
"""


@pytest.mark.parametrize(
    ("body", "message"),
    [
        (
            # A wave in a rate is in the proof, so an event cannot put another number for its angle.
            """
    jump = event([(u, 0)])
    return lasts(
        [(u, 0), (x, sin(u))], [], never_falls=[u >= 0], throughout=[x >= 0], events=[jump]
    )
""",
            "`events` cannot put a formula in for u",
        ),
        (
            """
    return repeats([(u, 0), (x, sin(u))], start=[(u, 0), (x, 0)], keeps=[u >= 0])
""",
            "`steps` cannot put a formula in for u",
        ),
        (
            """
    return repeats([(x, x)], start=[(x, 0)], keeps=[x >= 0], new=[pi_angle])
""",
            "`new` takes ordinary unknowns, and pi is not one",
        ),
        (
            """
    m = unknown("m", above=0)
    return settles(x, [(x, 0)], at=sin(u), within=m, never_below=0, throughout=[x >= 0])
""",
            "`at` takes an ordinary unknown, and sin(u) is not one",
        ),
    ],
)
def test_the_prover_refuses_what_the_checker_would_refuse_to_place(body: str, message: str) -> None:
    result = check(
        f"from totum import *\n{_MOTION_WITH_A_WAVE}\n@theorem\ndef it():{body}", "waves.totum.py"
    )
    assert not result.ok
    assert message in result.problems[0].message


def test_a_wave_of_the_opposite_angle_is_the_wave_turned() -> None:
    u, v = angle("u"), angle("v")
    assert show(sin(-u) == -sin(u))
    assert show(cos(-u) == cos(u))
    assert show(sin(u - v) == sin(u) * cos(v) - cos(u) * sin(v))
    assert show(cos(u - v) == cos(u) * cos(v) + sin(u) * sin(v))
    assert show(sin(-u) ** 2 + cos(-u) ** 2 == 1)


def test_a_wave_of_a_multiple_is_made_of_the_waves_of_the_angle() -> None:
    u = angle("u")
    assert show(sin(2 * u) == 2 * sin(u) * cos(u))
    assert show(cos(2 * u) == 1 - 2 * sin(u) ** 2)
    assert show(sin(3 * u) == 3 * sin(u) - 4 * sin(u) ** 3)
    assert show(cos(3 * u) == 4 * cos(u) ** 3 - 3 * cos(u))
    assert show(sin(-2 * u) == -2 * sin(u) * cos(u))
    assert show(sin(2 * u) ** 2 + cos(2 * u) ** 2 == 1)
    assert show(sin(2 * u) <= 1)
    # Each wave is still the wave of its own angle, so a law of the sum sees the multiple.
    assert show(sin(2 * u + u) == sin(3 * u))


def test_a_false_claim_about_a_multiple_is_refuted_by_an_angle() -> None:
    u = angle("u")
    with pytest.raises(ChemError, match=r"fails for u = "):
        show(sin(2 * u) == 2 * sin(u))
    with pytest.raises(ChemError, match=r"fails for u = "):
        show(cos(-u) == -cos(u))


def test_a_share_of_an_angle_is_built_from_its_smallest_part() -> None:
    u = angle("u")
    half = u / 2
    assert show(sin(-half) == -sin(half))
    assert show(sin(3 * half) == 3 * sin(half) - 4 * sin(half) ** 3)
    # A half of an angle is not tied to the whole of it: that is the half-angle law, which is
    # not here. So this is true, and not shown.
    with pytest.raises(ChemError, match="may still be true"):
        show(sin(u) == 2 * sin(half) * cos(half))


def test_a_multiple_that_is_too_large_stays_one_wave_and_still_turns() -> None:
    u = angle("u")
    assert len(sin(40 * u).top) == 1  # Taken apart, it would have 20 terms of degree 40.
    assert show(sin(-40 * u) == -sin(40 * u))
    assert show(sin(40 * u) ** 2 + cos(40 * u) ** 2 == 1)
    # Many multiples in one sum are not taken apart either, as the terms multiply.
    v, w = angle("v"), angle("w")
    assert len(sin(4 * u + 4 * v + 4 * w).top) < 30


def test_a_wave_of_a_multiple_changes_by_the_chain_rule() -> None:
    u = angle("u")
    assert show(change(sin(2 * u), [(u, 1)]) == 2 * cos(2 * u))
    assert show(change(cos(3 * u), [(u, 1)]) == -3 * sin(3 * u))
    assert show(change(sin(-u), [(u, 1)]) == -cos(u))


def test_an_angle_that_is_kept_whole_turns_and_doubles_too() -> None:
    x, y = unknown("x"), unknown("y")
    assert show(sin(-x * y) == -sin(x * y))
    assert show(cos(-x * y) == cos(x * y))
    assert show(sin(2 * x * y) == 2 * sin(x * y) * cos(x * y))
    part = x / (y**2 + 1)
    assert show(sin(-part) == -sin(part))
    assert show(cos(2 * part) == 2 * cos(part) ** 2 - 1)
    # A wave of a share of such an angle is the wave of that share, and changes as it does.
    assert show(change(sin(x * y / 2), [(x, 1)]) == y / 2 * cos(x * y / 2))
    assert show(change(cos(40 * x * y), [(x, 1)]) == -40 * y * sin(40 * x * y))
    with pytest.raises(ChemError, match=r"fails for"):
        show(sin(x * y / 2) == sin(x * y))


def test_a_half_of_a_whole_turn_is_still_left_open_when_it_is_turned() -> None:
    k = integer("k")
    # sin(-pi k) is 0 too, and nothing here knows it. It is the sine of pi k, turned.
    assert show(sin(-pi_angle * k) == -sin(pi_angle * k))
    with pytest.raises(ChemError, match="may still be true"):
        show(sin(-pi_angle * k) == 0)


def test_the_written_proof_about_a_multiple_is_checked_without_the_prover() -> None:
    data = written(
        """
u = angle("u")

@theorem
def a_double_angle_is_bounded():
    return show(sin(2 * u) <= 1)

@theorem
def the_opposite_angle_turns_the_sine():
    with given(sin(u) > 0):
        return show(sin(-u) < 0)

@theorem
def a_double_angle_that_rises():
    rise, keeps = [cos(2 * u) >= 0], [sin(2 * u) >= 0]
    return lasts([(u, 1)], always=[], never_falls=keeps, throughout=rise, example=[u == 0])
"""
    )
    assert not certificates.check(data).problems
    # Every wave in the file is of the angle itself: the checker never meets a multiple.
    for statement in data["statements"]:
        for atom in statement["atoms"]:
            for kind in ("sin", "cos"):
                if kind in atom:
                    assert atom[kind] == [["1", [[0, 1]]]]
    # A sine that is not above zero no longer makes the turned one fall below it.
    turned = data["statements"][1]
    turned["given"] = []
    assert certificates.check(data).problems


def _as_a_float(top: Mapping[Any, Fraction], at: Mapping[int, float]) -> float:
    """A formula with a number for each name, and each wave worked out from its own angle."""

    def of(number: int) -> float:
        name = _names[number]
        if name.wave_angle is None:
            return at[number]
        angle_now = _as_a_float(name.wave_angle.top, at)
        return math.sin(angle_now) if name.trig == "sin" else math.cos(angle_now)

    total = 0.0
    for monomial, share in top.items():
        term = float(share)
        for number, power in monomial:
            term *= of(number) ** power
        total += term
    return total


def test_random_shares_of_angles_give_the_waves_that_floats_give() -> None:
    """What a wave is written as when it is made is not seen by the checker, so it is held here
    against the sine and cosine of the standard library, at angles that nobody chose."""
    draw = random.Random(34)
    names = [angle(f"r{n}") for n in range(3)]
    numbers = [next(iter(next(iter(one.top))))[0] for one in names]
    apart = whole = 0
    for _ in range(400):
        shares = [
            Fraction(draw.randint(-7, 7), draw.choice((1, 1, 2, 3)))
            for _ in range(draw.randint(1, 3))
        ]
        turned = sum(
            (share * name for share, name in zip(shares, names, strict=False)), 0 * names[0]
        )
        turned = turned + Fraction(draw.randint(-2, 2), 2)
        if not turned.top:
            continue
        for kind, wave, real in (("sin", sin(turned), math.sin), ("cos", cos(turned), math.cos)):
            for _ in range(3):
                at = {number: draw.uniform(-4, 4) for number in numbers}
                expected = real(_as_a_float(turned.top, at))
                assert abs(_as_a_float(wave.top, at) - expected) < 1e-9, (kind, shares)
        apart += len(sin(turned).top) > 1
        whole += len(sin(turned).top) == 1
    assert apart > 100 and whole > 10  # Both were tried: taken apart, and left as one wave.


def test_random_false_claims_about_multiples_are_never_shown() -> None:
    draw = random.Random(35)
    u, v = angle("u"), angle("v")
    refused = 0
    for _ in range(40):
        a, b = draw.randint(-4, 4), draw.randint(-4, 4)
        c, d = draw.randint(-4, 4), draw.randint(-4, 4)
        if (a, b) == (c, d):
            continue
        left = draw.choice((sin, cos))(a * u + b * v)
        right = draw.choice((sin, cos))(c * u + d * v)
        try:
            true = left.top == right.top or bool(show(left == right))
        except ChemError:
            refused += 1
            continue
        # What was shown has to be so: the two are the same at every angle that is tried.
        assert true
        for _ in range(5):
            at = {n: draw.uniform(-4, 4) for n in (*_wave_angles_in(left), *_wave_angles_in(right))}
            assert abs(_as_a_float(left.top, at) - _as_a_float(right.top, at)) < 1e-9
    assert refused > 20


def test_a_wave_of_a_multiple_is_still_between_minus_one_and_one() -> None:
    """Taken apart, `sin(5 u)` is a polynomial of degree 5 in the waves of `u`, and no longer a wave
    with a circle of its own. What its circle gave is offered to the search as facts instead."""
    u = angle("u")
    for count in (2, 3, 4, 5, 7):
        assert show(sin(count * u) <= 1)
        assert show(sin(count * u) >= -1)
        assert show(cos(count * u) <= 1)
        assert show(cos(count * u) >= -1)
    assert show(2 * sin(3 * u) * cos(3 * u) <= 1)
    assert show(sin(2 * u) * sin(3 * u) <= 1)
    assert show(sin(3 * u) + cos(2 * u) <= 2)
    assert show(3 + 2 * sin(4 * u) - cos(3 * u) >= 0)
    with pytest.raises(ChemError, match=r"fails for u = "):
        show(sin(3 * u) + cos(2 * u) <= 1)


def test_a_product_of_waves_is_bounded_as_the_waves_that_it_adds_up_to() -> None:
    """`cos(2 u)^4` is a sum of the waves of `4 u` and `8 u`, and each of those is at most 1."""
    u, v = angle("u"), angle("v")
    assert show(cos(2 * u) ** 4 <= 1)
    assert show(sin(4 * u) * cos(2 * v) * cos(4 * u) <= 1)
    assert show(sin(5 * u) * cos(5 * u) * sin(5 * v) <= 1)
    assert show(sin(u + v) * cos(u - v) <= 1)
    assert show(sin(u) * cos(v) * cos(u) >= -1)


def test_the_angles_whose_waves_a_goal_is_a_sum_of() -> None:
    u, v = angle("u"), angle("v")
    s, t = (next(iter(next(iter(sin(one).top))))[0] for one in (u, v))
    assert _harmonics((cos(u) ** 2).top) == [((s, 2),)]
    assert _harmonics((sin(u) * cos(u) ** 3).top) == [((s, 2),), ((s, 4),)]
    assert _harmonics((sin(u) * cos(v)).top) == [((s, 1), (t, -1)), ((s, 1), (t, 1))]
    assert _harmonics((1 + u * v).top) == []
    # A wave of a multiple is many terms, and one wave: what is not there has left.
    assert len(sin(5 * u).top) == 3
    assert _harmonics(sin(5 * u).top) == [((s, 5),)]
    assert _harmonics((sin(5 * u) * cos(5 * u) * sin(5 * v)).top) == [
        ((s, 10), (t, -5)),
        ((s, 10), (t, 5)),
    ]
    # What a wave is times is kept apart, so that no wave is lost against another.
    assert _harmonics((u * sin(2 * u) - v * sin(2 * u) + cos(3 * v)).top) == [((s, 2),), ((t, 3),)]
    assert _harmonics((u * sin(2 * u) - u * sin(2 * u) + cos(3 * v)).top) == [((t, 3),)]
    # No more than sixteen angles get bounds for one search.
    assert len(_harmonics((cos(u) ** 12 * cos(v) ** 12).top)) == 16


def test_parts_add_up_by_the_circle_and_by_nothing_else() -> None:
    """The prover compares the two sides as the second checker does: with each sine squared
    written as one less the cosine squared. That is the one thing that it writes out."""
    u = angle("u")
    sine, cosine = sin(3 * u).top, cos(3 * u).top
    half = Fraction(1, 2)
    beside = (1 - sin(3 * u)).top
    assert _adds_up(beside, False, [(half, (), (beside,)), (half, (), (cosine,))], [])
    assert not _adds_up(beside, False, [(half, (), (beside,)), (half, (), (sine,))], [])
    assert not _adds_up(beside, False, [(half, (), (beside,))], [])
    assert not _adds_up(beside, True, [(half, (), (beside,)), (half, (), (cosine,))], [])


def test_the_written_bound_of_a_multiple_is_checked_without_the_prover() -> None:
    data = written(
        """
u = angle("u")

@theorem
def a_wave_of_five_times_an_angle_is_at_most_one():
    return show(sin(5 * u) <= 1)

@theorem
def two_waves_of_multiples_multiply_to_at_most_one():
    return show(sin(2 * u) * sin(3 * u) <= 1)
"""
    )
    assert not certificates.check(data).problems
    # The proof is two squares that add up by the circle of the angle itself.
    first = data["statements"][0]
    [steps] = first["proofs"]
    kind, _, _, parts = steps[0]
    assert kind == "sum"
    assert [share for share, _, _ in parts] == ["1/2", "1/2"]
    assert all(not facts and len(squares) == 1 for _, facts, squares in parts)
    # With the square of 1 in place of the square of the cosine, they add up to something else.
    parts[1][2][0] = [["1", []]]
    problems = certificates.check(data).problems
    assert problems
    assert "the parts do not add up to the goal" in problems[0]


def test_a_false_claim_of_high_degree_meets_its_case_before_any_search(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Taken apart, a product of waves of multiples has a high degree, and even the quick search
    for a proof of it is long. So every case is tried first, where a few were tried before."""
    first, second = angle("first angle"), angle("second angle")
    claim = -sin(2 * first + second) * sin(2 * first) * sin(-first) <= Fraction(1, 2)
    assert _a_case([claim.opposite()], 20) is None
    assert _a_case([claim.opposite()]) is not None

    def searched(*_: object, **__: object) -> None:
        raise AssertionError("a search was started for a claim that a case refutes")

    monkeypatch.setattr(prover_core, "_found", searched)
    with pytest.raises(ChemError, match=r"it fails for ") as refused:
        show(claim)
    assert "first angle = 2" in str(refused.value)
    assert "second angle = 0" in str(refused.value)
    # A goal of low degree is searched after a few tries, as before.
    with pytest.raises(AssertionError, match="a search was started"):
        show(sin(first) * cos(second) <= 1)


def test_a_claim_that_main_showed_with_the_circle_of_a_multiple_needs_its_squares_named() -> None:
    """What is lost: `sin(3 u)` and `cos(3 u)` no longer share a circle that the search sees, so
    a bound that needs it, and is below what each wave gives alone, is left open. Naming the
    squares brings it back."""
    u = angle("u")
    claim = 2 * cos(5 * u) * sin(3 * u) - 3 * cos(3 * u) <= Fraction(9, 2)
    assert show(claim, using=[cos(5 * u) - sin(3 * u), sin(5 * u), 2 * cos(3 * u) + 3])
    assert show(2 * cos(5 * u) * sin(3 * u) - 3 * cos(3 * u) <= 5)


def test_bounds_add_up_to_a_strict_claim_only_with_something_to_spare() -> None:
    u = angle("u")
    assert show(sin(5 * u) < 2)
    assert show(2 * sin(5 * u) - 3 * cos(4 * u) > -6)
    # `sin(5 u)` is 1 at a tenth of pi, so it is not below 1 everywhere, and no bound says so.
    goal = (1 - sin(5 * u)).top
    bounds = _bounds_of_harmonics(goal)
    assert [fact.strict for fact in bounds] == [False] * 4
    assert _by_bounds(goal, False, bounds) is not None
    assert _by_bounds(goal, True, bounds) is None
    # Nor do they add up to a bound that is too low.
    assert _by_bounds((Fraction(1, 2) - sin(5 * u)).top, False, bounds) is None


def test_the_bounds_of_a_goal_of_high_degree_come_before_any_search(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The quick search took 13 seconds to fail for a goal like the first one here, and it ran
    twice before the bounds. They add up at once, so from degree 4 on they go first."""
    u, v = angle("u"), angle("v")

    def searched(*_: object, **__: object) -> None:
        raise AssertionError("a search was started")

    monkeypatch.setattr(prover_core, "_searched", searched)
    assert show(-sin(2 * u + v) * sin(2 * u) * sin(-u) <= 1)
    assert show(sin(5 * u) <= 1)
    assert show(sin(2 * u - 3 * v) >= -1)
    assert show(cos(3 * v - 2 * u) + sin(2 * u - 3 * v) <= 2)
    # A goal of low degree is searched first, so that what was found before is found as before.
    with pytest.raises(AssertionError, match="a search was started"):
        show(sin(u) * cos(v) <= 1)


def test_a_wave_of_a_number_stays_one_wave() -> None:
    """A number is no share of a name. The second checker makes the wave of an end of an interval
    as one atom of that angle, and an end is often a number, so the prover keeps it one too."""
    u, x = angle("u"), unknown("x")

    def atoms(formula: Unknown) -> set[str]:
        return {_names[atom].text for monomial in formula.top for atom, _ in monomial}

    assert atoms(sin(x - x + 2)) == {"sin(2)"}
    assert atoms(sin(x - x - 2)) == {"sin(-2)"}
    assert atoms(cos(u - 3)) == {"sin(u)", "cos(u)", "sin(-3)", "cos(-3)"}
    # However large it is, it counts as one angle of a sum, so the rest is still taken apart.
    assert atoms(sin(2 * u + 100)) == {"sin(u)", "cos(u)", "sin(100)", "cos(100)"}
    assert show(
        sin(2 * u + 100) == 2 * sin(u) * cos(u) * cos(x - x + 100) + cos(2 * u) * sin(x - x + 100)
    )
