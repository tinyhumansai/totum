"""Wave-aware FTC composition for polynomials in t, sin(t), and cos(t)."""

import json
import re
from collections.abc import Callable
from typing import Any, cast

import pytest

from totum import (
    ChemError,
    angle,
    certificates,
    change,
    cos,
    exp,
    integer,
    integral,
    quantity,
    show,
    sin,
    sqrt,
    whole_turn,
)
from totum.checker import check
from totum.witness import Book


def _sine_and_cosine_cases() -> list[tuple[Callable[[Any], Any], str, str, Callable[[Any], Any]]]:
    return [
        (lambda t: sin(t), "sin(t)", "a", lambda a: sin(a)),
        (lambda t: -cos(t), "-cos(t)", "a", lambda a: 1 - cos(a)),
        (lambda t: sin(t), "sin(t)", "whole_turn(k)", lambda a: 0),
        (lambda t: -cos(t), "-cos(t)", "whole_turn(k)", lambda a: 0),
    ]


@pytest.mark.parametrize("which", range(4))
def test_prover_composes_sine_and_cosine_at_the_ends(which: int) -> None:
    t, a, k = angle("t"), angle("a"), integer("k")
    antiderivative, _, end, expected = _sine_and_cosine_cases()[which]
    last = whole_turn(k) if end == "whole_turn(k)" else a
    area = integral(antiderivative(t), [(t, 1)], by=t, start=0, end=last)
    assert show(area == expected(a))


def test_prover_composes_the_signed_k7_linear_combination() -> None:
    t, alpha, k = angle("t"), angle("alpha"), integer("k")
    a, b = angle("a"), angle("b")
    antiderivative = t + a * sin(t) - b * cos(t)
    window = integral(antiderivative, [(t, 1)], by=t, start=0, end=alpha)
    assert show(window == alpha + a * sin(alpha) + b * (1 - cos(alpha)))
    turn = whole_turn(k)
    full = integral(antiderivative, [(t, 1)], by=t, start=0, end=turn)
    assert show(full == turn)


def test_prover_composes_quadratic_wave_products_over_both_windows() -> None:
    t, alpha, k = angle("t"), angle("alpha"), integer("k")
    antiderivative = t / 2 + sin(t) * cos(t) / 2
    turn = whole_turn(k)
    full = integral(antiderivative, [(t, 1)], by=t, start=0, end=turn)
    assert show(full == turn / 2)
    window = integral(antiderivative, [(t, 1)], by=t, start=alpha, end=turn)
    assert show(window == turn / 2 - alpha / 2 - sin(alpha) * cos(alpha) / 2)


def test_prover_composes_cubic_wave_antiderivatives() -> None:
    t, k = angle("t"), integer("k")
    turn = whole_turn(k)
    cubic_sine = integral(-cos(t) + cos(t) ** 3 / 3, [(t, 1)], by=t, start=0, end=turn)
    assert show(cubic_sine == 0)
    sine_cubed = integral(sin(t) ** 3 / 3, [(t, 1)], by=t, start=0, end=turn)
    assert show(sine_cubed == 0)


def test_prover_differentiates_the_semantic_wave_value_of_an_integral() -> None:
    t, a = angle("t"), angle("a")
    area = integral(sin(t), [(t, 1)], by=t, start=0, end=a)
    assert show(change(area, [(a, 1)]) == cos(a))


def _written(body: str) -> dict[str, Any]:
    """Serialize one proved wave integral, then read the certificate back as JSON."""
    result = check("from totum import *\n" + body, "wave_integrals.totum.py")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    return cast(dict[str, Any], json.loads(json.dumps(book.data())))


@pytest.mark.parametrize("which", range(4))
def test_certificates_check_sine_and_cosine_wave_integrals(which: int) -> None:
    _, source, end, _ = _sine_and_cosine_cases()[which]
    expected = ["sin(a)", "1 - cos(a)", "0", "0"][which]
    data = _written(
        f"""
t, a, k = angle("t"), angle("a"), integer("k")
area = integral({source}, [(t, 1)], by=t, start=0, end={end})

@theorem
def it():
    return show(area == {expected})
"""
    )
    assert not certificates.check(data).problems


def test_integral_of_exp_times_sine() -> None:
    data = _written(
        """
t, a = angle("t"), angle("a")
antiderivative = -exp(-t) * (sin(t) + cos(t)) / 2
area = integral(antiderivative, [(t, 1)], by=t, start=0, end=a)

@theorem
def it():
    show(change(antiderivative, [(t, 1)]) == exp(-t) * sin(t))
    return show(area == (1 - exp(-a) * (sin(a) + cos(a))) / 2)
"""
    )
    assert not certificates.check(data).problems

    statement = next(
        statement
        for statement in data["statements"]
        if any("integral" in atom for atom in statement["atoms"])
    )
    integral_atom = next(atom["integral"] for atom in statement["atoms"] if "integral" in atom)
    integral_atom["of"] = integral_atom["antiderivative"]
    assert "does not change at the integrand" in _why(data)


def test_certificates_check_the_k7_quadratic_and_cubic_wave_integrals() -> None:
    data = _written(
        """
t, alpha, k = angle("t"), angle("alpha"), integer("k")
a, b = angle("a"), angle("b")
turn = whole_turn(k)
linear = integral(t + a * sin(t) - b * cos(t), [(t, 1)], by=t, start=0, end=alpha)
full_linear = integral(t + a * sin(t) - b * cos(t), [(t, 1)], by=t, start=0, end=turn)
quadratic = t / 2 + sin(t) * cos(t) / 2
full_quadratic = integral(quadratic, [(t, 1)], by=t, start=0, end=turn)
window_quadratic = integral(quadratic, [(t, 1)], by=t, start=alpha, end=turn)
cubic = integral(-cos(t) + cos(t)**3 / 3, [(t, 1)], by=t, start=0, end=turn)
sine_cubed = integral(sin(t)**3 / 3, [(t, 1)], by=t, start=0, end=turn)

@theorem
def linear_value():
    return show(linear == alpha + a * sin(alpha) + b * (1 - cos(alpha)))

@theorem
def full_linear_value():
    return show(full_linear == turn)

@theorem
def full_quadratic_value():
    return show(full_quadratic == turn / 2)

@theorem
def window_quadratic_value():
    return show(window_quadratic == turn / 2 - alpha / 2 - sin(alpha) * cos(alpha) / 2)

@theorem
def cubic_value():
    return show(cubic == 0)

@theorem
def sine_cubed_value():
    return show(sine_cubed == 0)
"""
    )
    assert len(data["statements"]) == 6
    assert not certificates.check(data).problems


def test_checker_differentiates_an_integral_through_its_semantic_wave_value() -> None:
    data = _written(
        """
t, a = angle("t"), angle("a")
area = integral(sin(t), [(t, 1)], by=t, start=0, end=a)

@theorem
def it():
    return lasts(
        [(a, 1)],
        always=[],
        never_falls=[area >= 0],
        throughout=[cos(a) >= 0],
        example=[a == 0],
    )
"""
    )
    assert not certificates.check(data).problems


def test_symbolic_endpoint_waves_are_genuine_atoms_before_the_integral() -> None:
    data = _written(
        """
t, a = angle("t"), angle("a")
area = integral(sin(t), [(t, 1)], by=t, start=0, end=a)

@theorem
def it():
    return show(area == sin(a))
"""
    )
    assert not certificates.check(data).problems
    [statement] = data["statements"]
    atoms = statement["atoms"]
    n, integral_atom = next(
        (n, atom["integral"]) for n, atom in enumerate(atoms) if "integral" in atom
    )
    endpoint = integral_atom["at_to"][0][1]
    assert any(atom.get("sin") == endpoint for atom in atoms[:n])
    assert all("integral" not in atom for atom in atoms[:n])
    assert "value" not in integral_atom


@pytest.mark.parametrize(
    "make",
    [
        lambda t, a: sin(a),
        lambda t, a: sin(t / 2),
        lambda t, a: sin(t + a),
        lambda t, a: sin(sin(t)),
        lambda t, a: t * sin(a),
        lambda t, a: exp(sin(t)) * sin(t),
    ],
)
def test_prover_refuses_waves_outside_the_exact_parameter_angle(
    make: Callable[[Any, Any], Any],
) -> None:
    t, a = angle("t"), angle("a")
    with pytest.raises(ChemError, match="wave integral antiderivative"):
        integral(make(t, a), [(t, 1)], by=t, start=0, end=a)


def test_a_wave_of_a_multiple_of_the_parameter_is_a_polynomial_in_its_waves() -> None:
    """`sin(2 t)` is `2 sin(t) cos(t)` when it is made, so it is in what an integral takes."""
    t, a = angle("t"), angle("a")
    area = integral(-cos(2 * t) / 2, [(t, 1)], by=t, start=0, end=a)
    assert show(area == sin(a) ** 2)
    data = _written(
        """
t, a = angle("t"), angle("a")

@theorem
def the_sine_of_a_double_angle_adds_up_to_a_square():
    return show(integral(-cos(2 * t) / 2, [(t, 1)], by=t, start=0, end=a) == sin(a) ** 2)
"""
    )
    assert not certificates.check(data).problems


def test_prover_wave_integrals_refuse_compound_terms_and_hidden_wave_ends() -> None:
    t, a = angle("t"), angle("a")
    for antiderivative in (sin(t) + sqrt(t**2), sin(t) + 1 / (t**2 + 1)):
        with pytest.raises(ChemError, match="wave integral antiderivative"):
            integral(antiderivative, [(t, 1)], by=t, start=0, end=1)
    inner = integral(t, [(t, 1)], by=t, start=0, end=1)
    with pytest.raises(ChemError, match="wave integral antiderivative"):
        integral(sin(t) + inner, [(t, 1)], by=t, start=0, end=1)
    with pytest.raises(ChemError, match="end of a wave integral"):
        integral(sin(t), [(t, 1)], by=t, start=0, end=sin(a))


_RATE_ONE = "the parameter t has to change at the rate 1"
_ONE_RATE = "a wave integral has exactly one rate: its parameter changes at the rate 1"


@pytest.mark.parametrize(
    ("rates", "message"),
    [
        ([], _RATE_ONE),
        ([("t", 2)], _RATE_ONE),
        ([("t", 1), ("t", 1)], "t has two rates"),
        ([("t", 1), ("v", 1)], _ONE_RATE),
        ([("t", 1), ("v", 0)], _ONE_RATE),
        ([("t", 1), ("sin(t)", 1)], "give the rate of the angle whose wave sin(t) is"),
        ([("t", "1 m/s")], _RATE_ONE),
    ],
)
def test_prover_wave_integrals_require_exactly_the_parameter_rate(
    rates: list[tuple[str, Any]], message: str
) -> None:
    """The end is a fixed angle that is no rate, so that only the rates can be what is refused."""
    t, v, a = angle("t"), angle("v"), angle("a")
    names = {"t": t, "v": v, "sin(t)": sin(t)}
    given = [
        (names[name], quantity(rate) if isinstance(rate, str) else rate) for name, rate in rates
    ]
    with pytest.raises(ChemError, match=re.escape(message)):
        integral(sin(t), given, by=t, start=0, end=a)


def _symbolic_sine_certificate() -> dict[str, Any]:
    return _written(
        """
t, a = angle("t"), angle("a")
area = integral(sin(t), [(t, 1)], by=t, start=0, end=a)

@theorem
def it():
    return show(area == sin(a))
"""
    )


def _coefficient_sine_certificate() -> dict[str, Any]:
    return _written(
        """
t, a, b = angle("t"), angle("a"), angle("b")
area = integral(a * sin(t), [(t, 1)], by=t, start=0, end=b)

@theorem
def it():
    return show(area == a * sin(b))
"""
    )


def _whole_turn_certificate() -> dict[str, Any]:
    return _written(
        """
t, k = angle("t"), integer("k")
area = integral(sin(t), [(t, 1)], by=t, start=0, end=whole_turn(k))

@theorem
def it():
    return show(area == 0)
"""
    )


def _parts(data: dict[str, Any]) -> tuple[dict[str, Any], int, dict[str, Any]]:
    [statement] = data["statements"]
    n, one = next((n, atom) for n, atom in enumerate(statement["atoms"]) if "integral" in atom)
    return statement, n, one["integral"]


def _atom(number: int) -> list[Any]:
    return [["1", [[number, 1]]]]


def _why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "the forged certificate was accepted"
    return problems[0]


def test_checker_recomputes_a_changed_symbolic_end_instead_of_keeping_its_value() -> None:
    data = _symbolic_sine_certificate()
    statement, n, one = _parts(data)
    one["at_to"][0][1] = []
    atoms = certificates._read_atoms(statement["atoms"])
    assert atoms[n].value == {}
    assert "the parts do not add up to the goal" in _why(data)


def test_checker_refuses_auxiliary_wave_values_at_an_integral_end() -> None:
    data = _symbolic_sine_certificate()
    statement, n, one = _parts(data)
    endpoint = one["at_to"][0][1]
    wave = next(i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("sin") == endpoint)
    one["at_to"].append([wave, endpoint])
    assert "an end names the value of something else" in _why(data)


@pytest.mark.parametrize("forgery", ["missing", "swapped", "old_angle"])
def test_checker_requires_the_genuine_symbolic_endpoint_wave(forgery: str) -> None:
    data = _symbolic_sine_certificate()
    statement, n, one = _parts(data)
    endpoint = one["at_to"][0][1]
    wave = next(i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("sin") == endpoint)
    if forgery == "missing":
        del statement["atoms"][wave]
    elif forgery == "swapped":
        statement["atoms"][wave] = {"cos": endpoint}
    else:
        statement["atoms"][wave] = {"sin": _atom(one["by"])}
    assert "no genuine wave atom" in _why(data)


@pytest.mark.parametrize("angle_kind", ["other", "scaled", "shifted", "nested"])
def test_checker_refuses_an_antiderivative_wave_at_another_angle(angle_kind: str) -> None:
    data = _coefficient_sine_certificate()
    statement, n, one = _parts(data)
    by = one["by"]
    a = next(i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("name") == "a")
    sine = next(i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("sin") == _atom(by))
    cosine = next(
        i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("cos") == _atom(by)
    )
    angles = {
        "other": _atom(a),
        "scaled": [["2", [[by, 1]]]],
        "shifted": [["1", [[by, 1]]], ["1", [[a, 1]]]],
        "nested": _atom(cosine),
    }
    statement["atoms"][sine] = {"sin": angles[angle_kind]}
    assert "only a polynomial in t, sin(t), cos(t)" in _why(data)


def test_checker_refuses_a_wrong_integrand_or_a_missing_wave_partner() -> None:
    for forgery in ("integrand", "partner"):
        data = _symbolic_sine_certificate()
        statement, n, one = _parts(data)
        if forgery == "integrand":
            one["of"] = one["antiderivative"]
            assert "does not change at the integrand" in _why(data)
        else:
            cosine = next(
                i
                for i, atom in enumerate(statement["atoms"][:n])
                if atom.get("cos") == _atom(one["by"])
            )
            statement["atoms"][cosine] = {"name": "not the cosine"}
            assert "change of a wave needs the other one" in _why(data)


@pytest.mark.parametrize(
    ("forgery", "message"),
    [
        ("missing", "an integral is over a parameter that changes at the rate 1"),
        ("doubled", "an unknown has two rates"),
        ("wave", "only an unknown changes at a rate"),
        ("changing", "a wave integral has exactly the rate of its parameter"),
        ("extra_zero", "a wave integral has exactly the rate of its parameter"),
    ],
)
def test_checker_refuses_every_rate_map_except_exactly_parameter_rate_one(
    forgery: str, message: str
) -> None:
    data = _symbolic_sine_certificate()
    statement, n, one = _parts(data)
    by = one["by"]
    if forgery == "missing":
        one["rates"] = []
    elif forgery == "doubled":
        one["rates"].append([by, [["1", []]]])
    elif forgery == "wave":
        sine = next(
            i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("sin") == _atom(by)
        )
        one["rates"].append([sine, [["1", []]]])
    else:
        a = one["at_to"][0][1][0][1][0][0]
        one["rates"].append([a, [["0" if forgery == "extra_zero" else "1", []]]])
    assert message in _why(data)


@pytest.mark.parametrize("kind", ["root", "inverse", "integral"])
def test_checker_refuses_compound_atoms_in_a_wave_antiderivative(kind: str) -> None:
    data = _symbolic_sine_certificate()
    statement, n, one = _parts(data)
    by = one["by"]
    sine = next(i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("sin") == _atom(by))
    endpoint = one["at_to"][0][1]
    extra = next(i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("sin") == endpoint)
    if kind == "integral":
        statement["atoms"][extra] = {
            "integral": {
                "of": [["1", []]],
                "by": by,
                "antiderivative": _atom(by),
                "rates": [[by, [["1", []]]]],
                "at_from": [[by, []]],
                "at_to": [[by, []]],
            }
        }
    else:
        statement["atoms"][extra] = {kind: _atom(by)}
    one["antiderivative"] = [["1", [[sine, 1]]], ["1", [[extra, 1]]]]
    assert "only a polynomial in t, sin(t), cos(t)" in _why(data)


def test_checker_refuses_a_hidden_wave_endpoint() -> None:
    data = _symbolic_sine_certificate()
    statement, n, one = _parts(data)
    endpoint = one["at_to"][0][1]
    wave = next(i for i, atom in enumerate(statement["atoms"][:n]) if atom.get("sin") == endpoint)
    one["at_to"][0][1] = _atom(wave)
    assert "wave integral end" in _why(data)


@pytest.mark.parametrize(
    ("count", "message"),
    [
        ("fraction", "a whole turn is not a whole number of turns"),
        ("unknown", "a whole turn is not a whole number of turns"),
        (
            "doubled_whole",
            "a wave integral end is only 0, one fixed ordinary angle, or whole_turn(k)",
        ),
    ],
)
def test_checker_refuses_malformed_or_indirect_whole_turn_endpoints(
    count: str, message: str
) -> None:
    data = _whole_turn_certificate()
    statement, n, one = _parts(data)
    turn = next(i for i, atom in enumerate(statement["atoms"][:n]) if "whole_turn" in atom)
    whole = next(i for i, atom in enumerate(statement["atoms"][:n]) if "whole" in atom)
    if count == "fraction":
        statement["atoms"][turn] = {"whole_turn": [["1/2", []]]}
    elif count == "unknown":
        statement["atoms"][turn] = {"whole_turn": _atom(one["by"])}
    else:
        statement["atoms"][turn] = {"whole_turn": [["2", [[whole, 1]]]]}
    assert message in _why(data)


def test_an_integral_whose_ends_cancel_still_writes_the_waves_that_the_checker_reads() -> None:
    """At start == end the value is 0, but the checker still rebuilds the wave at each end."""
    data = _written(
        """
u, a = angle("u"), angle("a")
area = integral(-cos(u), [(u, 1)], by=u, start=a, end=a)

@theorem
def it():
    return show(area == 0)
"""
    )
    assert not certificates.check(data).problems
    statement, _, _ = _parts(data)
    # The cosine of the angle in the antiderivative, and the cosine at the ends.
    assert sum("cos" in atom for atom in statement["atoms"]) == 2


def test_adjacent_integrals_of_exp_times_sine_add() -> None:
    data = _written("""
t, a, b = angle("t"), angle("a"), angle("b")
F = -exp(-t) * (sin(t) + cos(t)) / 2
whole = integral(F, [(t, 1)], by=t, start=0, end=b)
left = integral(F, [(t, 1)], by=t, start=0, end=a)
right = integral(F, [(t, 1)], by=t, start=a, end=b)

@theorem
def it():
    return show(whole == left + right)
""")
    assert not certificates.check(data).problems
