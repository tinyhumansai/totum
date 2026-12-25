"""Proof replay for partial derivatives of explicit formulas and fields."""

import copy
import json
import re
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import check, check_file
from totum.checking.library import LIBRARY, check_once
from totum.prover.witness.book import Book


def partial_proof(source: str) -> dict[str, Any]:
    result = check(dedent(source), "partial.totum.py")
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    return data


def test_replays_repeated_partials_in_a_residual_that_cancels() -> None:
    data = partial_proof("""
        @theorem
        def mixed():
            x, y = unknown("x"), unknown("y")
            f = x**2 * y
            return show(partial(partial(f, x), y) == 2*x)
        """)
    [statement] = data["statements"]
    assert statement["rule"] == "partials"
    forged = copy.deepcopy(data)
    del forged["statements"][0]["residuals"]
    assert certificates.check(forged).problems


def test_heat_kernel_solves_the_diffusion_equation_everywhere() -> None:
    library = Path(__file__).resolve().parents[1] / "src/lib/bulk/diffusion.totum.py"
    result = check_file(library)
    assert result.ok, result.problems
    [theorem] = [
        theorem
        for theorem in result.theorems
        if theorem.name == "the_cloud_solves_the_diffusion_equation_everywhere"
    ]
    book = Book()
    assert book.add(theorem)
    data = book.data()
    replay = certificates.check(data)
    assert not replay.problems, replay.problems

    [statement] = data["statements"]
    assert statement["rule"] == "partials"
    [residual] = statement["residuals"]
    derivatives = [row for row in residual if row[0] == "partial"]
    assert [statement["atoms"][row[2]]["name"] for row in derivatives] == ["time", "place", "place"]

    derivatives[-1][2] = derivatives[0][2]
    assert certificates.check(data).problems


def test_turing_condition_for_two_species() -> None:
    result = check("""
modes = use("reaction_diffusion")

@theorem
def exact_modes():
    jacobian = ((1, 2), (-2, -3))
    return (
        modes.turing_mode(jacobian, (1, 10)) == exact("7/20")
        and modes.turing_mode(jacobian, (1, 9)) is None
        and modes.turing_mode(jacobian, (1, 8)) is None
        and modes.turing_mode(jacobian, (1, 1)) is None
        and modes.turing_mode(((-1, 0), (0, -3)), (1, 10)) is None
    )
""")
    assert result.ok, result.problems
    library = check_file(
        Path(__file__).resolve().parents[1] / "src/lib/bulk/reaction_diffusion.totum.py"
    )
    assert library.ok, library.problems
    book = Book()
    for theorem in library.theorems:
        book.add(theorem)
    replay = certificates.check(book.data())
    assert not replay.problems, replay.problems
    assert {name for name, _ in replay.theorems} == {
        "mode_trace_and_determinant",
        "a_growing_mode_requires_both_signs",
        "both_signs_give_a_growing_mode",
        "a_plane_wave_has_curvature_minus_its_squared_wave_number",
        "a_tanh_front_solves_the_cubic_reaction",
        "the_growth_rate_is_the_larger_root_of_the_linearised_stripe",
    }


def test_turing_condition_requires_strict_stability_and_positive_diffusion() -> None:
    for jacobian, diffusion, reason in (
        (((0, 1), (-1, 0)), (1, 10), "negative trace and positive determinant"),
        (((1, 1), (-1, -2)), (1, 10), "negative trace and positive determinant"),
        (((1, 2), (-2, -3)), (1, 0), "positive diffusivities"),
    ):
        result = check(f'use("reaction_diffusion").turing_mode({jacobian!r}, {diffusion!r})')
        assert len(result.problems) == 1
        assert reason in result.problems[0].message


def test_partial_requires_an_independent_real_unknown() -> None:
    result = check("x = unknown('x')\npartial(x, x**2)", "partial.totum.py")
    assert "one independent real unknown" in result.problems[0].message


def test_partial_preserves_the_units_of_a_zero_derivative() -> None:
    partial_proof("""
        @theorem
        def independent():
            distance = unknown("distance", "m")
            time = unknown("time", "s")
            return show(partial(distance, time) == quantity("0 m/s"))
        """)


def test_partial_checks_the_domain_of_a_root_even_when_its_derivative_is_zero() -> None:
    bad = check(
        "x, y = unknown('x'), unknown('y')\npartial(sqrt(x**2), y)",
        "partial.totum.py",
    )
    assert "strictly positive square root arguments" in bad.problems[0].message

    data = partial_proof("""
        @theorem
        def independent():
            x, y = unknown("x"), unknown("y")
            with given(x > 0):
                return show(partial(sqrt(x), y) == 0)
        """)
    forged = copy.deepcopy(data)
    [statement] = forged["statements"]
    [residual] = statement["residuals"]
    [derivative] = [row for row in residual if row[0] == "partial"]
    derivative[-1].clear()
    assert "needs every root to be strictly positive" in certificates.check(forged).problems[0]


def test_partial_replays_the_curvature_of_a_wave() -> None:
    partial_proof("""
        @theorem
        def curvature():
            x, k = angle("x"), unknown("k")
            wave = cos(k*x)
            return show(partial(partial(wave, x), x) == -k**2 * wave)
        """)


def test_rejects_operations_that_would_discard_partial_provenance() -> None:
    for expression, operation in (
        ("cos(partial(x**2, x))", "take cos of"),
        ("x ** partial(x**2 - x**2, x)", "use as an exponent"),
        ("1 / partial(x, x)", "divide by"),
    ):
        result = check(f"x = unknown('x')\n{expression}", "partial.totum.py")
        assert f"cannot {operation} a partial derivative" in result.problems[0].message


def test_derivative_axes_and_sources_count_as_used_in_theorem_evidence() -> None:
    result = check(
        dedent("""
            @theorem
            def independent():
                x, y = unknown("x"), unknown("y")
                return show(partial(x, y) == 0)
            """),
        "partial.totum.py",
    )
    assert result.ok, result.problems
    [theorem] = result.theorems
    assert {item.name for item in theorem.evidence.unknowns if not item.unused} == {"x", "y"}


def test_partial_keeps_domain_of_operands_simplified_by_a_function() -> None:
    for expression in ("exp(x/x)", "sin(sqrt(x) - sqrt(x))"):
        result = check(
            dedent(f"""
                @theorem
                def lost_domain():
                    x = unknown("x")
                    with given(x > 0):
                        field = {expression}
                    return show(partial(field, x) == 0)
                """),
            "partial.totum.py",
        )
        assert "partial needs a defined formula" in result.problems[0].message

    data = partial_proof("""
        @theorem
        def kept_domain():
            x = unknown("x")
            with given(x > 0):
                return show(partial(exp(x/x), x) == 0)
        """)
    [statement] = data["statements"]
    [residual] = statement["residuals"]
    [derivative] = [row for row in residual if row[0] == "partial"]
    assert derivative[-2]


def test_partial_residual_rendering_keeps_repeated_operands_compact() -> None:
    data = partial_proof("""
        @theorem
        def shared():
            x = unknown("x")
            work = partial(x, x)
            for _ in range(40):
                work = work + work
            return show(work == 2**40)
        """)
    [(_, [lines])] = certificates.check(data).theorems
    assert "partial(x, x)" in lines[-1]
    assert len(lines[-1]) < 10_000


def test_partial_certificate_retains_a_canceled_root_from_the_source() -> None:
    data = partial_proof("""
        @theorem
        def independent():
            x, y = unknown("x", above=0), unknown("y")
            root = sqrt(x)
            return show(partial(root - root, y) == 0)
        """)
    [statement] = data["statements"]
    [residual] = statement["residuals"]
    [derivative] = [row for row in residual if row[0] == "partial"]
    derivative[-2].clear()
    derivative[-1].clear()
    assert "must retain its source domain" in certificates.check(data).problems[0]


def test_dalembert_solves_the_wave_equation_for_every_shape() -> None:
    data = partial_proof("""
        @theorem
        def traveling_profiles():
            x, t = unknown("x"), unknown("t")
            F = field("F", "1", of=[x], order=2)
            G = field("G", "1", of=[x], order=2)
            u = F(x - t) + G(x + t)
            return show(partial(partial(u, t), t) == partial(partial(u, x), x))
        """)
    [statement] = data["statements"]
    assert statement["rule"] == "partials"
    assert sum("jet" in atom for atom in statement["atoms"]) >= 4


def test_mixed_partials_of_a_field_commute() -> None:
    partial_proof("""
        @theorem
        def mixed_field():
            x, t = unknown("x", "m"), unknown("t", "s")
            h = field("h", "K", of=[x, t], order=2)
            xt = partial(partial(h(x, t), x), t)
            tx = partial(partial(h(x, t), t), x)
            shift = quantity("1 K/m/s")
            return show(xt + shift == tx + shift)
        """)


def test_a_wrong_wave_speed_is_refused_with_a_counterexample() -> None:
    result = check(
        dedent("""
        @theorem
        def wrong_speed():
            x, t = unknown("x"), unknown("t")
            F = field("F", "1", of=[x], order=2)
            u = F(x - 2*t)
            return show(partial(partial(u, t), t) == partial(partial(u, x), x))
        """)
    )
    assert len(result.problems) == 1
    message = result.problems[0].message
    assert "it fails for" in message
    jet = re.search(r"F at jet point \(([^)]+)\), index \(2,\) = ([^,\s]+)", message)
    assert jet, message
    assert 3 * Fraction(jet[2]) != 0


@pytest.mark.parametrize(
    ("key", "value", "reason"),
    [
        ("index", [3], "needs the next jet"),
        ("result_dimension", [1, 0, 0, 0, 0, 0, 0], "wrong dimension"),
    ],
)
def test_certificate_refuses_a_tampered_field_derivative(
    key: str, value: list[int], reason: str
) -> None:
    data = partial_proof("""
        @theorem
        def curvature():
            x = unknown("x")
            F = field("F", "1", of=[x], order=3)
            u = F(2*x)
            curved = partial(partial(u, x), x)
            return show(curved == curved)
        """)
    [statement] = data["statements"]
    jet = next(
        atom["jet"] for atom in statement["atoms"] if "jet" in atom and atom["jet"]["index"] == [2]
    )
    jet[key] = value
    [problem] = certificates.check(data).problems
    assert reason in problem


def test_a_field_refuses_a_derivative_above_its_declared_order() -> None:
    result = check(
        dedent("""
        x = unknown("x")
        F = field("F", "1", of=[x], order=1)
        partial(partial(F(x), x), x)
        """)
    )
    assert len(result.problems) == 1
    assert "order" in result.problems[0].message


def test_a_counterexample_cannot_assign_different_jets_at_the_same_point() -> None:
    result = check(
        dedent("""
        @theorem
        def coincident_arguments():
            x, t = unknown("x"), unknown("t")
            F = field("F", "1", of=[x], order=1)
            with given(x == 0):
                return show(partial(F(t + x), t) == partial(F(t), t))
        """)
    )
    # A prover can conservatively leave the equality open. It cannot refute it.
    assert result.problems
    for problem in result.problems:
        assert problem.message.startswith("cannot show"), problem.message


def test_field_arguments_keep_their_domain_when_the_application_cancels() -> None:
    result = check(
        dedent("""
        @theorem
        def lost_argument_domain():
            x, y = unknown("x"), unknown("y")
            F = field("F", "1", of=[x], order=1)
            with given(x > 0):
                u = F(x / x)
            return show(partial(u - u, y) == 0)
        """)
    )
    assert len(result.problems) == 1
    assert "partial needs a defined formula" in result.problems[0].message


def test_a_given_on_a_jet_establishes_a_derivative_domain() -> None:
    partial_proof("""
        @theorem
        def reciprocal_field():
            x = unknown("x")
            F = field("F", "1", of=[x], order=1)
            u = F(x)
            with given(u > 0):
                return show(partial(1/u, x) * u**2 == -partial(u, x))
        """)


def test_certificate_refuses_inconsistent_jet_values_at_a_coincident_point() -> None:
    data = partial_proof("""
        @theorem
        def different_signs_at_two_points():
            x = unknown("x")
            F = field("F", "1", of=[x], order=1)
            with given(F(x) > 0, F(0) < 0):
                return show(F(x) - F(0) > 0)
        """)
    [statement] = data["statements"]
    x = next(n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "x")
    assignment = next(pair for pair in statement["witness"] if pair[0] == x)
    assert Fraction(assignment[1]) != 0
    assignment[1] = "0"
    [problem] = certificates.check(data).problems
    assert "coincident" in problem or "same jet" in problem


def test_partial_replays_a_second_derivative_with_a_rational_field_argument() -> None:
    partial_proof("""
        @theorem
        def rational_argument():
            x = unknown("x")
            F = field("F", of=[x], order=2)
            with given(x > 0):
                u = F(1/x)
                curvature = partial(partial(u, x), x)
                return show(curvature == curvature)
        """)


def test_a_canceled_field_application_retains_its_required_order() -> None:
    result = check("""
x = unknown("x")
F = field("F", of=[x], order=0)
partial(F(x) - F(x), x)
""")
    assert "need order 1" in result.problems[0].message


def test_a_zero_field_argument_retains_its_divisor() -> None:
    data = partial_proof("""
        @theorem
        def at_zero():
            x, y = unknown("x"), unknown("y")
            F = field("F", of=[x], order=0)
            with given(x != 0):
                return show(partial(F((x-x)/x) - F(0), y) == 0)
        """)
    [statement] = data["statements"]
    assert sum("jet" in atom for atom in statement["atoms"]) == 1
    [residual] = statement["residuals"]
    source = next(row for row in residual if row[0] == "formula")
    assert any("inverse" in statement["atoms"][n] for n in source[2])


def test_a_fixed_field_argument_can_have_a_canceled_inner_chain_rule() -> None:
    partial_proof("""
        @theorem
        def fixed_argument():
            x = unknown("x")
            F = field("F", of=[x], order=1)
            G = field("G", of=[x], order=0)
            u = F(x)
            with given(u > 0):
                return show(partial(G(u/u), x) == 0)
        """)


TRAVELING = """
    @theorem
    def traveling():
        x, t = unknown("x"), unknown("t")
        F = field("F", "1", of=[x], order=2)
        G = field("G", "1", of=[x], order=2)
        u = F(x - t) + G(x + t)
        return show(partial(partial(u, t), t) == partial(partial(u, x), x))
    """


def jets_of(statement: dict[str, Any], name: str) -> list[dict[str, Any]]:
    return [atom["jet"] for atom in statement["atoms"] if atom.get("jet", {}).get("name") == name]


@pytest.mark.parametrize(
    "word", ["sin", "cos", "exp", "log", "partial", "first_order", "pi", "sqrt", "floor"]
)
def test_certificate_refuses_a_field_named_like_a_word_of_a_formula(word: str) -> None:
    data = partial_proof(TRAVELING)
    [statement] = data["statements"]
    for jet in jets_of(statement, "F"):
        jet["name"] = word
    [problem] = certificates.check(data).problems
    assert "reads as a word of a formula" in problem


def test_certificate_refuses_an_unused_field_named_partial() -> None:
    data = partial_proof(TRAVELING)
    [statement] = data["statements"]
    extra = copy.deepcopy(jets_of(statement, "F")[0])
    extra["name"] = "partial"
    statement["atoms"].append({"jet": extra})
    [problem] = certificates.check(data).problems
    assert "reads as a word of a formula" in problem


def test_certificate_refuses_an_unknown_named_like_a_field_that_follows_it() -> None:
    data = partial_proof(TRAVELING)
    [statement] = data["statements"]
    statement["atoms"][0]["name"] = "F"
    [problem] = certificates.check(data).problems
    assert "a field has the name of an unknown" in problem


def test_certificate_refuses_an_unknown_named_like_a_field_before_it() -> None:
    data = partial_proof(TRAVELING)
    [statement] = data["statements"]
    statement["atoms"].append({"name": "F"})
    [problem] = certificates.check(data).problems
    assert "a field has the name of an unknown" in problem


def test_certificate_refuses_a_whole_unknown_named_like_a_field() -> None:
    data = partial_proof(TRAVELING)
    [statement] = data["statements"]
    statement["atoms"].append({"whole": "G"})
    [problem] = certificates.check(data).problems
    assert "a field has the name of an unknown" in problem


def test_a_field_may_share_a_displayed_name_with_an_unknown_in_the_prover() -> None:
    data = partial_proof("""
        @theorem
        def honest_names():
            x = unknown("x")
            F = field("x", "1", of=[x], order=1)
            same = unknown("F")
            return show(partial(F(x), x) + same == partial(F(x), x) + same)
        """)
    [statement] = data["statements"]
    unknowns = {atom["name"] for atom in statement["atoms"] if "name" in atom}
    [field_name] = {atom["jet"]["name"] for atom in statement["atoms"] if "jet" in atom}
    assert field_name not in unknowns
    [(_, shown)] = certificates.check(data).theorems
    assert any("partial((x #2)(x), x)" in line for block in shown for line in block)


def test_a_field_named_like_no_word_of_a_formula_is_certified() -> None:
    partial_proof("""
        @theorem
        def honest_field():
            x = unknown("x")
            sine = field("sine", "1", of=[x], order=1)
            return show(partial(sine(x), x) == partial(sine(x), x))
        """)


@pytest.mark.parametrize("word", ["sin", "partial", "first_order", "pi", "sqrt", "gamma", "least"])
def test_a_field_named_like_a_word_of_a_formula_is_refused_in_the_prover(word: str) -> None:
    result = check(
        dedent(f"""
        x = unknown("x")
        field("{word}", "1", of=[x], order=1)
        """)
    )
    [problem] = result.problems
    assert f"rename the field {word!r}" in problem.message


def test_every_function_word_that_a_formula_prints_is_a_reserved_field_name() -> None:
    import ast
    import inspect
    from collections.abc import Callable

    sources: list[Callable[..., object]] = [
        certificates.printing._formula_in_words,
        certificates.printing._atom_in_words,
        certificates.rules_numbers._read_residual,
        certificates.rules_numbers._read_first_order,
    ]
    printed: set[str] = set()
    for function in sources:
        for node in ast.walk(ast.parse(dedent(inspect.getsource(function)))):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                printed.update(re.findall(r"\b([a-z][a-z_]*)\(", node.value))
            if isinstance(node, ast.Constant) and node.value in ("pi", "sqrt"):
                printed.add(node.value)
    assert {
        "partial",
        "first_order",
        "integral",
        "least",
        "sqrt",
        "floor",
        "whole_turn",
    } <= printed
    assert printed <= certificates.atoms._FUNCTION_WORDS


def test_a_field_applied_at_an_argument_of_another_unit_is_refused_in_the_prover() -> None:
    result = check(
        dedent("""
        x, t = unknown("x", "m"), unknown("t", "s")
        F = field("F", "K", of=[x], order=1)
        F(t)
        """)
    )
    [problem] = result.problems
    assert "give field coordinate x an exact argument with matching units" in problem.message


def test_certificate_refuses_a_field_derivative_recorded_under_another_field_name() -> None:
    data = partial_proof(TRAVELING)
    [statement] = data["statements"]
    next(jet for jet in jets_of(statement, "F") if jet["index"] == [1])["name"] = "G"
    [problem] = certificates.check(data).problems
    assert "needs the next jet at the same arguments" in problem


def test_certificate_refuses_a_field_derivative_recorded_at_another_argument() -> None:
    data = partial_proof(TRAVELING)
    [statement] = data["statements"]
    jet = next(jet for jet in jets_of(statement, "F") if jet["index"] == [1])
    jet["arguments"][0][1] = [["1", [[0, 1]]], ["1", [[1, 1]]]]
    [problem] = certificates.check(data).problems
    assert "needs the next jet at the same arguments" in problem


def test_first_order_replays_the_chain_rule_and_specializes_all_field_arguments() -> None:
    partial_proof("""
        @theorem
        def coefficient():
            x, y, eps = unknown("x"), unknown("y"), unknown("eps")
            F = field("F", "1", of=[x, y], order=2)
            dx = partial(F(x, y), x)
            dy = partial(F(x, y), y)
            return show(first_order(F(x + eps, y - 2*eps), eps) == dx - 2*dy)
        """)


def test_first_order_replays_field_arguments_that_are_themselves_fields() -> None:
    partial_proof("""
        @theorem
        def coefficient():
            x, eps = unknown("x"), unknown("eps")
            F = field("F", of=[x], order=2)
            G = field("G", of=[x], order=2)
            return show(first_order(F(G(x + eps)), eps) == partial(F(G(x)), x))
        """)


def test_first_order_checks_a_cancelled_field_applications_argument_at_zero() -> None:
    result = check(
        dedent("""
        @theorem
        def coefficient():
            eps, x = unknown("eps"), unknown("x")
            F = field("F", of=[x], order=1)
            with given(eps > 0):
                return show(first_order(0 * F(1/eps), eps) == 0)
        """)
    )
    [problem] = result.problems
    assert "first_order needs an open domain at zero" in problem.message


def test_first_order_replays_a_field_partial_source() -> None:
    partial_proof("""
        @theorem
        def coefficient():
            x, eps = unknown("x"), unknown("eps")
            F = field("F", of=[x], order=2)
            return show(first_order(partial(F(x + eps), x), eps) == partial(partial(F(x), x), x))
        """)


@pytest.mark.parametrize(
    "forgery",
    ["free polynomial", "plain source", "different partial", "partial axis", "zero axis"],
)
def test_first_order_refuses_a_forged_partial_source(forgery: str) -> None:
    data = partial_proof("""
        @theorem
        def coefficient():
            x, eps = unknown("x"), unknown("eps")
            F = field("F", of=[x], order=2)
            other = partial(F(2*x), x)
            return show(0*other + first_order(partial(F(2*x + eps), x), eps)
                        == partial(other, x)/2)
        """)
    [statement] = data["statements"]
    [rows] = statement["residuals"]
    row = next(row for row in rows if row[0] == "first_order_from")
    x = next(n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "x")
    eps = next(n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "eps")
    derivative = rows[row[1]]
    if forgery == "free polynomial":
        row[1] = derivative[3]
        expected = "a partial residual uses an earlier operation"
    elif forgery == "plain source":
        row[1] = derivative[1]
        expected = "a first_order source row must use partial derivatives"
    elif forgery == "different partial":
        row[1] = next(n for n, step in enumerate(rows) if step[0] == "partial")
        expected = "a first_order derivative must retain its source domain"
    elif forgery == "partial axis":
        derivative[2] = eps
        expected = "the partial derivative does not match"
    else:
        row[3] = x
        expected = "first_order"
    assert any(expected in problem for problem in certificates.check(data).problems)


def test_first_order_after_a_partial_checks_cancelled_denominators_at_zero() -> None:
    result = check(
        dedent("""
        @theorem
        def coefficient():
            x, eps = unknown("x"), unknown("eps")
            with given(eps > 0):
                return show(first_order(partial(x + 0/eps, x), eps) == 0)
        """)
    )
    [problem] = result.problems
    assert "first_order needs an open domain at zero" in problem.message


def test_formula_has_field_even_when_the_application_cancels() -> None:
    result = check(
        dedent("""
        x = unknown("x")
        F = field("F", of=[x], order=1)
        assert F(x).has_field
        assert (F(x) - F(x)).has_field
        assert partial(F(x), x).has_field
        assert (1/(1 + F(x)**2)).has_field
        assert not (x**2 + 1).has_field
        """)
    )
    assert result.ok, result.problems


_FIELD_PARTIAL_SOURCE = """
    @theorem
    def coefficient():
        x, eps = unknown("x"), unknown("eps")
        F = field("F", of=[x], order=2)
        return show(first_order(partial(F(x + eps), x), eps) == partial(partial(F(x), x), x))
    """


def test_first_order_refuses_a_free_source_that_holds_a_field_derivative() -> None:
    """A free row has no link to the partial row, so a derivative jet in it is unchecked."""
    data = partial_proof(_FIELD_PARTIAL_SOURCE)
    [statement] = data["statements"]
    [rows] = statement["residuals"]
    row = next(row for row in rows if row[0] == "first_order_from")
    derivative = rows[row[1]]
    assert derivative[0] == "partial"
    row[0] = "first_order"
    row[1] = derivative[3]
    problems = certificates.check(data).problems
    assert any("must be a first_order_from row" in problem for problem in problems), problems


def test_first_order_from_refuses_a_source_that_is_an_earlier_first_order() -> None:
    """Only a partial derivative may be a source: the earlier row has already been evaluated."""
    data = partial_proof(_FIELD_PARTIAL_SOURCE)
    [statement] = data["statements"]
    [rows] = statement["residuals"]
    first = next(n for n, row in enumerate(rows) if row[0] == "first_order_from")
    again = copy.deepcopy(rows[first])
    again[1] = first
    rows.insert(first + 1, again)
    problems = certificates.check(data).problems
    assert any(
        "a first_order source row must use partial derivatives only" in problem
        for problem in problems
    ), problems


_FACTORED_FIRST_ORDER = """
    @theorem
    def coefficient():
        eps, x = unknown("eps"), unknown("x")
        F = field("F", of=[x], order=2)
        A = first_order(2 + eps, eps, factored=True)
        B = first_order(eps * partial(F(x), x), eps, factored=True)
        C = first_order(3 - eps, eps, factored=True)
        product = A * B * C
        total = product + A * C + 2 * B
        return (
            show(total.value == 6)
            and show(total.coefficient == 8 * partial(F(x), x) + 1)
        )
"""


def test_first_order_arithmetic_replays_flat_and_nonflat_products() -> None:
    partial_proof(_FACTORED_FIRST_ORDER)


@pytest.mark.parametrize(
    "forgery", ["sum", "product", "value", "axis", "plain operand", "plain value"]
)
def test_first_order_arithmetic_refuses_forged_operations(forgery: str) -> None:
    data = partial_proof(_FACTORED_FIRST_ORDER)
    statement = next(
        s
        for s in data["statements"]
        if any(row[0] == "first_order_value" for row in s["residuals"][0])
    )
    [rows] = statement["residuals"]
    if forgery == "axis":
        # A constant can be expanded in either axis, so changing this leaf alone is valid.
        leaf = next(row for row in rows if row[0] == "first_order" and row[1] == [["2", []]])
        leaf[3] = next(n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "x")
        expected = "first_order arithmetic needs the same axis"
    elif forgery == "plain operand":
        # A formula row has a value but no coefficient, so it cannot be one side of a sum.
        operation = next(row for row in rows if row[0] == "first_order_product")
        operation[2] = next(n for n, row in enumerate(rows) if row[0] == "formula")
        expected = "first_order arithmetic needs coefficients"
    elif forgery == "plain value":
        value = next(row for row in rows if row[0] == "first_order_value")
        value[1] = next(n for n, row in enumerate(rows) if row[0] == "formula")
        expected = "first_order value needs a coefficient"
    elif forgery == "value":
        value = next(row for row in rows if row[0] == "first_order_value")
        value[1] = next(n for n, row in enumerate(rows) if row[0] == "first_order")
        expected = "a partial residual does not match the comparison"
    else:
        row = next(row for row in rows if row[0] == f"first_order_{forgery}")
        row[0] = "first_order_product" if forgery == "sum" else "first_order_sum"
        expected = "a partial residual does not match the comparison"
    assert any(expected in problem for problem in certificates.check(data).problems)


def test_first_order_arithmetic_retains_a_zero_factors_domain() -> None:
    result = check(
        dedent("""
        @theorem
        def coefficient():
            eps = unknown("eps")
            with given(eps > 0):
                zero = first_order(0, eps, factored=True)
                return show((zero * (1 / eps)).coefficient == 0)
        """)
    )
    [problem] = result.problems
    assert "first_order needs an open domain at zero" in problem.message


@pytest.mark.parametrize(
    ("operation", "message"),
    [
        ("1 - pair", "subtract a first_order pair only from another pair"),
        ("pair / 2", "divide a first_order pair"),
        ("2 / pair", "divide a first_order pair"),
        ("pair ** 2", "raise a first_order pair to a power"),
        ("2 ** pair", "raise a first_order pair to a power"),
        ("pair == 0", "compare the .value or the .coefficient of a first_order pair"),
        ("pair != 0", "compare the .value or the .coefficient of a first_order pair"),
    ],
)
def test_first_order_pairs_refuse_what_they_cannot_replay_with_a_message(
    operation: str, message: str
) -> None:
    result = check(
        dedent(f"""
        @theorem
        def pair_arithmetic():
            eps = unknown("eps")
            pair = first_order(2 + eps, eps, factored=True)
            return show({operation})
        """)
    )
    [problem] = result.problems
    assert message in problem.message
    assert "TypeError" not in problem.message


@pytest.mark.parametrize("forgery", ["axis", "other jet", "missing trace", "coincident jets"])
def test_replays_derivative_premises_for_an_ordinary_goal(forgery: str) -> None:
    data = partial_proof("""
        @theorem
        def fixed_slope():
            x, y, z = unknown("x"), unknown("y"), unknown("z")
            F = field("F", "1", of=[x], order=1)
            first = partial(F(x), x)
            second = partial(F(y), y)
            with given(first == z, second == 2, first == 1,
                       example=[x == 0, y == 1, z == 1, first == 1, second == 2]):
                return show(z == 1)
        """)
    [statement] = data["statements"]
    first, second, third = statement["given_residuals"]
    assert statement["rule"] == "partials"
    assert "partial(F(x), x)" in " ".join(certificates.check(data).theorems[0][1][0])
    if forgery == "axis":
        operation = next(row for row in first["residual"] if row[0] == "partial")
        operation[2] = next(
            n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "y"
        )
        reason = "partial derivative does not match"
    elif forgery == "other jet":
        third["residual"] = second["residual"]
        reason = "partial residual does not match the comparison"
    elif forgery == "missing trace":
        statement["given_residuals"][0] = None
        reason = "field derivative premise needs a residual"
    else:
        y = next(n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "y")
        next(pair for pair in statement["witness"] if pair[0] == y)[1] = "0"
        reason = "same jet point"
    [problem] = certificates.check(data).problems
    assert reason in problem


def _forged_premise(extra: str) -> dict[str, Any]:
    """A certificate whose premise polynomial hides an atom that its residual never builds.

    The printed premise says only that the derivative equals z. The polynomial also holds an atom
    that `run.same` sees as zero where it has a value, so taking the premise whole would assume
    that value exists. The conclusion shown for the root forgery, x >= 5, is not in the premise.
    """
    data = partial_proof("""
        @theorem
        def slope():
            x, z = unknown("x"), unknown("z")
            F = field("F", "1", of=[x], order=1)
            with given(partial(F(x), x) == z):
                return show(z == partial(F(x), x))
        """)
    [s] = data["statements"]
    atoms = s["atoms"]
    names = {atom["name"]: n for n, atom in enumerate(atoms) if "name" in atom}
    x, z = names["x"], names["z"]
    slope = next(n for n, atom in enumerate(atoms) if "jet" in atom and atom["jet"]["index"] == [1])
    value = next(n for n, atom in enumerate(atoms) if "jet" in atom and atom["jet"]["index"] == [0])
    base = [["-1", [[z, 1]]], ["1", [[slope, 1]]]]
    witness = [[z, "0"], [slope, "0"], [x, "6"]]
    if extra == "inverse":
        atoms.append({"inverse": [["1", [[x, 1]]]]})
        hidden = len(atoms) - 1
        premise = [*base, ["1", [[x, 1], [hidden, 1]]], ["-1", []]]
        goal, kind, steps = base, "==", [["sum", "==", base, [["1", [0], []]]]]
    else:
        # The root of x - 5 or of F(x) - 5, whichever the premise polynomial is about.
        of = x if extra == "root" else value
        atoms.append({"root": [["1", [[of, 1]]], ["-5", []]]})
        hidden = len(atoms) - 1
        premise = [*base, ["1", [[hidden, 2]]], ["-1", [[of, 1]]], ["5", []]]
        goal = [["1", [[of, 1]]], ["-5", []]]
        square = [["1", [], [[["1", [[hidden, 1]]]]]]]
        kind, steps = ">=", [["sum", ">=", goal, square]]
        if extra == "value":
            witness.append([value, "6"])
    s["given"] = [["==", premise]]
    s["always"] = [[kind, goal]]
    s["proofs"] = [[["given", "==", premise, True], *steps]]
    s["residuals"] = [None]
    s["construction"] = [
        ["given", 0, [["normalized", premise]]],
        ["always", 0, [["normalized", goal]]],
    ]
    s["witness"] = witness
    return data


@pytest.mark.parametrize("extra", ["root", "value", "inverse"])
def test_refuses_a_premise_polynomial_with_an_atom_that_has_no_earlier_value(extra: str) -> None:
    data = _forged_premise(extra)
    problems = certificates.check(data).problems
    assert any("uses what may have no value before it" in problem for problem in problems), problems


@pytest.mark.parametrize(
    ("example", "message"),
    [
        (
            "[x == 0, y == 0, first == 1, second == 2]",
            "the example gives different values for the same jet entry at one point",
        ),
        ("[y == 1, first == 1, second == 2]", "example gives no number for x"),
        ("[x == 0, y == 1, first == 1]", "example gives no number for"),
        ("[x == 0, y == 1, first == 1, second == 3]", "no case was found"),
    ],
)
def test_derivative_examples_must_supply_one_consistent_jet_at_each_point(
    example: str, message: str
) -> None:
    result = check(
        dedent(f"""
        @theorem
        def slopes():
            x, y = unknown("x"), unknown("y")
            F = field("F", "1", of=[x], order=1)
            first, second = partial(F(x), x), partial(F(y), y)
            with given(first == 1, second == 2, example={example}):
                return show(first < second)
        """)
    )
    assert message in result.problems[0].message


def test_refuses_an_example_that_names_a_jet_no_premise_mentions() -> None:
    result = check(
        dedent("""
        @theorem
        def a_slope_nothing_restricts():
            x, y = unknown("x"), unknown("y")
            F = field("F", "1", of=[x], order=1)
            with given(partial(F(x), x) == 1, example=[x == 0, y == 1, partial(F(y), y) == 2,
                                                       partial(F(x), x) == 1]):
                return show(partial(F(x), x) == 1)
        """)
    )
    [problem] = result.problems
    assert "the example names F(y) jet (1,), which no given mentions" in problem.message


def test_refuses_a_derivative_premise_under_a_rule_that_cannot_write_it() -> None:
    """Only `show` about numbers has a residual for each premise, so another rule refuses it."""
    result = check(
        dedent("""
        @theorem
        def a_slope_with_a_witness():
            x, z = unknown("x"), unknown("z")
            F = field("F", "1", of=[x], order=1)
            slope = partial(F(x), x)
            with given(slope == z, example=[x == 0, z == 1, slope == 1]):
                return there_is(z == 1)
        """)
    )
    [problem] = result.problems
    assert "a premise about partial derivatives is allowed only in `show`" in problem.message


def test_does_not_join_branches_whose_premise_is_about_a_derivative() -> None:
    """The join of two sides would be a `cases` statement, which has no residual to replay."""
    result = check(
        dedent("""
        @theorem
        def a_slope_on_both_sides():
            x, z = unknown("x"), unknown("z")
            F = field("F", "1", of=[x], order=1)
            slope = partial(F(x), x)
            with given(slope == z):
                with given(x > 0):
                    show(z == slope)
                with given(x <= 0):
                    show(z == slope)
                return True
        """)
    )
    assert result.ok, result.problems
    [theorem] = result.theorems
    assert [getattr(one, "rule", None) for one in theorem.shown] == ["numbers", "numbers"]
    book = Book()
    assert book.add(theorem)
    assert not certificates.check(book.data()).problems


def test_derivative_example_checks_retained_domain_at_its_point() -> None:
    result = check(
        dedent("""
        @theorem
        def slope_at_an_undefined_argument():
            x, y = unknown("x"), unknown("y")
            F = field("F", "1", of=[x], order=1)
            with given(y > 0):
                slope = partial(F(x) + sqrt(y), x)
            with given(x == 0, partial(F(x), x) == 1, example=[x == 0, y == 0, slope == 1]):
                return show(x == 0)
        """)
    )
    assert (
        "the derivative in an example must have a value at that point" in result.problems[0].message
    )


def test_derivative_premise_can_use_an_earlier_domain_premise() -> None:
    data = partial_proof("""
        @theorem
        def root_slope():
            x = unknown("x")
            F = field("F", "1", of=[x], order=1)
            with given(F(x) > 0):
                root = sqrt(F(x))
                slope = partial(root, x)
                with given(slope == 0):
                    return show(partial(F(x), x) == 0)
        """)
    [statement] = data["statements"]
    statement["given"].reverse()
    statement["given_residuals"].reverse()
    [problem] = certificates.check(data).problems
    assert "a proof assumes what it may not" in problem


@pytest.mark.library_program("motion/waves")
def test_dalembert_wave_has_no_time_change_at_an_event_given_flat_profiles() -> None:
    result = check_once(LIBRARY / "motion/waves.totum.py")
    assert result.ok, result.problems
    [theorem] = [
        one
        for one in result.theorems
        if one.name == "flat_profiles_at_an_event_give_no_time_change"
    ]
    book = Book()
    assert book.add(theorem)
    data = book.data()
    [statement] = [row for row in data["statements"] if "given_residuals" in row]
    assert len(statement["given_residuals"]) == 2
    checked = certificates.check(data)
    assert not checked.problems
    [lines] = [
        lines for lines in checked.theorems[0][1] if any("partial(" in line for line in lines)
    ]
    given = next(line for line in lines if line.startswith("given:"))
    so = next(line for line in lines if line.startswith("so:"))
    assert given.count("partial(") == 2
    assert "partial(" in so
