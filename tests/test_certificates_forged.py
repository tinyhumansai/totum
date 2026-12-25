"""Replay forged theorem certificates and compare motion claims with exact trajectories."""

import copy
import json
import random
from collections.abc import Iterator
from fractions import Fraction
from textwrap import dedent, indent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book


def _returns_certificate() -> dict[str, Any]:
    """Write a cycle whose moving coordinate returns to its start by exact integration."""
    source = dedent(
        """
        from totum import *
        q, x, k, Q = (unknown(name) for name in ("q", "x", "k", "Q"))

        @theorem
        def it_returns():
            with given(Q > 0, example=[k == 1, Q == 2, q == 2, x == 0]):
                return returns(x == 0, [(q, -1), (x, -k * (q - Q / 2))], cycles=q, by=Q)
        """
    )
    return _written(source)


def _written(source: str) -> dict[str, Any]:
    result = check(source, "forged.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all(book.add(theorem) for theorem in result.theorems)
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    problems = certificates.check(data).problems
    assert not problems, problems
    return data


def test_rejects_a_forged_return_rate_and_simulates_exact_random_cycles() -> None:
    """The altered rate fails; exact rational starts return under the original rate."""
    data = _returns_certificate()
    forged = copy.deepcopy(data)
    statement = forged["statements"][0]
    [moving] = [atom for atom, _ in statement["rates"] if statement["atoms"][atom]["name"] == "x"]
    statement["rates"] = [
        [atom, [["1", []]]] if atom == moving else [atom, rate] for atom, rate in statement["rates"]
    ]
    assert certificates.check(forged).problems

    random_ = random.Random(263)
    for _ in range(100):
        k = Fraction(random_.randint(-9, 9), random_.randint(1, 9))
        duration = Fraction(random_.randint(1, 9), random_.randint(1, 9))
        # Midpoint integration is exact for the affine rate over this full cycle.
        pieces = random_.randint(1, 12)
        step = duration / pieces
        net_change = sum(
            (
                -k * (duration * (1 - Fraction(2 * index + 1, 2 * pieces)) - duration / 2) * step
                for index in range(pieces)
            ),
            Fraction(0),
        )
        # The certificate starts at x = 0 and claims x = 0 at the end.
        assert net_change == 0


def test_refuses_a_return_with_a_moving_coefficient() -> None:
    """The same rate now integrates to a nonzero displacement."""
    data = _returns_certificate()
    [statement] = data["statements"]
    [coefficient] = [i for i, atom in enumerate(statement["atoms"]) if atom.get("name") == "k"]
    statement["fixed"].remove(coefficient)
    statement["rates"].append([coefficient, [["1", []]]])

    # From q=2, k=1, x=0, the forged rate is -(1+t)(1-t).
    # Simpson's rule is exact for this quadratic.
    times = (Fraction(0), Fraction(1), Fraction(2))
    start_rate, middle_rate, end_rate = (-(1 + time) * (1 - time) for time in times)
    assert Fraction(2, 6) * (start_rate + 4 * middle_rate + end_rate) == Fraction(2, 3)
    [problem] = certificates.check(data).problems
    assert "the rate depends on another moving unknown" in problem


def test_rejects_a_changed_proof_step_in_a_valid_return_certificate() -> None:
    """Changing the equality step must invalidate an otherwise valid return proof."""
    data = _returns_certificate()
    [statement] = data["statements"]
    [proof] = statement["proofs"]
    [step] = proof
    assert step[0] == "sum"
    assert step[1] == "=="

    step[1] = ">"

    assert certificates.check(data).problems


_STATEMENT_CASES = [
    (
        "numbers",
        "x = unknown('x')\n@theorem\ndef it():\n    return show(x**2 >= 0)\n",
        "proofs",
        [],
        "each claim needs a proof",
    ),
    (
        "cases",
        "x = unknown('x')\n@theorem\ndef it():\n"
        "    if x >= 0:\n        return show(x**4 >= 0)\n    return show(x**4 >= 0)\n",
        "on",
        [">", [["1", [[0, 1]]]]],
        "a proof assumes what it may not",
    ),
    (
        "partials",
        "@theorem\ndef it():\n"
        "    x, y = unknown('x'), unknown('y')\n"
        "    return show(partial(x*y, x) == y)\n",
        "residuals",
        [],
        "needs a residual with partial derivatives",
    ),
    (
        "each_n",
        "from totum import *\nG, c = unknown('G'), unknown('c')\nN = unknown('2^n', above=0)\n"
        "@theorem\ndef it():\n"
        "    if G > 0:\n"
        "        return for_each_n(N, G <= 0, each=[G * N <= c], large=[G * N - 2 * c >= 0])\n"
        "    return show(G <= 0)\n",
        "large",
        [],
        "a proof assumes what it may not",
    ),
    (
        "eventually",
        "x = unknown('x')\n@theorem\ndef it():\n    return eventually(x >= 0, [(x, 1)], by=1)\n",
        "counts",
        [[], []],
        "distance",
    ),
    (
        "happens",
        "x = unknown('x')\n@theorem\ndef it():\n"
        "    return happens(x >= 0, [(x, 1)], counts_down=-x, by=1)\n",
        "counts",
        [[], []],
        "a proof shows something else",
    ),
    (
        "repeats",
        "from totum import *\nx = unknown('x')\n"
        "@theorem\ndef it():\n    return repeats([(x, x + 1)], [(x, 0)], keeps=[x >= 0])\n",
        "after",
        [[0, [["-1", []], ["1", [[0, 1]]]]]],
        "a step is another one",
    ),
    (
        "root",
        "from totum import *\nu, r = unknown('u'), unknown('r')\n"
        "@theorem\ndef it():\n"
        "    return root_between(u**3 + u - 2, by=u, start=0, end=2, rising_by=1, at=r)\n",
        "low",
        [["1", []]],
        "a root says something else than it shows",
    ),
    (
        "joined",
        "x = unknown('x')\nmotion = [(x, 1)]\n"
        "@theorem\ndef stays():\n    return lasts(motion, always=[x > 0])\n"
        "@theorem\ndef it():\n"
        "    return joined([stays], motion, start=[x > 0], always=[x > 0])\n",
        "links",
        [],
        "a proof assumes what it may not",
    ),
    (
        "settles_at",
        "x, margin = unknown('x'), unknown('margin', above=0)\n"
        "@theorem\ndef it():\n"
        "    return settles_at(x, [(x, -x)], at=[(x, 0)], within=margin, "
        "lyapunov=x**2, box=[(x, -1, 1)], always=[x > -1, x < 1])\n",
        "box",
        [],
        "the box and point must cover each moving coordinate exactly once",
    ),
    (
        "lasts_for",
        "x, s, h = unknown('x'), unknown('s'), unknown('h')\n"
        "@theorem\ndef it():\n    with given(h > 0):\n"
        "        return lasts_for(h, [(x, -x), (s, 1)], clock=s, box=[(x, 0, 1)],"
        " always=[x > 0], never_falls=[1 - x >= 0], at_end=[x > 0])\n",
        "box",
        [],
        "a box bounds each unknown that moves, but the clock",
    ),
    (
        "periodic_orbit",
        "x, y = unknown('x'), unknown('y')\n"
        "radial = 1 - x**2 - y**2\n"
        "rates = [(x, -y + x * radial), (y, x + y * radial)]\n"
        "@theorem\ndef it():\n"
        "    return periodic_orbit(rates, section=y, level=0, "
        "interval=(-1001/1000, -999/1000), direction='decreasing', within=7, digits=6)\n",
        "when",
        [[], 0],
        "it may not be crossed",
    ),
    (
        "hopf",
        "x, y, mu = unknown('x'), unknown('y'), unknown('mu')\n"
        "@theorem\ndef it():\n"
        "    return hopf_at([-y + mu*x - x**3, x], [x, y], mu, [0, 0, 0], "
        "kind='supercritical', crossing='increasing')\n",
        ("hopf", "crossing"),
        "decreasing",
        "trace crosses in the wrong direction",
    ),
    (
        "comes_back",
        "x, t = unknown('x'), unknown('t')\nmotion = [(x, 0), (t, 1)]\n"
        "@theorem\ndef stays():\n"
        "    return lasts(motion, always=[], never_falls=[x >= 0, x <= 0])\n"
        "@theorem\ndef later():\n"
        "    return happens(t >= 1, motion, counts_down=1 - t, by=1)\n"
        "@theorem\ndef from_rest():\n"
        "    return joined([stays, later], motion, start=[x == 0, t == 0], "
        "once=[x == 0, t > 0])\n"
        "@theorem\ndef it():\n    return comes_back(from_rest, motion, clock=t)\n",
        "back",
        -1,
        "no such statement yet",
    ),
    (
        "tells",
        "x, a = unknown('x'), unknown('a')\nmotion = [(x, 1)]\n"
        "far = ending('gets there', says(once=[x >= 0]))\n"
        "@theorem\ndef arrives():\n"
        "    return happens(x >= 0, motion, counts_down=-x, by=1)\n"
        "@theorem\ndef it():\n"
        "    return tells(motion, start=[x == a], endings=[far], "
        "method=answers(far, [arrives]))\n",
        "endings",
        [],
        "ending",
    ),
    (
        "goes",
        "x, a = unknown('x'), unknown('a')\nmotion = [(x, 1)]\n"
        "far = ending('gets there', says(once=[x >= 0]))\n"
        "@theorem\ndef arrives():\n"
        "    return happens(x >= 0, motion, counts_down=-x, by=1)\n"
        "@theorem\ndef it():\n"
        "    return goes(motion, start=[x == a], ways=[far], by=answers(far, [arrives]))\n",
        ("by", "says", 0, "links"),
        [],
        "it has to say what it waits for",
    ),
    (
        "no_closed_orbit",
        "x, y = unknown('x'), unknown('y')\n@theorem\ndef it():\n"
        "    return no_closed_orbit([(x, y), (y, -x - y)])\n",
        "weight",
        [],
        "divergence",
    ),
    (
        "finite_states",
        "start, end, off = (False, False), (True, False), (True, True)\n"
        "graph = finite_states([start, end, off], [(start, end)], asynchronous=True)\n"
        "@theorem\ndef it():\n    return graph.reaches([start], end)\n",
        ("finite_claim", 1),
        [True, True],
        "contradicts the reachable states",
    ),
    (
        "linear_program",
        "@theorem\ndef it():\n"
        "    return optimum((3, 2), [((1, 1), 4), ((1, 0), 2), ((0, 1), 3)]) == 10\n",
        ("linear_program", "primal", 0),
        "3",
        "primal",
    ),
    (
        "finite_spectrum",
        "m = use('matrices')\n@theorem\ndef it():\n"
        "    return m.ground_energy_polynomial(((1, 0), (0, 2))) == (1, -3, 2)\n",
        ("finite_spectrum", "polynomial"),
        ["1", "-4", "4"],
        "the determinant differs",
    ),
    (
        "network_production",
        "model = network([({'A': 1}, {'B': 1})])\n"
        "@theorem\ndef it():\n    return cannot_make(model, medium('empty', []), 'B')\n",
        ("production", "nutrients"),
        ["A"],
        "zero at nutrients",
    ),
    (
        "gene_reaction",
        "cells, code = use('cells_gene_reactions'), use('genetic_code')\n"
        "make_water = reaction(2 * hydrogen + oxygen >> 2 * water)\n"
        "note = cells.catalyses(protein('MA'), make_water, organism='Test organism', "
        "source='Synthetic fixture')\n"
        "data = cells.gene_reaction_data(make_water, (('a',),), {'a': dna('ATGGCTTAA')}, "
        "{'a': note}, code.standard)\n"
        "@theorem\ndef it():\n    return show_gene_reaction(data, enabled=True)\n",
        ("gene_reaction", "enabled"),
        False,
        "the Boolean gene rule gives a different result",
    ),
    (
        "there_is",
        "x = unknown('x')\n@theorem\ndef it():\n    return there_is(x > 2)\n",
        ("witness", 0, 1),
        "2",
        "witness does not meet the claim",
    ),
    (
        "there_is_by",
        "x, y = unknown('x'), unknown('y')\n@theorem(example=[x == 1])\n"
        "def it():\n    with given(x > 0):\n        return there_is(y > 0, witness=[(y, x)])\n",
        ("terms", 0, 1, 0, 0),
        "-1",
        "a proof shows something else",
    ),
    (
        "refutes",
        "x = unknown('x')\n@theorem(example=[x == 1])\n"
        "def conjecture():\n    with stated('x is at least one'):\n"
        "        with given(x > 0):\n            return show(x >= 1)\n"
        "@theorem\ndef it():\n    return refutes(conjecture)\n",
        ("witness", 0, 1),
        "0",
        "witness does not meet every given",
    ),
    (
        "whether",
        "x = unknown('x')\n@theorem\ndef it():\n    return whether(x**2 >= 0, yes=True)\n",
        ("answer", "side"),
        "no",
        "a side no is an exact point",
    ),
    (
        "emerges",
        "x, th, u = unknown('x'), unknown('th'), unknown('u')\n@theorem\ndef it():\n"
        "    with given(x > 0):\n"
        "        rates = [(x, 1), (th, x * u), (u, -(th + 3 * u) / x)]\n"
        "    return emerges(rates, clock=x, series=[(th, 1 - x**2 / 6 + x**4 / 120),"
        " (u, -exact('1/3') + x**2 / 30)], until=exact('0.5'), goal=[th > exact('0.95885')])\n",
        "until",
        "4",
        "a path may leave its box",
    ),
    (
        "handover",
        "x, t = unknown('x'), unknown('t')\n@theorem\ndef first():\n"
        "    return reaches([(x, -x), (t, 1)], start=[x >= 1, x <= exact('1.1'), t == 0],"
        " goal=[x == exact('0.5'), t >= exact('0.69'), t <= exact('0.79')], within=1)\n"
        "@theorem\ndef second():\n"
        "    return reaches([(x, -2 * x), (t, 1)], start=[x == exact('0.5'), t >= exact('0.6'),"
        " t <= exact('0.8')], goal=[x == exact('0.25'), t >= exact('0.94'), t <= exact('1.15')],"
        " within=1)\n"
        "@theorem\ndef it():\n    return handed_over(first, second)\n",
        ("links", 1, "statement"),
        "2",
        "no such statement yet",
    ),
    (
        "same_for_all",
        "k, C = unknown('k', above=0), unknown('C')\n@theorem\ndef it():\n"
        "    return same_for_all([(C, 1 / k)], of=[k], show=lambda: show(C * k - 1 >= 0))\n",
        ("choice", 0, 0),
        [["2", []]],
        "a given is not the formula of its number",
    ),
]


_MOTION_RULES = ("lasts", "hits", "settles", "reaches", "encloses")


def test_every_statement_rule_has_a_forgery_case() -> None:
    assert {rule for rule, *_ in _STATEMENT_CASES} | {*_MOTION_RULES, "returns"} == set(
        certificates.statement_reader._FIELDS
    )


@pytest.mark.parametrize(
    ("rule", "source", "field", "replacement", "expected"),
    _STATEMENT_CASES,
    ids=[rule for rule, *_ in _STATEMENT_CASES],
)
def test_refuses_forged_writer_certificates(
    rule: str, source: str, field: str | tuple[str | int, ...], replacement: Any, expected: str
) -> None:
    """Each serialized mutant starts from a certificate accepted from the writer."""
    data = _written(source)
    [statement] = [one for one in data["statements"] if one["rule"] == rule]
    path = (field,) if isinstance(field, str) else field
    target: Any = statement
    for key in path[:-1]:
        target = target[key]
    assert target[path[-1]] != replacement
    target[path[-1]] = replacement
    [problem] = certificates.check(data).problems
    assert expected in problem


def _theorem_source(setup: str, claim: str, assumptions: str = "") -> str:
    body = f"return {claim}\n"
    if assumptions:
        body = f"with given({assumptions}):\n" + indent(body, "    ")
    return f"{setup}\n@theorem\ndef it():\n" + indent(body, "    ")


_X = "x = unknown('x')"
_XY = "x, y = unknown('x'), unknown('y')"
_POSITIVE = "a, b = unknown('a', above=0), unknown('b', above=0)"
_INCREASE = _theorem_source(_XY, "show(increases(y * x, by=x, start=0, end=2))", "y >= 1")
_USE = """\
x, y, z = (unknown(name) for name in ('x', 'y', 'z'))
@theorem
def tangent():
    return show(exp(x) >= 1 + x)
@theorem
def it():
    return show(exp(y + z) >= 1 + y + z, using=[tangent.where([(x, y + z)])])
"""
_KEPT = """\
x, y = unknown('x'), unknown('y')
step = [(x, x + y), (y, y + 1)]
start = [(x, 0), (y, 0)]
@theorem
def increment_stays_nonnegative():
    return repeats(step, start, keeps=[y >= 0])
@theorem
def sum_stays_nonnegative():
    return repeats(step, start, keeps=[x >= 0], using=[increment_stays_nonnegative])
"""
_WINDOW = """\
t, a, b = angle('t'), angle('a'), angle('b')
outer = abs_wave_integral(None, [(t, 1)], by=t, wave=sin(t), start=0, end=b)
inner = abs_wave_integral(None, [(t, 1)], by=t, wave=sin(t), start=a, end=b)
@theorem
def it():
    with given(a >= 0, b >= a):
        return show(inner <= outer)
"""

_BOX_ROOT = """\
x, y = unknown("x"), unknown("y")
box = root_in([x * y - 2, x - 1], [y, x], [(19/10, 21/10), (9/10, 11/10)])
r, s = box.coordinates
"""

_EVERYWHERE = """\
x, y, eps = unknown('x'), unknown('y'), unknown('eps')
F = field('F', '1', of=[y], order=1)
@theorem
def it():
    with given(eps > 0):
        with everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * eps**2 - x**2 > 0])
"""
_DIFFERENTIATED = """\
q, p, J, s, a, b = (unknown(name) for name in ('q', 'p', 'J', 's', 'a', 'b'))
H = field('H', '1', of=[a, b], order=2)
K = field('K', '1', of=[s], order=2)
P = field('P', '1', of=[a, b], order=2)
@theorem
def it():
    rates = [(q, partial(H(q, p), p)), (p, -partial(H(q, p), q))]
    with everywhere([H(a, b) == K(P(a, b))], at=[a, b],
                    example=[(H, a**2 + b**2), (K, s), (P, a**2 + b**2)]):
        return lasts(rates, [], never_falls=[J - P(q, p) >= 0, P(q, p) - J >= 0])
"""

# Source, path to the operand (empty removes the step), forged value, and replay error.
_WRITER_STEPS: dict[str, tuple[str, tuple[int, ...], Any, str]] = {
    "whole": (
        _theorem_source("q = unknown('q', whole=True)", "show(q - 1 >= 0)", "q > 0"),
        (1,),
        [["1/2", [[0, 1]]]],
        "that may not be a whole number",
    ),
    "given": (
        _theorem_source(_X, "show(x >= 0)", "x >= 0"),
        (1,),
        ">",
        "a proof assumes what it may not",
    ),
    "moving": (
        _theorem_source(_X, "lasts([(x, -1 / x)], always=[x > 0], using=[x != 0])", "x > 0"),
        (),
        None,
        "it uses what may have no value",
    ),
    "above": (
        _theorem_source(_X + "\na = unknown('a', above=0)", "show(a > 0)", "x >= 0"),
        (1,),
        0,
        "an unknown has no bound",
    ),
    "below": (
        _theorem_source(_X + "\nh = unknown('h', below=3)", "show(h < 3)", "x >= 0"),
        (1,),
        0,
        "an unknown has no upper bound",
    ),
    "between_bound": (
        _theorem_source("k = unknown('k', between=(1, 3))", "show(k >= 1)"),
        (2,),
        1,
        "parts do not add up to the goal",
    ),
    "exists": (
        _theorem_source(_X, "show(sqrt(x) >= 0)", "x >= 0"),
        (1,),
        0,
        "that is shown of another formula",
    ),
    "sum": (
        _theorem_source(_X, "show(x**2 >= 0)"),
        (2,),
        [["-1", [[0, 2]]]],
        "the parts do not add up to the goal",
    ),
    "absurd": (
        _theorem_source(_X, "show(x > 0)", "x >= 0, x*x > 0"),
        (3,),
        [["1", [], []]],
        "the parts do not add up to 0 > 0",
    ),
    "equal": (
        _theorem_source(_X, "show(x == 0)", "x >= 0, x <= 0"),
        (1,),
        [["2", [[0, 1]]]],
        "another formula",
    ),
    "nonzero": (_theorem_source(_POSITIVE, "show(a*b != 0)"), (2,), [["2", []]], "another formula"),
    "factors": (_theorem_source(_POSITIVE, "show(a*b != 0)"), (2,), [], "another formula"),
    "square": (
        _theorem_source(_XY, "show(x*x + y > 0)", "y >= 0, x != 0"),
        (1,),
        0,
        "that may be zero",
    ),
    "integral": (
        _theorem_source(
            _X, 'show(integral(x**2 / 2, [(x, 1)], by=x, start=0, end=3) == exact("9/2"))'
        ),
        (1,),
        0,
        "only a definite integral has this step",
    ),
    "least": (
        _theorem_source(_XY, "show(least(x, y) <= x)"),
        (2,),
        1,
        "the parts do not add up to the goal",
    ),
    "lower": (
        _theorem_source(_XY, "show(least(x, y) > 0)", "x > 0, y > 0"),
        (3,),
        0,
        "only a least has members",
    ),
    "use": (_USE, (3, 0), [["1", [[0, 1]]]], "it is e to another power"),
    "kept": (_KEPT, (3,), "next", "the parts do not add up to the goal"),
    "window": (_WINDOW, (3,), 3, "that is not the order of these ends"),
    "import": (_INCREASE, (1,), 1, "the parts do not add up to the goal"),
    "increases": (_INCREASE, (3,), [["1", []]], "another thing"),
    "exp": (_theorem_source(_X, "show(exp(x) > 0)"), (1,), 0, "only e to a power has this step"),
    "exp_zero": (
        _theorem_source(_X, "show(exp(x) * exp(-x) == 1)"),
        (1,),
        1,
        "the power is not zero",
    ),
    "exp_add": (
        _theorem_source(_XY, "show(exp(x + y) == exp(x) * exp(y))"),
        (2,),
        4,
        "the powers do not add up",
    ),
    "exp_log": (
        _theorem_source(_X, "show(exp(log(x)) == x)", "x > 0"),
        (2,),
        0,
        "only for an atom of the kind log",
    ),
    "log_exp": (
        _theorem_source(_X, "show(log(exp(x)) == x)"),
        (2,),
        0,
        "only for an atom of the kind exp",
    ),
    "exp_mono": (
        _theorem_source(_XY, "show(exp(x) > exp(y))", "x > y"),
        (1,),
        3,
        "that is shown of other powers",
    ),
    "log_mono": (
        _theorem_source(_XY, "show(log(x) > log(y))", "x > y, y > 0"),
        (1,),
        3,
        "that is shown of other numbers",
    ),
    "exp_bound": (
        _theorem_source(_X, "show(exp(x) >= 1 + x)", "x > 0"),
        (1,),
        0,
        "only for an atom of the kind exp",
    ),
    "exp_strict": (
        _theorem_source(_XY, "show(exp(x) > 1 + x)", "y > 0, x > 0"),
        (2,),
        0,
        "the power is not shown to differ from zero",
    ),
    "exp_quadratic": (
        _theorem_source(_XY, "show(exp(x) >= 1 + x + x**2 / 2)", "y >= 0, x >= 0"),
        (2,),
        0,
        "the power is not shown to be nonnegative",
    ),
    "exp_midpoint": (
        _theorem_source(_XY, "show((exp(x) + exp(y)) / 2 >= exp((x + y) / 2))"),
        (1,),
        2,
        "the third power is not the midpoint",
    ),
    "log_enclosure": (
        _theorem_source("", "show(exact_log(2) > 69 / 100)"),
        (3,),
        "7/10",
        "the series does not verify this log endpoint",
    ),
    "pi_positive": (
        _theorem_source(_X, "show(pi_angle + x > 0)", "x >= 0"),
        (1,),
        0,
        "only for an atom of the kind pi",
    ),
    "pi_between": (
        _theorem_source("", "show(4 - pi_angle > 0)"),
        (2,),
        "above",
        "a bound on pi is lower or upper",
    ),
    "complex_gamma_value": (
        _theorem_source(
            "y = unknown('y')\ng, h = complex_gamma(1, y)\n",
            "show(g**2 + h**2 >= 0)",
        ),
        (2,),
        [],
        "missing complex Gamma conditions",
    ),
    "complex_gamma_equation": (
        _theorem_source(
            "y = unknown('y')\n"
            "g, h = complex_gamma(1, y)\n"
            "a, b = gamma_integral(1, y, 0, 1, abel=True)\n",
            "show(b == -g * exp(y*pi_angle/2))",
        ),
        (2,),
        9,
        "no such Gamma integral equation",
    ),
    "gamma_positive": (
        _theorem_source(_X, "show(gamma(x) > 0)", "x > 0"),
        (1,),
        0,
        "only for an atom of the kind gamma",
    ),
    "gamma_prime_sign": (
        _theorem_source(_X, "show(change(gamma(x), [(x, 1)]) > 0)", "x >= 2"),
        (3,),
        False,
        "wrong gamma argument range",
    ),
    "log_bound": (
        _theorem_source(_X, "show(log(x) <= x - 1)", "x > 0"),
        (1,),
        0,
        "only for an atom of the kind log",
    ),
    "box_bound": (
        _BOX_ROOT + "@theorem\ndef it():\n    return show(s < 11/10)\n",
        (2,),
        "upper",
        "expected a box coordinate and a side",
    ),
    "box_equation": (
        _BOX_ROOT + "@theorem\ndef it():\n    return show(r * s == 2)\n",
        (2,),
        5,
        "no such box equation",
    ),
    "at_point": (
        _EVERYWHERE,
        (3,),
        [[["2", []]]],
        "a premise at that point needs a jet that is not an atom here",
    ),
    "differentiated": (
        _DIFFERENTIATED,
        (3,),
        [],
        "an equation is differentiated by points of its premise",
    ),
}


def _step_locations(record: Any, kind: str) -> Iterator[tuple[list[Any], int]]:
    """Find steps even inside interval proofs or induction records."""
    if isinstance(record, dict):
        for value in record.values():
            yield from _step_locations(value, kind)
    elif isinstance(record, list):
        for index, value in enumerate(record):
            if isinstance(value, list) and value and value[0] == kind:
                yield record, index
            else:
                yield from _step_locations(value, kind)


@pytest.mark.parametrize("kind", _WRITER_STEPS)
def test_refuses_a_forged_writer_proof_step(kind: str) -> None:
    source, path, replacement, expected = _WRITER_STEPS[kind]
    data = _written(source)
    location = next(_step_locations(data["statements"], kind), None)
    assert location is not None, f"the writer did not emit {kind!r}"
    proof, index = location
    for operand in path:
        proof, index = proof[index], operand

    assert proof[index] != replacement
    if path:
        proof[index] = replacement
    else:
        del proof[index]

    [problem] = certificates.check(data).problems
    assert expected in problem


# These two steps have no writer. Replay a valid handwritten certificate before mutating it.
_A = [["1", [[0, 1]]]]
_K = [["1", [[1, 1]]]]
_AK = [["1", [[0, 1], [1, 1]]]]
_CHECKER_STEPS: dict[str, tuple[dict[str, Any], int, Any, str]] = {
    "floor": (
        {
            "atoms": [{"name": "x"}, {"floor": _A}],
            "always": [[">=", [*_A, ["-1", [[1, 1]]]]]],
            "proofs": [[["floor", 1, "below"]]],
        },
        2,
        "above",
        "a proof shows something else",
    ),
    "multiple": (
        {
            "atoms": [{"whole": "a"}, {"whole": "k"}],
            "given": [[">", _A], [">", _AK]],
            "witness": [[0, "1"], [1, "2"]],
            "always": [[">=", [*_AK, ["-1", [[0, 1]]]]]],
            "proofs": [
                [
                    ["given", ">", _A, False],
                    ["given", ">", _AK, False],
                    ["multiple", _A, _AK, _K, 0, 1],
                ]
            ],
        },
        3,
        _A,
        "the witness does not make the multiple",
    ),
}


@pytest.mark.parametrize("kind", _CHECKER_STEPS)
def test_refuses_a_forged_checker_only_proof_step(kind: str) -> None:
    statement, operand, replacement, expected = _CHECKER_STEPS[kind]
    data = {
        "format": 2,
        "statements": [{"rule": "numbers", **copy.deepcopy(statement)}],
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
    }
    add_normalized_construction(data)
    problems = certificates.check(data).problems
    assert not problems, problems
    [(proof, index)] = _step_locations(data["statements"], kind)
    assert proof[index][operand] != replacement
    proof[index][operand] = replacement

    [problem] = certificates.check(data).problems
    assert expected in problem


def test_every_primitive_step_has_a_forgery_case() -> None:
    assert not _WRITER_STEPS.keys() & _CHECKER_STEPS.keys()
    assert _WRITER_STEPS.keys() | _CHECKER_STEPS.keys() == certificates.steps._STEPS


@pytest.mark.parametrize("field", ["each", "large"])
def test_refuses_a_changed_each_n_polynomial_construction(field: str) -> None:
    """The checker rebuilds both serialized polynomial claims of an each_n statement."""
    source = (
        "from totum import *\nG, c = unknown('G'), unknown('c')\n"
        "N = unknown('2^n', above=0)\n"
        "@theorem\ndef it():\n"
        "    if G > 0:\n"
        "        return for_each_n(N, G <= 0, each=[G * N <= c], "
        "large=[G * N - 2 * c >= 0])\n"
        "    return show(G <= 0)\n"
    )
    data = _written(source)
    [statement] = [one for one in data["statements"] if one["rule"] == "each_n"]
    [record] = [one for one in statement["construction"] if one[0] == field]
    assert not certificates.check(data).problems
    record[2][-1] = ["number", "17"]

    [problem] = certificates.check(data).problems
    assert "construction does not match the written polynomial" in problem


@pytest.mark.parametrize("rule", _MOTION_RULES)
def test_constant_rate_certificates_agree_with_exact_trajectories_and_reject_a_reversal(
    rule: str,
) -> None:
    """Solve x' = a exactly, then ask the checker about the written rate and its reverse."""
    random_ = random.Random(263)
    for _ in range(5):
        speed = Fraction(random_.randint(1, 9), random_.randint(1, 9))
        distance = Fraction(random_.randint(1, 9), random_.randint(1, 9))
        starts = distance if rule in ("lasts", "settles") else -distance
        crossing = distance / speed
        time = crossing + 1
        times = [time * i / 8 for i in range(9)]
        positions = [starts + speed * t for t in times]
        rate = f"exact({str(speed)!r})"
        motion = f"[(x, {rate})]"
        start = f"[x == exact({str(starts)!r})]"
        duration = f"exact({str(time)!r})"
        body = f"return {rule}({motion}"
        if rule == "lasts":
            body += ", always=[], never_falls=[x >= 0])"
            assert all(position >= 0 for position in positions)
        elif rule == "hits":
            body = f"return hits(x, {motion}, rising_by={rate})"
            assert starts < 0 and starts + speed * crossing == 0
        elif rule == "settles":
            body = (
                "with given(x > 0):\n"
                f"        return settles(1 / x, {motion}, at=limit, within=margin, "
                "never_below=0, throughout=[x > 0])"
            )
            values = [1 / position for position in positions]
            assert values == sorted(values, reverse=True) and values[-1] > 0
            # The same motion is inside a sampled positive margin at this later exact time.
            margin = Fraction(1, random_.randint(1, 9))
            later = time + 1 / (speed * margin)
            assert 0 < 1 / (starts + speed * later) < margin
        elif rule == "reaches":
            body += f", start={start}, goal=[x > 0], within={duration})"
            assert positions[-1] > 0
        else:
            body += f", start={start}, time={duration}, steps=8, goal=[x >= 0])"
            assert positions[-1] >= 0

        source = (
            'x = unknown("x")\nlimit = unknown("limit")\nmargin = unknown("margin", above=0)\n'
            f"@theorem\ndef it():\n    {body}\n"
        )
        data = _written(source)
        [statement] = data["statements"]
        assert statement["rule"] == rule
        [[_, [term]]] = statement["rates"]
        term[0] = str(-speed)
        assert certificates.check(data).problems


@pytest.mark.parametrize("rule", ["reaches", "encloses"])
def test_tubes_agree_with_exact_quadratic_paths(rule: str) -> None:
    """Follow x' = a + b*t and t' = 1 from several exact rational starts."""
    random_ = random.Random(290)
    for _ in range(5):
        a = Fraction(random_.randint(1, 5), random_.randint(1, 5))
        b = Fraction(random_.randint(1, 5), random_.randint(1, 5))
        initial = Fraction(random_.randint(2, 5), random_.randint(1, 5))
        exact_end = initial + a + b / 2
        # Midpoint integration of this affine rate is exact at each rational time.
        step = Fraction(1, 8)
        path = [initial]
        for index in range(8):
            path.append(path[-1] + step * (a + b * (index * step + step / 2)))
        assert path[-1] == exact_end

        def code(value: Fraction) -> str:
            return f"exact({str(value)!r})"

        rates = f"[(x, {code(a)} + {code(b)} * t), (t, 1)]"
        start = f"[x == {code(initial)}, t == 0]"
        if rule == "reaches":
            threshold = (initial + exact_end) / 2
            assert path[0] < threshold < path[-1]
            claim = f"reaches({rates}, start={start}, goal=[x >= {code(threshold)}], within=1)"
        else:
            floor = initial / 2
            assert all(point > floor for point in path)
            claim = f"encloses({rates}, start={start}, time=1, steps=8, goal=[x > {code(floor)}])"
        data = _written(
            f"x, t = unknown('x'), unknown('t')\n@theorem\ndef it():\n    return {claim}\n"
        )
        [statement] = data["statements"]
        assert statement["rule"] == rule
        [rate] = [
            rate for atom, rate in statement["rates"] if statement["atoms"][atom]["name"] == "x"
        ]
        for term in rate:
            term[0] = str(-Fraction(term[0]))
        assert certificates.check(data).problems


_COMPLEX_SPECTRUM = (
    "m = use('matrices')\n@theorem\ndef it():\n"
    "    return m.ground_energy_polynomial(((1, 0), (0, 0)), ((0, 1), (-1, 0))) == (1, -1, -1)\n"
)
_CHAIN_SPECTRUM = (
    "d = use('density_and_potential')\n@theorem\ndef it():\n"
    "    return d.hohenberg_kohn((1, 2, 1), 2)\n"
)


def _spectrum_claim(source: str) -> tuple[dict[str, Any], dict[str, Any]]:
    """A certificate accepted from the writer, and the finite spectrum record inside it."""
    data = _written(source)
    [statement] = [one for one in data["statements"] if one["rule"] == "finite_spectrum"]
    return data, statement["finite_spectrum"]


def _refusals(data: dict[str, Any]) -> list[str]:
    return certificates.check(data).problems


def test_refuses_a_wrong_polynomial_for_a_complex_hamiltonian() -> None:
    """The complex branch compares the doubled determinant with the squared polynomial."""
    data, claim = _spectrum_claim(_COMPLEX_SPECTRUM)
    assert claim["imaginary"] != []
    # (x - 1)(x + 1) = x^2 - 1 has the other roots, but it is not the polynomial of H.
    claim["polynomial"] = ["1", "0", "-1"]
    [problem] = _refusals(data)
    assert "the determinant differs" in problem


def test_refuses_an_imaginary_part_that_is_not_skew() -> None:
    """A symmetric imaginary part would make the matrix non-Hermitian."""
    data, claim = _spectrum_claim(_COMPLEX_SPECTRUM)
    claim["imaginary"] = [["0", "1"], ["1", "0"]]
    [problem] = _refusals(data)
    assert "the imaginary part is skew-symmetric" in problem


def test_refuses_a_chain_with_a_missing_filling() -> None:
    data, claim = _spectrum_claim(_CHAIN_SPECTRUM)
    del claim["fillings"][-1], claim["parents"][-1]
    [problem] = _refusals(data)
    assert "there is one entry for each filling" in problem


def test_refuses_a_chain_with_a_repeated_filling() -> None:
    """The count is right, but one filling stands in for another."""
    data, claim = _spectrum_claim(_CHAIN_SPECTRUM)
    claim["fillings"][-1] = claim["fillings"][0]
    claim["parents"][-1] = claim["parents"][0]
    [problem] = _refusals(data)
    assert "the fillings are distinct and therefore complete" in problem


@pytest.mark.parametrize("particles", [0, 4, True, "2"], ids=["none", "all", "bool", "text"])
def test_refuses_a_chain_that_is_not_partially_filled(particles: Any) -> None:
    """With no fermion or no empty site the density does not fix the potential."""
    data, claim = _spectrum_claim(_CHAIN_SPECTRUM)
    claim["particles"] = particles
    [problem] = _refusals(data)
    assert "the chain is partially filled" in problem


def _words(data: dict[str, Any]) -> str:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    [(_, shown)] = checked.theorems
    return "\n".join(line for claim in shown for line in claim)


def test_words_of_a_ground_energy_say_which_way_the_coefficients_run() -> None:
    data, _ = _spectrum_claim(_COMPLEX_SPECTRUM)
    words = _words(data)
    assert "coefficients 1, -1, -1, highest power first" in words
    assert "Hermitian Hamiltonian H = real part + i * imaginary part" in words


def test_words_of_a_density_chain_say_what_the_hamiltonian_is() -> None:
    data, _ = _spectrum_claim(_CHAIN_SPECTRUM)
    words = _words(data)
    assert "minus the hopping strength as the matrix entry of each nearest-neighbor hop" in words
    assert "a fixed real diagonal interaction" in words
    assert "the site potential times the occupations" in words


def _theorem_law_certificate() -> dict[str, Any]:
    result = check(
        dedent("""
        from totum import *

        y, nu = unknown("y"), unknown("nu")

        def positive(y, nu):
            "Both frequencies are positive."
            return y > 0, nu > 0

        def projection(y, nu):
            re, im = gamma_integral(1, y, 0, nu, abel=True)
            return re**2 + im**2

        @theorem
        def projection_is_nonnegative():
            with given(*positive(y, nu)):
                return show(projection(y, nu) >= 0)

        @law(when=positive, over=(y, nu), from_=[projection_is_nonnegative])
        def nonnegative_projection(y, nu):
            "The squared projection is nonnegative."
            return projection(y, nu) >= 0
        """),
        "projection.totum.py",
    )
    assert result.ok, result.problems
    book = Book()
    book.add_law(result.laws[-1])
    data = book.data()
    assert not certificates.check(data).problems
    return data


def test_a_law_cannot_use_an_open_theorem() -> None:
    data = _theorem_law_certificate()
    statement = data["statements"][-1]
    statement.pop("proofs")
    statement["open"] = "the projection has no proof yet"
    assert certificates.check(data).problems == ["a law premise theorem must be proved"]


def test_a_law_refuses_a_changed_theorem_statement() -> None:
    data = _theorem_law_certificate()
    data["statements"][-1]["always"][0][0] = "=="
    assert any(
        "a proof shows something else" in problem for problem in certificates.check(data).problems
    )


def test_a_law_refuses_a_gamma_atom_at_moved_arguments() -> None:
    data = _theorem_law_certificate()
    application = data["laws"][-1]["uses"][0]["proof"][-1]
    statement = data["statements"][application[1]]
    [y] = [n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "y"]
    [nu] = [n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "nu"]
    into = application[3]
    into[y] = into[nu]
    assert certificates.check(data).problems == ["it is a complex Gamma atom at other arguments"]


def test_a_law_refuses_a_theorem_with_a_different_checked_conclusion() -> None:
    data = _theorem_law_certificate()
    # Keep the theorem's proof intact and forge the conclusion claimed for its application.
    data["laws"][-1]["uses"][0]["claim"][0] = "=="
    assert certificates.check(data).problems == ["a proof shows something else"]


def test_a_law_replays_gamma_arguments_after_a_nonidentity_binding() -> None:
    result = check(
        dedent("""
        y, nu = unknown("y"), unknown("nu")

        def range_(y, nu):
            "Both inputs are positive."
            return y > 0, nu > 0

        @law(over=(y, nu), when=range_, source="test premise")
        def positive(y, nu):
            "The squared magnitude of the component is nonnegative."
            re, im = gamma_integral(1, y / nu, 0, nu, abel=True)
            return re**2 + im**2 >= 0

        @law(over=(y, nu), when=range_, from_=[(positive, (y, 2 * nu))])
        def positive_at_twice_the_frequency(y, nu):
            "The same magnitude at twice the frequency is nonnegative."
            re, im = gamma_integral(1, y / (2 * nu), 0, 2 * nu, abel=True)
            return re**2 + im**2 >= 0
        """),
        "gamma_binding.totum.py",
    )
    assert result.ok, result.problems
    book = Book()
    book.add_law(result.laws[-1])
    assert not certificates.check(book.data()).problems


def test_law_words_refuse_to_call_an_unknown_pi_when_the_angle_is_used() -> None:
    result = check(
        dedent("""
        x = unknown("x")

        @law(over=(x,), source="test premise")
        def comparison(x):
            "The input exceeds the angle pi."
            return x > pi_angle
        """),
        "angle.totum.py",
    )
    assert result.ok, result.problems
    book = Book()
    book.add_law(result.laws[-1])
    data = book.data()
    assert not certificates.check(data).problems
    data["laws"][0]["atoms"][0]["name"] = "pi"
    assert certificates.check(data).problems == ["an unknown is named pi, and so is the angle"]


def _law_over_gamma_certificate() -> dict[str, Any]:
    """A law that cites another at `y + 1`, whose own range `y > 1` is a premise only."""
    result = check(
        dedent("""
        from totum import *

        y = unknown("y")

        def positive(y):
            "The input is positive."
            return y > 0

        def large(y):
            "The input exceeds one."
            return y > 1

        def size(y):
            re, im = complex_gamma(1, y)
            return re**2 + im**2

        @law(when=large, over=(y,), source="invented premise for the forgery test")
        def small(y):
            "Invented: the size is below one above y = 1."
            return 1 - size(y) > 0

        @law(when=positive, over=(y,), from_=[(small, (y + 1,))])
        def small_shifted(y):
            "The size at y + 1 is below one."
            return 1 - size(y + 1) > 0
        """),
        "gamma_shift.totum.py",
    )
    assert result.ok, result.problems
    book = Book()
    book.add_law(result.laws[-1])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    return data


def test_a_law_cannot_reuse_a_gamma_atom_at_other_arguments_through_another_law() -> None:
    """The cited law holds only for `y > 1`, so its Gamma atom may not move from `y + 1` to `y`."""
    data = _law_over_gamma_certificate()
    gamma = [atom for atom in data["laws"][-1]["atoms"] if "gamma_re" in atom or "gamma_im" in atom]
    assert len(gamma) == 2
    for atom in gamma:
        [arguments] = atom.values()
        # The second argument is `1 + y`: put `y` there, where the cited law was never shown.
        assert arguments[1] == [["1", []], ["1", [[0, 1]]]]
        arguments[1] = [["1", [[0, 1]]]]
    assert certificates.check(data).problems == ["it is a complex Gamma atom at other arguments"]


def _two_theorem_law_certificate() -> dict[str, Any]:
    """A law that cites one theorem, with another about the same unknowns written before it."""
    result = check(
        dedent("""
        from totum import *

        y, nu = unknown("y"), unknown("nu")

        def positive(y, nu):
            "Both frequencies are positive."
            return y > 0, nu > 0

        def projection(y, nu):
            re, im = gamma_integral(1, y, 0, nu, abel=True)
            return re**2 + im**2

        @theorem
        def frequencies_add_to_something_positive():
            with given(*positive(y, nu)):
                return show(y + nu > 0)

        @theorem
        def projection_is_nonnegative():
            with given(*positive(y, nu)):
                return show(projection(y, nu) >= 0)

        @law(when=positive, over=(y, nu), from_=[projection_is_nonnegative])
        def nonnegative_projection(y, nu):
            "The squared projection is nonnegative."
            return projection(y, nu) >= 0
        """),
        "two_theorems.totum.py",
    )
    assert result.ok, result.problems
    book = Book()
    for theorem in result.theorems:
        assert book.add(theorem)
    book.add_law(result.laws[-1])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    assert [theorem["name"] for theorem in data["theorems"]] == [
        "frequencies_add_to_something_positive",
        "projection_is_nonnegative",
    ]
    return data


def test_a_law_premise_refuses_a_theorem_that_does_not_show_the_statement_cited() -> None:
    data = _two_theorem_law_certificate()
    premise = data["laws"][-1]["uses"][0]
    assert premise["theorem"] == 1
    premise["theorem"] = 0
    assert certificates.check(data).problems == ["a law premise must use its named theorem"]


def test_a_law_premise_refuses_a_proof_that_also_reads_another_statement() -> None:
    data = _two_theorem_law_certificate()
    proof = data["laws"][-1]["uses"][0]["proof"]
    *_, cited = proof
    [other] = data["theorems"][0]["shows"]
    assert other != cited[1]
    # Apply the other theorem's statement to the same unknowns just before the cited one.
    proof.insert(-1, ["use", other, 0, [cited[3][0], cited[3][1]], cited[4], []])
    assert certificates.check(data).problems == [
        "a law theorem application may use only its named statement"
    ]


def test_a_law_refuses_a_binding_that_differs_from_what_is_placed() -> None:
    result = check(
        dedent("""
        y, nu = unknown("y"), unknown("nu")

        def range_(y, nu):
            "Both inputs are positive."
            return y > 0, nu > 0

        @law(over=(y, nu), when=range_, source="test premise")
        def positive(y, nu):
            "The squared magnitude of the component is nonnegative."
            re, im = gamma_integral(1, y / nu, 0, nu, abel=True)
            return re**2 + im**2 >= 0

        @law(over=(y, nu), when=range_, from_=[(positive, (y, 2 * nu))])
        def positive_at_twice_the_frequency(y, nu):
            "The same magnitude at twice the frequency is nonnegative."
            re, im = gamma_integral(1, y / (2 * nu), 0, 2 * nu, abel=True)
            return re**2 + im**2 >= 0
        """),
        "gamma_binding_words.totum.py",
    )
    assert result.ok, result.problems
    book = Book()
    book.add_law(result.laws[-1])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems

    [application] = data["laws"][-1]["uses"]
    binding = application[1]
    assert binding[1] == [["2", [[1, 1]]]]
    # The words would say `positive(y, 3 * nu)` while the placement is still at `2 * nu`.
    binding[1] = [["3", [[1, 1]]]]
    assert certificates.check(data).problems == ["a law placement changes its stated binding"]


def _first_order_certificate(formula: str, answer: str) -> dict[str, Any]:
    """A written proof that the coefficient of `eps` in `formula` is `answer`, for `x > 0`."""
    source = dedent(
        f"""
        @theorem
        def coefficient():
            eps, x = unknown("eps"), unknown("x")
            with given(x > 0, x + eps > 0):
                return show(first_order({formula}, eps) == {answer})
        """
    )
    return _written(source)


def _first_order_row(data: dict[str, Any]) -> list[Any]:
    [row] = [
        row
        for statement in data["statements"]
        for residual in statement["residuals"]
        for row in residual
        if row[0] == "first_order"
    ]
    assert isinstance(row, list)
    return row


def _eps_atom(data: dict[str, Any]) -> dict[str, Any]:
    [statement] = data["statements"]
    return next(atom for atom in statement["atoms"] if atom.get("name") == "eps")


def _eps_polynomial(data: dict[str, Any]) -> list[Any]:
    [statement] = data["statements"]
    [eps] = [n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "eps"]
    return [["1", [[eps, 1]]]]


def test_accepts_the_unaltered_first_order_certificates_the_forgeries_start_from() -> None:
    """The unaltered certificates the forgeries start from are accepted."""
    for formula, answer in [
        ("log(x + eps)", "1/x"),
        ("1/(x + eps)", "-1/x**2"),
        ("sqrt(x + eps)", "1/(2*sqrt(x))"),
    ]:
        assert not certificates.check(_first_order_certificate(formula, answer)).problems


@pytest.mark.parametrize(
    ("formula", "answer", "key", "expected"),
    [
        ("log(x + eps)", "1/x", "log", "a first_order domain must hold at zero"),
        ("1/(x + eps)", "-1/x**2", "inverse", "a first_order denominator may be zero at zero"),
        ("sqrt(x + eps)", "1/(2*sqrt(x))", "root", "a first_order domain must hold at zero"),
    ],
    ids=["log-of-eps", "one-over-eps", "root-of-eps-at-zero"],
)
def test_refuses_a_first_order_source_whose_compound_is_undefined_at_zero(
    formula: str, answer: str, key: str, expected: str
) -> None:
    """Turn the argument into `eps` itself: the witness still claims a value at zero."""
    data = _first_order_certificate(formula, answer)
    [statement] = data["statements"]
    eps = _eps_polynomial(data)
    [by] = [n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "eps"]
    # The compound that has the axis in its argument is the one the source uses; the one
    # without it is the value the source takes at zero.
    forged = [
        (atom, kind)
        for atom in statement["atoms"]
        # The derivative of a log is the inverse of its argument, so change both together.
        for kind in ([key, "inverse"] if key == "log" else [key])
        if kind in atom and any(power[0] == by for term in atom[kind] for power in term[1])
    ]
    assert forged, "the forgery did not change the source"
    for atom, kind in forged:
        atom[kind] = eps
    problems = certificates.check(data).problems
    assert problems
    assert any(expected in problem for problem in problems), problems


@pytest.mark.parametrize(
    ("bound", "witness"),
    [
        ({"above": "0"}, "1/3"),
        ({"above": "1"}, "2"),
        ({"below": "0"}, "-1/3"),
        ({"below": "-1"}, "-2"),
    ],
)
def test_refuses_a_first_order_axis_that_does_not_have_zero_inside(
    bound: dict[str, str], witness: str
) -> None:
    """An axis bounded at zero, or on one side of it, cannot be differentiated at zero."""
    data = _first_order_certificate("log(x + eps)", "1/x")
    _eps_atom(data).update(bound)
    # Move the example point inside the new bound, so only the position of zero is wrong.
    [statement] = data["statements"]
    [by] = [n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == "eps"]
    statement["witness"] = [
        [by, witness] if n == by else [n, value] for n, value in statement["witness"]
    ]
    problems = certificates.check(data).problems
    assert any("first_order needs zero in the interior" in problem for problem in problems), (
        problems
    )


@pytest.mark.parametrize("coefficient", ["2", "-1", "0"])
def test_refuses_a_first_order_result_with_the_wrong_coefficient(coefficient: str) -> None:
    """The written coefficient must be the derivative of the source at zero."""
    data = _first_order_certificate("sqrt(x + eps)", "1/(2*sqrt(x))")
    result = _first_order_row(data)[5]
    assert result
    result[0][0] = coefficient
    if coefficient == "0":
        result.clear()
    problems = certificates.check(data).problems
    assert any(
        "the first_order result does not match at zero" in problem for problem in problems
    ), problems


def test_refuses_a_first_order_source_changed_after_its_result_was_written() -> None:
    """Scaling the source scales its coefficient, which the written result no longer is."""
    data = _first_order_certificate("sqrt(x + eps)", "1/(2*sqrt(x))")
    source = _first_order_row(data)[1]
    source[0][0] = "2"
    problems = certificates.check(data).problems
    assert any(
        "the first_order result does not match at zero" in problem for problem in problems
    ), problems


@pytest.mark.parametrize("replacement", ["field", "index", "argument", "field_and_argument"])
def test_refuses_a_forged_first_order_jet_specialization(replacement: str) -> None:
    data = _written(
        dedent("""
        @theorem
        def coefficient():
            eps, x, y = unknown("eps"), unknown("x"), unknown("y")
            F = field("F", of=[x, y], order=1)
            return show(first_order(F(x, y + eps), eps) == partial(F(x, y), y))
        """)
    )
    [statement] = data["statements"]
    atoms = statement["atoms"]
    [y] = [n for n, atom in enumerate(atoms) if atom.get("name") == "y"]
    argument = [["1", [[y, 1]]]]
    [correct] = [
        n
        for n, atom in enumerate(atoms)
        if (jet := atom.get("jet"))
        and jet["index"] == [0, 0]
        and jet["arguments"][1][1] == argument
    ]
    if replacement == "index":
        [wrong] = [
            n
            for n, atom in enumerate(atoms)
            if (jet := atom.get("jet"))
            and jet["index"] == [0, 1]
            and jet["arguments"][1][1] == argument
        ]
    else:
        forged = copy.deepcopy(atoms[correct])
        jet = forged["jet"]
        if replacement in ("field", "field_and_argument"):
            jet["name"] = "G"
        if replacement in ("argument", "field_and_argument"):
            jet["arguments"][1][1] = [["5", []]]
        wrong = len(atoms)
        atoms.append(forged)
    row = _first_order_row(data)
    [entry] = [entry for entry in row[6] if entry[1] == [["1", [[correct, 1]]]]]
    entry[1] = [["1", [[wrong, 1]]]]
    assert certificates.check(data).problems == [
        "coefficient: a first_order field application does not match at zero"
    ]
