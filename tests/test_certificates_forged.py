"""Replay forged theorem certificates and compare motion claims with exact trajectories."""

import copy
import json
import random
from collections.abc import Iterator
from fractions import Fraction
from textwrap import dedent, indent
from typing import Any

import pytest

from totum import certificates
from totum.checker import check
from totum.witness import Book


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
]


_MOTION_RULES = ("lasts", "hits", "settles", "reaches", "encloses")


def test_every_statement_rule_has_a_forgery_case() -> None:
    assert {rule for rule, *_ in _STATEMENT_CASES} | {*_MOTION_RULES, "returns"} == set(
        certificates._FIELDS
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

# Source, path to the operand (empty removes the step), forged value, and replay error.
_WRITER_STEPS: dict[str, tuple[str, tuple[int, ...], Any, str]] = {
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
    "log_bound": (
        _theorem_source(_X, "show(log(x) <= x - 1)", "x > 0"),
        (1,),
        0,
        "only for an atom of the kind log",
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


# These three steps have no writer. Replay a valid handwritten certificate before mutating it.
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
    "whole": (
        {
            "atoms": [{"whole": "a"}],
            "given": [[">", _A]],
            "witness": [[0, "1"]],
            "always": [[">=", [*_A, ["-1", []]]]],
            "proofs": [[["given", ">", _A, False], ["whole", _A, 0]]],
        },
        1,
        [["1/2", [[0, 1]]]],
        "that may not be a whole number",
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
        "format": 1,
        "statements": [{"rule": "numbers", **copy.deepcopy(statement)}],
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
    }
    problems = certificates.check(data).problems
    assert not problems, problems
    [(proof, index)] = _step_locations(data["statements"], kind)
    assert proof[index][operand] != replacement
    proof[index][operand] = replacement

    [problem] = certificates.check(data).problems
    assert expected in problem


def test_every_primitive_step_has_a_forgery_case() -> None:
    assert not _WRITER_STEPS.keys() & _CHECKER_STEPS.keys()
    assert _WRITER_STEPS.keys() | _CHECKER_STEPS.keys() == certificates._STEPS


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
