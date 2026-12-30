"""Whole numbers and whole powers of fixed numbers in what holds at every point (ADR 123).

A premise of `everywhere` may hold a whole number N, and `p ** (2 * N)`, which is
`exp(2 N log(p))`: e to a power of fixed numbers, one number at every point and every moment.
Each premise comes with a proof that it has a value wherever it holds, `everywhere_defined`. A
field chosen in `same_for_all` may be made of whole numbers too, and its witness may have whole
powers of exact numbers, as `2 ** -N`. Each way in which a file changed by hand could make the
second checker print a false claim is refused here, with its message.
"""

import copy
import json
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates import premises, rules_methods
from totum.certificates.formulas import _unknowns
from totum.certificates.premises import _check_examples
from totum.certificates.statement_reader import _read_statement
from totum.checking.checker import check
from totum.prover.witness.book import Book

DOCS = Path(__file__).parent.parent / "docs"


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "powers.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def said(data: dict[str, Any]) -> dict[str, list[str]]:
    """What the second checker prints for each theorem, shown or resting on what is stated."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    shown = [(name, lines) for name, [lines] in checked.theorems]
    resting = [(name, lines) for name, [lines], _ in checked.resting]
    return dict([*shown, *resting])


def why(data: dict[str, Any]) -> str:
    """Why the second checker refuses a file."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def refused(program: str) -> str:
    """Why the prover refuses a program."""
    result = check("from totum import *\n" + dedent(program), "powers.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def shown(data: dict[str, Any], theorem: str) -> dict[str, Any]:
    """The statement that a theorem shows."""
    [entry] = [one for one in data["theorems"] if one["name"] == theorem]
    found: dict[str, Any] = data["statements"][entry["shows"][-1]]
    return found


def atom(statement: dict[str, Any], kind: str, name: str = "") -> int:
    """The number of the one atom of a kind, or of the one unknown or whole number of a name."""
    if kind in ("name", "whole"):
        found = [n for n, one in enumerate(statement["atoms"]) if one.get(kind) == name]
    else:
        found = [n for n, one in enumerate(statement["atoms"]) if kind in one]
    assert len(found) == 1, found
    return found[0]


def alone(number: int, scale: str = "1") -> list[Any]:
    """An atom as a polynomial in a file."""
    return [[scale, [[number, 1]]]]


def _is_term(record: Any) -> bool:
    """Whether a record of a file is a term of a formula: a number and its powers of atoms."""
    return (
        isinstance(record, list)
        and len(record) == 2
        and isinstance(record[0], str)
        and isinstance(record[1], list)
        and all(
            isinstance(pair, list) and len(pair) == 2 and all(type(n) is int for n in pair)
            for pair in record[1]
        )
    )


def renamed(record: Any, old: int, new: int) -> Any:
    """A proof or a formula with one atom in for another: in each term, and in `exp` and
    `exists`, whose first argument is an atom."""
    if _is_term(record):
        return [record[0], sorted([new if a == old else a, n] for a, n in record[1])]
    if isinstance(record, list):
        if record and record[0] in ("exp", "exists") and record[1] == old:
            return [record[0], new, *(renamed(one, old, new) for one in record[2:])]
        return [renamed(one, old, new) for one in record]
    return record


def json_atoms(record: Any) -> set[int]:
    """Every atom in the terms of a formula, or of a list of claims."""
    if _is_term(record):
        return {pair[0] for pair in record[1]}
    if isinstance(record, list):
        return {one for part in record for one in json_atoms(part)}
    return set()


def json_steps(record: Any) -> list[list[Any]]:
    """Every step of a proof, anywhere in a record."""
    if isinstance(record, list):
        if record and isinstance(record[0], str):
            return [record]
        return [step for one in record for step in json_steps(one)]
    if isinstance(record, dict):
        return [step for one in record.values() for step in json_steps(one)]
    return []


# A decay that a push F below p^N, at every point, slows: x stays below 2 p^N.
POWER = """
x, y, p = (unknown(n) for n in ("x", "y", "p"))
N = integer("N")
F = field("F", "1", of=[y], order=1)


@theorem
def decays():
    with given(p > 0):
        with everywhere([F(y) ** 2 <= p ** (2 * N)], at=[y], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * p ** (2 * N) - x**2 > 0])
"""


@pytest.fixture(scope="module")
def power() -> dict[str, Any]:
    return written(POWER)


# --- Part A: a whole number and a power of fixed numbers in a premise. ---


def test_a_premise_with_a_whole_power_of_a_fixed_number_is_shown(power: dict[str, Any]) -> None:
    """The proofs hold with N free: nothing is given of N, so they hold for N below zero too."""
    assert said(power)["decays"] == [
        "field F of (y) through order 1, defined at every point",
        "at every point y: exp(2 * N * log(p)) - F(y)**2 >= 0",
        "N is a whole number",
        "x changes at the rate -x + F(x)",
        "p, N never change",
        "given: p > 0",
        "at first: -x**2 + 4 * exp(2 * N * log(p)) > 0",
        "so, from then on: -x**2 + 4 * exp(2 * N * log(p)) > 0",
    ]
    statement = shown(power, "decays")
    log, e = atom(statement, "log"), atom(statement, "exp")
    # It has a value where it holds, from p > 0: the log of p is there, and so e to its power.
    [steps] = statement["everywhere_defined"]
    assert [step[0] for step in steps] == ["given", "sum", "sum", "exists", "exp"]
    assert steps[3][1] == log and steps[4] == ["exp", e]


# A push below C p^N, for a whole N >= 1 and 0 < p < 1, keeps the state below 2 C p. False for
# a real N = 1/2: F = C sqrt(p) meets the premise, and from x0 = 0 the motion tends to C sqrt(p),
# which is above 2 C p for p < 1/4. The search needs the steps of p^(2N) <= p^2 named.
EXAMPLE = """
x, y, C, p = (unknown(n) for n in ("x", "y", "C", "p"))
N = integer("N")
F = field("F", "1", of=[y], order=1)


@theorem
def a_push_below_a_whole_power_keeps_the_state_small():
    with given(C > 0, p > 0, 1 - p > 0, N > 0):
        with everywhere([F(y) ** 2 <= C**2 * p ** (2 * N)], at=[y], example=[(F, 0)]):
            return lasts(
                [(x, -x + F(x))],
                [4 * C**2 * p**2 - x**2 > 0],
                using=[
                    N - 1 >= 0,
                    log(p) < 0,
                    (2 * N - 2) * log(p) <= 0,
                    1 - p ** (2 * N - 2) >= 0,
                    p**2 == exp(2 * log(p)),
                    p ** (2 * N) == p ** (2 * N - 2) * p**2,
                    C**2 * p**2 - F(x) ** 2 >= 0,
                ],
            )
"""


@pytest.fixture(scope="module")
def example() -> dict[str, Any]:
    return written(EXAMPLE)


def test_a_push_below_a_whole_power_keeps_the_state_small(example: dict[str, Any]) -> None:
    assert said(example)["a_push_below_a_whole_power_keeps_the_state_small"] == [
        "field F of (y) through order 1, defined at every point",
        "at every point y: C**2 * exp(2 * N * log(p)) - F(y)**2 >= 0",
        "N is a whole number",
        "x changes at the rate -x + F(x)",
        "C, p, N never change",
        "given: C > 0 and p > 0 and -p + 1 > 0 and N > 0",
        "at first: -x**2 + 4 * C**2 * p**2 > 0",
        "so, from then on: -x**2 + 4 * C**2 * p**2 > 0",
    ]


def test_the_program_of_the_decision_is_the_example_and_prints_what_it_shows(
    example: dict[str, Any],
) -> None:
    page = (DOCS / "adr/0123-whole-numbers-in-premises.md").read_text(encoding="utf-8")
    program = page.split("```python totum\n")[1].split("```")[0]
    shown = page.split("```text\n")[1].split("```")[0]
    assert program.strip() == EXAMPLE.strip()
    assert said(example)["a_push_below_a_whole_power_keeps_the_state_small"] == shown.splitlines()


def test_refuses_the_example_for_a_number_that_need_not_be_whole(example: dict[str, Any]) -> None:
    """For a real N = 1/2 it is false, and only the step `whole` gives N - 1 >= 0 from N > 0."""
    forged = copy.deepcopy(example)
    statement = forged["statements"][0]
    statement["atoms"][atom(statement, "whole", "N")] = {"name": "N"}
    assert why(forged) == (
        "a_push_below_a_whole_power_keeps_the_state_small: that may not be a whole number"
    )


def test_the_prover_takes_a_whole_number_in_a_premise() -> None:
    data = written("""
x, y = unknown("x"), unknown("y")
n = unknown("n", whole=True)
F = field("F", "1", of=[y], order=1)

@theorem
def decays():
    with given(n > 0):
        with everywhere([F(y)**2 <= n], at=[y], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * n - x**2 > 0])
""")
    lines = said(data)["decays"]
    assert lines[1:5] == [
        "at every point y: n - F(y)**2 >= 0",
        "n is a whole number",
        "x changes at the rate -x + F(x)",
        "n never changes",
    ]
    assert shown(data, "decays")["everywhere_defined"] == [[]]


@pytest.mark.parametrize(
    ("premise", "message"),
    [
        (
            "everywhere([F(y)**2 <= exp(y)], at=[y], example=[(F, 0)])",
            "a premise with a power of a point is not taken yet: e to a power or a log in "
            "`everywhere` is of fixed numbers alone, and not '- F(y)^2 + exp(y)'",
        ),
        (
            "everywhere([F(y)**2 <= p ** F(y)], at=[y], example=[(F, 0)])",
            "a premise with e to a power or a log of a field is not taken yet, and not "
            "'- F(y)^2 + exp(F(y) log(p))'",
        ),
        (
            "everywhere([F(y)**2 <= exp(sqrt(p))], at=[y], example=[(F, 0)])",
            "e to a power or a log in `everywhere` is of fixed numbers alone, so far: not of a "
            "root, a division, a wave or another function, and not '- F(y)^2 + exp(sqrt(p))'",
        ),
        (
            "everywhere([F(y)**2 <= 1], at=[y], where=[p ** N - y > 0], example=[(F, 0)])",
            "what holds at every point is a polynomial in unknowns, whole numbers and fields, "
            "with no division, root or other function but e to a power or a log of fixed numbers "
            "in what it claims, and not '- y + exp(N log(p))'",
        ),
    ],
)
def test_the_prover_refuses_a_power_of_a_point_of_a_field_or_in_where(
    premise: str, message: str
) -> None:
    program = POWER.replace(
        "everywhere([F(y) ** 2 <= p ** (2 * N)], at=[y], example=[(F, 0)])", premise
    )
    assert refused(program) == message


# A point under e to a power is left as it is at every instance, and so is one free number.
# With `F(y) <= exp(y)` and `exp(y) - 1 <= F(y)` where y < 0, at two points x1 and x2 it would give
# F(x1) - F(x2) <= 1, and the file below prints that z, with z' = 1 - F(x1) + F(x2), never falls.
# That is false: F(y) = e^y - phi(y), with a smooth phi that is 1 far to the left and 0 near 0,
# meets both, and F(x1) - F(x2) is near 2 for x1 near 0 and x2 far to the left.
TWO_POINTS = """
x1, x2, z, y, c = (unknown(n) for n in ("x1", "x2", "z", "y", "c"))
F = field("F", "1", of=[y], order=1)


@theorem
def two_points():
    with everywhere(
        [F(y) - c <= 0, c - 1 - F(y) <= 0], at=[y], where=[-y > 0], example=[(F, c)]
    ):
        return lasts(
            [(x1, 0), (x2, 0), (z, 1 - F(x1) + F(x2))],
            [],
            never_falls=[z >= 0],
            throughout=[-x1 > 0, -x2 > 0],
        )
"""


def _shifted(steps: list[Any]) -> list[Any]:
    """The steps of a proof after one more fact at its start: each fact they cite is one on."""
    moved = []
    for step in steps:
        step = copy.deepcopy(step)
        if step[0] == "sum":
            step[3] = [
                [number, [fact + 1 for fact in facts], squares]
                for number, facts, squares in step[3]
            ]
        elif step[0] == "at_point":
            step[4] = [fact + 1 for fact in step[4]]
        moved.append(step)
    return moved


def _at_two_points() -> dict[str, Any]:
    """The file of TWO_POINTS, with e to the power y for the fixed c, and its proofs by hand."""
    data = written(TWO_POINTS)
    statement = data["statements"][0]
    y, c = atom(statement, "name", "y"), atom(statement, "name", "c")
    assert c > y
    statement["atoms"][c] = {"exp": alone(y)}
    statement["atoms"].append({"exp": []})
    zero = len(statement["atoms"]) - 1
    statement["fixed"] = []
    statement["examples"] = [["F", []]]
    statement["examples_shown"] = [
        [
            # With F := 0: e^y >= 0, and 1 - e^y >= 0 where -y > 0, as e^0 = 1 and -y = 0 - y.
            [["exp", c], ["sum", ">=", alone(c), [["1", [0], []]]]],
            [
                ["given", ">", alone(y, "-1"), False],
                ["exp", zero],
                ["exp", c],
                ["exp_zero", zero],
                ["exp_mono", zero, c, 0],
                ["sum", ">=", [["1", []], ["-1", [[c, 1]]]], [["1", [4], []], ["-1", [3], []]]],
            ],
        ]
    ]
    statement["everywhere_defined"] = [[["exp", c]]]
    [proof] = statement["proofs"]
    statement["proofs"] = [[["exp", c], *_shifted(proof)]]
    return data


def test_refuses_a_point_under_e_to_a_power_in_a_premise(monkeypatch: pytest.MonkeyPatch) -> None:
    forged = _at_two_points()
    assert why(forged) == "two_points: a premise with a power of a point is not taken yet"
    # Each proof of the file is right: without the check, the false claim is printed.
    monkeypatch.setattr(premises, "_ask_shape", lambda s, premise, steady, claimed=None: None)
    assert said(forged)["two_points"][-1] == "so, from then on: z >= 0"


_NOT_FIXED = (
    "decays: e to a power or a log in a premise is of fixed numbers alone, so far: not of a root, "
    "a division, a wave or another function"
)


@pytest.mark.parametrize(
    ("inside", "message"),
    [
        # e to N times the log of F(0): no formula is put in for that jet, by an example or at a
        # point, so the example proof would be about another number.
        ("log of F(0)", "decays: a premise with e to a power or a log of a field is not taken yet"),
        (
            "log of F(y)^2 + 1",
            "decays: a premise with e to a power or a log of a field is not taken yet",
        ),
        ("root", _NOT_FIXED),
        ("inverse", _NOT_FIXED),
        ("sin", _NOT_FIXED),
        ("pi", _NOT_FIXED),
        ("x", "decays: a premise at every point is about what never changes"),
    ],
)
def test_refuses_a_power_of_what_is_not_made_of_fixed_numbers(
    power: dict[str, Any], inside: str, message: str
) -> None:
    forged = copy.deepcopy(power)
    statement = forged["statements"][0]
    atoms = statement["atoms"]
    p, x, n = (
        atom(statement, "name", "p"),
        atom(statement, "name", "x"),
        atom(statement, "whole", "N"),
    )
    at_y = next(
        n
        for n, one in enumerate(atoms)
        if "jet" in one and one["jet"]["arguments"][0][1] == alone(atom(statement, "name", "y"))
    )
    if inside == "log of F(0)":
        jet = copy.deepcopy(atoms[at_y])
        jet["jet"]["arguments"][0][1] = []
        atoms += [jet, {"log": alone(len(atoms))}]
        atoms.append({"exp": [["1", [[n, 1], [len(atoms) - 1, 1]]]]})
    elif inside == "log of F(y)^2 + 1":
        atoms.append({"log": [["1", []], ["1", [[at_y, 2]]]]})
    else:
        made = {
            "root": {"root": alone(p)},
            "inverse": {"inverse": alone(p)},
            "sin": {"sin": alone(p)},
            "pi": {"pi": []},
            "x": {"name": "x2"},
        }[inside]
        if inside == "x":
            atoms.append({"exp": alone(x)})
        else:
            atoms += [made, {"exp": alone(len(atoms))}]
    statement["everywhere"][0]["claims"][0][1].append(["1", [[len(atoms) - 1, 1]]])
    assert why(forged) == message


def test_refuses_e_to_a_power_in_where_a_premise_holds(power: dict[str, Any]) -> None:
    """`where` stays a polynomial in unknowns, whole numbers and jets, as ADR 114 asks of the set
    on which an equation is differentiated."""
    forged = copy.deepcopy(power)
    statement = forged["statements"][0]
    statement["everywhere"][0]["where"] = [[">", alone(atom(statement, "exp"))]]
    assert why(forged) == (
        "decays: where a premise holds is a polynomial in unknowns, whole numbers and fields"
    )


# A constant atom in the argument of a jet, in a claim: at a point the argument is rebuilt with the
# point's formula in, and the constant left as it is.
IN_AN_ARGUMENT = """
x, y, p = (unknown(n) for n in ("x", "y", "p"))
N = integer("N")
F = field("F", "1", of=[y], order=1)


@theorem
def decays():
    with given(p > 0):
        with everywhere([F(p**N * y) ** 2 <= 1], at=[y], example=[(F, 0)]):
            return lasts([(x, -x)], [4 - x**2 > 0])
"""


def test_a_power_of_fixed_numbers_in_the_argument_of_a_jet_is_taken() -> None:
    """The jet has a value where its argument has one, so its proof of a value shows the power's."""
    data = written(IN_AN_ARGUMENT)
    assert said(data)["decays"] == [
        "field F of (y) through order 1, defined at every point",
        "at every point y: -F(y * exp(N * log(p)))**2 + 1 >= 0",
        "N is a whole number",
        "x changes at the rate -x",
        "p, N never change",
        "given: p > 0",
        "at first: -x**2 + 4 > 0",
        "so, from then on: -x**2 + 4 > 0",
    ]
    statement = data["statements"][0]
    assert [step[0] for step in statement["everywhere_defined"][0]][-2:] == ["exists", "exp"]
    statement["everywhere_defined"] = [[]]
    assert why(data) == (
        "decays: a premise at every point may have no value where it holds: show that each of "
        "its parts has one, from what is given and where it holds"
    )


# --- That a premise has a value wherever it holds: `everywhere_defined` (check 2). ---


def test_refuses_a_premise_without_a_proof_that_it_has_a_value(power: dict[str, Any]) -> None:
    """With nothing shown of p, `exp(2 N log(p))` may have no value: at p <= 0 no field would meet
    the premise, and the statement would say nothing there, which its words do not show."""
    missing = copy.deepcopy(power)
    del missing["statements"][0]["everywhere_defined"]
    assert why(missing) == "decays: each premise needs a proof that it has a value where it holds"
    short = copy.deepcopy(power)
    short["statements"][0]["everywhere_defined"] = []
    assert why(short) == "decays: each premise needs a proof that it has a value where it holds"
    empty = copy.deepcopy(power)
    empty["statements"][0]["everywhere_defined"] = [[]]
    assert why(empty) == (
        "decays: a premise at every point may have no value where it holds: show that each of "
        "its parts has one, from what is given and where it holds"
    )


def test_refuses_a_proof_of_a_value_that_takes_for_true_what_is_not_given(
    power: dict[str, Any],
) -> None:
    """Nothing given of p: the proof may take for true only what is given and `where`."""
    forged = copy.deepcopy(power)
    statement = forged["statements"][0]
    p = atom(statement, "name", "p")
    statement["given"], statement["witness"] = [], []
    statement["construction"] = [one for one in statement["construction"] if one[0] != "given"]
    assert statement["everywhere_defined"][0][0] == ["given", ">", alone(p), False]
    assert why(forged) == "decays: a proof assumes what it may not"


def test_refuses_an_example_proof_that_gives_the_power_no_value(power: dict[str, Any]) -> None:
    """The example check asks it too, on its own: here the proof of a value is right, and the
    example proof takes e to the power without the log of p."""
    forged = copy.deepcopy(power)
    [[proof]] = forged["statements"][0]["examples_shown"]
    [exists] = [n for n, step in enumerate(proof) if step[0] == "exists"]
    del proof[exists]
    assert why(forged) == "decays: an atom is made of what may have no value"


def test_refuses_a_proof_of_a_value_that_uses_a_premise(power: dict[str, Any]) -> None:
    """It has no premise at hand: with one, it could rest on what it is to show."""
    forged = copy.deepcopy(power)
    statement = forged["statements"][0]
    x = atom(statement, "name", "x")
    statement["everywhere_defined"][0].insert(0, ["at_point", 0, 0, [alone(x)], []])
    assert why(forged) == "decays: there is no such premise at every point"


def test_refuses_a_proof_of_a_value_in_which_something_moves(power: dict[str, Any]) -> None:
    forged = copy.deepcopy(power)
    forged["statements"][0]["everywhere_defined"][0].append(["moving"])
    assert why(forged) == "decays: nothing moves here"


# Where F(y) > 0 the premise says F(y) p^N >= 0. With p > 0 given, it has a value there.
WHERE_F = """
x, y, p = (unknown(n) for n in ("x", "y", "p"))
N = integer("N")
F = field("F", "1", of=[y], order=1)


@theorem
def holds_where_it_is_above_zero():
    with given(p > 0):
        with everywhere(
            [F(y) * p**N >= 0], at=[y], where=[F(y) > 0], example=[(F, p / 2)]
        ):
            return lasts([(x, -x)], [1 - x**2 > 0])
"""


def test_refuses_a_premise_that_has_a_value_only_for_the_example() -> None:
    """With nothing given of p, the example F = p/2 gives p > 0 from `where`, as p/2 > 0, and so
    log(p) a value. Yet `where` is F(y) > 0 for every field, and of p it says nothing: the proof of
    a value has the jets as they are, and is refused, though the example proof is right."""
    data = written(WHERE_F)
    statement = data["statements"][0]
    p, y = atom(statement, "name", "p"), atom(statement, "name", "y")
    log, e = atom(statement, "log"), atom(statement, "exp")
    statement["given"], statement["witness"] = [], []
    statement["construction"] = [one for one in statement["construction"] if one[0] != "given"]
    statement["fixed"] = sorted({*statement["fixed"], p})
    where = statement["everywhere"][0]["where"][0][1]
    statement["examples_shown"] = [
        [
            [
                # With F := p/2: p/2 > 0 from `where`, so p > 0, its log, and (p/2) e^(N log p).
                ["given", ">", alone(p, "1/2"), False],
                ["sum", ">", alone(p), [["2", [0], []]]],
                ["exists", log, 1],
                ["exp", e],
                ["sum", ">=", [["1/2", [[p, 1], [e, 1]]]], [["1", [0, 3], []]]],
            ]
        ]
    ]
    statement["everywhere_defined"] = [[["given", ">", where, False]]]
    reader = _read_statement(copy.deepcopy(statement))
    # No premise is claimed, and the example proofs may take all that is given (ADR 122).
    _check_examples(reader, statement, [], {y}, open_ones=(), taken=reader.given)
    assert why(data) == (
        "holds_where_it_is_above_zero: a premise at every point may have no value where it "
        "holds: show that each of its parts has one, from what is given and where it holds"
    )


def test_a_premise_whose_where_gives_its_power_a_value_is_taken() -> None:
    """`where` with F(y) > 0 and p - F(y) > 0 gives p > 0 for every field, and so a value."""
    program = WHERE_F.replace("with given(p > 0):", "with given(p > 0):  # for `**` alone")
    data = written(program.replace("where=[F(y) > 0]", "where=[F(y) > 0, p - F(y) > 0]"))
    assert said(data)["holds_where_it_is_above_zero"][1] == (
        "at every point y with F(y) > 0 and p - F(y) > 0: F(y) * exp(N * log(p)) >= 0"
    )


# A method still to be found, with a power in its premise: its shape and the proof that it has a
# value are checked as for a shown one, by the driver's path for open statements.
STATED_METHOD = """
x, y, a = (unknown(n) for n in ("x", "y", "a"))
p = unknown("p", above=0)
N = integer("N")
F = field("F", "1", of=[y], order=1)
small = ending("it stays small", says(always=[4 * p ** (2 * N) - x**2 > 0]))


@theorem
def decays():
    with stated("a push below p^N"):
        with everywhere([F(y) ** 2 <= p ** (2 * N)], at=[y], example=[(F, 0)]):
            return tells([(x, -x + F(x))], [x == a], [small])
"""


def test_an_open_method_with_a_power_in_its_premise_shows_that_it_has_a_value() -> None:
    data = written(STATED_METHOD)
    assert said(data)["decays"][1] == "at every point y: exp(2 * N * log(p)) - F(y)**2 >= 0"
    no_value = (
        "decays: a premise at every point may have no value where it holds: show that each of its "
        "parts has one, from what is given and where it holds"
    )
    emptied = copy.deepcopy(data)
    emptied["statements"][0]["everywhere_defined"] = [[]]
    assert why(emptied) == no_value
    # Without the bound of p, nothing shows p > 0, so no proof could give log(p) a value.
    unbounded = copy.deepcopy(emptied)
    statement = unbounded["statements"][0]
    del statement["atoms"][atom(statement, "name", "p")]["above"]
    assert why(unbounded) == no_value


# --- A whole number of a premise in a method that goes by another, and in a link. ---

RISE = """
x, a, y, R = unknown("x"), unknown("a"), unknown("y"), unknown("R")
p = unknown("p", above=0)
N = integer("N")
F = field("F", "1", of=[y], order=1)
rise = [(x, p ** (2 * N) - F(x) ** 2)]
up = ending("it stays up", says(always=[x >= R]), some=[R])
SMALL = everywhere([F(y) ** 2 <= p ** (2 * N)], at=[y], example=[(F, 0)])


@theorem
def stays_up():
    with SMALL:
        return lasts(rise, always=[], never_falls=[x >= R])


near = answers(up, [stays_up], some=[(R, a)])


@theorem
def first():
    with SMALL:
        return tells(rise, [x == a], [up], near)


@theorem
def second():
    with SMALL:
        return tells(rise, [x == a], [up], goes_by(first))
"""


def test_a_method_that_goes_by_another_holds_the_whole_numbers_of_its_premise(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With N := N - 1 put in, `F(y)^2 <= p^(2N)` there is `F(y)^2 <= p^(2N - 2)` here, which
    lets F be larger for p < 1. The endings are compared by name, so `second` would print that x
    stays up for those pushes too, which is false: with p = 1/2, N = 1 and F = 1 everywhere,
    x' = 1/4 - 1 < 0. Only that N stands for itself refuses it."""
    data = written(RISE)
    assert said(data)["second"][1] == "at every point y: exp(2 * N * log(p)) - F(y)**2 >= 0"
    forged = copy.deepcopy(data)
    second = shown(forged, "second")
    n, log, e = atom(second, "whole", "N"), atom(second, "log"), atom(second, "exp")
    second["atoms"].append({"exp": [["2", [[n, 1], [log, 1]]], ["-2", [[log, 1]]]]})
    lower = len(second["atoms"]) - 1
    [premise] = second["everywhere"]
    premise["claims"] = renamed(premise["claims"], e, lower)
    second["examples_shown"] = renamed(second["examples_shown"], e, lower)
    second["everywhere_defined"] = renamed(second["everywhere_defined"], e, lower)
    node = second["method"]["tree"]
    node["into"][n] = [["1", [[n, 1]]], ["-1", []]]
    node["into"][e] = alone(lower)
    node["steps"].append(["exp", lower])
    assert why(forged) == "second: an exact number of the start stands for another one"
    # Each proof of the file is right: with the whole numbers of a premise left free, as before,
    # the false claim is printed.
    monkeypatch.setattr(rules_methods, "_unknowns_and_wholes", _unknowns)
    assert said(forged)["second"][1] == (
        "at every point y: -F(y)**2 + exp(2 * N * log(p) - 2 * log(p)) >= 0"
    )


JOINED = """
x, a, y = unknown("x"), unknown("a"), unknown("y")
p = unknown("p", above=0)
N = integer("N")
F = field("F", "1", of=[y], order=1)
rise = [(x, p ** (2 * N) - F(x) ** 2)]
SMALL = everywhere([F(y) ** 2 <= p ** (2 * N)], at=[y], example=[(F, 0)])


@theorem
def stays_up():
    with SMALL:
        return lasts(rise, always=[], never_falls=[x - a >= 0])


@theorem
def stays_up_again():
    with SMALL:
        return joined([stays_up], rise, always=[x - a >= 0], start=[x - a >= 0])
"""


@pytest.fixture(scope="module")
def linked() -> dict[str, Any]:
    return written(JOINED)


def _one_on(data: dict[str, Any], here: str) -> dict[str, Any]:
    """The link with N := N + 1, and e to the power there as `here` says: the power put in, or
    the one of the statement here, at N."""
    forged = copy.deepcopy(data)
    joined = shown(forged, "stays_up_again")
    n, log, e = atom(joined, "whole", "N"), atom(joined, "log"), atom(joined, "exp")
    [link] = joined["links"]
    link["into"][n] = [["1", [[n, 1]]], ["1", []]]
    if here == "all one on":
        # The motion here is the one there at N + 1: its rates, its premise and its claims.
        joined["atoms"][e] = {"exp": [["2", [[n, 1], [log, 1]]], ["2", [[log, 1]]]]}
    elif here == "premise at N":
        joined["atoms"].append({"exp": [["2", [[n, 1], [log, 1]]], ["2", [[log, 1]]]]})
        link["into"][e] = alone(len(joined["atoms"]) - 1)
        link["fits"].append(["exp", len(joined["atoms"]) - 1])
    return forged


def test_a_link_puts_in_a_whole_formula_for_a_whole_number(linked: dict[str, Any]) -> None:
    """N := N + 1 is a whole number for each whole N, and the premise there, put in, is the one
    here: e to the power there stands for e to the power put in."""
    forged = _one_on(linked, "all one on")
    assert said(forged)["stays_up_again"][1] == (
        "at every point y: exp(2 * N * log(p) + 2 * log(p)) - F(y)**2 >= 0"
    )


@pytest.mark.parametrize(
    ("here", "message"),
    [
        ("premise at N", "stays_up_again: a premise at every point there is not one here"),
        ("power at N", "stays_up_again: it is e to another power"),
    ],
)
def test_refuses_a_link_whose_premise_is_at_another_whole_number(
    linked: dict[str, Any], here: str, message: str
) -> None:
    assert why(_one_on(linked, here)) == message


def test_refuses_a_link_that_puts_in_a_half_for_a_whole_number(linked: dict[str, Any]) -> None:
    forged = copy.deepcopy(linked)
    joined = shown(forged, "stays_up_again")
    [link] = joined["links"]
    link["into"][atom(joined, "whole", "N")] = alone(atom(joined, "name", "x"), "1/2")
    assert why(forged) == "stays_up_again: a whole number is only for a whole number"


def test_refuses_an_event_that_moves_a_whole_number_of_a_premise() -> None:
    """A statement cannot take a better push at each event by N -> N + 1: N is fixed (ADR 108)."""
    data = written(
        POWER.replace(
            "return lasts([(x, -x + F(x))], [4 * p ** (2 * N) - x**2 > 0])",
            "return lasts([(x, -x + F(x))], [4 * p ** (2 * N) - x**2 > 0],\n"
            "                         events=[event(when=[x**2 >= 1], steps=[(x, x / 2)])])",
        )
    )
    statement = data["statements"][0]
    n = atom(statement, "whole", "N")
    [event] = statement["events"]
    event["steps"].append([n, [["1", [[n, 1]]], ["1", []]]])
    assert why(data) == "decays: only an unknown changes or is fixed by itself"


# --- Outside premises: the prover leaves e to a power alone when nothing it is made of moves. ---

# An event halves x. The claim has e to a power of fixed numbers, which the event does not change,
# so the claim after the event is the same formula with x / 2 in for x. Before this change the
# prover refused it, as it refused every e to a power in what an event puts formulas in.
HALVED = """
x, p = unknown("x"), unknown("p")
N = integer("N")


@theorem
def halved():
    with given(p > 0):
        return lasts(
            [(x, -x)],
            [4 * p ** (2 * N) - x**2 > 0],
            events=[event(when=[x**2 >= 1], steps=[(x, x / 2)])],
        )
"""


def test_an_event_keeps_a_power_of_fixed_numbers_as_it_is() -> None:
    """It is proven, with no premise at all, and the second checker accepts it again."""
    assert said(written(HALVED))["halved"] == [
        "N is a whole number",
        "x changes at the rate -x",
        "p, N never change",
        "at each event, if x**2 - 1 >= 0 just before it: x becomes (1/2) * x",
        "given: p > 0",
        "at first: -x**2 + 4 * exp(2 * N * log(p)) > 0",
        "so, from then on: -x**2 + 4 * exp(2 * N * log(p)) > 0",
    ]


def test_the_prover_refuses_an_event_that_moves_what_a_power_is_made_of() -> None:
    """e to the power x is made of x, which the event halves: it is not left as it is."""
    program = HALVED.replace("[4 * p ** (2 * N) - x**2 > 0]", "[exp(x) > 0]")
    assert refused(program) == (
        "'exp(x) > 0' may have no value after the event 'x -> 1/2 x': e to a power, or a log, "
        "cannot be put in for another name yet. Say in `always` or `throughout` why it does"
    )


# --- Part C: a whole number in the list of a chosen field, and powers of exact numbers. ---

# The mode N of a spring moves as x' = v, v' = -N^2 x: there is a field U, made of N alone, with
# U'(y) = N^2 y at every point, with which v^2/2 + U(x) never rises.
SPRINGS = """
x, v, E, q, y = (unknown(n) for n in ("x", "v", "E", "q", "y"))
N = integer("N")
U = field("U", "1", of=[q], order=2)
mode = [(x, v), (v, -(N**2) * x)]


@theorem
def each_mode_keeps_an_energy():
    return same_for_all(
        [(U, N**2 * q**2 / 2)],
        of=[N],
        show=lambda: claimed_everywhere(
            [partial(U(y), y) - N**2 * y == 0],
            at=[y],
            show=lambda: lasts(mode, [], never_falls=[E - v**2 / 2 - U(x) >= 0]),
        ),
    )
"""


def test_a_field_is_made_of_a_whole_number() -> None:
    data = written(SPRINGS)
    assert said(data)["each_mode_keeps_an_energy"] == [
        "N is a whole number",
        "N never changes",
        "there is a field U of (q) through order 2, made of N alone besides (q), defined at every "
        "point, with which at every point y: -N**2 * y + U(y) [jet q=1] == 0, and all that "
        "follows is so",
        "x changes at the rate v",
        "v changes at the rate -x * N**2",
        "E never changes",
        "at first: -(1/2) * v**2 + E - U(x) >= 0",
        "so, from then on: -(1/2) * v**2 + E - U(x) >= 0",
    ]
    forged = copy.deepcopy(data)
    statement = shown(forged, "each_mode_keeps_an_energy")
    statement["chosen_fields"][0][1] = []
    assert why(forged) == (
        "each_mode_keeps_an_energy: a witness of a field names something that is neither its "
        "coordinates nor in its list"
    )


def test_the_program_on_the_page_of_claims_prints_what_the_page_shows() -> None:
    page = (DOCS / "specs/language/claims.md").read_text(encoding="utf-8")
    section = page.split("## Fields that are known to exist")[1].split("\n## ")[0]
    program = section.split("```python totum\n")[2].split("```")[0]
    shown = section.split("```text\n")[2].split("```")[0]
    assert program.strip() == SPRINGS.strip()
    assert said(written(program))["each_mode_keeps_an_energy"] == shown.splitlines()


# A climb at the rate U'(x), for U made of N alone: U = 2^-N q, so x never falls.
HALVES = """
x, a, q = unknown("x"), unknown("a"), unknown("q")
N = integer("N")
U = field("U", "1", of=[q], order=2)


@theorem
def it_climbs_by_a_power_of_a_half():
    return same_for_all(
        [(U, 2 ** (-N) * q)],
        of=[N],
        show=lambda: lasts([(x, partial(U(x), x))], [], never_falls=[x - a >= 0]),
    )
"""


@pytest.fixture(scope="module")
def halves() -> dict[str, Any]:
    return written(HALVES)


def test_a_witness_has_a_whole_power_of_an_exact_number(halves: dict[str, Any]) -> None:
    """For each whole N, 2^-N is a fraction, so the witness is a polynomial in q with exact
    coefficients. Its premise U(y) == 2^-N y is differentiated, as `where` is empty."""
    assert said(halves)["it_climbs_by_a_power_of_a_half"][2] == (
        "there is a field U of (q) through order 2, made of N alone besides (q), defined at every "
        "point, with which all that follows is so"
    )
    statement = shown(halves, "it_climbs_by_a_power_of_a_half")
    assert any(step[0] == "differentiated" for step in json_steps(statement["inner"]["proofs"]))
    [[_, place]] = statement["field_choice"]
    assert [step[0] for step in statement["inner"]["everywhere_defined"][place]] == [
        "sum",
        "exists",
        "exp",
    ]


_POWER_OF_EXACT = (
    "it_climbs_by_a_power_of_a_half: a power in a witness of a field is of exact numbers above "
    "zero, to whole powers made of whole numbers of its list, as 2 ** -N, so far"
)


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ("N not in the list", _POWER_OF_EXACT),
        ("N/2 log 2", _POWER_OF_EXACT),
        ("1 + N log 2", _POWER_OF_EXACT),
        ("N log(2)^2", _POWER_OF_EXACT),
        ("N log(-2)", _POWER_OF_EXACT),
        ("N log q", _POWER_OF_EXACT),
        ("e inside", _POWER_OF_EXACT),
        (
            "a log alone",
            (
                "it_climbs_by_a_power_of_a_half: a witness of a field is a polynomial in its "
                "coordinates and its list alone, so far: not a division, a root, a field, or "
                "another function"
            ),
        ),
    ],
)
def test_refuses_a_witness_with_another_power(
    halves: dict[str, Any], change: str, message: str
) -> None:
    """Each is e times a power, a root, or a power of what may be zero or below: no fraction for
    each whole N, or no value at all, so the witness would not be a field with exact
    coefficients made of its list alone."""
    forged = copy.deepcopy(halves)
    statement = shown(forged, "it_climbs_by_a_power_of_a_half")
    atoms = statement["atoms"]
    n, log, e = atom(statement, "whole", "N"), atom(statement, "log"), atom(statement, "exp")
    q = next(axis for axis, _ in next(one for one in atoms if "jet" in one)["jet"]["coordinates"])
    if change == "N not in the list":
        statement["chosen_fields"][0][1] = []
    elif change == "N/2 log 2":
        atoms[e] = {"exp": [["-1/2", [[n, 1], [log, 1]]]]}
    elif change == "1 + N log 2":
        atoms[e] = {"exp": [["1", []], ["-1", [[n, 1], [log, 1]]]]}
    elif change == "N log(2)^2":
        atoms[e] = {"exp": [["-1", [[n, 1], [log, 2]]]]}
    elif change == "N log(-2)":
        atoms[log] = {"log": [["-2", []]]}
    elif change == "N log q":
        assert q < log
        atoms[log] = {"log": alone(q)}
    elif change == "e inside":
        atoms.append({"exp": [["1", [[log, 1], [e, 1]]]]})
        [[witness, _]] = statement["field_choice"]
        statement["field_choice"][0][0] = renamed(witness, e, len(atoms) - 1)
    elif change == "a log alone":
        [[witness, _]] = statement["field_choice"]
        statement["field_choice"][0][0] = renamed(witness, e, log)
    assert why(forged) == message


# A pull of x by U(x) - 2^N x, with U chosen of N alone: with U = 2^N q, x never moves. A file
# with c^N for 2^N, c a fixed number above zero, would say that there is one U for every c, made
# of N alone, and that is false: x' = U(x) - c^N x is 0 for every c only if U(q) = c^N q.
PULLED = """
x, a, q, c = unknown("x"), unknown("a"), unknown("q"), unknown("c")
N = integer("N")
U = field("U", "1", of=[q], order=2)


@theorem
def it_never_moves():
    with given(c > 0):
        return same_for_all(
            [(U, 2**N * q)],
            of=[N],
            show=lambda: lasts([(x, U(x) - 2**N * x)], [], never_falls=[x - a >= 0, a - x >= 0]),
        )
"""


@pytest.mark.parametrize("listed", [False, True])
def test_refuses_a_witness_with_a_power_of_an_unknown(listed: bool) -> None:
    """A log of c has no value where c <= 0, and c^N is made of c, in the list or not."""
    data = written(PULLED)
    statement = shown(data, "it_never_moves")
    atoms = statement["atoms"]
    n, c, e = atom(statement, "whole", "N"), atom(statement, "name", "c"), atom(statement, "exp")
    atoms += [{"log": alone(c)}, {"exp": [["1", [[n, 1], [len(atoms), 1]]]]}]
    statement["field_choice"] = renamed(statement["field_choice"], e, len(atoms) - 1)
    statement["inner"]["rates"] = renamed(statement["inner"]["rates"], e, len(atoms) - 1)
    if listed:
        statement["chosen_fields"][0][1].append(c)
    assert why(data) == (
        "it_never_moves: a power in a witness of a field is of exact numbers above zero, to whole "
        "powers made of whole numbers of its list, as 2 ** -N, so far"
    )


def test_the_prover_refuses_a_witness_with_a_power_of_an_unknown() -> None:
    program = HALVES.replace("2 ** (-N) * q", "a**N * q").replace("of=[N]", "of=[N, a]")
    program = program.replace(
        "    return same_for_all(", "    with given(a > 0):\n        return same_for_all("
    )
    assert refused(program) == (
        "a power in the witness of field U is of exact numbers above zero, to whole powers made "
        "of whole numbers of its list, as 2 ** -N, so far, and not 'q exp(N log(a))'"
    )


# --- What is claimed of what is chosen: a number in it is a plain factor (ADR 110). ---

# For each whole N there are a number C and a field S of (q), made of N and p alone, with which
# S(y)^2 <= C^2 p^(2N) at every point, and x' = -x + S(x) stays small. Stated, not shown.
STATED = """
x, y, q, C, a = (unknown(n) for n in ("x", "y", "q", "C", "a"))
p = unknown("p", above=0)
N = integer("N")
S = field("S", "1", of=[q], order=1)
small = ending("it stays small", says(always=[4 * C**2 * p ** (2 * N) - x**2 > 0]))


@theorem
def a_change_with_a_small_error():
    with stated("for each N a change with an error below C p^N"):
        return same_for_all(
            [C, S],
            of=[(C, [N, p]), (S, [N, p])],
            show=lambda: claimed_everywhere(
                [S(y) ** 2 - C**2 * p ** (2 * N) <= 0],
                at=[y],
                show=lambda: tells([(x, -x + S(x))], [x == a], [small]),
            ),
        )
"""


@pytest.fixture(scope="module")
def stated_change() -> dict[str, Any]:
    return written(STATED)


def test_a_power_is_claimed_of_a_chosen_field_in_what_is_stated(
    stated_change: dict[str, Any],
) -> None:
    lines = said(stated_change)["a_change_with_a_small_error"]
    assert lines[:4] == [
        "N is a whole number",
        "p, N are exact numbers, fractions such as 3/7, and never change",
        "given: p > 0",
        "there are a number C, made of p, N alone, and a field S of (q) through order 1, made of "
        "p, N alone besides (q), defined at every point, with which at every point y: C**2 * "
        "exp(2 * N * log(p)) - S(y)**2 >= 0, and all that follows is so",
    ]


def test_refuses_a_claimed_premise_of_what_is_stated_with_no_value(
    stated_change: dict[str, Any],
) -> None:
    """It is the only check of what is claimed there: nothing of p gives log(p) a value."""
    forged = copy.deepcopy(stated_change)
    statement = forged["statements"][0]
    del statement["atoms"][atom(statement, "name", "p")]["above"]
    statement["inner"]["everywhere_defined"] = [[]]
    assert why(forged) == (
        "a_change_with_a_small_error: a premise at every point may have no value where it holds: "
        "show that each of its parts has one, from what is given and where it holds"
    )


_PLAIN_FACTOR = (
    "what is claimed of the numbers has one inside a root, a division, or another atom, so far: "
    "write each as a plain factor"
)


@pytest.mark.parametrize("inside", ["power", "jet"])
def test_refuses_a_chosen_number_inside_an_atom_of_what_is_claimed_at_every_point(
    stated_change: dict[str, Any], inside: str
) -> None:
    """A number is put in for by its formula at the top only. Inside e to a power, as
    `exp(2 N log(C))`, or in the argument of a jet under e to a power, it would be left out."""
    forged = copy.deepcopy(stated_change)
    statement = forged["statements"][0]
    atoms = statement["atoms"]
    c, n, y = (
        atom(statement, "name", "C"),
        atom(statement, "whole", "N"),
        atom(statement, "name", "y"),
    )
    [premise] = statement["inner"]["everywhere"]
    at_y = next(
        n
        for n, one in enumerate(atoms)
        if "jet" in one and one["jet"]["arguments"][0][1] == alone(y)
    )
    if inside == "power":
        atoms += [{"log": alone(c)}, {"exp": [["2", [[n, 1], [len(atoms), 1]]]]}]
        premise["claims"] = [[">=", [["1", [[len(atoms) - 1, 1]]], ["-1", [[at_y, 2]]]]]]
    else:
        atoms.append({"exp": alone(c)})
        jet = copy.deepcopy(atoms[at_y])
        jet["jet"]["arguments"][0][1] = [["1", [[y, 1], [len(atoms) - 1, 1]]]]
        atoms.append(jet)
        premise["claims"] = renamed(premise["claims"], at_y, len(atoms) - 1)
    assert why(forged) == f"a_change_with_a_small_error: {_PLAIN_FACTOR}"


SPRING_OF_ITS_OWN = """
x, v, E, q, y, C = (unknown(n) for n in ("x", "v", "E", "q", "y", "C"))
N = integer("N")
U = field("U", "1", of=[q], order=2)
mode = [(x, v), (v, -C * x)]


@theorem
def each_mode_keeps_an_energy_of_its_own():
    return same_for_all(
        [(C, N**2), (U, N**2 * q**2 / 2)],
        of=[(C, [N]), (U, [N])],
        show=lambda: claimed_everywhere(
            [partial(U(y), y) - C * y == 0],
            at=[y],
            show=lambda: lasts(mode, [], never_falls=[E - v**2 / 2 - U(x) >= 0]),
        ),
    )
"""


def test_refuses_a_chosen_number_inside_a_power_of_what_is_claimed_and_shown() -> None:
    data = written(SPRING_OF_ITS_OWN)
    assert said(data)["each_mode_keeps_an_energy_of_its_own"][2] == (
        "there are a number C, made of N alone, and a field U of (q) through order 2, made of N "
        "alone besides (q), defined at every point, with which at every point y: -C * y + U(y) "
        "[jet q=1] == 0, and all that follows is so"
    )
    statement = shown(data, "each_mode_keeps_an_energy_of_its_own")
    atoms, c = statement["atoms"], atom(statement, "name", "C")
    atoms += [{"log": [["2", []]]}, {"exp": [["1", [[c, 1], [len(atoms), 1]]]]}]
    [premise] = [one for one in statement["inner"]["everywhere"] if c in json_atoms(one["claims"])]
    premise["claims"] = renamed(premise["claims"], c, len(atoms) - 1)
    assert why(data) == f"each_mode_keeps_an_energy_of_its_own: {_PLAIN_FACTOR}"


def test_the_prover_refuses_a_chosen_number_inside_a_power_of_what_is_claimed() -> None:
    program = (
        STATED.replace("[S(y) ** 2 - C**2 * p ** (2 * N) <= 0]", "[S(y) ** 2 - C ** (2 * N) <= 0]")
        .replace('"C", "a"', '"a"')
        .replace("x, y, q, C, a =", 'C = unknown("C", above=0)\nx, y, q, a =')
    )
    assert refused(program) == (
        "what is claimed at every point has a number that `same_for_all` chooses inside log(C), "
        "so far: write each as a plain factor"
    )


# --- With premises around numbers alone and in `goes` (ADR 122): what the two say together. ---

# q = 4 P - C x^2, with P = p^(2N) > 0 and C = k^2: q' + k q = k (k x - F)^2 + k (4 P - F^2) > 0.
NUMBERS_AROUND_A_POWER = """
x, k, C, y = (unknown(n) for n in ("x", "k", "C", "y"))
p = unknown("p", above=0)
N = integer("N")
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y)**2 <= p ** (2 * N)], at=[y], example=[(F, 0)])


@theorem
def one_band_for_every_push_below_a_whole_power():
    with given(k > 0, p > 0, C > 0), SMALL:
        return same_for_all([(C, k**2)], of=[k], show=lambda: lasts(
            [(x, -k * x + F(x))], [4 * p ** (2 * N) - C * x**2 > 0]))
"""

# The decay pushed by F with F^2 <= p^(2N): each motion stays in the band, or starts far out.
GOES_WITH_A_POWER = """
x, x0, y = (unknown(n) for n in ("x", "x0", "y"))
p = unknown("p", above=0)
N = integer("N")
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y) ** 2 <= p ** (2 * N)], at=[y], example=[(F, 0)])
rates = [(x, -x + F(x))]
inside = ending("it stays in the band", says(always=[4 * p ** (2 * N) - x**2 > 0]))
far = ending("it starts far out", says(always=[x0**2 - 4 * p ** (2 * N) >= 0]))


@theorem
def decays():
    with given(p > 0), SMALL:
        return lasts(rates, [4 * p ** (2 * N) - x**2 > 0])


@theorem
def far_out():
    with given(p > 0), SMALL:
        return lasts(rates, [], never_falls=[x0**2 - 4 * p ** (2 * N) >= 0])


@theorem
def from_inside():
    with given(p > 0, 4 * p ** (2 * N) - x0**2 > 0), SMALL:
        return goes(rates, [x == x0], [inside], by=answers(inside, [decays]))


@theorem
def from_far():
    with given(p > 0, x0**2 - 4 * p ** (2 * N) >= 0), SMALL:
        return goes(rates, [x == x0], [far], by=answers(far, [far_out]))


@theorem
def each_pushed_decay_stays_in_the_band_or_starts_far_out():
    with given(p > 0), SMALL:
        return goes(
            rates,
            [x == x0],
            [inside, far],
            by=either_fixed(4 * p ** (2 * N) - x0**2 > 0, from_inside, from_far),
        )
"""

# A slide that never speeds up, from a start at N, beside a field U made of N alone.
FIELD_OF_N_AROUND_GOES = """
x, w, q, y = unknown("x"), unknown("w"), unknown("q"), unknown("y")
N = integer("N")
U = field("U", "1", of=[q], order=1)
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= N + 1]))


@theorem
def a_field_of_n_around_goes():
    with given(w <= 0), stated("a U for every N"):
        return same_for_all(
            [U],
            of=[N],
            show=lambda: claimed_everywhere(
                [U(y) - N * y == 0], at=[y], show=lambda: goes(slide, [x == N], [stays])
            ),
        )
"""


@pytest.fixture(scope="module")
def around_a_power() -> dict[str, Any]:
    return written(NUMBERS_AROUND_A_POWER)


@pytest.fixture(scope="module")
def goes_with_a_power() -> dict[str, Any]:
    return written(GOES_WITH_A_POWER)


def test_numbers_alone_stand_around_a_premise_with_a_whole_power(
    around_a_power: dict[str, Any],
) -> None:
    """C is made of k alone, for every push below p^(2N): the premise is taken for true inside,
    after the "there is" line, and its proof of a value rests on the bound of p, not on C's formula
    (ADR 122 and 123)."""
    name = "one_band_for_every_push_below_a_whole_power"
    assert said(around_a_power)[name] == [
        "k never changes",
        "given: k > 0",
        "there is a number C, made of k alone, with which C > 0, and all that follows is so",
        "field F of (y) through order 1, defined at every point",
        "at every point y: exp(2 * N * log(p)) - F(y)**2 >= 0",
        "N is a whole number",
        "x changes at the rate -x * k + F(x)",
        "p, N never change",
        "given: p > 0",
        "at first: -x**2 * C + 4 * exp(2 * N * log(p)) > 0",
        "so, from then on: -x**2 * C + 4 * exp(2 * N * log(p)) > 0",
    ]
    [steps] = shown(around_a_power, name)["inner"]["everywhere_defined"]
    assert [step[0] for step in steps] == ["above", "sum", "exists", "exp"]


def test_numbers_alone_still_ask_the_proof_that_a_premise_has_a_value(
    around_a_power: dict[str, Any],
) -> None:
    name = "one_band_for_every_push_below_a_whole_power"
    forged = copy.deepcopy(around_a_power)
    del shown(forged, name)["inner"]["everywhere_defined"]
    assert why(forged) == f"{name}: each premise needs a proof that it has a value where it holds"


def test_goes_splits_on_fixed_numbers_beside_a_premise_with_a_whole_power(
    goes_with_a_power: dict[str, Any],
) -> None:
    """Fields and premises in `goes` (ADR 122), with a whole power in the premise (ADR 123)."""
    assert said(goes_with_a_power)["each_pushed_decay_stays_in_the_band_or_starts_far_out"] == [
        "field F of (y) through order 1, defined at every point",
        "at every point y: exp(2 * N * log(p)) - F(y)**2 >= 0",
        "N is a whole number",
        "x changes at the rate -x + F(x)",
        "x0, p, N never change",
        "given: p > 0",
        "at first: x - x0 == 0",
        "for each motion from such a start, it goes one of these ways, which is then true of it:",
        "the way 'it stays in the band' says that all of this is so",
        "from the start on: -x**2 + 4 * exp(2 * N * log(p)) > 0",
        "the way 'it starts far out' says that all of this is so",
        "from the start on: x0**2 - 4 * exp(2 * N * log(p)) >= 0",
    ]


def test_goes_still_asks_that_its_premise_with_a_whole_power_has_a_value(
    goes_with_a_power: dict[str, Any],
) -> None:
    name = "each_pushed_decay_stays_in_the_band_or_starts_far_out"
    forged = copy.deepcopy(goes_with_a_power)
    shown(forged, name)["everywhere_defined"] = [[]]
    assert why(forged) == (
        f"{name}: a premise at every point may have no value where it holds: show that each of its "
        "parts has one, from what is given and where it holds"
    )


def test_a_field_made_of_a_whole_number_is_chosen_around_goes() -> None:
    """A field chosen around `goes` (ADR 122), made of a whole N (ADR 123): stated, it rests."""
    assert said(written(FIELD_OF_N_AROUND_GOES))["a_field_of_n_around_goes"] == [
        "N is a whole number",
        "N never changes",
        "there is a field U of (q) through order 1, made of N alone besides (q), defined at every "
        "point, with which at every point y: -N * y + U(y) == 0, and all that follows is so",
        "x changes at the rate w",
        "w never changes",
        "given: -w >= 0",
        "at first: x - N == 0",
        "for each motion from such a start, it goes one of these ways, which is then true of it:",
        "the way 'it stays behind a mark' says that all of this is so",
        "from the start on: -x + N + 1 >= 0",
    ]
