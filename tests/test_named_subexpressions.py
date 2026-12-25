"""Names for formulas in the printed words: `let` (ADR 124).

`r = let("r", sqrt(x**2 + y**2))` is the formula itself to every proof and every rule. Only the
words print the name, in a line `r stands for ...` first, and wherever its formula is found. Each
way in which the words could say something else is refused here, by the second checker, in a
file that was changed by hand, and by the prover, with its message: a name over an unknown that
the words bind after its line, a name that reads as a word of the text, a name that costs too
much to read or to print, and the rest. And each statement without a name prints as before.
"""

import ast
import copy
import dataclasses
import json
import random
import re
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import ChemError, certificates
from totum.certificates.core import Polynomial, Refused
from totum.certificates.folds import _fold, _named, _put_names, _Work
from totum.certificates.polynomials import _times
from totum.certificates.printing import _formula_in_words, _Names
from totum.certificates.statement_reader import _read_statement
from totum.certificates.words import in_words
from totum.checking.checker import check
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten

# The programs are proved once, in one process, for all the tests that change their files.
pytestmark = pytest.mark.xdist_group("named_subexpressions")

Data = dict[str, Any]
CERTIFICATES = Path(certificates.__file__).parent
DOCS = Path(__file__).parent.parent / "docs"


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "names.totum.py")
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


def opened(data: Data) -> list[list[str]]:
    """The words of each open statement that a theorem rests on."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return [lines for _, _, found in checked.resting for _, _, lines in found]


def not_written(program: str) -> str:
    """Why the prover refuses to write the proofs of a program, in the second checker's words."""
    result = check("from totum import *\n" + dedent(program), "names.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    with pytest.raises(NotWritten) as refused:
        for one in result.theorems:
            book.add(one)
    return str(refused.value)


def why(data: Data) -> str:
    """Why the second checker refuses a file."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


def refused(program: str) -> str:
    """Why the prover refuses a program."""
    result = check("from totum import *\n" + dedent(program), "names.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def atom(statement: Data, name: str) -> int:
    """The number of the atom with this name in a statement of a file."""
    return next(n for n, one in enumerate(statement["atoms"]) if name in one.values())


def named(data: Data, entries: list[Any], where: int = 0) -> Data:
    """The file with these names given to one of its statements, in place of any it had."""
    changed = copy.deepcopy(data)
    changed["statements"][where]["let"] = entries
    return changed


def product(*atoms: int) -> list[Any]:
    """A formula of a file that is the product of some atoms."""
    return [["1", [[n, 1] for n in sorted(atoms)]]]


# A planet about a sun at the origin, with a pull of 1. Its eccentricity vector (A1, A2) stays put.
KEPLER = """
x, y, vx, vy, A10, A20 = (unknown(n) for n in ("x", "y", "vx", "vy", "A10", "A20"))
r = let("r", sqrt(x**2 + y**2))


@theorem
def the_eccentricity_vector_stays_put():
    with given(x**2 + y**2 > 0):
        ir = let("ir", 1 / r)
        L = let("L", x * vy - y * vx)
        A1 = let("A1", vy * L - x * ir)
        A2 = let("A2", -vx * L - y * ir)
        orbit = [(x, vx), (y, vy), (vx, -x * ir**3), (vy, -y * ir**3)]
        return lasts(
            orbit,
            [],
            never_falls=[A1 - A10 >= 0, A10 - A1 >= 0, A2 - A20 >= 0, A20 - A2 >= 0],
            throughout=[x**2 + y**2 > 0],
        )
"""

MOMENTS = "each name stands for its formula at each moment"


KEPLER_WORDS = [
    MOMENTS,
    "r stands for sqrt(x**2 + y**2)",
    "ir stands for (1 / (r))",
    "L stands for x * vy - vx * y",
    "A1 stands for -x * ir + vy * r * ir * L",
    "A2 stands for -vx * r * ir * L - y * ir",
    "x changes at the rate vx",
    "vx changes at the rate -x * ir**3",
    "y changes at the rate vy",
    "vy changes at the rate -y * ir**3",
    "A10, A20 never change",
    "at every moment: x**2 + y**2 > 0",
    "at first: -r * ir * A10 + A1 >= 0 and r * ir * A10 - A1 >= 0 and -r * ir * A20 + A2 >= 0 and "
    "r * ir * A20 - A2 >= 0",
    "so, from then on: -r * ir * A10 + A1 >= 0 and r * ir * A10 - A1 >= 0 and -r * ir * A20 + A2 "
    ">= 0 and r * ir * A20 - A2 >= 0",
]


@pytest.fixture(scope="module")
def kepler() -> Data:
    return written(KEPLER)


def test_a_planets_eccentricity_vector_prints_with_its_names(kepler: Data) -> None:
    """The roots, one over them, and the vector print as names, with a line for each first."""
    assert said(kepler)["the_eccentricity_vector_stays_put"] == KEPLER_WORDS


def test_the_same_planet_without_names_prints_each_formula_written_out(kepler: Data) -> None:
    plain = copy.deepcopy(kepler)
    del plain["statements"][0]["let"]
    [words] = said(plain).values()
    assert not any("stands for" in line for line in words)
    assert words[1] == ("vx changes at the rate -x * (1 / (sqrt(x**2 + y**2)))**3")


def test_a_statement_with_names_is_read_as_the_same_without_them(kepler: Data) -> None:
    """Every field that a rule reads is the same: only the names differ."""
    statement = kepler["statements"][0]
    plain = {key: value for key, value in statement.items() if key != "let"}
    one, other = _read_statement(statement), _read_statement(plain)
    assert one.lets and not other.lets
    for field in dataclasses.fields(one):
        if field.name != "lets":
            assert getattr(one, field.name) == getattr(other, field.name), field.name


def test_the_names_are_in_the_file_each_with_its_formula_in_atoms(kepler: Data) -> None:
    """The prover writes each formula out in atoms. The second checker also takes an earlier
    name as a factor, which a file written by hand may use."""
    statement = kepler["statements"][0]
    names = [name for name, _ in statement["let"]]
    assert names == ["r", "ir", "L", "A1", "A2"]
    factors = [factor[0] for _, formula in statement["let"] for _, of in formula for factor in of]
    assert all(type(factor) is int for factor in factors)
    x, y = atom(statement, "x"), atom(statement, "y")
    written_by_hand = named(kepler, [["S", product(x, y)], ["T", [["2", [["S", 1]]], ["1", []]]]])
    assert not certificates.check(written_by_hand).problems


# --- Names over what the words bind after their lines. ---


SLIDE = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R = unknown("N"), unknown("R")
slide = [(x, w)]
gets_away = ending("it goes past every mark", says(once=[x > N], always=[x > N], for_each=[N]))
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])


@theorem
def it_goes_one_way():
    with stated("it goes past every mark, or it stays behind one"):
        return goes(slide, [x == a], [gets_away, stays])
"""


BAND = """
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def it():
    with given(k > 0):
        return same_for_all(
            [(U, k * q**2 / 2 + q**4)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y - 4 * y**3 == 0],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts(
                    spring, [], throughout=[1 - x**2 > 0], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
"""

BY_PARTS = """
t, e, edot, e0, ea, eb, th = (unknown(n) for n in ("t", "e", "edot", "e0", "ea", "eb", "th"))
k = integer("k")
turn = whole_turn(k)
sin(th)
M1, M2 = by_parts(e - e0, sin(t), [(t, 1), (e, edot)], by=t, start=th, end=turn,
                  at_start=[(e, ea)], at_end=[(e, eb)])


@theorem
def it():
    with given(turn > th, ea == e0):
        return show(M1 == -M2)
"""

# A ball thrown up at the speed u from the height h, under a gravity of 1: how long it is up.
BALL = """
y, v, s, dy, dv = (unknown(n) for n in ("y", "v", "s", "dy", "dv"))
u1, h1, u, h = unknown("u1"), unknown("h1"), unknown("u"), unknown("h")
flight = follow(
    "flight",
    [(y, v), (v, -1), (s, 1)],
    of=[u1, h1],
    start=[(y, h1), (v, u1), (s, 0)],
    clock=s,
    until=-y >= 0,
)
falls = flight.motion
kept = [
    s >= 0,
    v - u1 + s >= 0,
    u1 - s - v >= 0,
    y - h1 - u1 * s + s**2 / 2 >= 0,
    h1 + u1 * s - s**2 / 2 - y >= 0,
]


@theorem
def it_keeps_its_speed_and_height():
    return lasts(falls, always=[], never_falls=kept)


@theorem
def where_it_lands():
    with given(u1 >= 0, h1 > 0):
        return joined(
            [it_keeps_its_speed_and_height],
            falls,
            once=[s**2 - 2 * u1 * s - 2 * h1 == 0, v - u1 + s == 0, -v > 0],
            start=flight.starts(),
            first=-y >= 0,
        )


@theorem
def it_is_down_in_time():
    late = 2 * u1 + h1 + 1
    with given(u1 >= 0, h1 > 0):
        return lasts_for(
            late,
            falls,
            clock=s,
            box=[(y, -(late**2), h1 + u1 * late), (v, u1 - late, u1)],
            always=[],
            never_falls=kept,
            at_end=[-y >= 0],
        )


T = flight.end(s)(u, h)
down = ends(flight, at=[u, h], first=where_it_lands, goes=it_is_down_in_time)


@theorem
def the_flight_time():
    with given(u >= 0, h > 0):
        return show(T**2 - 2 * u * T - 2 * h == 0, using=[down])
"""


# The odd numbers add up to a square, and the last term of a sum over indices splits off it.
ODD = """
n = unknown("n")


@theorem
def it():
    def invariant(i):
        return [i.sum(2 * i.position + 1) == n**2]

    return indexed(n, invariant)
"""

SPLIT = """
n = unknown("n")


@theorem
def it():
    def invariant(i):
        x = i.family("x")
        return [i.sum(x**2 + x, through=True) == i.sum(x**2 + x) + x**2 + x]

    return indexed(n, invariant)
"""

# Lane and Emden's equation for n = 1, from its regular singular point (see test_emerges.py).
EMERGES = """
x, th, u, eps = unknown("x"), unknown("th"), unknown("u"), unknown("eps")
SERIES = [(th, 1 - x**2 / 6 + x**4 / 120), (u, -exact("1/3") + x**2 / 30)]


@theorem
def it():
    with given(x > 0):
        rates = [(x, 1), (th, x * u), (u, -(th + 3 * u) / x)]
        return emerges(
            rates,
            clock=x,
            series=SERIES,
            until=exact("0.5"),
            remainders=[(th, eps)],
            goal=[th > exact("0.95885"), th < exact("0.95886"), eps > -exact("0.00001")],
        )
"""


# A pendulum of length L, and how its swing changes as L is moved, in its rates and its start.
MOVED = """
q, w, a, b, t = unknown("q"), unknown("w"), unknown("a"), unknown("b"), unknown("t")
L, g, q0 = unknown("L", above=0), unknown("g", above=0), unknown("q0")
swing = tangent([(q, w), (w, -(g / L) * sin(q)), (t, 1)], along=[(q, a), (w, b)], moving=L)


@theorem
def in_its_length():
    return joined([], swing, always=[a**2 + b**2 >= 0], start=[q == q0, w == 0, t == 0])
"""

BINDERS = {
    "an integral": (
        """
        @theorem
        def it():
            u, c = unknown("u"), unknown("c")
            with given(c > 0):
                area = integral(c * u**2 / 2, [(u, 1)], by=u, start=0, end=3)
                return show(area == 9 * c / 2)
        """,
        "u",
        "c",
    ),
    "a number that an ending says there is": (SLIDE, "R", "x"),
    "a number that an ending is said for each of": (SLIDE, "N", "x"),
    "a number the same for all": (
        """
        x, B = unknown("x"), unknown("B", above=1)

        @theorem
        def it():
            return same_for_all([(B, 2)], of=[], show=lambda: show(B * x**2 + 1 > x**2))
        """,
        "B",
        "x",
    ),
    "the point of a premise": (
        BAND,
        "y",
        "x",
    ),
    "a root": (
        """
        u, r = unknown("u"), unknown("r")

        @theorem
        def it():
            return root_between(u**3 + u - 2, by=u, start=0, end=2, rising_by=1, at=r)
        """,
        "r",
        "u",
    ),
    "the value of there_is_by": (
        """
        x, y = unknown("x"), unknown("y")

        @theorem(example=[x == 1])
        def it():
            with given(x > 0):
                return there_is(y > 0, witness=[(y, x)])
        """,
        "y",
        "x",
    ),
    "what each step has anew": (
        """
        x, y = unknown("x"), unknown("y")

        @theorem
        def it():
            return repeats(
                [(x, x / 2 + y)], [(x, 0)], keeps=[x <= 1], each=[2 * y <= 1], new=[y]
            )
        """,
        "y",
        "x",
    ),
    "what grows for each n": (
        """
        G, c = unknown("G"), unknown("c")
        N = unknown("n2", above=0)

        @theorem
        def it():
            if G > 0:
                return for_each_n(N, G <= 0, each=[G * N <= c], large=[G * N - 2 * c >= 0])
            return show(G <= 0)
        """,
        "n2",
        "G",
    ),
    "what changes along an integral by parts": (BY_PARTS, "e", "th"),
    "the rate along an integral by parts": (BY_PARTS, "edot", "th"),
    "a coordinate of a field": (BAND, "q", "x"),
    "the position of a sum over indices": (ODD, "n", "sum 1"),
    "a family value of a sum over indices": (SPLIT, "x at index", "sum 1"),
    "the clock of emerges": (EMERGES, "x", "eps"),
    "an unknown of a motion that defines numbers": (BALL, "y", "u"),
    "an argument of a motion that defines numbers": (BALL, "u1", "u"),
    "a number that derivatives in the start move": (MOVED, "L", "g"),
}


@pytest.fixture(scope="module")
def binders() -> dict[str, Data]:
    programs = {program for program, _, _ in BINDERS.values()}
    found = {program: written(program) for program in programs}
    return {kind: found[program] for kind, (program, _, _) in BINDERS.items()}


@pytest.mark.parametrize("kind", list(BINDERS))
def test_a_name_over_what_the_words_bind_later_is_refused(
    binders: dict[str, Data], kind: str
) -> None:
    """`A stands for ...` comes first: a reader could take A for a number fixed there."""
    data = binders[kind]
    _, bound, partner = BINDERS[kind]
    where = next(
        n
        for n, one in reversed(list(enumerate(data["statements"])))
        if any(bound in atom.values() for atom in one["atoms"])
    )
    statement = data["statements"][where]
    entries = [["A", product(atom(statement, bound), atom(statement, partner))]]
    assert why(named(data, entries, where)) == (
        f"the name 'A' stands for a formula of {bound}, which the words bind after its line; "
        "write it out where it is bound"
    )


def test_a_name_over_an_integral_parameter_inside_a_root_is_refused(
    binders: dict[str, Data],
) -> None:
    """At any depth: sqrt(u^2 + c^2) reaches u, the parameter, inside its root."""
    data = binders["an integral"]
    statement = data["statements"][0]
    u, c = atom(statement, "u"), atom(statement, "c")
    roots = [n for n, one in enumerate(statement["atoms"]) if "root" in one]
    statement = copy.deepcopy(statement)
    statement["atoms"].append({"root": [["1", [[u, 2]]], ["1", [[c, 2]]]]})
    data = copy.deepcopy(data)
    data["statements"][0] = statement
    entries = [["R", product(len(statement["atoms"]) - 1)]]
    assert not roots
    assert "stands for a formula of u, which the words bind" in why(named(data, entries))


def test_a_name_of_a_whole_integral_is_taken(binders: dict[str, Data]) -> None:
    """Its parameter is bound inside it, so the name binds nothing that comes after."""
    data = binders["an integral"]
    statement = data["statements"][0]
    [integral] = [n for n, one in enumerate(statement["atoms"]) if "integral" in one]
    changed = named(data, [["I", product(integral)]])
    [words] = said(changed).values()
    assert words[0].startswith("I stands for integral(")
    assert "I" in words[-1].split()


def test_a_name_over_a_field_that_same_for_all_says_there_is_is_refused(
    binders: dict[str, Data],
) -> None:
    data = binders["the point of a premise"]
    statement = data["statements"][0]
    x = atom(statement, "x")
    [jet] = [
        n
        for n, one in enumerate(statement["atoms"])
        if "jet" in one
        and not any(one["jet"]["index"])
        and any(f[0] == x for _, of in one["jet"]["arguments"] for _, fs in of for f in fs)
    ]
    assert why(named(data, [["W", product(jet, x)]])) == (
        "the name 'W' stands for a formula of the field U, which the words say there is after its "
        "line"
    )


def test_a_name_in_a_way_of_goes_over_a_number_it_says_there_is_is_refused_from_the_program() -> (
    None
):
    """The prover refuses it, with the second checker's message, as it prints the statement with
    the checker's words before it writes it; the checker refuses it in a file (`BINDERS`)."""
    program = SLIDE.replace(
        'stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])',
        'D = let("D", x - R)\nstays = ending("it stays behind a mark", says(always=[D <= 0]),'
        " some=[R])",
    )
    with pytest.raises(ChemError) as refusal:
        written(program)
    assert str(refusal.value) == (
        "the name 'D' stands for a formula of R, which the words bind after its line; write it "
        "out where it is bound"
    )


# A body slides back at a speed V, which a name stands for: it stays behind a mark.
BACK = """
x, w, a, R = unknown("x"), unknown("w"), unknown("a"), unknown("R")
V = let("V", w**2 + 1)
slide = [(x, -V)]
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])


@theorem
def it_stays_behind():
    return lasts(slide, always=[], never_falls=[x <= R])


@theorem
def it_goes_one_way():
    with stated("it stays behind a mark"):
        return goes(slide, [x == a], [stays])


@theorem
def it_goes_that_way():
    return goes(slide, [x == a], [stays], by=answers(stays, [it_stays_behind], some=[(R, a)]))
"""


def test_a_name_in_the_rates_of_goes_is_printed() -> None:
    [words] = opened(written(BACK))
    assert words[:3] == [MOMENTS, "V stands for w**2 + 1", "x changes at the rate -V"]


# --- What a name may be, and what it may stand for. ---


@pytest.mark.parametrize(
    ("name", "message"),
    [
        ("x", "the name 'x' is taken by an atom, a field or a motion"),
        ("pi", "the name 'pi' is a word of the printed text; choose another"),
        ("sqrt", "the name 'sqrt' is a word of the printed text; choose another"),
        ("so", "the name 'so' is a word of the printed text; choose another"),
        ("given", "the name 'given' is a word of the printed text; choose another"),
        ("stands", "the name 'stands' is a word of the printed text; choose another"),
        ("for", "the name 'for' is a word of the printed text; choose another"),
        ("n", "the name 'n' is a word of the printed text; choose another"),
        ("d", "the name 'd' is a word of the printed text; choose another"),
        ("each", "the name 'each' is a word of the printed text; choose another"),
        ("indices", "the name 'indices' is a word of the printed text; choose another"),
        *(
            (
                bad,
                "a name is one word of ASCII letters, digits and _, that begins with a letter",
            )
            for bad in ("x'", "r^2", "|v|", "#a", "a b", "2a", "_a", "", "é")
        ),
    ],
)
def test_a_name_that_could_read_as_something_else_is_refused(
    kepler: Data, name: str, message: str
) -> None:
    statement = kepler["statements"][0]
    entries = [[name, product(atom(statement, "x"), atom(statement, "y"))]]
    assert why(named(kepler, entries)) == message


def test_a_name_of_a_field_or_of_a_motion_that_defines_numbers_is_refused(
    binders: dict[str, Data],
) -> None:
    data = binders["the point of a premise"]
    statement = data["statements"][0]
    entries = [["U", product(atom(statement, "x"), atom(statement, "v"))]]
    assert why(named(data, entries)) == "the name 'U' is taken by an atom, a field or a motion"


def test_a_name_given_twice_is_refused(kepler: Data) -> None:
    statement = kepler["statements"][0]
    x, y = atom(statement, "x"), atom(statement, "y")
    entries = [["A", product(x, y)], ["A", product(x)]]
    assert why(named(kepler, entries)) == "the name 'A' is given twice"


def test_two_names_of_one_formula_are_refused(kepler: Data) -> None:
    """One name per formula, so a formula never prints two ways in one text."""
    statement = kepler["statements"][0]
    x, y = atom(statement, "x"), atom(statement, "y")
    entries = [["A", product(x, y)], ["B", [["1", [["A", 1]]]]]]
    assert why(named(kepler, entries)) == (
        "the name 'B' stands for a formula that another name stands for"
    )


def test_a_name_that_refers_to_a_later_name_is_refused(kepler: Data) -> None:
    statement = kepler["statements"][0]
    x, y = atom(statement, "x"), atom(statement, "y")
    entries = [["A", [["1", [["B", 1], [x, 1]]]]], ["B", product(x, y)]]
    assert why(named(kepler, entries)) == (
        "a name's formula has a factor that is no atom and no earlier name"
    )


@pytest.mark.parametrize(
    ("formula", "message"),
    [
        ([["3", []]], "the name 'A' stands for a number; write the number"),
        (
            "x",
            "the name 'A' stands for one unknown, or pi, which prints as one word already",
        ),
    ],
)
def test_a_name_of_a_number_or_of_one_unknown_is_refused(
    kepler: Data, formula: Any, message: str
) -> None:
    statement = kepler["statements"][0]
    if formula == "x":
        formula = product(atom(statement, "x"))
    assert why(named(kepler, [["A", formula]])) == message


def test_a_name_of_a_whole_number_or_of_pi_is_refused() -> None:
    data = written("""
        k, x = integer("k"), unknown("x")

        @theorem
        def it():
            with given(k >= 1, x > 0):
                return show(k * x + x * pi > 0)
        """)
    statement = data["statements"][0]
    whole = next(n for n, one in enumerate(statement["atoms"]) if "whole" in one)
    angle = next(n for n, one in enumerate(statement["atoms"]) if "pi" in one)
    message = "the name 'A' stands for one unknown, or pi, which prints as one word already"
    assert why(named(data, [["A", product(whole)]])) == message
    assert why(named(data, [["A", product(angle)]])) == message


def test_a_name_of_a_box_root_alone_is_refused() -> None:
    data = written("""
        x, y = unknown("x"), unknown("y")
        box = root_in([x * y - 2, x - 1], [y, x], [(19/10, 21/10), (9/10, 11/10)])
        r, s = box.coordinates

        @theorem
        def it():
            return show(r * s == 2)
        """)
    statement = data["statements"][0]
    root = next(n for n, one in enumerate(statement["atoms"]) if "box_root" in one)
    assert why(named(data, [["A", product(root)]])) == (
        "the name 'A' stands for one unknown, or pi, which prints as one word already"
    )


def test_a_name_whose_formula_grows_past_the_cap_is_refused(kepler: Data) -> None:
    """A file cannot make the reader build a huge polynomial that cancels."""
    statement = kepler["statements"][0]
    five = [atom(statement, name) for name in ("x", "y", "vx", "vy", "A10")]
    entries = [["S", [["1", [[n, 1]]] for n in five]], ["P", [["1", [["S", 40]]]]]]
    assert why(named(kepler, entries)) == (
        "a name's formula passes 20000 terms and factors when it is worked out; name smaller parts"
    )


@pytest.mark.parametrize(
    ("entries", "message"),
    [
        ("A", "names are a list of at least one name"),
        ([], "names are a list of at least one name"),
        ([["A"]], "a name is written with its formula"),
        ([["A", []]], "a name stands for a formula, and this one is empty"),
        ([["A", [["x", [[0, 1]]]]]], "a number of a name's formula is not exact"),
        ([["A", [[1.5, [[0, 1]]]]]], "a number is inexact"),
        ([["A", [["0", [[0, 1]]]]]], "a term of a name's formula is 0"),
        ([["A", [["1", [[0, 0]]]]]], "a power is not a whole number above zero"),
        ([["A", [["1", [[999, 1]]]]]], "a name's formula has an atom that is not there"),
        (
            [["A", [["1", [[0]]]]]],
            "a factor of a name's formula is an atom or a name, with its power",
        ),
    ],
)
def test_a_name_that_is_not_written_well_is_refused(
    kepler: Data, entries: Any, message: str
) -> None:
    assert why(named(kepler, entries)) == message


def test_a_shown_form_in_the_file_is_refused_as_a_field_that_nothing_reads(kepler: Data) -> None:
    """The words fold the names in themselves, from the statement alone: a file gives no form."""
    changed = copy.deepcopy(kepler)
    changed["statements"][0]["shown"] = []
    assert why(changed) == "a statement has a field that its rule does not read"


def test_names_on_the_statement_inside_same_for_all_are_refused(binders: dict[str, Data]) -> None:
    data = copy.deepcopy(binders["a number the same for all"])
    statement = data["statements"][0]
    statement["inner"]["let"] = [["A", product(atom(statement, "x"))]]
    assert why(data) == (
        "names are given to the statement around the one inside, whose words they print"
    )


def test_an_unknown_named_with_the_word_stands_is_refused_beside_names() -> None:
    """Otherwise `a stands for ...` could open a line that is no line of a name."""
    data = written("""
        x, y = unknown("a stands"), unknown("y")

        @theorem
        def it():
            with given(x > 0, y > 0):
                return show(x * y + y > 0)
        """)
    statement = data["statements"][0]
    entries = [["A", product(atom(statement, "a stands"), atom(statement, "y"))]]
    assert why(named(data, entries)) == (
        "with names, an atom's name has no word 'stands', as a line of a name opens with it"
    )


def test_a_rule_whose_words_are_made_while_it_is_checked_takes_no_name() -> None:
    data = written("""
        @theorem
        def mixed():
            x, y = unknown("x"), unknown("y")
            f = x**2 * y
            return show(partial(partial(f, x), y) == 2*x)
        """)
    statement = data["statements"][0]
    entries = [["A", product(atom(statement, "x"), atom(statement, "y"))]]
    assert why(named(data, entries)) == (
        "the rule 'partials' takes no name: its words are made while its residuals are checked"
    )


def test_a_hand_over_takes_no_name() -> None:
    first = """
        x, t = unknown("x"), unknown("t")

        @theorem
        def it_cools_to_a_half():
            return reaches(
                [(x, -x), (t, 1)],
                start=[x >= 1, x <= exact("1.1"), t == 0],
                goal=[x == exact("0.5"), t >= exact("0.69"), t <= exact("0.79")],
                within=1,
            )

        @theorem
        def it_then_cools_faster():
            return reaches(
                [(x, -2 * x), (t, 1)],
                start=[x == exact("0.5"), t >= exact("0.6"), t <= exact("0.8")],
                goal=[x == exact("0.25"), t >= exact("0.94"), t <= exact("1.15")],
                within=1,
            )

        @theorem
        def it_cools_in_two_stages():
            return handed_over(it_cools_to_a_half, it_then_cools_faster)
        """
    data = written(first)
    where = next(n for n, one in enumerate(data["statements"]) if one["rule"] == "handover")
    statement = data["statements"][where]
    entries = [["A", product(atom(statement, "x"), atom(statement, "t"))]]
    assert why(named(data, entries, where)) == (
        "the rule 'handover' takes no name: its words print the rates of each stage in that "
        "stage's own atoms"
    )


def test_a_rule_that_writes_its_own_words_takes_no_name() -> None:
    data = written("""
        @theorem
        def it():
            return optimum((3, 2), [((1, 1), 4), ((1, 0), 2), ((0, 1), 3)]) == 10
        """)
    where = next(n for n, one in enumerate(data["statements"]) if one["rule"] == "linear_program")
    entries = [["A", [["1", [[0, 1]]], ["1", []]]]]
    data["statements"][where].setdefault("atoms", [{"name": "x"}])
    if not data["statements"][where]["atoms"]:
        data["statements"][where]["atoms"] = [{"name": "x"}]
    assert why(named(data, entries, where)) == (
        "the rule 'linear_program' writes its own words, so it takes no name"
    )


def test_a_statement_that_builds_on_one_with_names_reads_its_formulas_and_prints_its_own() -> None:
    """A theorem that uses another reads the other's formulas, written out: its names are not
    read, nor printed in the words of the theorem that uses it."""
    data = written("""
        x, y = unknown("x"), unknown("y")

        @theorem
        def helper():
            s = let("s", x**2 + y**2)
            return show(s >= 0)

        @theorem
        def it():
            return show(x**2 + y**2 + 1 > 0, using=[helper])
        """)
    words = said(data)
    assert words["helper"] == ["s stands for x**2 + y**2", "so: s >= 0"]
    assert words["it"] == ["so: x**2 + y**2 + 1 > 0"]


# --- The prover. ---


@pytest.mark.parametrize(
    ("call", "message"),
    [
        ('let("x\'", x + 1)', "a name for a formula is one word of ASCII letters"),
        ('let("A", 3)', "the name 'A' stands for a number; write the number"),
        (
            'let("A", x)',
            "the name 'A' stands for one unknown, or pi, which prints as one word already",
        ),
        ('let("n", x + 1)', "the name 'n' is a word of the printed text; choose another"),
        ('let("so", x + 1)', "the name 'so' is a word of the printed text; choose another"),
        ("let(3, x + 1)", "a name for a formula is one word of ASCII letters"),
        ('let("A", "x + 1")', "a name stands for a formula of unknowns, not 'x + 1'"),
    ],
)
def test_the_prover_refuses_a_name_that_cannot_be(call: str, message: str) -> None:
    with pytest.raises(ChemError, match=re.escape(message)):
        exec(f"from totum import *\nx = unknown('x')\n{call}", {})


def test_the_prover_refuses_two_formulas_of_one_name_in_one_statement() -> None:
    """It is refused when the statement is written down, as only then are its names known."""
    with pytest.raises(ChemError, match="two formulas of one statement are named 'A'"):
        written("""
            x, y = unknown("x"), unknown("y")

            @theorem
            def it():
                A, B = let("A", x**2 + y**2), let("A", x**2 + 2 * y**2)
                return show(A * B + 1 > 0)
            """)


def test_one_formula_named_twice_alike_is_written_once() -> None:
    data = written("""
        x, y = unknown("x"), unknown("y")

        def s():
            return let("s", x**2 + y**2)

        @theorem
        def it():
            with given(x > 0):
                return show(s() * x + s() * x**2 + x > 0)
        """)
    assert [name for name, _ in data["statements"][0]["let"]] == ["s"]


def test_a_name_is_the_formula_itself_to_every_proof() -> None:
    """The file is the one without the name, but for the name: every proof and rule read that."""
    plain = written("""
        x = unknown("x")
        q = x**2 + 1

        @theorem
        def it():
            return show(q * q >= 1)
        """)
    with_name = written("""
        x = unknown("x")
        q = let("q", x**2 + 1)

        @theorem
        def it():
            return show(q * q >= 1)
        """)
    statement = with_name["statements"][0]
    assert {k: v for k, v in statement.items() if k != "let"} == plain["statements"][0]
    assert said(with_name)["it"] == ["q stands for x**2 + 1", "so: q**2 - 1 >= 0"]


# --- One statement, one text (ADR 71). ---


def test_an_open_goal_and_its_proof_print_one_text_with_names() -> None:
    """The names are taken from what the statement says, before any proof, and folded from it."""
    goal = """
        x, y, z = unknown("x"), unknown("y"), unknown("z")
        s = let("s", x**2 + y**2)

        @theorem(example=[x == 1, y == 1, z == 1])
        def it():
            with given(z > 0):
                {body}
        """
    stated = written(
        goal.format(
            body='with stated("the square"):\n' + " " * 20 + "return show(3 * s * z + 3 * z >= 0)"
        )
    )
    shown = written(goal.format(body="return show(3 * s * z + 3 * z >= 0)"))
    helped = written(
        goal.format(body="return show(3 * s * z + 3 * z >= 0, using=[x**2 + y**2 >= 0])")
    )
    [open_words] = opened(stated)
    assert open_words == said(shown)["it"] == said(helped)["it"]
    assert open_words == ["s stands for x**2 + y**2", "given: z > 0", "so: 3 * z + 3 * z * s >= 0"]


def test_a_way_of_goes_prints_one_text_open_and_shown() -> None:
    data = written(BACK)
    assert opened(data)[0] == said(data)["it_goes_that_way"]


def test_terms_with_names_and_atoms_print_in_one_order() -> None:
    """Names come after atoms, in the order of the names, whatever the program wrote first."""
    data = written("""
        x, y = unknown("x"), unknown("y")
        q = let("q", y**2 + 1)
        p = let("p", x**2 + 1)

        @theorem
        def it():
            return show(p * q * y**2 + q * p * x**2 + x**2 * y**2 + 1 > 0)
        """)
    texts = {tuple(said(data)["it"]) for _ in range(3)}
    assert texts == {
        (
            "q stands for y**2 + 1",
            "p stands for x**2 + 1",
            "so: -y**2 + y**2 * q * p + q * p**2 - p + 1 > 0",
        )
    }


def _evaluated(text: str, values: dict[str, Fraction]) -> Fraction:
    """The exact value of a formula as the words print it, at a point."""
    tree = ast.parse(text, mode="eval")

    class Exact(ast.NodeTransformer):
        def visit_Constant(self, node: ast.Constant) -> ast.AST:
            if isinstance(node.value, int):
                return ast.Call(ast.Name("Fraction", ast.Load()), [node], [])
            return node

    exact = ast.fix_missing_locations(Exact().visit(tree))
    value = eval(compile(exact, "<words>", "eval"), {"Fraction": Fraction}, dict(values))
    assert isinstance(value, Fraction)
    return value


def test_putting_each_name_back_gives_the_formula_without_names() -> None:
    """A property: printed with random names, then each name put back in brackets, a random
    formula has the value of the formula printed without names, at random points."""
    from totum.certificates.atoms import Atom
    from totum.certificates.statements import Let

    rng = random.Random(124)
    atoms = [Atom("unknown", name) for name in ("x", "y", "z", "w")]
    for _ in range(60):

        def polynomial(terms: int, degree: int) -> dict[Any, Fraction]:
            found: dict[Any, Fraction] = {}
            for _ in range(terms):
                powers = {
                    n: rng.randint(1, degree) for n in rng.sample(range(4), rng.randint(0, 3))
                }
                found[tuple(sorted(powers.items()))] = Fraction(
                    rng.randint(-5, 5) or 1, rng.randint(1, 3)
                )
            return found

        lets: list[Let] = []
        for index in range(rng.randint(1, 3)):
            expansion = polynomial(rng.randint(2, 3), 2)
            if len(expansion) > 1 and all(one.expansion != expansion for one in lets):
                lets.append(Let(f"N{index}", expansion))
        if not lets:
            continue
        from totum.certificates.polynomials import _add, _times

        formula = polynomial(rng.randint(1, 4), 2)
        for one in lets:
            formula = _add(formula, _times(one.expansion, polynomial(rng.randint(1, 2), 1)))
        naming = _Names(len(atoms), lets)
        text = _formula_in_words(atoms, formula, naming)
        plain = _formula_in_words(atoms, formula)
        lines = naming.lines(atoms)
        for line in reversed(lines):
            name, of = line.split(" stands for ")
            text = re.sub(rf"\b{name}\b", f"({of})", text)
        for _ in range(3):
            point = {one.name: Fraction(rng.randint(-9, 9), rng.randint(1, 4)) for one in atoms}
            assert _evaluated(text.replace("**", "**"), point) == _evaluated(plain, point)


def test_a_fold_is_a_function_of_the_formula_and_the_names_alone() -> None:
    """Folding a formula, with its terms in any order, gives one result: it reads nothing else."""

    s: Polynomial = {((0, 2),): Fraction(1), ((1, 2),): Fraction(1)}
    a: Polynomial = {((0, 2), (1, 1)): Fraction(3), ((1, 3),): Fraction(3), (): Fraction(1)}
    backwards: Polynomial = dict(reversed(list(a.items())))
    assert _fold(a, [_named(2, s)], _Work(10**6)) == _fold(backwards, [_named(2, s)], _Work(10**6))
    assert _fold(a, [_named(2, s)], _Work(10**6)) == {
        ((1, 1), (2, 1)): Fraction(3),
        (): Fraction(1),
    }


def test_a_form_that_is_the_formula_only_where_an_atom_has_a_value_is_never_printed(
    kepler: Data, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The words hold each form with names to be the formula exactly, as a polynomial. r**2 is
    x**2 + y**2 only where the root has a value, and could print another claim elsewhere."""
    from totum.certificates import printing
    from totum.certificates.polynomials import _add

    statement = kepler["statements"][0]
    x, y = atom(statement, "x"), atom(statement, "y")
    [root] = [n for n, one in enumerate(statement["atoms"]) if "root" in one]
    # r**2 - x**2 - y**2 is 0 wherever r has a value, and has none elsewhere.
    nothing: Polynomial = {
        ((root, 2),): Fraction(1),
        ((x, 2),): Fraction(-1),
        ((y, 2),): Fraction(-1),
    }

    def loose(a: Any, names: Any, work: Any, known: Any = None, depth: int = 0) -> Any:
        return _add(a, nothing)

    monkeypatch.setattr(printing, "_fold", loose)
    assert certificates.check(kepler).problems == [
        "the_eccentricity_vector_stays_put: a name does not stand for its formula"
    ]


# --- No other line reads as the line of a name. ---


_WORDS = ("words.py", "printing.py", "frees.py")
"""`words.py`, and `printing.py` and `frees.py`, which were split from it: every string that the
words print is in one of them."""


def _printed(path: Path) -> list[str]:
    """Every string that a module prints: not a docstring, not the message of a refusal, and not
    the names of the slots of a class. f-strings give their parts."""
    tree = ast.parse(path.read_text())
    skip: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
            skip.add(id(node.value))
        if isinstance(node, ast.Call) and getattr(node.func, "id", "") == "_ask":
            skip |= {id(sub) for arg in node.args[1:] for sub in ast.walk(arg)}
        if isinstance(node, ast.Assert) and node.msg is not None:
            skip |= {id(sub) for sub in ast.walk(node.msg)}
        if isinstance(node, ast.Assign) and any(
            getattr(target, "id", "") == "__slots__" for target in node.targets
        ):
            skip |= {id(sub) for sub in ast.walk(node.value)}
    return [
        node.value
        for node in ast.walk(tree)
        if isinstance(node, ast.Constant) and isinstance(node.value, str) and id(node) not in skip
    ]


def test_no_template_of_the_words_but_the_lines_of_names_has_the_word_stands() -> None:
    """A line of a name opens with `<name> stands for `, one word and then "stands". Every line of
    a statement that takes a name is made in `_WORDS`: the rules whose words are made elsewhere
    take none (`_NO_NAMES` and the rules that write their own words). There, "stands" is in no
    text but the line of a name and the line above the names, which opens with two words, "each
    name"; no name of an atom has it beside names, and no name is it, nor "each". So no other line
    opens as the line of a name does."""
    found = [
        text
        for name in _WORDS
        for text in _printed(CERTIFICATES / name)
        if re.search(r"\bstands\b", text)
    ]
    headers = [text for text in found if text != " stands for "]
    assert found.count(" stands for ") == 1
    assert headers and all(text.startswith("each name stands for its formula ") for text in headers)


def _template_words() -> set[str]:
    """Every word of every string that `_WORDS` print."""
    return {
        word
        for name in _WORDS
        for text in _printed(CERTIFICATES / name)
        for word in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", text)
    }


def test_every_word_that_the_lines_print_is_a_word_that_no_name_may_be() -> None:
    """A new word in a template of the words fails here until it is reserved: so no name can be
    the n of "for each n", or any other word that a line binds or prints. The "s" that makes a
    plural is glued to a word, and is no word of its own."""
    from totum.certificates.atoms import _FUNCTION_WORDS
    from totum.certificates.lets import _LINE_WORDS

    printed = _template_words() - {"s"}
    assert {"n", "d", "each", "stands", "for", "so", "given", "indices"} <= printed
    assert printed - _FUNCTION_WORDS <= _LINE_WORDS, sorted(printed - _FUNCTION_WORDS - _LINE_WORDS)


# Words that lines still to come will print: the answer of a question about a motion, a moment that
# comes after another, and the least or greatest value over a window. They are reserved before
# those lines are, so that no name in a file written before them is ever refused for being one.
COMING_WORDS = (
    "claimed",
    "comes",
    "fixed",
    "followed",
    "greatest",
    "have",
    "moments",
    "none",
    "while",
)


def test_the_words_of_lines_still_to_come_are_reserved_already() -> None:
    """A release that prints a new word would refuse a name that is that word, in a file that an
    older release took. So the words of the lines planned next are no names already."""
    from totum.certificates.lets import _LINE_WORDS

    assert set(COMING_WORDS) <= _LINE_WORDS
    assert why(named(written(KEPLER), [["while", product(0, 1)]])) == (
        "the name 'while' is a word of the printed text; choose another"
    )


def test_every_template_line_of_the_words_opens_with_no_name_and_stands() -> None:
    """Held to every line that the words print for a large set of statements: the examples of
    this file, each with and without its names."""
    from totum.certificates.lets import _LINE_WORDS

    assert {"stands", "for"} <= _LINE_WORDS
    for program in (KEPLER, BACK, SLIDE):
        data = written(program)
        for lines in [*said(data).values(), *opened(data)]:
            for line in lines:
                if re.match(r"^\S+ stands for ", line):
                    name = line.split()[0]
                    assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name)
                    assert line.split(" stands for ", 1)[0] == name


def test_the_line_of_a_theorem_cannot_be_the_line_of_a_name() -> None:
    """A theorem's name is one Python name, with no space, and its line is not indented."""
    from totum.certificates.names import _theorem_name

    assert not _theorem_name("A stands for x")
    assert _theorem_name("A")


def test_the_command_prints_the_lines_of_names_inside_the_theorem(
    kepler: Data, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    from totum.certificates.cli import main

    path = tmp_path / "proofs.json"
    path.write_text(json.dumps(kepler))
    assert main([str(path)]) == 0
    lines = capsys.readouterr().out.splitlines()
    at = lines.index("the_eccentricity_vector_stays_put")
    assert lines[at + 1 : at + 3] == [f"  {MOMENTS}", "  r stands for sqrt(x**2 + y**2)"]


# --- Where the names are not printed. ---


def test_a_law_prints_a_theorem_it_rests_on_without_its_names(tmp_path: Path) -> None:
    """Its words go beside formulas of the law's own atoms, where a name could be an unknown's."""
    from totum.checking.library import check_once

    (tmp_path / "premise.totum.py").write_text(
        dedent("""
        t = unknown("t")
        e1 = let("e1", exp(t))

        @theorem
        def exponential_is_positive():
            return show(e1 + e1**2 > 0)
        """),
        encoding="utf-8",
    )
    program = tmp_path / "derived.totum.py"
    program.write_text(
        dedent("""
        premise = use("premise")
        t = premise.t

        @law(over=(t,), from_=[premise.exponential_is_positive])
        def positive(t):
            "The exponential and its square add to more than 0."
            return exp(t) + exp(t)**2 > 0
        """),
        encoding="utf-8",
    )
    result = check_once(program)
    assert result.ok, result.problems
    book = Book()
    book.add_law(result.laws[-1])
    replayed = certificates.check(book.data())
    assert not replayed.problems
    [line] = [one for one in dict(replayed.law_words)["positive"] if "from theorem" in one]
    assert "e1" not in line and "stands for" not in line
    assert "exp(t)" in line
    assert said(book.data())["exponential_is_positive"][0] == "e1 stands for exp(t)"


# --- Binders, words, where names come from, and what they cost. ---


def test_a_name_over_the_position_of_a_sum_over_indices_is_refused_from_the_program() -> None:
    """`odd stands for 2 * n + 1` above "the sum of odd over indices from 0 up to n" would read,
    by scope, as n (2 n + 1) == n**2, which is false: so it is refused, with no hand edit. The
    prover checks the rule first, as the checker does, so it refuses to write it (ADR 129)."""
    program = ODD.replace("i.sum(2 * i.position + 1)", 'i.sum(let("odd", 2 * i.position + 1))')
    assert not_written(program) == (
        "the name 'odd' stands for a formula of n, which the words bind after its line; write it "
        "out where it is bound"
    )


def test_a_name_over_a_family_value_of_a_sum_over_indices_is_refused_from_the_program() -> None:
    words = not_written("""
        n = unknown("n")

        @theorem
        def it():
            def invariant(i):
                x = i.family("x")
                sq = let("sq", x**2 + x)
                return [i.sum(sq, through=True) == i.sum(sq) + sq]

            return indexed(n, invariant)
        """)
    assert words == (
        "the name 'sq' stands for a formula of x at index, which the words bind after its line; "
        "write it out where it is bound"
    )


def test_a_name_n_beside_for_each_n_is_refused_by_the_prover() -> None:
    assert (
        refused("""
        G, c = unknown("G"), unknown("c")
        N = unknown("n2", above=0)
        k = let("n", c**2 + 1)
        """)
        == "the name 'n' is a word of the printed text; choose another"
    )


DU = """
@theorem
def it():
    u, c = unknown("u"), unknown("c")
    k = let("{name}", c**2 + 1)
    with given(c > 0):
        area = integral(k * u, [(u, 1)], by=u, start=0, end=3)
        return show(area == 3 * k)
"""


def test_a_name_du_beside_the_du_of_an_integral_is_refused() -> None:
    """`integral(du du from 0 to 3)` would not say which du is the name: the prover refuses to
    write it, and the second checker refuses it in a file."""
    with pytest.raises(ChemError, match="the name 'du' reads as the differential of an integral"):
        written(DU.format(name="du"))
    data = written(DU.format(name="k2"))
    [entry] = data["statements"][0]["let"]
    entry[0] = "du"
    assert why(data) == "the name 'du' reads as the differential of an integral; choose another"


FAMILY = """
n = unknown("n")


@theorem
def it():
    def invariant(i):
        x = i.family("x")
        k = let("{name}", x**2 + 1)
        return [i.sum(x**2 + x, through=True) == i.sum(x**2 + x) + k - 1 + x]

    return indexed(n, invariant)
"""


@pytest.mark.parametrize("name", ["x", "index", "next"])
def test_a_name_that_is_a_word_of_the_name_of_an_atom_is_refused(name: str) -> None:
    """The atoms `x at index` and `x next` print without brackets at the start of a line, and
    after "another": a name x, index or next beside them would read as a part of them. The
    prover refuses it, with the message of the second checker."""
    with pytest.raises(ChemError, match=f"the name '{name}' is taken by an atom, a field or a"):
        written(FAMILY.replace("{name}", name))


def test_a_word_of_the_name_of_an_atom_is_refused_in_a_file() -> None:
    """A name over a family value is refused before it is written, so the file is of a name over
    an unknown that the sum does not bind, beside the atoms `x at index` and `x next`."""
    data = written("""
        n, m = unknown("n"), unknown("m")
        K = let("k2", m**2 + 1)


        @theorem
        def it():
            def invariant(i):
                x = i.family("x")
                return [i.sum(x**2 + x, through=True) == i.sum(x**2 + x) + x**2 + x, K > 0]

            return indexed(n, invariant)
        """)
    assert not certificates.check(data).problems
    [entry] = data["statements"][0]["let"]
    entry[0] = "index"
    assert why(data) == "the name 'index' is taken by an atom, a field or a motion"


def test_a_hint_that_names_a_sum_does_not_change_the_text_of_the_goal() -> None:
    """A name of a sum or a product comes only from how the statement was built: so a hint of a
    proof, which is not part of what it says, adds none."""
    goal = """
        x, y, z = unknown("x"), unknown("y"), unknown("z")
        s = let("s", x**2 + y**2)

        @theorem(example=[x == 1, y == 1, z == 1])
        def it():
            with given(z > 0):
                {body}
        """
    stated = 'with stated("the square"):\n' + " " * 20 + "return show(3 * s * z + 3 * z >= 0)"
    hinted = "return show(3 * s * z + 3 * z >= 0, using=[let('zs', z * x**2 + z * y**2) >= 0])"
    [open_words] = opened(written(goal.format(body=stated)))
    assert said(written(goal.format(body=hinted)))["it"] == open_words
    assert open_words == ["s stands for x**2 + y**2", "given: z > 0", "so: 3 * z + 3 * z * s >= 0"]


def test_the_order_of_two_parts_does_not_change_a_name_of_a_sum_in_either() -> None:
    program = """
        x, y, z = unknown("x"), unknown("y"), unknown("z")

        @theorem
        def it():
            with given(z > 0):
                return {first} and {second}
        """
    p = 'show(let("s", x**2 + y**2) * z >= 0)'
    q = "show(x**2 * z + y**2 * z + z > 0)"
    first = certificates.check(written(program.format(first=p, second=q))).theorems
    second = certificates.check(written(program.format(first=q, second=p))).theorems
    [(_, [p_first, q_first])] = first
    [(_, [q_second, p_second])] = second
    assert (p_first, q_first) == (p_second, q_second)
    assert q_first == ["given: z > 0", "so: z + z * x**2 + z * y**2 > 0"]
    assert p_first == ["s stands for x**2 + y**2", "given: z > 0", "so: z * s >= 0"]


def test_a_helper_that_names_a_root_again_keeps_the_name_given_first() -> None:
    """A root named r, and named dist again by a helper, as a law of the library might: the file
    is one that the second checker takes, with the name that was given first."""
    data = written("""
        x, y = unknown("x"), unknown("y")
        r = let("r", sqrt(x**2 + y**2))

        def distance():
            return let("dist", sqrt(x**2 + y**2))

        @theorem
        def it():
            with given(x**2 + y**2 > 0):
                return show(r * distance() + 1 > 0)
        """)
    assert [name for name, _ in data["statements"][0]["let"]] == ["r"]
    assert said(data)["it"] == [
        "r stands for sqrt(x**2 + y**2)",
        "given: x**2 + y**2 > 0",
        "so: r**2 + 1 > 0",
    ]


def test_a_name_of_an_earlier_part_is_no_name_of_a_later_one() -> None:
    """Two parts that each name their own formula p: each prints its own."""
    data = written("""
        x, y = unknown("x"), unknown("y")

        @theorem
        def it():
            p = let("p", x * y + 1)
            lemma = show(p**2 >= 0)
            q = let("p", x * y - 1)
            return lemma and show(q**2 >= 0)
        """)
    [(_, [first, second])] = certificates.check(data).theorems
    assert first[0] == "p stands for x * y + 1"
    assert second[0] == "p stands for x * y - 1"


def test_a_name_of_one_atom_from_the_code_before_a_statement_names_a_root_of_a_law() -> None:
    """The one kind of name that comes from code which is not the statement: a name of one
    atom, as of a root that a law writes, which the program cannot build with its own name."""
    data = written("""
        x, y = unknown("x"), unknown("y")

        def law(a, b):
            return 1 / sqrt(a**2 + b**2)

        @theorem
        def it():
            with given(x**2 + y**2 > 0):
                r = let("r", sqrt(x**2 + y**2))
                return show(law(x, y) * x**2 + 1 > 0)
        """)
    assert said(data)["it"][0] == "r stands for sqrt(x**2 + y**2)"


def test_in_words_refuses_a_name_over_what_its_words_bind_for_every_caller(
    binders: dict[str, Data],
) -> None:
    """Not only the driver: a caller that reads a statement and prints it gets the refusal too."""
    data = binders["an integral"]
    statement = copy.deepcopy(data["statements"][0])
    statement["let"] = [["A", product(atom(statement, "c"), atom(statement, "u"))]]
    with pytest.raises(Refused, match="the name 'A' stands for a formula of u, which the words"):
        in_words(_read_statement(statement))


def test_the_text_without_names_is_the_text_of_the_file_without_them(kepler: Data) -> None:
    """How a caller gets the name-free text, as a judge that compares texts should: print the
    statement with its names left out. It is the text of the same file with `let` deleted."""
    statement = kepler["statements"][0]
    plain = {key: value for key, value in statement.items() if key != "let"}
    assert in_words(replace(_read_statement(statement), lets=())) == in_words(
        _read_statement(plain)
    )


def test_a_statement_about_a_motion_says_that_its_names_move_with_it() -> None:
    """Read by scope, "at every moment: room > 0" would be about one number. The line above the
    names says that each stands for its formula at each moment, as the unknowns do."""
    data = written("""
        x = unknown("x")
        room = let("room", 1 - x)

        @theorem
        def it_stays_below_two():
            return lasts([(x, 1)], always=[x < 2], throughout=[room > 0])
        """)
    assert said(data)["it_stays_below_two"] == [
        MOMENTS,
        "room stands for -x + 1",
        "x changes at the rate 1",
        "at every moment: room > 0",
        "at first: -x + 2 > 0",
        "so, from then on: -x + 2 > 0",
    ]


def test_steps_and_questions_say_how_their_names_stand_for_their_formulas() -> None:
    steps = written("""
        x, y = unknown("x"), unknown("y")

        @theorem
        def it():
            half = let("half", x / 2 + y)
            return repeats([(x, half)], [(x, 0)], keeps=[x <= 1], each=[2 * y <= 1])
        """)
    assert said(steps)["it"][:2] == [
        "each name stands for its formula at each step",
        "half stands for (1/2) * x + y",
    ]
    question = written("""
        x = unknown("x")

        @theorem
        def it():
            return whether(let("q", x**2 + 1) > 0, yes=True)
        """)
    assert said(question)["it"][:2] == [
        "each name stands for its formula in every case",
        "q stands for x**2 + 1",
    ]


PARTS = """
x, y = unknown("x"), unknown("y")


@theorem
def it():
    with given(x**2 + y**2 > 0):
        return {first} and {second}
"""


def test_a_name_of_one_atom_from_an_earlier_part_names_that_atom_in_a_later_one() -> None:
    """A name of one atom may come from the code before a statement, so an earlier part, or a
    helper run before it, can name a root that a later part prints. That changes what it shows,
    and not what it says: put the name back, and the text is the same."""
    p = 'show(let("r", sqrt(x**2 + y**2)) > 0)'
    q = "show(sqrt(x**2 + y**2) + x**2 > 0)"
    [(_, [_, q_after_p])] = certificates.check(written(PARTS.format(first=p, second=q))).theorems
    [(_, [q_first, _])] = certificates.check(written(PARTS.format(first=q, second=p))).theorems
    assert q_after_p == [
        "r stands for sqrt(x**2 + y**2)",
        "given: x**2 + y**2 > 0",
        "so: x**2 + r > 0",
    ]
    assert q_first == ["given: x**2 + y**2 > 0", "so: x**2 + sqrt(x**2 + y**2) > 0"]


def test_a_helper_run_before_a_statement_names_a_root_of_it() -> None:
    data = written("""
        x, y = unknown("x"), unknown("y")

        def setup():
            return let("dist", sqrt(x**2 + y**2))

        @theorem
        def it():
            with given(x**2 + y**2 > 0):
                setup()
                return show(sqrt(x**2 + y**2) + x**2 > 0)
        """)
    assert said(data)["it"] == [
        "dist stands for sqrt(x**2 + y**2)",
        "given: x**2 + y**2 > 0",
        "so: x**2 + dist > 0",
    ]


def test_a_point_says_that_its_names_stand_for_their_formulas_there() -> None:
    """ "at the point x = 1, y = -2" gives the unknowns values after the lines of the names."""
    refuted = written("""
        x, y = unknown("x"), unknown("y")
        P = let("P", x * y + 1)

        @theorem(example=[x == 1, y == 1])
        def claim():
            with stated("open"):
                return show(P > 0)

        @theorem
        def it():
            return refutes(claim, witness=[(x, 1), (y, -2)])
        """)
    assert said(refuted)["it"] == [
        "each name stands for its formula at the point below",
        "P stands for x * y + 1",
        "at the point x = 1, y = -2",
        "P > 0 fails",
    ]
    found = written("""
        x, y = unknown("x"), unknown("y")
        P = let("P", x * y + 1)

        @theorem
        def it():
            with given(x > 0):
                return there_is(P > 2)
        """)
    assert said(found)["it"][:2] == [
        "each name stands for its formula at the point below",
        "P stands for x * y + 1",
    ]


def test_a_statement_about_places_says_that_its_names_stand_for_their_formulas_at_each() -> None:
    """The claims of `no_closed_orbit` are about each place, not each moment."""
    data = written("""
        x, y = unknown("x"), unknown("y")
        pull = let("pull", -x - y)

        @theorem
        def it():
            return no_closed_orbit([(x, y), (y, pull)])
        """)
    assert said(data)["it"][:2] == [
        "each name stands for its formula at each place",
        "pull stands for -x - y",
    ]


def test_the_prover_refuses_what_the_checker_would_refuse_for_names() -> None:
    """An unknown whose name has the word "stands", a name of a box root alone, and a name past
    the cap: the prover refuses each with the checker's words, rather than write the file."""
    with pytest.raises(ChemError, match="with names, an atom's name has no word 'stands'"):
        written("""
            x, y = unknown("x stands"), unknown("y")
            s = let("s", x**2 + y**2)

            @theorem
            def it():
                return show(s >= 0)
            """)
    with pytest.raises(ChemError, match="the name 'R' stands for one unknown, or pi"):
        written("""
            x, y = unknown("x"), unknown("y")
            box = root_in([x * y - 2, x - 1], [y, x], [(19/10, 21/10), (9/10, 11/10)])
            r, s = box.coordinates
            R = let("R", r)

            @theorem
            def it():
                return show(R * s == 2)
            """)
    with pytest.raises(ChemError, match="passes 20000 terms and factors when it is worked out"):
        written("""
            xs = [unknown(f"x{i}") for i in range(10)]
            P = let("P", sum(xs) ** 8)

            @theorem(example=[x == 1 for x in xs])
            def it():
                with stated("open"):
                    return show(P + 1 > 0)
            """)


def _free_as_it_was(atoms: Any, *formulas: Any) -> set[int]:
    """`_free` as it was before it kept what each atom names: walked once for each path."""
    from totum.certificates.atoms import _COMPLEX_GAMMA, _atoms_in
    from totum.certificates.printing import _by_parts

    found: set[int] = set()
    for atom in {a for one in formulas for a in _atoms_in(one)}:
        one = atoms[atom]
        if one.kind in ("unknown", "whole"):
            found.add(atom)
        elif one.kind in ("integral", "open"):
            inside = [one.of, one.factor]
            bound = {one.by}
            if _by_parts(one):
                inside += one.rates.values()
                bound |= one.rates.keys() | {a for r in one.rates.values() for a in _atoms_in(r)}
            found |= _free_as_it_was(atoms, *inside) - bound
            found |= _free_as_it_was(atoms, *one.at_from.values(), *one.at_to.values())
        elif one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
            found |= _free_as_it_was(atoms, *one.members)
        else:
            found |= _free_as_it_was(atoms, one.of)
    return found


def test_what_each_atom_names_freely_is_what_it_was_on_random_atoms() -> None:
    """The table that works each atom out once gives what the walk of each path gave, on random
    lists of unknowns, roots, ones over, logs, leasts, integrals and integrals by parts."""
    from totum.certificates.atoms import Atom
    from totum.certificates.frees import _free

    rng = random.Random(124)

    def formula(below: int) -> dict[Any, Fraction]:
        found: dict[Any, Fraction] = {}
        for _ in range(rng.randint(1, 3)):
            picked = sorted(rng.sample(range(below), rng.randint(1, min(3, below))))
            found[tuple((n, rng.randint(1, 2)) for n in picked)] = Fraction(rng.randint(1, 5))
        return found

    for _ in range(300):
        atoms: list[Atom] = [Atom("unknown", "x0"), Atom("unknown", "x1")]
        for n in range(2, rng.randint(4, 30)):
            kind = rng.choice(["unknown", "whole", "root", "inverse", "log", "least", "integral"])
            if kind in ("unknown", "whole"):
                atoms.append(Atom(kind, f"u{n}"))
            elif kind == "least":
                atoms.append(Atom("least", members=(formula(n), formula(n))))
            elif kind == "integral":
                unknowns = [k for k, one in enumerate(atoms) if one.kind == "unknown"]
                by = rng.choice(unknowns)
                rates: dict[int, Polynomial] = {by: {(): Fraction(1)}}
                if rng.random() < 0.5:
                    other = rng.choice(unknowns)
                    rates[other] = formula(n)
                atoms.append(
                    Atom(
                        rng.choice(["integral", "open"]),
                        of=formula(n),
                        by=by,
                        rates=rates,
                        at_from={by: formula(n)},
                        at_to={by: formula(n)},
                        against=None,
                    )
                )
            else:
                atoms.append(Atom(kind, of=formula(n)))
        for _ in range(5):
            asked = formula(len(atoms))
            assert _free(atoms, asked) == _free_as_it_was(atoms, asked)


def test_the_fields_that_each_atom_names_are_those_that_its_walk_reached_on_random_atoms() -> None:
    """The table of the fields that each atom names (`_Fields`) gives the jets that the walk of
    `_reachable` reached, as `_fields_named` asked it before, on random lists of unknowns, roots,
    ones over, leasts, jets of three fields, and integrals closed, between their ends, as windows
    and by parts; one table answers many questions in turn, and a fresh table each alone."""
    from totum.certificates.atoms import Atom, Jet
    from totum.certificates.formulas import _reachable
    from totum.certificates.frees import _Fields, _fields_named

    rng = random.Random(129)
    jet = Jet(coordinates=((0, ()),), dimension=(), order=1, index=(1,), result_dimension=())

    def formula(below: int) -> dict[Any, Fraction]:
        found: dict[Any, Fraction] = {}
        for _ in range(rng.randint(1, 3)):
            picked = sorted(rng.sample(range(below), rng.randint(1, min(3, below))))
            found[tuple((n, rng.randint(1, 2)) for n in picked)] = Fraction(rng.randint(1, 5))
        return found

    for _ in range(300):
        atoms: list[Atom] = [Atom("unknown", "x0"), Atom("unknown", "x1")]
        for n in range(2, rng.randint(4, 30)):
            kind = rng.choice(["unknown", "root", "inverse", "least", "jet", "integral", "open"])
            if kind == "unknown":
                atoms.append(Atom(kind, f"u{n}"))
            elif kind in ("least", "jet"):
                members = (formula(n),) if kind == "jet" else (formula(n), formula(n))
                name = rng.choice("FGH") if kind == "jet" else ""
                atoms.append(Atom(kind, name, members=members, jet=jet if kind == "jet" else None))
            elif kind in ("integral", "open"):
                unknowns = [k for k, one in enumerate(atoms) if one.kind == "unknown"]
                by = rng.choice(unknowns)
                how = rng.choice(["value", "between", "window", "parts"])
                atoms.append(
                    Atom(
                        "open" if kind == "open" else "integral",
                        of=formula(n),
                        value=formula(n),
                        by=by,
                        antiderivative=formula(n),
                        rates={by: {(): Fraction(1)}},
                        at_from={by: formula(n)},
                        at_to={by: formula(n)},
                        factor=formula(n),
                        opaque=how == "window",
                        between=how == "between",
                        against=rng.choice(range(n)) if how == "parts" else None,
                    )
                )
            else:
                atoms.append(Atom(kind, of=formula(n)))
        table = _Fields(atoms)
        for _ in range(5):
            asked = formula(len(atoms))
            reached = _reachable(atoms, asked)
            walked = {atoms[n].name for n in reached if atoms[n].jet is not None}
            assert table.of(asked) == _fields_named(atoms, asked) == walked


def _ladder(depth: int, names: int) -> Data:
    """A file whose atoms are a ladder of roots, each the root of the two before it, and names
    over its top: each atom is reached on as many paths as a Fibonacci number."""
    atoms: list[Any] = [{"name": "x"}, {"name": "y"}]
    for k in range(2, depth + 2):
        atoms.append({"root": [["1", [[k - 1, 2]]], ["1", [[k - 2, 2]]], ["1", []]]})
    top = len(atoms) - 1
    claim = [["1", [[top, 1]]], ["1", []]]
    statement = {
        "rule": "numbers",
        "open": "a ladder",
        "atoms": atoms,
        "given": [],
        "always": [[">", claim]],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [[0, "1"], [1, "1"]],
        "construction": [["always", 0, [["normalized", claim]]]],
        "let": [[f"A{j}", [["1", [[top, 1], [0, 1]]], [str(j + 1), []]]] for j in range(names)],
    }
    return {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }


def test_the_prover_reads_a_statement_for_each_n_as_the_driver_does_before_it_prints_it() -> None:
    """What holds for each n and for n large enough are claims that the construction of such a
    statement reads. The prover reads them as the driver does (`_constructed_bounds`) when it
    prints a statement with the checker's words, so it takes this program, which it refused when
    it read the construction with the claims of other rules alone."""
    data = written("""
        G, c = unknown("G"), unknown("c")
        N = unknown("n2", above=0)
        T = let("T", c**2 + c + 1)

        @theorem
        def it():
            if G > 0:
                return for_each_n(N, G <= 0, each=[G * N <= c], large=[G * N - T >= 0])
            return show(G <= 0)
        """)
    checked = certificates.check(data)
    assert checked.problems == []
    [(_, [first, _])] = checked.theorems
    assert first[:2] == [
        "T stands for c + c**2 + 1",
        "and n2 may be other numbers for each n, and n2 grows past every number",
    ]


_DEEPEST_BEFORE = 495
"""The most sines nested in each other that a plain `joined` printed before names, under Python's
limit of 1,000 nested calls: two calls for each level of atoms. Names took four, and 247."""


def _nested_sines(depth: int, names: bool) -> Data:
    """A `joined` whose rate is sines nested `depth` deep, x' = sin(sin(...sin(x))), written by
    hand. With `names`, the rate is that and x, named W, and the innermost sine is named S."""
    atoms: list[Any] = [{"name": "x"}]
    for inner in range(depth):
        atoms.append({"sin": [["1", [[inner, 1]]]]})
    rate = [["1", [[depth, 1]]]] + ([["1", [[0, 1]]]] if names else [])
    statement: dict[str, Any] = {
        "rule": "joined",
        "atoms": atoms,
        "rates": [[0, rate]],
        "fixed": [],
        "at_once": False,
        "links": [],
        "proofs": [[["sum", ">=", [], []]]],
        "given": [],
        "always": [[">=", []]],
        "goal": [],
        "throughout": [],
        "start": [],
        "construction": [["always", 0, [["number", "0"]]]],
        "witness": [],
    }
    if names:
        statement["let"] = [["S", [["1", [[1, 1]]]]], ["W", rate]]
    return {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }


@pytest.mark.parametrize("names", [False, True])
def test_atoms_nested_deeper_than_python_nests_calls_still_print(names: bool) -> None:
    """Printing makes each formula and each atom a step on a list, not a call inside a call, so a
    file prints however deeply its atoms nest: four times as deep as it printed before names, with
    names or without, and the words are as they were."""
    depth = 4 * _DEEPEST_BEFORE
    checked = certificates.check(_nested_sines(depth, names))
    assert checked.problems == []
    [(_, [lines])] = checked.theorems
    rate = "sin(" * depth + "x" + ")" * depth
    if names:
        inner = "sin(" * (depth - 1) + "S" + ")" * (depth - 1)
        assert lines[:4] == [
            "each name stands for its formula at each moment",
            "S stands for sin(x)",
            f"W stands for x + {inner}",
            "x changes at the rate W",
        ]
    else:
        assert lines[0] == f"x changes at the rate {rate}"


def test_the_check_of_what_names_bind_walks_each_atom_once(monkeypatch: pytest.MonkeyPatch) -> None:
    """A ladder of 40 roots, with 256 names: each atom is worked out once, though it is reached on
    millions of paths."""
    from totum.certificates import frees, words

    made: list[int] = []
    real = frees._Frees._made

    def counted(self: Any, atom: int) -> Any:
        made.append(atom)
        return real(self, atom)

    monkeypatch.setattr(frees._Frees, "_made", counted)
    statement = _read_statement(_ladder(40, 256)["statements"][0])
    words._ask_names_bind_nothing(statement)
    assert sorted(made) == list(range(42))


def test_the_prover_refuses_more_names_than_the_checker_takes() -> None:
    with pytest.raises(ChemError, match="a statement has at most 256 names"):
        written("""
            xs = [unknown(f"x{i}") for i in range(25)]
            pairs = [(i, j) for i in range(25) for j in range(i + 1, 25)]
            names = [let(f"N{i}_{j}", xs[i] * xs[j] + 1) for i, j in pairs]

            @theorem(example=[x == 1 for x in xs])
            def it():
                with stated("open"):
                    return show(sum(names[:300]) > 0)
            """)


def test_the_prover_prints_a_statement_with_names_as_the_checker_does_before_it_writes_it() -> None:
    """Names that ask more work to print than the checker gives are refused by the prover, with
    the checker's words, as it prints the statement once with the checker's own `in_words`."""
    with pytest.raises(ChemError, match="the names of this statement take too much work to print"):
        written("""
            xs = [unknown(f"x{i}") for i in range(12)]
            names = [let(f"N{i}", xs[i] + xs[(i + 1) % 12] + xs[(i + 2) % 12]) for i in range(12)]
            names += [
                let(f"M{i}", xs[i] * xs[(i + 5) % 12] + xs[(i + 3) % 12] + 1) for i in range(12)
            ]

            @theorem(example=[x == 1 for x in xs])
            def it():
                with stated("open"):
                    return show(sum(n**2 for n in names) * (sum(xs) + 1)**2 + 1 > 0)
            """)


# A file of names may be small and still ask for a great deal of work: each is refused quickly.

TEN = """
xs = [unknown(f"x{i}") for i in range(10)]


@theorem
def it():
    return show(sum(x**2 for x in xs) >= 0)
"""


def test_a_product_of_two_names_is_refused_before_it_is_made(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from totum.certificates import lets

    data = written(TEN)
    seen: list[int] = []
    real = _times

    def counted(a: Any, b: Any) -> Any:
        seen.append(len(a) * len(b))
        return real(a, b)

    monkeypatch.setattr(lets, "_times", counted)
    terms = [["1", [[n, 1]]] for n in range(10)]
    data["statements"][0]["let"] = [
        ["S", terms],
        ["P", [["1", [["S", 4]]]]],
        ["Q", [["1", [["P", 2]]]]],
    ]
    assert why(data) == (
        "a name's formula passes 20000 terms and factors when it is worked out; name smaller parts"
    )
    assert max(seen) <= 20_000  # 715 terms times 715 is never made


def test_many_large_names_are_refused_by_the_cap_on_all_their_terms() -> None:
    data = written(TEN)
    terms = [["1", [[n, 1]]] for n in range(10)]
    entries = [["S", terms], ["P", [["1", [["S", 3]]]]]]  # 220 terms of up to 3 atoms
    entries += [[f"N{i}", [["1", [["P", 1]]], [str(i), []]]] for i in range(1, 80)]
    data["statements"][0]["let"] = entries
    assert why(data) == "the formulas of the names pass 50000 terms and factors together"


def _with_unknowns(data: Data, many: int) -> tuple[Data, int]:
    """A file with `many` more unknowns in its first statement, which nothing else speaks of, and
    the number of the first of them."""
    changed = copy.deepcopy(data)
    statement = changed["statements"][0]
    first = len(statement["atoms"])
    statement["atoms"] += [{"name": f"z{n}"} for n in range(many)]
    return changed, first


def test_a_name_of_long_terms_weighs_its_factors_and_not_only_its_terms() -> None:
    """One term of 300 atoms times a sum of 160 terms is 160 terms, but 48,000 factors: it is
    refused before it is made, as so many terms would be, with no long work or large memory."""
    data, z = _with_unknowns(written(TEN), 300)
    data["statements"][0]["let"] = [
        ["P", [["1", [[n, 1] for n in range(z, z + 300)]]]],
        ["S", [["1", [[n, 1]]] for n in range(z, z + 160)]],
        ["Q", [["1", [["P", 1], ["S", 1]]]]],
    ]
    assert why(data) == (
        "a name's formula passes 20000 terms and factors when it is worked out; name smaller parts"
    )


def test_printing_weighs_the_factors_of_the_terms_that_it_looks_through() -> None:
    """To look through one term of 200 atoms for a name spends 201 of the budget, and not 1."""
    from totum.certificates import folds

    long: Polynomial = {tuple((n, 1) for n in range(200)): Fraction(1)}
    name = folds._named(200, {tuple((n, 1) for n in range(199)): Fraction(1)})
    plenty, little = folds._Work(10**6), folds._Work(150)
    folds._divided(long, name[1], name[2], plenty)
    assert 10**6 - plenty.left >= 201
    with pytest.raises(Refused, match="too much work to print"):
        folds._divided(long, name[1], name[2], little)


def test_an_atom_to_a_large_power_costs_nothing_more_in_a_name(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """An atom to the highest power that a file may write, 1,000, is one factor: no product."""
    from totum.certificates import lets

    data = written("""
        x, y = unknown("x"), unknown("y")

        @theorem
        def it():
            return show(x**2 + y**2 >= 0)
        """)
    data["statements"][0]["let"] = [["A", [["1", [[0, 1000]]], ["1", [[1, 1]]]]]]
    calls: list[int] = []
    real = _times

    def counted(a: Any, b: Any) -> Any:
        calls.append(1)
        return real(a, b)

    monkeypatch.setattr(lets, "_times", counted)
    assert not certificates.check(data).problems
    assert not calls


def test_a_name_may_be_a_factor_of_one_term_at_most_64_times(kepler: Data) -> None:
    statement = kepler["statements"][0]
    x, y = atom(statement, "x"), atom(statement, "y")
    entries = [["A", product(x, y)], ["B", [["1", [["A", 65]]]]]]
    assert why(named(kepler, entries)) == "a name is a factor at most 64 times in one term"


def test_the_check_of_a_form_puts_back_the_names_and_leaves_the_atoms() -> None:
    """An atom to the power 10**9 is not multiplied out, in the check that a form is its formula."""

    form: Polynomial = {((0, 10**9), (3, 2)): Fraction(1)}
    back: dict[int, Polynomial] = {3: {((1, 1),): Fraction(1), ((2, 1),): Fraction(1)}}
    assert _put_names(form, back, _Work(100)) == {
        ((0, 10**9), (1, 2)): Fraction(1),
        ((0, 10**9), (1, 1), (2, 1)): Fraction(2),
        ((0, 10**9), (2, 2)): Fraction(1),
    }


def test_names_that_take_too_much_work_to_print_are_refused(
    kepler: Data, monkeypatch: pytest.MonkeyPatch
) -> None:
    """All that the names of one statement do to print is spent from one budget."""
    from totum.certificates import printing

    monkeypatch.setattr(printing, "_WORK", 10)
    assert certificates.check(kepler).problems == [
        "the_eccentricity_vector_stays_put: the names of this statement take too much work to "
        "print; name fewer or smaller formulas"
    ]


# --- Names beside derivatives in the start (ADR 125). ---


# The swing of a pendulum, differentiated in its start along two directions, and then mixed.
TWO_MOVES = """
q, w, a, b, c, e, f, g = (unknown(n) for n in ["q", "w", "a", "b", "c", "e", "f", "g"])
inner = tangent([(q, w), (w, -sin(q))], along=[(q, a), (w, b)], direction=[1, 0])
mixed = tangent(inner, along=[(q, c), (w, e), (a, f), (b, g)], direction=[0, 1, 0, 0])


@theorem
def mixed_second():
    return joined([], mixed, always=[f**2 + g**2 >= 0])
"""


def test_the_letters_of_the_moves_are_no_name_of_the_statement() -> None:
    """With two moves the line binds h1 and h2: a name h1 would print beside "derivatives at h1 =
    h2 = 0", and read as one of them. So the line takes letters that no name has, and the text
    without names is the text of the program without the name."""
    named = written(
        TWO_MOVES.replace(
            "    return joined([], mixed, always=[f**2 + g**2 >= 0])",
            '    h1 = let("h1", f**2 + g**2)\n    return joined([], mixed, always=[h1 >= 0])',
        )
    )
    words = said(named)["mixed_second"]
    assert words[1] == "h1 stands for f**2 + g**2"
    [line] = [one for one in words if "these are derivatives at" in one]
    assert line.startswith("so, at each moment, these are derivatives at hh1 = hh2 = 0 of q, w ")
    assert line.endswith("f, g once in hh1 and once in hh2")
    plain = copy.deepcopy(named)
    del plain["statements"][0]["let"]
    assert said(plain) == said(written(TWO_MOVES))
    assert "these are derivatives at h1 = h2 = 0 of q, w " in "\n".join(said(plain)["mixed_second"])


TOP = """
y, v, s = unknown("y"), unknown("v"), unknown("s")
y1, v1 = unknown("y1"), unknown("v1")
top = follow(
    "top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)], clock=s,
    until=-v >= 0,
)
kept = [
    s >= 0,
    v - v1 + s >= 0,
    v1 - s - v >= 0,
    y - y1 - v1 * s + s**2 / 2 >= 0,
    y1 + v1 * s - s**2 / 2 - y >= 0,
]

@theorem
def it_keeps_its_speed_and_height():
    return lasts(top.motion, always=[], never_falls=kept)

@theorem
def where_it_turns():
    with given(v1 > 0):
        return joined(
            [it_keeps_its_speed_and_height],
            top.motion,
            once=[v == 0, s - v1 == 0, y - y1 - v1**2 / 2 == 0],
            start=top.starts(),
            first=-v >= 0,
        )

@theorem
def it_turns_in_time():
    late = v1 + 1
    with given(v1 > 0):
        return lasts_for(
            late,
            top.motion,
            clock=s,
            box=[(y, y1 - late**2, y1 + v1 * late), (v, v1 - late, v1)],
            always=[],
            never_falls=kept,
            at_end=[-v >= 0],
        )

p, w, C = unknown("p"), unknown("w"), unknown("C")
ends_here = ends(top, at=[p, w], first=where_it_turns, goes=it_turns_in_time)

@theorem
def one_number():
    with given(w > 0):
        T = let("NAME", top.end(s)(p, w))
        return same_for_all([(C, 1)], of=[], show=lambda: show(C * w - T >= 0, using=[ends_here]))
"""
"""A motion that defines numbers, `top`, whose time to the top is at most C w for one C the same
for all: the definition is in the statement inside "same_for_all", and the names are on the
statement around (ADR 126)."""


def test_a_name_may_not_be_a_motion_of_the_statement_inside_same_for_all() -> None:
    """The words print "motion top of (y1, v1)" beside the lines of the names: a name top would
    be a motion and a number in one text. The prover refuses it, and so does the checker, which
    reads the motions of the statement inside too, with the same words."""
    with pytest.raises(ChemError) as refusal:
        written(TOP.replace("NAME", "top"))
    message = "the name 'top' is taken by an atom, a field or a motion"
    assert str(refusal.value) == message
    data = written(TOP.replace("NAME", "T"))
    [same] = [one for one in data["statements"] if one["rule"] == "same_for_all"]
    assert [one["name"] for one in same["inner"]["follows"]] == ["top"]
    assert said(data)["one_number"][:2] == [
        "T stands for top.s(p, w)",
        "motion top of (y1, v1): y changes at the rate v, v changes at the rate -1, s changes at "
        "the rate 1 (its clock); at first: y - y1 == 0 and v - v1 == 0 and s == 0; it ends at the "
        "first moment at which -v >= 0",
    ]
    same["let"][0][0] = "top"
    assert why(data) == message


def test_the_letter_of_the_moves_is_no_motion_of_the_statement_inside_same_for_all() -> None:
    """The motions of the statement inside "same_for_all" print first, and then the rest of it:
    the letter of its derivatives in the start is no name of those motions either. A motion
    named h, written into the file by hand, makes the letter hh, as it does outside."""
    data = written("""
        x, v, dx, dv = unknown("x"), unknown("v"), unknown("dx"), unknown("dv")
        k, C = unknown("k", above=0), unknown("C")
        spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction=[1, 0])

        @theorem
        def kept():
            return lasts(spring, always=[], never_falls=[k + 1 - k * dx**2 - dv**2 >= 0])

        @theorem
        def one_bound():
            return same_for_all(
                [(C, k + 1)],
                of=[k],
                show=lambda: joined([kept], spring, always=[C - k * dx**2 - dv**2 >= 0]),
            )
        """)

    def letter(name: str | None) -> tuple[str, list[str]]:
        changed = copy.deepcopy(data)
        [same] = [one for one in changed["statements"] if one["rule"] == "same_for_all"]
        if name is not None:
            atoms = same["atoms"]
            y, t = len(atoms), len(atoms) + 1
            atoms += [{"name": "y"}, {"name": "t"}]
            same["inner"]["follows"] = [
                {
                    "name": name,
                    "unknowns": [y, t],
                    "of": [],
                    "rates": [[["1", []]], [["1", []]]],
                    "start": [[], []],
                    "clock": t,
                    "until": [["1", [[t, 1]]], ["-1", []]],
                }
            ]
        words = said(changed)["one_bound"]
        [line] = [one for one in words if "these are derivatives at" in one]
        found = re.search(r"derivatives at (\w+) = 0", line)
        assert found is not None
        return found.group(1), [one for one in words if one.startswith("motion ")]

    assert letter(None) == ("h", [])
    assert letter("h") == ("hh", [_motion_line("h")])
    assert letter("g") == ("h", [_motion_line("g")])


def _motion_line(name: str) -> str:
    """The line of the motion that `test_the_letter_of_the_moves_is_no_motion_...` writes in."""
    return (
        f"motion {name} of (): y changes at the rate 1, t changes at the rate 1 (its clock); at "
        "first: y == 0 and t == 0; it ends at the first moment at which t - 1 >= 0"
    )


def test_a_name_over_a_number_that_the_start_moves_is_refused_by_the_prover() -> None:
    """ "with L moved by h, in the rates and in that start": read by scope, a name of g / L would
    stay as it was while L moves. The prover refuses to write it, with the checker's words, as
    the second checker refuses one in a file (above)."""
    program = MOVED.replace(
        "swing = tangent([(q, w), (w, -(g / L) * sin(q))",
        'K = let("K", g / L)\nswing = tangent([(q, w), (w, -K * sin(q))',
    )
    with pytest.raises(
        ChemError,
        match="the name 'K' stands for a formula of L, which the words bind after its line; "
        "write it out where it is bound",
    ):
        written(program)


def test_a_name_over_fixed_numbers_that_the_start_does_not_move_is_taken() -> None:
    """Only the moved number is bound: a name of what stays as it was prints, also in the start
    that the line moves, and the text without names is the text of the program without it."""
    named = written(
        MOVED.replace("swing = tangent(", 'S = let("S", q0 + g)\nswing = tangent(').replace(
            "start=[q == q0,", "start=[q == S,"
        )
    )
    words = said(named)["in_its_length"]
    assert words[1] == "S stands for g + q0"
    assert any(
        "after a start q = S, w = 0 with L moved by h, in the rates and in that start" in line
        for line in words
    )
    plain = copy.deepcopy(named)
    del plain["statements"][0]["let"]
    assert said(plain) == said(written(MOVED.replace("start=[q == q0,", "start=[q == q0 + g,")))


# --- Names inside same_for_all, beside premises and derivatives in the start (ADR 122 to 125). ---


# Numbers alone around a push below a whole power: P is a name of the power.
AROUND_A_POWER = """
x, k, C, y = (unknown(n) for n in ("x", "k", "C", "y"))
p = unknown("p", above=0)
N = integer("N")
F = field("F", "1", of=[y], order=1)
P = let("P", p ** (2 * N))
SMALL = everywhere([F(y)**2 <= P], at=[y], example=[(F, 0)])


@theorem
def one_band_for_every_push_below_a_whole_power():
    with given(k > 0, p > 0, C > 0), SMALL:
        return same_for_all([(C, k**2)], of=[k], show=lambda: lasts(
            [(x, -k * x + F(x))], [4 * P - C * x**2 > 0]))
"""


@pytest.fixture(scope="module")
def around_a_power() -> Data:
    return written(AROUND_A_POWER)


def test_a_name_of_a_whole_power_prints_in_the_premise_inside_same_for_all(
    around_a_power: Data,
) -> None:
    words = said(around_a_power)["one_band_for_every_push_below_a_whole_power"]
    assert words[:3] == [
        "each name stands for its formula at each moment",
        "P stands for exp(2 * N * log(p))",
        "k never changes",
    ]
    assert "at every point y: P - F(y)**2 >= 0" in words
    assert words[-1] == "so, from then on: -x**2 * C + 4 * P > 0"


@pytest.mark.parametrize(
    ("over", "bound"),
    [("the point of the premise", "y"), ("the chosen number", "C"), ("its list", "")],
)
def test_a_name_inside_same_for_all_reaches_no_point_and_no_chosen_number(
    around_a_power: Data, over: str, bound: str
) -> None:
    """The point y and the number C are bound after the lines of the names; k, which C is made
    of, is not: a name over it is taken."""
    statement = around_a_power["statements"][0]
    x, k = atom(statement, "x"), atom(statement, "k")
    table: dict[str, list[Any]] = {
        "the point of the premise": [["Q", [["1", [[atom(statement, "y"), 2]]], ["1", []]]]],
        "the chosen number": [["Q", [["1", sorted([[atom(statement, "C"), 1], [x, 2]])]]]],
        "its list": [["Q", product(x, k)]],
    }
    entries = table[over]
    changed = named(around_a_power, entries)
    if bound:
        assert why(changed) == (
            f"the name 'Q' stands for a formula of {bound}, which the words bind after its line; "
            "write it out where it is bound"
        )
    else:
        [words] = said(changed).values()
        assert words[1] == "Q stands for x * k"


# A spring, and how its swing changes as its stiffness k is moved, inside same_for_all.
MOVED_INSIDE = """
x, v, a, b = unknown("x"), unknown("v"), unknown("a"), unknown("b")
k, C, x0 = unknown("k", above=0), unknown("C"), unknown("x0")
spring = tangent([(x, v), (v, -k * x)], along=[(x, a), (v, b)], moving=k)


@theorem
def one_bound():
    return same_for_all(
        [(C, 2)], of=[],
        show=lambda: joined([], spring, always=[C * (a**2 + b**2) >= 0], start=[x == x0, v == 0]),
    )
"""


def test_a_name_over_a_number_that_the_start_moves_inside_same_for_all_is_refused() -> None:
    """The moved number k of the statement inside is bound, as one of a statement alone is: by
    the second checker, on a file changed by hand, and by the prover, which will not write it. A
    name over x0, which is not moved, is taken."""
    data = written(MOVED_INSIDE)
    statement = data["statements"][0]
    x, k, x0 = atom(statement, "x"), atom(statement, "k"), atom(statement, "x0")
    assert why(named(data, [["Q", product(k, x)]])) == (
        "the name 'Q' stands for a formula of k, which the words bind after its line; write it out "
        "where it is bound"
    )
    [words] = said(named(data, [["Q", [["1", [[x, 1]]], ["-1", [[x0, 1]]]]]])).values()
    assert words[1] == "Q stands for x - x0"
    program = MOVED_INSIDE.replace(
        "spring = tangent([(x, v), (v, -k * x)]",
        'K = let("K", k * x)\nspring = tangent([(x, v), (v, -K)]',
    )
    with pytest.raises(
        ChemError, match="the name 'K' stands for a formula of k, which the words bind after its"
    ):
        written(program)


# --- The pages show what the checker prints. ---


@pytest.mark.parametrize(
    ("page", "heading"),
    [
        ("specs/language/claims.md", "## Names in the printed words"),
        ("adr/0124-names-in-the-printed-words.md", "## Decision"),
    ],
)
def test_the_program_on_a_page_prints_what_the_page_shows(page: str, heading: str) -> None:
    section = (DOCS / page).read_text(encoding="utf-8").split(heading)[1].split("\n## ")[0]
    program = section.split("```python totum\n")[1].split("```")[0]
    shown = section.split("```text\n")[1].split("```")[0]
    checked = certificates.check(written(program))
    assert not checked.problems, checked.problems
    [(_, texts)] = checked.theorems
    assert "\n\n".join("\n".join(one) for one in texts) + "\n" == shown
