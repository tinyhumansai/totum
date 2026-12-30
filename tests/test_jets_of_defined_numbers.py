"""Derivatives of any order of numbers that a motion defines, said and not shown (ADR 149).

`top` follows a ball thrown up from the height y1 at the speed v1 until it stops rising, with
`order=3`: `top.end(y, by=[v1, v1])(p, w)` is how the height at the top bends with the speed,
the partial derivative twice in v1, with the moment at which it stops moving too. A motion that
passes ADR 119's checks is smooth wherever its numbers have a value, so such a derivative has a
meaning, but no step gives it a value yet: it is in what an open statement says alone. Each way
to make the checker read one as a fact is refused here, in a file changed by hand and checked by
the second checker, with its exact words, and by the prover where a program can say it.
"""

import copy
import json
from dataclasses import replace
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates import report
from totum.certificates.atoms import Atom, Follow
from totum.certificates.core import Polynomial, Refused
from totum.certificates.follow_keys import _OWN, _key
from totum.certificates.follows import _OF_EVERY_ORDER, _ask_smooth
from totum.certificates.formulas import _change, _follow_change, _has_a_value, _reachable
from totum.certificates.polynomials import _atom, _number
from totum.certificates.statement_reader import _read_statement
from totum.certificates.statements import Definition
from totum.certificates.work import _Budget, _opened
from totum.checking.checker import Result, check
from totum.errors import ChemError
from totum.prover.witness.book import Book

# The programs are proved once, in one process, for all the tests that change what they wrote.
pytestmark = pytest.mark.xdist_group("jets_of_defined_numbers")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "jets.totum.py")


def problem(program: str) -> str:
    result = ran(program)
    assert result.problems, "it was accepted"
    return result.problems[0].message


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def statement_of(data: Data, name: str) -> Data:
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: Data = data["statements"][number]
    return found


def forged(data: Data, name: str, change: Any) -> str:
    """What the second checker says of one theorem in a copy of the file whose statement it
    shows was changed by `change(statement, data)`."""
    data = copy.deepcopy(data)
    change(statement_of(data, name), data)
    problems = certificates.check(data).problems
    found = [one.removeprefix(f"{name}: ") for one in problems if one.startswith(f"{name}: ")]
    assert found, f"it was accepted: {problems}"
    return found[0]


def resting_words(data: Data, name: str) -> list[str]:
    """What the second checker prints for a stated theorem."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    [lines] = [lines for theirs, [lines], _ in checked.resting if theirs == name]
    return lines


def follows_in(statement: Data) -> list[int]:
    """The atoms of a statement that are numbers a motion defines, in their order."""
    return [n for n, one in enumerate(statement["atoms"]) if "follow" in one]


def with_by(statement: Data, by: Any, at: int = 0) -> None:
    """The index of the `at`-th number that a motion defines, changed."""
    statement["atoms"][follows_in(statement)[at]]["follow"][3] = by


def named(statement: Data, name: str) -> int:
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


TOP = """
y, v, s = unknown("y"), unknown("v"), unknown("s")
y1, v1, p, w = unknown("y1"), unknown("v1"), unknown("p"), unknown("w")
dy, dv = unknown("dy"), unknown("dv")
top = follow(
    "top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)], clock=s,
    until=-v >= 0, along=[(v1, [(y, dy), (v, dv)])], order=3,
)


@theorem
def it_bends_with_the_speed():
    with stated("the height at the top bends with the speed as 1"):
        return goes(
            [(p, 0), (w, 0)],
            [w > 0],
            [ending("it bends", says(always=[
                top.end(y, by=[v1, v1])(p, w) - 1 == 0,
                top.end(s, by=[v1, y1])(p, w) + top.end(s, by=[y1, v1])(p, w) == 0,
                top.end(y, by=[v1, y1, v1])(p, w) == 0,
                top.end(y, by=v1)(p, w) - w == 0,
            ]))],
            example=[p == 0, w == 1],
        )
"""

NAME = "it_bends_with_the_speed"

TOP_LINES = [
    "motion top of (y1, v1): y changes at the rate v, v changes at the rate -1, s changes at the "
    "rate 1 (its clock), dy changes at the rate dv, dv changes at the rate 0; at first: y - y1 == "
    "0 and v - v1 == 0 and s == 0 and dy == 0 and dv - 1 == 0; it ends at the first moment at "
    "which -v >= 0",
    "dy, dv are how y, v change with v1: the derivatives of y, v, at the same time after the "
    "start, as v1 moves from where it is, with all else as it was",
    "top.y, top.v, top.s, top.dy, top.dv of (y1, v1) are y, v, s, dy, dv at that moment; each has "
    "a value only where -v is below 0 at the start, the motion goes on until that moment, and the "
    "rate of -v is above 0 then; top.y, top.v, top.s have derivatives in their arguments through "
    "order 3 wherever they have a value",
    "[jet v1=1] after a number of top is its derivative in its argument v1, with the moment at "
    "which the motion ends moving too, and it has a value wherever the number does",
    "[jet v1=2] after a number of top is its derivative of order 2, twice in its argument v1, "
    "with the moment at which the motion ends moving too, and it has a value wherever the number "
    "does",
    "[jet y1=1, v1=1] after a number of top is its derivative of order 2, once in its argument y1 "
    "and once in its argument v1, with the moment at which the motion ends moving too, and it has "
    "a value wherever the number does",
    "[jet y1=1, v1=2] after a number of top is its derivative of order 3, once in its argument y1 "
    "and twice in its argument v1, with the moment at which the motion ends moving too, and it has "
    "a value wherever the number does",
]

ORDER_OF_A_MOTION = "a motion that defines numbers has an order of 2 to 12, or none, which is 1"
COUNTS = (
    "a derivative of order 2 or more of a number that a motion defines is a list of counts, one "
    "for each argument, of 2 or more in all: one of order 1 is the place of its argument"
)
ONE_COUNT_EACH = (
    "a derivative of order 2 or more of a number that a motion defines has one count for each "
    "argument of its motion"
)
ONE_ORDER_MORE = (
    "the change of a derivative of a number that a motion defines is a derivative of one order "
    "more, which no step gives a value yet, so far"
)
NO_JET_STEP = "the jet step gives a first derivative: one of a higher order has no step, so far"
ORDER_NESTED = (
    "a motion that defines numbers through order 2 holds numbers of motions of order 2 or more: "
    "declare top with order=2"
)
ORDER_FIELD = (
    "in a motion that defines numbers through order 3, field F is needed through order 3 here: "
    "declare it so"
)
HIGHER_HELD = (
    "a definition holds no derivative of order 2 or more of a number of another motion, so far"
)
OF_ITSELF = "only a number of the motion itself has a derivative in an argument, so far"
SAME_NUMBER = (
    "a number that a motion defines may stand only for the same number of the same motion, as "
    "written"
)


@pytest.fixture(scope="module")
def bending() -> Data:
    return written(TOP)


# --- What is said, and how it prints. ---


def test_a_derivative_of_order_two_or_three_is_said_in_words(bending: Data) -> None:
    """The order is printed with the numbers, and each index of a higher order has a line of its
    own after the first derivatives' lines, in one order of its own."""
    lines = resting_words(bending, NAME)
    assert lines[:7] == TOP_LINES
    assert lines[-1] == (
        "from the start on: top.y(p, w) [jet v1=2] - 1 == 0 and 2 * top.s(p, w) [jet y1=1, v1=1] "
        "== 0 and top.y(p, w) [jet y1=1, v1=2] == 0 and -w + top.y(p, w) [jet v1=1] == 0"
    )


def test_an_index_written_in_any_order_of_its_arguments_is_one_atom(bending: Data) -> None:
    """`[v1, y1]` and `[y1, v1]` are one count of each, and the counts print in the order of the
    arguments, those of 0 left out: `[v1, y1, v1]` prints `[jet y1=1, v1=2]`."""
    statement = statement_of(bending, NAME)
    assert statement["follows"][0]["order"] == 3
    indices = [statement["atoms"][n]["follow"][1:4:2] for n in follows_in(statement)]
    assert sorted(map(str, indices)) == sorted(
        map(str, [[0, [0, 2]], [2, [1, 1]], [0, [1, 2]], [0, 1]])
    )


def test_an_order_one_motion_is_written_as_before() -> None:
    """A motion of order 1 writes no `order`, prints no line of it, keeps its key, and spends the
    same work as before ADR 149: these are the units of the base, 341aef0e2."""
    from test_numbers_a_motion_defines import BALL

    data = written(BALL)
    assert all("order" not in one for s in data["statements"] for one in s.get("follows", []))
    assert [one.units for one in report(data)] == [
        *(14911, 27707, 42870, 39553, 8232, 18437, 24122, 24389, 39139, 32038, 2611, 11435),
    ]
    first = written(FIRST_ONLY)
    assert [one.units for one in report(first)] == [6679]
    assert not any("through order" in line for line in resting_words(first, "first_only"))


FIRST_ONLY = """
y, v, s, dy, dv = (unknown(n) for n in ("y", "v", "s", "dy", "dv"))
y1, v1, p, w = unknown("y1"), unknown("v1"), unknown("p"), unknown("w")
top = follow("top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)],
             clock=s, until=-v >= 0, along=[(v1, [(y, dy), (v, dv)])])


@theorem
def first_only():
    with stated("the top grows with the speed, at every start"):
        return goes(
            [(p, 0), (w, 0)],
            [w > 0],
            [ending("it is w", says(always=[top.end(y, by=v1)(p, w) - w == 0]))],
            example=[p == 0, w == 1],
        )
"""


def test_the_order_is_part_of_the_key_and_an_order_one_key_is_as_before(bending: Data) -> None:
    """Two motions alike but for their order are two: the key holds `("order", K)` before its last
    part, the tangents, which the chain rule reads at the end. An order-1 key has no such part."""
    with _opened(_Budget(10**9, "too much")):
        s = _read_statement(statement_of(bending, NAME))
        [d] = s.follows
        key = _key(s.atoms, d)
        plain = _key(s.atoms, replace(d, order=1))
    assert key[-2] == ("order", 3) and key[-1] == plain[-1]
    assert key[:-2] == plain[:-1] and len(plain) == 9


# --- A motion of order 2 with first derivatives proved, and a second one said beside. ---

BALL2_EXTRA = """


@theorem
def how_the_landing_bends_with_the_throw():
    with stated("the landing height bends with the throw as 0"):
        return goes(
            [(u, 0), (h, 0)], [u > 0, h > 0],
            [ending("flat", says(always=[flight.end(y, by=[u1, u1])(u, h) == 0]))],
            example=[u == 1, h == 1],
        )
"""


@pytest.fixture(scope="module")
def ball2() -> Data:
    """The flight of `test_numbers_a_motion_defines`, of order 2, with a second derivative named
    at the arguments of `ends` before its first derivatives are proved there."""
    from test_numbers_a_motion_defines import BALL

    program = BALL.replace(
        "    along=[(u1, [(y, dy), (v, dv)])],\n)",
        "    along=[(u1, [(y, dy), (v, dv)])],\n    order=2,\n)",
    )
    assert "order=2" in program
    # Named before any theorem is proved, so that `ends` at (u, h) meets it among the numbers there.
    program = program.replace(
        "falls = flight.motion", "curve = flight.end(y, by=[u1, u1])(u, h)\nfalls = flight.motion"
    )
    assert "curve = " in program
    return written(program + BALL2_EXTRA)


def test_a_motion_of_order_two_proves_its_numbers_and_first_derivatives_as_before(
    ball2: Data,
) -> None:
    """`ends` gives no fact of a second derivative at its arguments (the prover writes none), and
    the first derivatives are proved by the steps of ADR 119, at order 2 as at order 1."""
    checked = certificates.check(ball2)
    assert not checked.problems
    shown = {name: lines for name, [lines] in checked.theorems}
    assert shown["how_the_flight_time_changes_with_the_throw"][-1] == (
        "so: -u * flight.s(u, h) [jet u1=1] - flight.s(u, h) + flight.s(u, h) * flight.s(u, h) "
        "[jet u1=1] == 0"
    )
    assert shown["the_flight_time"][2].endswith(
        "; flight.y, flight.v, flight.s have derivatives in their arguments through order 2 "
        "wherever they have a value"
    )
    steps = json.dumps(statement_of(ball2, "the_flight_time")["proofs"])
    assert "[2, 0]" not in steps


# --- The refusals: each in a file changed by hand, checked by the second checker. ---


def test_ends_gives_no_value_to_a_derivative_of_order_two(ball2: Data) -> None:
    """`_number_at` finds the numbers themselves by `by` None: a tuple is not None, so the moment
    at which the flight ends, made a second derivative, is not found (K18)."""

    def second(statement: Data, data: Data) -> None:
        clock = next(n for n in follows_in(statement) if statement["atoms"][n]["follow"][1] == 2)
        statement["atoms"][clock]["follow"][3] = [2, 0]

    assert forged(ball2, "the_flight_time", second) == (
        "the moment at which it ends, flight.s, is not in the list of atoms"
    )


def test_the_jet_step_refuses_a_derivative_of_order_two(ball2: Data) -> None:
    """A jet step on a first derivative made a second one is refused before anything (K9)."""

    def second(statement: Data, data: Data) -> None:
        jet = next(n for n in follows_in(statement) if statement["atoms"][n]["follow"][3] == 0)
        statement["atoms"][jet]["follow"][3] = [2, 0]

    assert forged(ball2, "how_the_flight_time_changes_with_the_throw", second) == NO_JET_STEP


def test_a_number_used_from_another_statement_has_its_order_and_its_index(ball2: Data) -> None:
    """A claim used from another statement is of the same motion only with the same order (K5),
    and a second derivative stands only for the same index (K6)."""

    def no_order(statement: Data, data: Data) -> None:
        del statement["follows"][0]["order"]

    assert forged(ball2, "it_is_longer_in_the_air_than_up", no_order) == SAME_NUMBER

    def other_index(statement: Data, data: Data) -> None:
        for n in follows_in(statement):
            statement["atoms"][n]["follow"][3] = [1, 1]

    assert forged(ball2, "it_is_longer_in_the_air_than_up", other_index) == SAME_NUMBER


@pytest.mark.parametrize(
    ("by", "order", "words"),
    [
        (
            [0, 4],
            None,
            "a derivative of order 4 of a number of a motion of order 3: declare order=4",
        ),
        (
            [2, 2],
            None,
            "a derivative of order 4 of a number of a motion of order 3: declare order=4",
        ),
        (
            [0, 2],
            "drop",
            "a derivative of order 2 of a number of a motion of order 1: declare order=2",
        ),
        ([0, 2, 0], None, ONE_COUNT_EACH),
        ([2], None, ONE_COUNT_EACH),
        ([0, 1], None, COUNTS),
        ([0, 0], None, COUNTS),
        ([], None, COUNTS),
        ([-1, 3], None, COUNTS),
        ([True, 1], None, COUNTS),
        ([1.0, 1], None, COUNTS),
        (
            [0, 13],
            12,
            "a derivative of order 13 of a number of a motion of order 12: declare order=13",
        ),
    ],
    ids=[
        "past",
        "past-mixed",
        "no-order",
        "too-long",
        "too-short",
        "of-order-one",
        "of-order-zero",
        "empty",
        "below-zero",
        "a-truth",
        "a-float",
        "past-12",
    ],
)
def test_an_index_is_read_against_its_motion(
    bending: Data, by: list[Any], order: Any, words: str
) -> None:
    """K1, K2, K12: a list `by` is counts, one for each argument, of 2 or more in all, and of an
    order its motion has."""

    def changed(statement: Data, data: Data) -> None:
        with_by(statement, by)
        if order == "drop":
            del statement["follows"][0]["order"]
        elif order is not None:
            statement["follows"][0]["order"] = order

    assert forged(bending, NAME, changed) == words


@pytest.mark.parametrize("order", [13, 0, 1, -2, True, 2.0, "2", None])
def test_an_order_is_two_to_twelve_or_none(bending: Data, order: Any) -> None:
    """K13: order 1 is written by leaving it out, so a motion of order 1 has one form."""

    def changed(statement: Data, data: Data) -> None:
        statement["follows"][0]["order"] = order

    assert forged(bending, NAME, changed) == ORDER_OF_A_MOTION


def test_a_derivative_of_order_two_is_of_a_number_of_the_motion_itself(bending: Data) -> None:
    """K3: a number of a tangent has no derivative, of any order, so far."""

    def of_a_tangent(statement: Data, data: Data) -> None:
        number = statement["atoms"][follows_in(statement)[0]]
        number["follow"][1] = statement["follows"][0]["unknowns"].index(named(statement, "dy"))

    assert forged(bending, NAME, of_a_tangent) == OF_ITSELF


NO_ALONG = """
y, v, s = unknown("y"), unknown("v"), unknown("s")
y1, v1, p, w = unknown("y1"), unknown("v1"), unknown("p"), unknown("w")
top = follow(
    "top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)], clock=s,
    until=-v >= 0, order=2,
)


@theorem
def it_bends():
    with stated("the height at the top bends with the speed as 1"):
        return goes(
            [(p, 0), (w, 0)], [w > 0],
            [ending("it bends", says(always=[top.end(y, by=[v1, v1])(p, w) - 1 == 0]))],
            example=[p == 0, w == 1],
        )
"""


def test_a_derivative_of_order_two_asks_for_no_tangents() -> None:
    """A derivative of order 2 has no step, so it asks for no tangents; a first derivative still
    needs its own, at any order (F4), in a statement that is shown, so the jet step never meets
    one without them. In an open one it is said, and asks for none either (ADR 155)."""
    data = written(NO_ALONG)
    assert resting_words(data, "it_bends")[-1] == (
        "from the start on: top.y(p, w) [jet v1=2] - 1 == 0"
    )
    first = copy.deepcopy(data)
    with_by(statement_of(first, "it_bends"), 1)
    assert certificates.check(first).problems == []

    def shown(statement: Data, data: Data) -> None:
        with_by(statement, 1)
        del statement["open"]

    assert forged(data, "it_bends", shown) == (
        "a derivative in an argument needs the derivatives of the motion in it: give them"
    )


def test_a_derivative_of_order_two_is_in_no_rate(ball2: Data) -> None:
    """K4: in no rate, with the words of a motion of order 2 or more; of order 1 the words are
    those of ADR 120."""
    from test_numbers_a_motion_defines import ADDS_UP, BALL

    program = BALL.replace(
        "    along=[(u1, [(y, dy), (v, dv)])],\n)",
        "    along=[(u1, [(y, dy), (v, dv)])],\n    order=2,\n)",
    )
    adding = written(program + ADDS_UP.split("waved = ")[0])

    def second(statement: Data, data: Data) -> None:
        for n in follows_in(statement):
            if statement["atoms"][n]["follow"][3] is None:
                statement["atoms"][n]["follow"][3] = [2, 0]

    assert forged(adding, "the_time_in_the_air_adds_up", second) == (
        "a derivative of a number that a motion defines is in no rate, so far"
    )
    in_a_rate = (
        TOP
        + """

@theorem
def it_adds_up():
    return lasts(
        [(p, 1), (w, top.end(y, by=[v1, v1])(p, 1))], always=[], never_falls=[p >= 0],
        example=[p == 0, w == 0],
    )
"""
    )
    assert (
        problem(in_a_rate) == "a derivative of a number that a motion defines is in no rate, so far"
    )


def test_what_is_given_speaks_of_no_derivative_of_order_two(bending: Data) -> None:
    """K11: as of any number that a motion defines (ADR 126)."""

    def given(statement: Data, data: Data) -> None:
        jet = follows_in(statement)[0]
        statement["given"].append([">", [["1", [[jet, 1]]]]])

    assert forged(bending, NAME, given) == (
        "what is given speaks of no number that a motion defines: say it in the claim"
    )


@pytest.fixture(scope="module")
def no_air() -> Data:
    """The top of a free ball of `test_defined_numbers_in_claims`, of order 2: a claim that lasts
    holds its numbers at arguments that move, so the chain rule reads its first derivatives."""
    from test_defined_numbers_in_claims import TOP as FREE

    program = FREE.replace(
        "    until=-v >= 0,\n    along=", "    until=-v >= 0,\n    order=2,\n    along="
    )
    assert "order=2" in program
    return written(program)


def test_the_change_of_a_derivative_of_order_two_is_refused(no_air: Data) -> None:
    """K7, K17: a claim that a motion keeps, with a second derivative at arguments that move."""

    def second(statement: Data, data: Data) -> None:
        # Beside top.y(p, w), its derivative of order 2 at the same arguments, less in the claim;
        # every proof shows 0 >= 0, so that the checker's own change of the claim is what is asked.
        atoms = statement["atoms"]
        [number] = [
            n
            for n in follows_in(statement)
            if atoms[n]["follow"][1] == 0 and atoms[n]["follow"][3] is None
        ]
        atoms.append({"follow": [*atoms[number]["follow"][:3], [1, 1]]})
        claim = [">=", [*statement["always"][0][1], ["-1", [[len(atoms) - 1, 1]]]]]
        statement["always"], statement["start"] = [claim], [claim]
        statement["proofs"] = [[["sum", ">=", [], []]] for _ in statement["proofs"]]

    assert forged(no_air, "the_top_with_no_air_never_rises", second) == ONE_ORDER_MORE


def test_the_chain_rule_finds_no_first_derivative_in_one_of_order_two() -> None:
    """K8: the change of a number whose argument moves needs its first derivative there; a
    derivative of order 2 in the same argument is not it."""
    p, w = Atom("unknown", "p"), Atom("unknown", "w")
    key: tuple[object, ...] = ("m", 2, 1, (), (), 1, (), False, ("order", 2), ((0, 0, 2),))
    members: tuple[Polynomial, ...] = (_atom(0),)
    number = Atom("follow", "m.x", members=members, follow=Follow(0, 0, None, key=key, order=2))
    second = Atom("follow", "m.x", members=members, follow=Follow(0, 0, (2,), key=key, order=2))
    with _opened(_Budget(10**6, "too much")), pytest.raises(Refused) as refused:
        _follow_change([p, w, number, second], number, {0: _number(1)}, set())
    assert str(refused.value) == (
        "the change of a number that a motion defines needs its derivative in each argument that "
        "moves, at the same arguments, among the atoms"
    )


# --- A motion of order 2 or more: a field or another's number of its order (ADR 151). ---


def test_a_motion_of_order_two_holds_a_field_of_order_two() -> None:
    """A field is C^r and no more: a motion of order K holds a field F(x) of order K at least (ADR
    151; W5-K refused every field here). Both checkers say so, in the second checker's words."""
    from test_fields_inside_a_definition import ONLY, TURN

    order_two = TURN.replace("at_time=2 * pi_angle,", "at_time=2 * pi_angle, order=2,")
    assert written(order_two + ONLY)
    assert problem(
        order_two.replace("at_time=2 * pi_angle, order=2,", "at_time=2 * pi_angle, order=3,") + ONLY
    ) == (ORDER_FIELD)
    data = written(TURN + ONLY)

    def of_order_three(statement: Data, data: Data) -> None:
        statement["follows"][0]["order"] = 3

    assert forged(data, "a_number", of_order_three) == ORDER_FIELD


def test_a_motion_of_order_two_holds_a_number_of_one_of_order_two() -> None:
    """Nor a number of an earlier definition of a lower order (ADR 145, 151), nor a derivative of
    order 2 of one."""
    from test_definitions_inside_rates import DRIFT, GOAL
    from test_definitions_inside_rates import TOP as UP

    assert problem(UP + DRIFT.replace("at_time=1,", "at_time=1, order=2,") + GOAL) == ORDER_NESTED
    data = written(UP + DRIFT + GOAL)

    def of_order_two(statement: Data, data: Data) -> None:
        statement["follows"][1]["order"] = 2

    assert forged(data, "the_gathered_time", of_order_two) == ORDER_NESTED

    def holds_a_second(statement: Data, data: Data) -> None:
        statement["follows"][0]["order"] = 2
        # The number of `top` in the rate of z, at drift's own unknowns p and w.
        rate = statement["follows"][1]["rates"][2]
        [[_, [[inner, _]]]] = rate
        statement["atoms"][inner]["follow"][3] = [1, 1]

    assert forged(data, "the_gathered_time", holds_a_second) == HIGHER_HELD


def test_a_kind_that_is_not_proven_smooth_is_refused_by_name() -> None:
    """Step 6 asks every atom, as written, to be of `_OF_EVERY_ORDER`: a kind to come that is not
    smooth, such as a least over a window, is refused by its name, and nothing is asked of order
    1."""
    x, s, a = Atom("unknown", "x"), Atom("unknown", "s"), Atom("unknown", "a")
    floor = Atom("floor", of={((0, 1),): Fraction(1)})
    d = Definition("m", (0, 1), (2,), (_atom(3), _number(1)), ({}, {}), 1, _atom(1))
    with _opened(_Budget(10**6, "too much")):
        _ask_smooth([x, s, a, floor], replace(d, rates=(_number(1), _number(1))), frozenset())
        with pytest.raises(Refused) as refused:
            _ask_smooth([x, s, a, floor], d, frozenset())
    assert str(refused.value) == (
        "a motion of order 2 or more is made of atoms that are smooth wherever they have a value, "
        "and one of the kind floor is not proven so, so far"
    )


def test_the_smooth_kinds_are_those_of_a_definition() -> None:
    """A kind added to `_OWN` fails this, and has to be argued smooth or left out of
    `_OF_EVERY_ORDER`."""
    assert _OF_EVERY_ORDER == _OWN
    assert set(_OF_EVERY_ORDER) == {
        *("unknown", "pi", "sin", "cos", "root", "inverse", "exp", "log", "atan", "erf_integral"),
    }


# --- Each smooth kind is closed under every order: the walk of step 3 to order 6. ---

CLOSED = {
    "every": """lambda: [
        (x, v + atan(w)),
        (v, -sin(x) - x / sqrt(1 + x**2) + erf(v) + log(1 + w**2) + exp(-x) * w),
        (w, -w + cos(v) * c1), (c1, x), (c2, 1 / (1 + w**2)), (c3, 1 / (1 + v**2)), (s, 1),
    ], of=[a, b], start=[(x, a), (v, b), (w, 0), (c1, 0), (c2, 0), (c3, 0), (s, 0)], clock=s,
    until=lambda: x - 2 + 1 / (1 + v**2) >= 0,
    where=[3 + x**2 > 0, 1 + v**2 > 0, 2 + w**2 > 0, 1 + x**2 > 0]""",
    "absolute": """lambda: [(x, v), (v, -x**2 / abs(x)), (s, 1)], of=[a, b],
    start=[(x, a), (v, b), (s, 0)], clock=s, until=x - 3 >= 0, where=[x != 0]""",
    "root_of_a_root": """lambda: [(x, v), (v, -(1 + sqrt(1 + v**2)) / sqrt(1 + sqrt(1 + v**2))
        + (1 + v**2) / sqrt(1 + v**2)), (s, 1)], of=[a, b], start=[(x, a), (v, b), (s, 0)],
    clock=s, until=x - 3 >= 0""",
    "root_of_an_argument": """lambda: [(x, a / sqrt(a)), (v, 0), (s, 1)], of=[a, b],
    start=[(x, 0), (v, b), (s, 0)], clock=s, until=x - 3 >= 0, where=[a > 0]""",
    "timed_root": """lambda: [(x, sqrt(a) * x), (v, 0), (s, 1)], of=[a, b],
    start=[(x, 1), (v, b), (s, 0)], clock=s, at_time=lambda: sqrt(a), where=[a > 0]""",
    "wave_of_a_wave": """lambda: [(x, sin(cos(v))), (v, -x), (s, 1)], of=[a, b],
    start=[(x, a), (v, b), (s, 0)], clock=s, until=x - 3 >= 0""",
    "atan_of_a_root": """lambda: [(x, atan(sqrt(1 + v**2))),
        (v, -x * (1 + v**2) / sqrt(1 + v**2)), (w, 1 / (1 + sqrt(1 + v**2) ** 2)), (s, 1)],
    of=[a, b], start=[(x, a), (v, b), (w, 0), (s, 0)], clock=s, until=x - 3 >= 0""",
}
"""A motion for each smooth kind, and for the cases a review named: abs with one over it, a root
of a root, a root of an argument alone, a time with a root, a wave of a wave, atan of a root."""

CLOSED_HEAD = """
x, v, w, c1, c2, c3, s = (unknown(n) for n in ("x", "v", "w", "c1", "c2", "c3", "s"))
a, b, p, q = unknown("a"), unknown("b"), unknown("p"), unknown("q")
"""


@pytest.mark.parametrize("name", list(CLOSED))
def test_a_motion_of_each_smooth_kind_needs_nothing_new_at_any_order(name: str) -> None:
    """ADR 149's argument: each atom that a derivative of order 2 to 6 of a rate or of `until`,
    along every unknown and argument, asks for is in the rates, or is asked for at order 1, or has
    a value whatever is true, and is of `_OF_EVERY_ORDER`. So what step 3 asks at order 1 is all
    that any order asks, and the motion is smooth where its rates have a value. It fails if
    `_atom_rate` comes to ask for an atom of another kind, or for one that order 1 does not ask
    for."""
    program = (
        CLOSED_HEAD
        + f"""
d = follow("{name}", {CLOSED[name]}, order=6)


@theorem
def said():
    with stated("it is said"):
        return goes([(p, 0), (q, 0)], [q > 0],
            [ending("it is", says(always=[d.end(x, by=[a, b, b, a, a, b])(p, q) == 0]))],
            example=[p == 1, q == 1])
"""
    )
    data = written(program)
    with _opened(_Budget(10**12, "too much")):
        s = _read_statement(data["statements"][-1])
        atoms = s.atoms
        [d] = s.follows
        base, axes = d.base(), (*d.base(), *d.arguments)
        formulas = [*(d.rate(y) for y in base), d.until]
        first: set[int] = set()
        for one in formulas:
            for y in axes:
                _change(atoms, one, {y: _number(1)}, first)
        allowed = _reachable(atoms, *(d.rate(y) for y in base), *(_atom(n) for n in first))
        frontier: dict[object, Polynomial] = {tuple(sorted(one.items())): one for one in formulas}
        for _ in range(2, 7):
            needed: set[int] = set()
            after: dict[object, Polynomial] = {}
            for one in frontier.values():
                for y in axes:
                    found = _change(atoms, one, {y: _number(1)}, needed)
                    if found:
                        after[tuple(sorted(found.items()))] = found
            assert all(n in allowed or _has_a_value(atoms, n, s.values) for n in needed)
            assert all(
                atoms[n].kind in _OF_EVERY_ORDER
                for n in _reachable(atoms, *(_atom(n) for n in needed))
            )
            frontier = after


# --- A bound of order K on a number of a motion of order K (ADR 147). ---


def bounded(order: int | None, orders: list[int], by: Any = None, unknown: str = "") -> Data:
    """The open goal of `test_defined_numbers_in_claims`, its claim made a bound by hand, as in
    `test_bounded_partials`, with the motion of order `order` (None leaves it out)."""
    from conftest import add_normalized_construction
    from test_bounded_partials import term
    from test_defined_numbers_in_claims import MEETS

    result = check("from totum import *\n" + MEETS, "meets.totum.py")
    book = Book()
    for one in result.theorems:
        book.add(one)
    found: Data = json.loads(json.dumps(book.data()))
    statement = copy.deepcopy(statement_of(found, "from_here_it_stays_below_h"))
    if order is not None:
        statement["follows"][0]["order"] = order
    atoms = statement["atoms"]
    number = next(n for n, one in enumerate(atoms) if "follow" in one)
    p, w = named(statement, "p"), named(statement, "w")
    at_slots = copy.deepcopy(atoms[number])
    at_slots["follow"][3] = by
    if unknown:
        at_slots["follow"][1] = statement["follows"][0]["unknowns"].index(named(statement, unknown))
    first = len(atoms)
    at_slots["follow"][2] = [[term(1, (first, 1))], [term(1, (first + 1, 1))]]
    atoms += [{"name": "ps"}, {"name": "ws"}, at_slots]
    atoms.append(
        {
            "partials": {
                "slots": [first, first + 1],
                "of": [1],
                "orders": orders,
                "formulas": [[term(1, (first + 2, 1))]],
                "at": [[term(1, (p, 1))], [term(1, (w, 1))]],
            }
        }
    )
    statement["always"] = [[">=", [term(1, (0, 1)), term(-1, (first + 3, 1))]]]
    statement.pop("construction")
    data: Data = add_normalized_construction(
        {
            "format": 2,
            "theorems": [{"name": "below_h", "file": "", "shows": [0]}],
            "statements": [statement],
        }
    )
    return data


def bound_problem(data: Data) -> str:
    [found] = certificates.check(data).problems
    return found.removeprefix("below_h: ")


def test_a_bound_of_order_k_reads_a_number_of_a_motion_of_order_k() -> None:
    """ADR 147's b <= 1 is b <= K for a motion of order K, of the number itself; of order 1 its
    words are as they were."""
    data = bounded(3, [0, 3])
    checked = certificates.check(data)
    assert not checked.problems
    [(_, [lines], _)] = checked.resting
    assert lines[-1] == (
        "so: top.y(p, w) and each of its partial derivatives in w through order 3 has a value, "
        "not above H and not below -H"
    )
    assert bound_problem(bounded(3, [0, 4])) == (
        "a bound on partial derivatives of order 4 of a number of motion top needs a motion of "
        "order 4: declare it so"
    )
    assert bound_problem(bounded(None, [0, 2])) == (
        "a number that a motion defines has derivatives through order 1, so far: a bound on its "
        "partial derivatives is of order 1 at most"
    )


@pytest.mark.parametrize("by", [0, [2, 0]], ids=["first", "second"])
def test_a_bound_is_of_a_number_itself_and_not_of_a_derivative(by: Any) -> None:
    """Of a motion of order 2 or more, a derivative of a number is in no bound's template."""
    assert bound_problem(bounded(3, [0, 1], by)) == (
        "a bound on partial derivatives is of a number that a motion defines itself, and not of a "
        "derivative of it, so far"
    )


def test_a_bound_of_order_two_is_of_a_number_of_the_motion_itself() -> None:
    """The words say the order of the numbers of the motion itself alone, so a bound of order 2
    or more is of one of them; of order 1 a tangent's number is taken, as ADR 147 takes it."""
    assert bound_problem(bounded(3, [0, 2], unknown="a1")) == (
        "a bound on partial derivatives of order 2 or more is of a number of the motion itself, "
        "and not of one of its derivatives in an argument, so far"
    )
    assert not certificates.check(bounded(3, [0, 1], unknown="a1")).problems


def test_around_same_for_all_the_order_of_a_bound_is_asked_inside() -> None:
    """The statement around same_for_all is read before the one inside reads its definitions, so
    its atoms have no order yet: it asks nothing of the order, and the one inside asks all of it,
    with its definitions, of the same atoms (review F4 of W6-K2)."""
    from totum.certificates.atoms import Bound
    from totum.certificates.bounded_partials import _ask_template

    slot = Atom("unknown", "u_slot")
    number = Atom(
        "follow", "top.s", members=(_atom(0),), follow=Follow(0, 0, None, key=("k",), order=1)
    )
    bound = Bound(slots=(0,), of=(0,), least=0, most=2, formulas=(_atom(1),))
    with _opened(_Budget(10**6, "too much")):
        _ask_template([slot, number], bound, at_every_point=False, follows=())
        d = Definition("top", (2,), (3,), (_number(1),), ({},), 2, _atom(2))
        with pytest.raises(Refused) as refused:
            _ask_template([slot, number], bound, at_every_point=False, follows=(d,))
    assert str(refused.value) == (
        "a number that a motion defines has derivatives through order 1, so far: a bound on its "
        "partial derivatives is of order 1 at most"
    )


# --- The prover refuses what the second checker refuses, in its words. ---


@pytest.mark.parametrize(
    ("change", "words"),
    [
        (("order=3", "order=13"), ORDER_OF_A_MOTION),
        (("order=3", "order=0"), ORDER_OF_A_MOTION),
        (("order=3", "order=True"), ORDER_OF_A_MOTION),
        (("order=3", 'order="2"'), ORDER_OF_A_MOTION),
        (
            ("by=[v1, y1, v1]", "by=[v1, y1, v1, v1]"),
            "a derivative of order 4 of a number of a motion of order 3: declare order=4",
        ),
        (
            ("top.end(y, by=[v1, v1])", "top.end(y, by=[v1])"),
            "a derivative of order 1 is in one argument: write it by=a, and not as a list",
        ),
        (
            ("top.end(y, by=[v1, v1])", "top.end(dy, by=[v1, v1])"),
            OF_ITSELF,
        ),
        (
            ("top.end(y, by=[v1, v1])", "top.end(y, by=[v1, p])"),
            "p is not an argument of the motion top",
        ),
        (
            ("top.end(y, by=[v1, v1])", "top.end(y, by=[])"),
            "a derivative is in at least one argument: write by=a, or a list of two or more",
        ),
    ],
    ids=[
        *("13", "0", "a-truth", "a-text", "past", "one", "of-a-tangent", "not-an-argument"),
        "none",
    ],
)
def test_the_prover_refuses_what_the_checker_refuses(change: tuple[str, str], words: str) -> None:
    assert change[0] in TOP
    assert problem(TOP.replace(*change)) == words


def test_the_prover_refuses_the_change_of_a_derivative_of_order_two() -> None:
    """Its chain rule gives no rate of one at arguments that move, in the checker's words."""
    from totum.prover.core.unknowns import _alone

    names: dict[str, Any] = {}
    exec("from totum import *\n" + TOP.split("@theorem")[0], names)
    top, y, v1, p, w = (names[one] for one in ("top", "y", "v1", "p", "w"))
    jet = top.end(y, by=[v1, v1])(p, w)
    moving = _alone(p)
    assert moving is not None
    with pytest.raises(ChemError) as refused:
        jet.change({moving.number: 1 + 0 * p})
    assert str(refused.value) == "top.y(p, w) [jet v1=2]: " + ONE_ORDER_MORE


def test_follow_takes_an_order_of_one_as_none() -> None:
    """`order=1` is the default: the file is the one without it."""
    with_one = FIRST_ONLY.replace("(v, dv)])])", "(v, dv)])], order=1)")
    assert with_one != FIRST_ONLY
    assert written(with_one) == written(FIRST_ONLY)


def test_a_motion_of_order_twelve_reads_as_one_of_order_two(bending: Data) -> None:
    """The order is a bound that is declared, not a cost: no work depends on it."""

    def of_order(order: int) -> list[int]:
        data = copy.deepcopy(bending)
        statement_of(data, NAME)["follows"][0]["order"] = order
        return [one.units for one in report(data)]

    assert of_order(12) == of_order(3)


# --- Review R1: around same_for_all, in files the second checker reads. ---


@pytest.mark.parametrize(
    ("order", "orders", "words"),
    [
        (3, [0, 3], None),
        (
            3,
            [0, 4],
            "a bound on partial derivatives of order 4 of a number of motion top needs a motion "
            "of order 4: declare it so",
        ),
        (
            None,
            [0, 2],
            "a number that a motion defines has derivatives through order 1, so far: a bound on "
            "its partial derivatives is of order 1 at most",
        ),
    ],
    ids=["taken", "past-its-order", "of-order-one"],
)
def test_around_same_for_all_the_statement_inside_asks_the_order_of_a_bound(
    order: int | None, orders: list[int], words: str | None
) -> None:
    """The file of `test_bounded_partials`, alone, under `same_for_all` with one claim, and with
    two claims under one choice: the statement around is read before the one inside reads the
    definitions, which then asks the order of each bound of the one table (review F4 of W6-K2)."""
    from test_bounded_partials import _bounded_under_a_choice
    from test_defined_numbers_in_claims import MEETS

    result = check("from totum import *\n" + MEETS, "meets.totum.py")
    book = Book()
    for one in result.theorems:
        book.add(one)
    found: Data = json.loads(json.dumps(book.data()))
    statement = copy.deepcopy(statement_of(found, "from_here_it_stays_below_h"))
    if order is not None:
        statement["follows"][0]["order"] = order
    number = follows_in(statement)[0]
    p, w = named(statement, "p"), named(statement, "w")
    files = _bounded_under_a_choice(statement, number, p, w)
    assert len(files) == 3
    for data in files:
        for one in data["statements"][0]["atoms"]:
            if "partials" in one:
                one["partials"]["orders"] = orders
        problems = certificates.check(data).problems
        if words is None:
            assert problems == []
        else:
            assert [one.split(": ", 1)[1] for one in problems] == [words]


# --- Review R2: the readers that a tuple index meets only in memory. ---


def test_the_jets_of_a_jet_step_are_first_derivatives_alone() -> None:
    """`_jets` finds the first derivatives in one argument: a tuple index is never one."""
    from types import SimpleNamespace

    from totum.certificates.follow_steps import _jets

    p = Atom("unknown", "p")
    at: tuple[Polynomial, ...] = (_atom(0),)
    first = Atom("follow", "m.x", members=at, follow=Follow(0, 0, 0, key=("k",)))
    second = Atom("follow", "m.x", members=at, follow=Follow(0, 0, (2,), key=("k",), order=2))
    run = SimpleNamespace(atoms=[p, first, second], same=lambda a, b: a == b)
    with _opened(_Budget(10**6, "too much")):
        assert _jets(run, 0, 0, at) == {1: _atom(1)}  # type: ignore[arg-type]


def test_two_indices_are_two_keys_across_statements() -> None:
    """`steps._atom_key`, which reads atoms across statements, keeps every index apart."""
    from totum.certificates.steps import _atom_key

    p = Atom("unknown", "p")
    at: tuple[Polynomial, ...] = (_atom(0), _atom(0))

    def key(by: Any) -> object:
        atom = Atom("follow", "m.x", members=at, follow=Follow(0, 0, by, key=("k",), order=2))
        with _opened(_Budget(10**6, "too much")):
            return _atom_key([p, atom], 1)

    keys = [key(None), key(0), key(1), key((2, 0)), key((1, 1)), key((0, 2))]
    assert len(set(keys)) == len(keys)
    assert key((1, 1)) == key((1, 1))


# --- Review R7, R9. ---


def test_a_tangents_number_of_a_motion_of_order_two_has_no_change_in_its_own_words() -> None:
    """A number of a derivative of the motion, at an argument that moves, is refused as one."""
    p, w = Atom("unknown", "p"), Atom("unknown", "w")
    key: tuple[object, ...] = ("m", 3, 1, (), (), 1, (), False, ("order", 2), ((0, 0, 2),))
    members: tuple[Polynomial, ...] = (_atom(0),)
    tangent = Atom("follow", "m.w", members=members, follow=Follow(0, 2, None, key=key, order=2))
    with _opened(_Budget(10**6, "too much")), pytest.raises(Refused) as refused:
        _follow_change([p, w, tangent], tangent, {0: _number(1)}, set())
    assert str(refused.value) == (
        "a number of a derivative of a motion that defines numbers changes by a derivative of one "
        "order more, which no step gives a value yet, so far"
    )


def test_atan_in_a_rate_needs_one_over_one_and_its_square_there() -> None:
    """One over 1 + p^2, atan's sibling, has no value whatever is true, so step 3 asks it to be in
    the rates: the closure walk rests on it (review F3 of the design)."""
    program = (
        CLOSED_HEAD
        + """
d = follow("m", [(x, atan(v)), (v, -x), (s, 1)], of=[a, b], start=[(x, a), (v, b), (s, 0)],
           clock=s, until=x - 3 >= 0, order=2)
"""
    )
    assert problem(program) == (
        "the rates, or the formula at which it ends, may have no derivative where the motion goes: "
        "what that needs is not in the rates of the motion itself"
    )
