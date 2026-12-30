"""Derivatives in the start, and first derivatives of defined numbers, said and not worked out.

ADR 155. In a stated `goes` or `tells`, `tangent(..., said=True)` writes the moves and the blocks
of the derivatives in the start, and no rate or start of any block: the checker asks only what
makes them exist (`tangents._check_said_in_start`). In any open statement, a first derivative of
a number that a motion defines asks for no tangents (`follows._check_definitions`). Nothing reads
such a statement as shown. Each way in which a file could make the checker take a false claim of
them is a file changed by hand here, refused by the second checker alone, in its words.
"""

import copy
import json
from textwrap import dedent
from typing import Any

import pytest
from test_named_subexpressions import named, not_written, opened

from totum import certificates
from totum.certificates import tangents
from totum.certificates.formulas import _Budget, _has_a_value
from totum.certificates.polynomials import _atom
from totum.certificates.work import recording
from totum.checking.checker import check
from totum.errors import ChemError
from totum.prover.witness.book import Book

# The programs are proved once, in one process, for all the tests that change their files.
pytestmark = pytest.mark.xdist_group("derivatives_in_the_start_said")

Data = dict[str, Any]


def ran(program: str) -> Any:
    return check("from totum import *\n" + dedent(program), "said.totum.py")


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    assert certificates.check(found).problems == []
    return found


def refused(program: str) -> str:
    """Why the prover refuses a program."""
    result = ran(program)
    assert not result.ok, "it was accepted"
    message: str = result.problems[0].message
    return message


def why(data: Data) -> str:
    """Why the second checker alone refuses a file, without the theorem's name."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


def spent(data: Data) -> list[int]:
    """The work that the second checker spends on each statement of a file (ADR 129)."""
    with recording() as records:
        assert not certificates.check(copy.deepcopy(data)).problems
    return [record.units for record in records]


def stated(data: Data, rule: str = "goes") -> Data:
    """The open statement of a rule in a file."""
    found: Data = next(s for s in data["statements"] if s["rule"] == rule and "open" in s)
    return found


def atom(statement: Data, name: str) -> int:
    return next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == name)


def p(*terms: tuple[int | str, dict[int, int]]) -> list[Any]:
    """A polynomial as the file writes it, from (coefficient, {atom: power}) pairs."""
    return [[str(c), [[a, n] for a, n in sorted(m.items())]] for c, m in terms]


def ball(order: int, field_order: int | None) -> str:
    """A ball in any potential V of three coordinates, and the derivatives through `order` of its
    state in the start along one direction, said, in a stated goes."""
    letters = "abcefg"
    blocks = [f"{c}{k}" for k in range(1, order + 1) for c in letters]
    state = ["q1", "q2", "q3", "u1", "u2", "u3"]
    along = ", ".join(
        "(" + ", ".join([x] + [f"{letters[i]}{k}" for k in range(1, order + 1)]) + ")"
        for i, x in enumerate(state)
    )
    return f"""
q1, q2, q3, u1, u2, u3, t = (unknown(n) for n in ("q1", "q2", "q3", "u1", "u2", "u3", "t"))
y1, y2, y3 = unknown("y1"), unknown("y2"), unknown("y3")
{", ".join(blocks)} = (unknown(n) for n in {tuple(blocks)!r})
V = field("V", "1", of=[y1, y2, y3], order={field_order})
pull = [(q1, u1), (q2, u2), (q3, u3), (u1, -partial(V(q1, q2, q3), q1)),
        (u2, -partial(V(q1, q2, q3), q2)), (u3, -partial(V(q1, q2, q3), q3)), (t, 1)]
bent = tangent(pull, along=[{along}], direction=[1, 0, 0, 0, 0, 0], said=True)


@theorem
def it_is_a_number():
    with stated("the derivative in the start is a number at every moment"):
        return goes(bent, [q1 == 1, q2 == 0, q3 == 0, u1 == 0, u2 == 1, u3 == 0, t == 0],
                    [ending("it is", says(always=[a{order}**2 >= 0]))])
"""


SWING = """
q, w, t = unknown("q"), unknown("w"), unknown("t")
L, g, q0 = unknown("L", above=0), unknown("g", above=0), unknown("q0")
a1, a2, a3, a4, a5, a6 = (unknown(f"a{n}") for n in range(1, 7))
b1, b2, b3, b4, b5, b6 = (unknown(f"b{n}") for n in range(1, 7))
swing = tangent(
    [(q, w), (w, -(g / L) * sin(q)), (t, 1)],
    along=[(q, a1, a2, a3, a4, a5, a6), (w, b1, b2, b3, b4, b5, b6)], moving=L, said=True,
)


@theorem
def in_its_length():
    with stated("how the swing changes with its length, to order 6"):
        return goes(swing, [q == q0, w == 0, t == 0],
                    [ending("it is", says(always=[a6**2 + b6**2 >= 0]))])
"""
"""A pendulum whose length L is moved, said to order 6: the start that is moved prints outright."""

CLOCK = """
x, v, t, z = unknown("x"), unknown("v"), unknown("t"), unknown("z")
a1, a2, b1, b2 = unknown("a1"), unknown("a2"), unknown("b1"), unknown("b2")
F = field("F", "1", of=[z], order=ORDER)
pushed = tangent([(x, v), (v, -x + F(t)), (t, 1)], along=[(x, a1, a2), (v, b1, b2)],
                 direction=[1, 0], said=True)


@theorem
def it_is_a_number():
    with stated("the pushed spring's derivative is a number"):
        return goes(pushed, [x == 1, v == 0, t == 0], [ending("it is", says(always=[a2**2 >= 0]))])
"""
"""A spring pushed by any F of the time: the field is at the clock, which the start does not
move."""

SPRING = """
x, v, c = unknown("x"), unknown("v"), unknown("c")
a1, b1 = unknown("a1"), unknown("b1")
spring = [(x, v), (v, -x)]
bent = tangent(spring, along=[(x, a1), (v, b1)], direction=[1, 0], said=True)
round_ = ending("it goes round", says(always=[a1**2 + b1**2 - 1 == 0]))
"""

TELLS = (
    SPRING
    + """

@theorem
def it_goes_round():
    with stated("the derivative in the start goes round the circle"):
        return tells(bent, [x == c, v == 0], [round_])
"""
)

GOES = (
    SPRING
    + """

@theorem
def it_goes_round():
    with stated("the derivative in the start goes round the circle"):
        return goes(bent, [x == c, v == 0], [round_])
"""
)

# The same, with a1 and b1 fixed numbers: split by a comparison of c, each side stated.
FIXED_SIDES = """
x, v, c = unknown("x"), unknown("v"), unknown("c")
a1, b1 = unknown("a1"), unknown("b1")
spring = [(x, v), (v, -x)]
round_ = ending("it goes round", says(always=[a1**2 + b1**2 - 1 == 0]))


@theorem
def when_up():
    with given(c > 0), stated("it goes round"):
        return goes(spring, [x == c, v == 0], [round_])


@theorem
def when_down():
    with given(c <= 0), stated("it goes round"):
        return goes(spring, [x == c, v == 0], [round_])


@theorem
def either_way():
    return goes(spring, [x == c, v == 0], [round_], by=either_fixed(c > 0, when_up, when_down))
"""

# A method that goes by a stated one, with a1 and b1 exact numbers.
FIXED_METHOD = """
x, v, c = unknown("x"), unknown("v"), unknown("c")
a1, b1 = unknown("a1"), unknown("b1")
spring = [(x, v), (v, -x)]
round_ = ending("it goes round", says(always=[a1**2 + b1**2 - 1 == 0]))


@theorem
def a_method():
    with stated("it goes round"):
        return tells(spring, [x == c, v == 0], [round_])


@theorem
def by_it():
    return tells(spring, [x == c, v == 0], [round_], goes_by(a_method))
"""

TOP = """
y, v, s, y1, v1 = (unknown(n) for n in ("y", "v", "s", "y1", "v1"))
top = follow("top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, START), (v, v1), (s, 0)],
             clock=s, until=-v >= 0)
a, b = unknown("a"), unknown("b")


@theorem
def it_rises():
    with stated("the top of a ball thrown up rises as fast as its speed with the speed"):
        return goes([(a, 0), (b, 0)], [b > 0],
            [ending("it is", says(always=[top.end(y, by=v1)(a, b) - b == 0]))],
            example=[a == 0, b == 1])
"""
"""A ball thrown up, and how its top rises with the speed: a first derivative with no `along`."""

TOP_LINES = [
    "motion top of (y1, v1): y changes at the rate v, v changes at the rate -1, s changes at the "
    "rate 1 (its clock); at first: y - y1 == 0 and v - v1 == 0 and s == 0; it ends at the first "
    "moment at which -v >= 0",
    "top.y, top.v, top.s of (y1, v1) are y, v, s at that moment; each has a value only where -v "
    "is below 0 at the start, the motion goes on until that moment, and the rate of -v is above 0 "
    "then",
    "[jet v1=1] after a number of top is its derivative in its argument v1, with the moment at "
    "which the motion ends moving too, and it has a value wherever the number does",
]

NEEDS_TANGENTS = "a derivative in an argument needs the derivatives of the motion in it: give them"
ONLY_OPEN = (
    "derivatives in the start that are said, and not worked out, are only in a stated goes or "
    "tells, so far"
)
HAS_NONE = (
    "a derivative in the start that is said has no rate, no start and is not fixed: the line "
    "after the start says what it is"
)
IN_WAYS = (
    "a derivative in the start that is said is only in the goal, always or so of what a way or an "
    "ending says, so far"
)
MATCHED = "a motion whose derivatives in the start are said is matched with no other, so far"
NO_GAMMA = (
    "a derivative in the start that is said needs rates made of sums, products, roots, one over, "
    "waves, e, logs, atan, erf, whole numbers and fields, and no Gamma, so far"
)
STATED_ONLY = (
    "derivatives in the start that are said are only for a stated goes or tells: put it inside "
    "`stated`, or leave out said=True to have them worked out"
)


@pytest.fixture(scope="module")
def ball_2() -> Data:
    return written(ball(2, 4))


@pytest.fixture(scope="module")
def spring_goes() -> Data:
    return written(GOES)


@pytest.fixture(scope="module")
def spring_tells() -> Data:
    return written(TELLS)


@pytest.fixture(scope="module")
def top() -> Data:
    return written(TOP.replace("START", "y1"))


# --- Half S: derivatives in the start, said. ---


def test_a_said_ball_prints_its_blocks_with_no_rates_and_no_starts(ball_2: Data) -> None:
    [lines] = opened(ball_2)
    assert (
        "a1, b1, c1, e1, f1, g1, a2, b2, c2, e2, f2, g2 change at the rates that make them the "
        "derivatives that the line after the start says"
    ) in lines
    assert (
        "at first: q1 - 1 == 0 and q2 == 0 and q3 == 0 and u1 == 0 and u2 - 1 == 0 and u3 == 0 "
        "and t == 0"
    ) in lines
    assert (
        "so, at each moment, these are derivatives at h = 0 of q1, q2, q3, u1, u2, u3 at the same "
        "time after a start moved by h times (1, 0, 0, 0, 0, 0) from where it is, with all else as "
        "it was: a1, b1, c1, e1, f1, g1 once in h; a2, b2, c2, e2, f2, g2 twice in h"
    ) in lines
    statement = stated(ball_2)
    blocks = {w for _, pairs in statement["in_start"]["blocks"] for _, w in pairs}
    assert statement["in_start"]["said"] is True
    assert not blocks & {n for n, _ in statement["rates"]}
    assert not blocks & set(statement["fixed"])


@pytest.mark.parametrize("order", [8, 12])
def test_a_said_ball_is_taken_at_orders_that_working_them_out_would_refuse(order: int) -> None:
    [lines] = opened(written(ball(order, order + 2)))
    assert lines[-1] == f"from the start on: a{order}**2 >= 0"


def test_the_work_of_a_said_form_grows_with_its_blocks_alone() -> None:
    """No term depends on the order but one for each block and each move of it, and for each
    name that the words print (ADR 129): order 12, with six times the blocks of order 2, spends
    far less than twice its work, where working them out was refused past order 7."""
    [low] = spent(written(ball(2, 4)))
    [high] = spent(written(ball(12, 14)))
    assert low < high < 2 * low


def test_a_field_one_order_short_where_the_start_moves_is_refused(ball_2: Data) -> None:
    words = (
        "derivatives of order 2 in the start need field V of order 4, one more than its "
        "derivatives in their rates: declare it so"
    )
    assert refused(ball(2, 3)) == words
    data = copy.deepcopy(ball_2)
    for one in stated(data)["atoms"]:
        if "jet" in one:
            one["jet"]["order"] = 3
    assert why(data) == words


def test_a_field_of_every_order_meets_the_order_of_any_said_derivative() -> None:
    """ADR 160 with ADR 155: a field of every order has no number for its order, and is of each
    order that the rule asks (`atoms._at_least`), where the start moves it and at the clock alone.
    The same file with a finite order one short is refused in ADR 138's words, by the prover and
    by the second checker alone."""
    data = written(ball(2, None))
    [lines] = opened(data)
    assert lines[0] == "field V of (y1, y2, y3) through every order, defined at every point"
    assert lines[-1] == "from the start on: a2**2 >= 0"
    assert {one["jet"]["order"] for one in stated(data)["atoms"] if "jet" in one} == {None}
    for one in stated(data)["atoms"]:
        if "jet" in one:
            one["jet"]["order"] = 3
    short = (
        "derivatives of order 2 in the start need field V of order 4, one more than its "
        "derivatives in their rates: declare it so"
    )
    assert why(data) == short
    assert refused(ball(2, 3)) == short
    clock = written(CLOCK.replace("ORDER", "None"))
    assert opened(clock)[0][-1] == "from the start on: a2**2 >= 0"
    for one in stated(clock)["atoms"]:
        if "jet" in one:
            one["jet"]["order"] = 1
    assert why(clock) == (
        "field F is at what the start does not move; derivatives of order 2 in the start still "
        "need it of order 2: declare it so"
    )


CHOSEN = """
a, b, a1, b1, q = (unknown(n) for n in ("a", "b", "a1", "b1", "q"))
Z = field("Z", "1", of=[q], order=ORDER)
bent = tangent([(a, b), (b, -Z(a))], along=[(a, a1), (b, b1)], direction=[1, 0], said=True)


@theorem
def it():
    with stated("there is a small push with which the derivative in the start is a number"):
        return same_for_all([Z], of=[], show=lambda: claimed_everywhere(
            [Z(q) ** 2 <= 1], at=[q],
            show=lambda: goes(bent, [a == 1, b == 0], [ending("e", says(always=[a1**2 >= 0]))])))
"""
"""A said derivative in the start whose rates hold a field that a stated same_for_all chooses."""


def test_a_chosen_field_of_every_order_meets_the_order_of_a_said_derivative() -> None:
    """ADR 155 with ADR 121 and 160: the rule asks a chosen field's order as any other's. Of every
    order it is taken; a file changed by hand to order 1 is refused in ADR 138's words, as the
    prover refuses order 1, and order 2 is the least taken."""
    data = written(CHOSEN.replace("ORDER", "None"))
    [lines] = opened(data)
    assert lines[:2] == [
        "there is a field Z of (q) through every order, made of (q) alone, defined at every point, "
        "with which at every point q: -Z(q)**2 + 1 >= 0, and all that follows is so",
        "a changes at the rate b",
    ]
    short = (
        "derivatives of order 1 in the start need field Z of order 2, one more than its "
        "derivatives in their rates: declare it so"
    )
    assert refused(CHOSEN.replace("ORDER", "1")) == short
    for order, why_not in [(1, [f"it: {short}"]), (2, [])]:
        changed = copy.deepcopy(data)
        [statement] = [one for one in changed["statements"] if one["rule"] == "same_for_all"]
        for one in statement["atoms"]:
            if "jet" in one:
                one["jet"]["order"] = order
        assert certificates.check(changed).problems == why_not


def at_the_cap(index: int) -> str:
    """A said first derivative in the start whose rate holds V [jet y=index], V of every order."""
    jet = "V(x)"
    for _ in range(index):
        jet = f"partial({jet}, x)"
    return f"""
x, v, y, a1, b1 = (unknown(n) for n in ("x", "v", "y", "a1", "b1"))
V = field("V", "1", of=[y], order=None)
bent = tangent([(x, v), (v, -{jet})], along=[(x, a1), (v, b1)], direction=[1, 0], said=True)


@theorem
def it_is_a_number():
    with stated("it is a number"):
        return goes(bent, [x == 1, v == 0], [ending("it is", says(always=[a1**2 >= 0]))])
"""


def test_a_said_derivative_at_the_index_cap_of_a_field_of_every_order_is_refused() -> None:
    """ADR 155's walk of one order asks the next jet of each jet in the rates (ADR 160, review
    A-S2): at index 31 it is jet 32, which a file may write, and at index 32 it is jet 33, which
    none may, so a rate of jet 32 is refused in the words of the chain rule, by the prover and by
    the second checker alone."""
    data = written(at_the_cap(31))
    assert opened(data)[0][2] == "v changes at the rate -V(x) [jet y=31]"
    words = "a field derivative needs the next jet at the same arguments"
    assert refused(at_the_cap(32)) == words
    # The file holds jet 32 for the walk; the rate is made of it.
    statement = stated(data)
    [top] = [
        n for n, one in enumerate(statement["atoms"]) if one.get("jet", {}).get("index") == [32]
    ]
    statement["rates"][1][1] = p(("-1", {top: 1}))
    assert why(data) == words


@pytest.mark.parametrize(("order", "taken"), [(2, True), (1, False)])
def test_a_field_at_the_clock_needs_its_order_and_no_more(order: int, taken: bool) -> None:
    """Where the start moves only what the clock is, the field needs j + K: the boundary pair."""
    program = CLOCK.replace("ORDER", str(order))
    words = (
        "field F is at what the start does not move; derivatives of order 2 in the start still "
        "need it of order 2: declare it so"
    )
    if taken:
        [lines] = opened(written(program))
        assert lines[-1] == "from the start on: a2**2 >= 0"
        data = written(program)
        for one in stated(data)["atoms"]:
            if "jet" in one:
                one["jet"]["order"] = 1
        assert why(data) == words
    else:
        assert refused(program) == words


def test_a_field_deep_inside_a_wave_is_held_to_the_order_too() -> None:
    """The rule is asked of each derivative of a field as written, at any depth (BRIEF-W6 3)."""
    program = """
x, v, y, a1, a2, b1, b2 = (unknown(n) for n in ("x", "v", "y", "a1", "a2", "b1", "b2"))
V = field("V", "1", of=[y], order=3)
bent = tangent([(x, v), (v, -sin(V(x)))], along=[(x, a1, a2), (v, b1, b2)], direction=[1, 0],
               said=True)


@theorem
def it_is_a_number():
    with stated("it is a number"):
        return goes(bent, [x == 1, v == 0], [ending("it is", says(always=[a2**2 >= 0]))])
"""
    data = written(program)
    for one in stated(data)["atoms"]:
        if "jet" in one:
            one["jet"]["order"] = 2
    assert why(data) == (
        "derivatives of order 2 in the start need field V of order 3, one more than its "
        "derivatives in their rates: declare it so"
    )
    assert refused(program.replace("order=3", "order=2")) == why(data)


def test_a_pendulum_with_a_moved_length_prints_the_moved_start() -> None:
    [lines] = opened(written(SWING))
    assert (
        "a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6 change at the rates that make them the "
        "derivatives that the line after the start says"
    ) in lines
    assert (
        "so, at each moment, these are derivatives at h = 0 of q, w at the same time after a start "
        "q = q0, w = 0 with L moved by h, in the rates and in that start, with all else as it "
        "was: a1, b1 once in h; a2, b2 twice in h; a3, b3 3 times in h; a4, b4 4 times in h; a5, "
        "b5 5 times in h; a6, b6 6 times in h"
    ) in lines


@pytest.fixture(scope="module")
def swing() -> Data:
    return written(SWING)


def test_a_moved_start_of_what_changes_is_refused(swing: Data) -> None:
    data = copy.deepcopy(swing)
    statement = stated(data)
    q, t = atom(statement, "q"), atom(statement, "t")
    statement["start"][0] = ["==", p((1, {q: 1}), (-1, {t: 1}))]
    statement["construction"][0] = ["start", 0, [["atom", q], ["atom", t], ["neg", 1], ["+", 0, 2]]]
    assert why(data) == tangents._SAID_MOVED_START


def test_a_claim_at_first_that_holds_the_moved_number_alone_is_refused(swing: Data) -> None:
    data = copy.deepcopy(swing)
    statement = stated(data)
    big = atom(statement, "L")
    statement["start"].append(["==", p((1, {big: 1}), (-1, {}))])
    statement["construction"].append(
        ["start", 3, [["atom", big], ["number", "1"], ["neg", 1], ["+", 0, 2]]]
    )
    assert why(data) == (
        "a claim at first that holds a moved number is the start of a tracked unknown"
    )


def test_what_is_given_ties_no_moved_number_to_what_is_held(swing: Data) -> None:
    data = copy.deepcopy(swing)
    statement = stated(data)
    g, big = atom(statement, "g"), atom(statement, "L")
    statement["given"].append([">=", p((1, {g: 1}), (-1, {big: 1}))])
    statement["construction"].append(
        ["given", 0, [["atom", g], ["atom", big], ["neg", 1], ["+", 0, 2]]]
    )
    assert why(data) == (
        "when a number is moved, what is taken for true of it names nothing else, as that would "
        "tie it to what is held"
    )


def test_the_shape_and_the_words_of_each_block_are_spent(ball_2: Data) -> None:
    """Review T-S3: no step 7 spends for a said form, so its shape is spent for each block and
    each move of each block, and its words for each name and block they join. One block less, of
    one move and six names, spends exactly that much less: 20 in the check, 20 in the words, and
    10 for each name. Nothing else of a said form grows with its blocks."""
    data = written(ball(3, 5))
    fewer = copy.deepcopy(data)
    statement = stated(fewer)
    statement["in_start"]["blocks"] = statement["in_start"]["blocks"][:2]
    [kept] = statement["ways"][0]["says"][0]["always"]
    a2 = atom(statement, "a2")
    statement["ways"][0]["says"][0]["always"] = [[">=", p((1, {a2: 2}))]]
    del kept
    [high], [low] = spent(data), spent(fewer)
    assert high - low == 20 + 20 + 60


def test_a_moved_start_whose_derivative_has_no_value_is_refused() -> None:
    """The start that is moved has derivatives in L where it has a value: one over a root of L is
    in the claims at first, as the derivative of the root needs it. Written as the root alone, the
    file is refused."""
    program = SWING.replace(
        "[q == q0, w == 0, t == 0]", "[q == (1 + L) / sqrt(1 + L), w == 0, t == 0]"
    ).replace(
        "a6**2 + b6**2 >= 0]))])",
        "a6**2 + b6**2 >= 0]))],\n"
        "                    example=[L == 3, g == 1, q == 2, w == 0, t == 0])",
    )
    data = written(program)
    statement = stated(data)
    q = atom(statement, "q")
    root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
    place = next(
        n
        for n, (_, of) in enumerate(statement["start"])
        if any(a == q for m in of for a, _ in m[1])
    )
    statement["start"][place] = ["==", p((1, {q: 1}), (-1, {root: 1}))]
    statement["construction"][place] = [
        "start",
        place,
        [["atom", q], ["atom", root], ["neg", 1], ["+", 0, 2]],
    ]
    assert why(data) == (
        "the start may have no derivative in a moved number: what that needs is not in the claims "
        "at first"
    )


def test_a_said_tells_prints_the_same_lines(spring_tells: Data) -> None:
    [lines] = opened(spring_tells)
    assert (
        "a1, b1 change at the rates that make them the derivatives that the line after the start "
        "says"
    ) in lines


# --- What the prover refuses. ---


def test_the_prover_takes_said_derivatives_only_in_a_stated_goes_or_tells() -> None:
    shown = SPRING + "\n\n@theorem\ndef it():\n    return joined([], bent, always=[a1**2 >= 0])\n"
    assert refused(shown) == STATED_ONLY
    unstated = GOES.replace(
        '    with stated("the derivative in the start goes round the circle"):\n        return',
        "    return",
    ).replace("[round_])", "[round_], by=answers(round_, []))")
    assert refused(unstated) == STATED_ONLY


def test_a_tangent_of_a_said_tangent_is_said_too() -> None:
    program = SPRING + "\nc1, c2, e1, e2 = (unknown(n) for n in ('c1', 'c2', 'e1', 'e2'))\n"
    mixed = program + "both = tangent(bent, along=[(x, c1), (v, c2), (a1, e1), (b1, e2)], "
    assert refused(mixed + "direction=[0, 1, 0, 0])\n") == (
        "a tangent of a tangent is said if, and only if, the one inside is: give both said=True"
    )
    said_twice = (
        mixed
        + "direction=[0, 1, 0, 0], said=True)\n"
        + dedent(
            """

        @theorem
        def mixed_second():
            with stated("the mixed derivative is a number"):
                return goes(both, [x == c, v == 0], [ending("it is", says(always=[e1**2 >= 0]))])
        """
        )
    )
    [lines] = opened(written(said_twice))
    assert lines[-1] == "from the start on: e1**2 >= 0"


def test_the_prover_refuses_gamma_in_said_rates() -> None:
    program = SPRING.replace("(v, -x)]", "(v, -gamma(1 + c**2) * x)]")
    assert refused(program + "\n") == NO_GAMMA


# --- Files changed by hand: the second checker alone refuses each. ---


def test_said_in_a_statement_that_is_not_open_is_refused(
    spring_goes: Data, spring_tells: Data
) -> None:
    for data, rule in ((spring_goes, "goes"), (spring_tells, "tells")):
        changed = copy.deepcopy(data)
        del stated(changed, rule)["open"]
        assert why(changed) == ONLY_OPEN


def test_said_written_as_anything_but_true_is_refused(spring_goes: Data) -> None:
    for value in (False, 1, "true", None):
        data = copy.deepcopy(spring_goes)
        stated(data)["in_start"]["said"] = value
        assert why(data) == (
            "derivatives in the start that are said write said as true, and others leave it out"
        )


def test_a_said_block_with_a_rate_or_fixed_is_refused(spring_goes: Data) -> None:
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    a1, b1 = atom(statement, "a1"), atom(statement, "b1")
    statement["rates"].append([a1, p((1, {b1: 1}))])
    assert why(data) == HAS_NONE
    data = copy.deepcopy(spring_goes)
    stated(data)["fixed"].append(atom(stated(data), "b1"))
    assert why(data) == HAS_NONE


def test_a_said_block_with_a_claim_at_first_is_refused(spring_goes: Data) -> None:
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    a1 = atom(statement, "a1")
    claim = ["==", p((1, {a1: 1}), (-1, {}))]
    statement["start"].append(claim)
    statement["construction"].append(
        ["start", len(statement["start"]) - 1, [["normalized", claim[1]]]]
    )
    assert why(data) == HAS_NONE


@pytest.mark.parametrize("part", ["given", "throughout"])
def test_a_said_block_in_what_is_taken_for_true_is_refused(spring_goes: Data, part: str) -> None:
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    claim = [">=", p((1, {atom(statement, "a1"): 2}))]
    statement[part].append(claim)
    statement["construction"].append([part, len(statement[part]) - 1, [["normalized", claim[1]]]])
    assert why(data) == IN_WAYS


def test_a_said_block_in_the_rates_of_the_motion_is_refused(spring_goes: Data) -> None:
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    x, a1 = atom(statement, "x"), atom(statement, "a1")
    statement["rates"] = [[n, p((1, {a1: 1})) if n == x else of] for n, of in statement["rates"]]
    assert why(data) == "the motion leans on a derivative in its start"


@pytest.mark.parametrize("where", ["first", "when", "by", "some"])
def test_a_said_block_outside_the_goal_always_or_so_of_a_way_is_refused(
    spring_goes: Data, where: str
) -> None:
    """Only a way's `goal`, `always` and `so` may speak of one (review T-S4): not its `by`,
    `first`, `when` or `moments`, nor a number that it chooses."""
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    a1 = atom(statement, "a1")
    [part] = statement["ways"][0]["says"]
    if where == "first":
        part["goal"], part["always"] = [], []
        part["first"] = [">=", p((1, {a1: 1}))]
        part["goal"] = [[">=", p((1, {a1: 1}))]]
    elif where == "when":
        part["so"], part["when"] = part["always"], [[">=", p((1, {a1: 1}))]]
        part["always"] = []
    elif where == "by":
        clock = len(statement["atoms"])
        statement["atoms"].append({"name": "tt"})
        statement["rates"].append([clock, p((1, {}))])
        part["by"] = [p((1, {clock: 1})), p((1, {a1: 1}))]
        part["goal"] = [[">=", p((-1, {clock: 1}), (1, {a1: 1}))]]
    else:
        statement["ways"][0]["some"] = [a1]
    assert why(data) == IN_WAYS


def test_a_said_block_with_a_bound_is_refused(spring_goes: Data) -> None:
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    statement["atoms"][atom(statement, "a1")]["above"] = "0"
    assert why(data) == "a derivative in the start that is said is a plain unknown with no bound"


def test_a_said_block_that_is_also_tracked_or_named_twice_is_refused(spring_goes: Data) -> None:
    data = copy.deepcopy(spring_goes)
    blocks = stated(data)["in_start"]["blocks"]
    blocks[0][1][1][1] = blocks[0][1][0][1]
    assert why(data) == "a derivative in the start names an unknown twice"


def test_a_said_form_that_is_not_closed_downwards_is_refused(ball_2: Data) -> None:
    data = copy.deepcopy(ball_2)
    blocks = stated(data)["in_start"]["blocks"]
    stated(data)["in_start"]["blocks"] = [blocks[1]]
    assert why(data) == "each move of a derivative in the start has a block of the first order"


def test_gamma_in_said_rates_is_refused(spring_goes: Data) -> None:
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    v, x, c = atom(statement, "v"), atom(statement, "x"), atom(statement, "c")
    statement["atoms"].append({"gamma": p((1, {c: 1}))})
    gamma = len(statement["atoms"]) - 1
    statement["rates"] = [
        [n, p((-1, {gamma: 1, x: 1})) if n == v else of] for n, of in statement["rates"]
    ]
    assert c in statement["fixed"]
    assert why(data) == NO_GAMMA


def test_a_root_without_its_one_over_in_said_rates_is_refused() -> None:
    """The first derivative of a root needs one over it in the rates, as ADR 116 asks: the closure
    of ADR 149 gives every higher order then, and without it the motion may reach where the root
    has no derivative."""
    program = SPRING.replace("(v, -x)]", "(v, -x * (1 + x**2) / sqrt(1 + x**2))]")
    data = written(GOES.replace(SPRING, program))
    statement = stated(data)
    v = atom(statement, "v")
    root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
    x = atom(statement, "x")
    statement["rates"] = [
        [n, p((-1, {root: 1, x: 1})) if n == v else of] for n, of in statement["rates"]
    ]
    assert why(data) == tangents._MOTION_ITSELF


# --- Comparisons and links: a said motion is matched with no other (review T-B1, T-S5). ---


def said_side(data: Data, name: str) -> None:
    """Give the stated statement of a theorem derivatives in the start of a1, b1, said, and take
    a1 and b1 out of what it holds fixed: so its claim of a1 is a claim of a derivative."""
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == name)
    statement = data["statements"][number]
    x, v, a1, b1 = (atom(statement, one) for one in ("x", "v", "a1", "b1"))
    statement["in_start"] = {
        "moves": [{"along": [[x, p((1, {}))], [v, []]]}],
        "blocks": [[[1], [[x, a1], [v, b1]]]],
        "said": True,
    }
    statement["fixed"] = [n for n in statement["fixed"] if n not in (a1, b1)]


def test_a_split_on_a_said_side_is_refused() -> None:
    """T-F12. A shown goes in which a1 is fixed has the same rates and start as an open one in
    which a1 is a said derivative. Matched by them, it would claim for every a1 what the open one
    says only of the derivative."""
    data = written(FIXED_SIDES)
    said_side(data, "when_up")
    assert why(data) == MATCHED
    assert (
        refused(
            GOES.replace("def it_goes_round", "def up_side").replace(
                'with stated("the derivative', 'with given(c > 0), stated("the derivative'
            )
            + "\n\n@theorem\ndef the_split():\n    return goes(spring, [x == c, v == 0], [round_], "
            "by=either_fixed(c > 0, up_side, up_side))\n"
        )
        == MATCHED
    )


def test_a_method_that_goes_by_a_said_one_is_refused() -> None:
    """T-F12b. `goes_by` compares the two motions by `_moves_alike` too, so the refusal is there,
    and covers each step that compares."""
    data = written(FIXED_METHOD)
    said_side(data, "a_method")
    assert why(data) == MATCHED
    assert (
        refused(
            TELLS + "\n\n@theorem\ndef by_it():\n    return tells(spring, [x == c, v == 0], "
            "[round_], goes_by(it_goes_round))\n"
        )
        == MATCHED
    )


def test_a_link_carries_no_claim_of_a_said_derivative(spring_tells: Data) -> None:
    """T-F20 (review T-S5). A joined that links a tells carries only the claims of its endings
    whose unknowns move or are fixed (`_common_starting_claims`), and places only those: a said
    block is in neither, so no link can make a claim of a derivative one of a number it puts in.
    Pinned here on the said tells as the second checker reads it, so that a later change to
    either list is seen."""
    from totum.certificates.rules_joined import _common_starting_claims
    from totum.certificates.statement_reader import _read_statement

    statement = _read_statement(copy.deepcopy(stated(spring_tells, "tells")))
    assert statement.in_start is not None
    blocks = set(statement.in_start.derivatives())
    assert not blocks & (statement.rates.keys() | statement.fixed)
    claims = [of for one in statement.endings for part in one.says for _, of in part.always]
    assert any(set(of) and {a for m in of for a, _ in m} & blocks for of in claims)
    assert _common_starting_claims(statement) == []


# --- Half A: a first derivative of a defined number, said with no tangents. ---


def test_a_first_derivative_with_no_tangents_is_said_in_a_stated_goes(top: Data) -> None:
    [lines] = opened(top)
    assert lines[:3] == TOP_LINES


def test_a_first_derivative_with_no_tangents_is_refused_in_a_shown_statement(top: Data) -> None:
    """A-F1. Shown, only the step `jet` gives it a value, and that needs the tangents."""
    data = copy.deepcopy(top)
    del stated(data)["open"]
    assert why(data) == NEEDS_TANGENTS
    # The prover takes the derivative with no `along`, and refuses it where a proof would need
    # its value: inside `stated` there is none.
    program = TOP.replace("START", "y1") + dedent(
        """

        @theorem
        def shown():
            with given(b > 0):
                return show(top.end(y, by=v1)(a, b) ** 2 >= 0)
        """
    )
    assert refused(program) == (
        "a derivative in v1 needs the derivatives of the motion in it: give them in `along`, as "
        "along=[(v1, [(x, dx), ...])]"
    )


def test_a_name_over_an_argument_of_a_said_first_derivative_is_refused(top: Data) -> None:
    """A-F3. The jet line moves v1 after the name's line, with no line of tangents (review T-S1):
    the prover refuses it in the checker's words, and the checker the file changed by hand."""
    message = (
        "the name 'E' stands for a formula of v1, in which motion top is differentiated after the "
        "name's line; write it out where it is"
    )
    assert not_written(TOP.replace("START", 'let("E", y1 + v1**2)')) == message
    data = written(TOP.replace("START", "y1 + v1**2"))
    statement = stated(data)
    y1, v1 = atom(statement, "y1"), atom(statement, "v1")
    entries = [["E", [["1", [[y1, 1]]], ["1", [[v1, 2]]]]]]
    assert why(named(data, entries, data["statements"].index(statement))) == message
    named_y1 = written(TOP.replace("START", 'let("Y", y1**2 + y1)'))
    assert any("Y stands for y1 + y1**2" in line for line in opened(named_y1)[0])


def test_the_place_of_a_said_first_derivative_is_no_part_of_the_key(top: Data) -> None:
    """It is kept beside `holds` on the definition, and the atoms' keys are as before."""
    from totum.certificates.statement_reader import _read_statement

    statement = _read_statement(stated(copy.deepcopy(top)))
    [definition] = statement.follows
    assert definition.said_along == frozenset({1})
    keys = {one.follow.key for one in statement.atoms if one.follow is not None}
    assert len(keys) == 1


SWING_E = """
q, w, s, E, e = unknown("q"), unknown("w"), unknown("s"), unknown("E"), unknown("e")
swing = follow("swing", [(q, w), (w, -q), (s, 1)], of=[E],
               start=[(q, 0), (w, sqrt(1 + E**2)), (s, 0)], clock=s, at_time=TIME)


@theorem
def it_moves_with_its_energy():
    with stated("the place after a while changes with the energy"):
        return goes([(e, 0)], [e > 0],
            [ending("it is", says(always=[swing.end(q, by=E)(e) ** 2 >= 0]))], example=[e == 1])
"""
"""A swing that starts at the speed sqrt(1 + E^2), and its place at a time, in E (review T-S2):
the root of the start needs one over it for its derivative in E, which no tangent asks for."""


@pytest.mark.parametrize("time", ["1", "1 / sqrt(1 + E**2)"])
def test_a_first_derivative_in_a_root_of_the_start_or_the_time_is_said(time: str) -> None:
    """The start and the time are C^1 where they have a value with no tangents: one over a root of
    what is above 0 has a value there (the lemma of ADR 155)."""
    [lines] = opened(written(SWING_E.replace("TIME", time)))
    assert lines[-1] == "from the start on: swing.q(e) [jet E=1]**2 >= 0"
    assert not any("are how" in line for line in lines)


NESTED = """
y, v, s = unknown("y"), unknown("v"), unknown("s")
y1, v1 = unknown("y1"), unknown("v1")
top = follow(
    "top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)], clock=s,
    until=-v >= 0,
)
p, w, z, c, p1, w1 = (unknown(n) for n in ("p", "w", "z", "c", "p1", "w1"))
a, b = unknown("a"), unknown("b")
drift = follow(
    "drift", [(p, 0), (w, 0), (z, top.end(s)(p, w)), (c, 1)], of=[p1, w1],
    start=[(p, p1), (w, w1), (z, 0), (c, 0)], clock=c, at_time=1,
)


@theorem
def it_grows_with_the_speed():
    with stated("the derivative of the gathered time in the speed is 1"):
        return goes([(a, 0), (b, 0)], [b > 0],
            [ending("it is one", says(always=[drift.end(z, by=w1)(a, b) - 1 == 0]))],
            example=[a == 1, b == 1])
"""

TURN = """
x, u, m, s = unknown("x"), unknown("u"), unknown("m"), unknown("s")
x1, u1, q = unknown("x1"), unknown("u1"), unknown("q")
a, b = unknown("a"), unknown("b")
F = field("F", "1", of=[q], order=2)
turn = follow(
    "turn", [(x, u), (u, -x), (m, F(x)), (s, 1)], of=[x1, u1],
    start=[(x, x1), (u, u1), (m, 0), (s, 0)], clock=s, at_time=2 * pi_angle,
)


@theorem
def the_push_moves_with_the_start():
    with stated("the push gathered over a turn changes with the start"):
        return goes([(a, 0), (b, 0)], [b > 0],
            [ending("it is", says(always=[turn.end(m, by=x1)(a, b) ** 2 >= 0]))],
            example=[a == 1, b == 1])
"""


@pytest.mark.parametrize("program", [NESTED, TURN], ids=["holds another's", "holds a field"])
def test_a_definition_that_holds_another_or_a_field_says_its_first_derivative(
    program: str,
) -> None:
    [lines] = opened(written(program))
    assert not any("are how" in line for line in lines)
    assert "[jet" in lines[-1]


# --- The closure: one order asks for all that any order does (review answer 6). ---

CLOSED = """
x, v, w, t = unknown("x"), unknown("v"), unknown("w"), unknown("t")
n = unknown("n", whole=True)
a1, b1, c1 = unknown("a1"), unknown("b1"), unknown("c1")
rates = [
    (x, v + atan(w) * pi_angle + 1 / (1 + w**2)),
    (v, -sin(x) - x / sqrt(1 + x**2) + erf(v) + log(1 + w**2) + exp(-x) * w * n),
    (w, -w + cos(v) / (1 + v**2)), (t, 1)]
bent = tangent(rates, along=[(x, a1), (v, b1), (w, c1)], direction=[1, 0, 0], said=True)


@theorem
def it_is_a_number():
    with given(n > 0), stated("it is a number"):
        return goes(bent, [x == 1, v == 0, w == 0, t == 0],
                    [ending("it is", says(always=[a1**2 >= 0]))])
"""
"""A motion of each kind that a said form takes but fields: waves, a root with one over it, one
over, a log, e, atan, erf, pi and a whole number."""

FIELDS = """
x, v, t, y = unknown("x"), unknown("v"), unknown("t"), unknown("y")
a1, a2, a3, a4, a5, a6 = (unknown(f"a{k}") for k in range(1, 7))
b1, b2, b3, b4, b5, b6 = (unknown(f"b{k}") for k in range(1, 7))
V = field("V", "1", of=[y], order=8)
bent = tangent([(x, v), (v, -partial(V(x), y) + V(t)), (t, 1)],
               along=[(x, a1, a2, a3, a4, a5, a6), (v, b1, b2, b3, b4, b5, b6)], direction=[1, 0])


@theorem
def it_is_a_number():
    return joined([], bent, start=[x == 1, v == 0, t == 0], always=[a6**2 >= 0])
"""
"""Derivatives of a field at what the start moves and at the clock, which it does not, in the
shown form, whose file holds every jet that six orders ask for: the said form asks their order."""


@pytest.mark.parametrize("program", [CLOSED, FIELDS], ids=["smooth kinds", "fields"])
def test_the_said_kinds_ask_for_nothing_new_at_any_order(program: str) -> None:
    """ADR 149's closure, for the kinds of `tangents._SAID_KINDS` and fields (review answer 6):
    each atom that a derivative of order 1 to 6 of the rates of the motion, along every unknown
    that moves, asks for is in the rates, or is one that order 1 asks for, or has a value whatever
    is true, and is of those kinds. So the walk of one order in `_check_said_in_start` is all that
    any order asks. The motion of every said kind holds each of `_SAID_KINDS`, so a kind added
    there needs a motion here first, and it fails if one is let in whose derivatives do not
    close."""
    from totum.certificates.formulas import _change, _reachable
    from totum.certificates.polynomials import _number
    from totum.certificates.statement_reader import _read_statement
    from totum.certificates.work import _opened

    data = written(program)
    with _opened(_Budget(10**12, "too much")):
        s = _read_statement(data["statements"][-1])
        atoms = s.atoms
        assert s.in_start is not None
        blocks = set(s.in_start.derivatives())
        moving = sorted(s.rates.keys() - blocks)
        formulas = [s.rates[x] for x in moving]
        first: set[int] = set()
        for one in formulas:
            for y in moving:
                _change(atoms, one, {y: _number(1)}, first)
        allowed = _reachable(atoms, *formulas, *(_atom(k) for k in first))
        if program is CLOSED:
            assert set(tangents._SAID_KINDS) <= {one.kind for one in atoms}
        frontier: dict[object, Any] = {tuple(sorted(one.items())): one for one in formulas}
        # The frontier holds the derivatives of the rates of order k - 1, from the rates
        # themselves; each pass makes those of order k, for k from 1 to 6.
        for _ in range(1, 7):
            needed: set[int] = set()
            after: dict[object, Any] = {}
            for one in frontier.values():
                for y in moving:
                    found = _change(atoms, one, {y: _number(1)}, needed)
                    if found:
                        after[tuple(sorted(found.items()))] = found
            assert all(k in allowed or _has_a_value(atoms, k, s.values) for k in needed)
            assert all(
                atoms[k].kind in (*tangents._SAID_KINDS, "jet")
                for k in _reachable(atoms, *(_atom(k) for k in needed))
            )
            frontier = after


# --- More files changed by hand: questions, numbers the same for all, links and lasts. ---


def said_form(statement: Data, why: str = "it is said") -> None:
    """Make the derivatives in the start of a written statement said: no rate, no start and no
    fixed place for any block, `"said": true`, and the statement open, with no proof."""
    found = statement["in_start"]
    blocks = {w for _, pairs in found["blocks"] for _, w in pairs}
    statement["rates"] = [[n, of] for n, of in statement["rates"] if n not in blocks]
    keep = [
        n
        for n, (_, of) in enumerate(statement["start"])
        if not any(a in blocks for _, monomial in of for a, _ in monomial)
    ]
    renumber = {old: new for new, old in enumerate(keep)}
    statement["start"] = [statement["start"][n] for n in keep]
    statement["construction"] = [
        [part, renumber[n] if part == "start" else n, ops]
        for part, n, ops in statement["construction"]
        if part != "start" or n in renumber
    ]
    statement["fixed"] = [n for n in statement["fixed"] if n not in blocks]
    found["said"] = True
    for word in ("method", "by"):
        statement.pop(word, None)
    statement["open"] = why


LINKED = """
x, v, c = unknown("x"), unknown("v"), unknown("c")
a1, b1 = unknown("a1"), unknown("b1")
bent = tangent([(x, v), (v, -x)], along=[(x, a1), (v, b1)], direction=[1, 0])
round_ = ending("it goes round", says(always=[a1**2 + b1**2 - 1 == 0]))


@theorem
def stays_round():
    return lasts(bent, always=[], never_falls=[a1**2 + b1**2 - 1 <= 0, a1**2 + b1**2 - 1 >= 0])


@theorem
def a_method():
    return tells(bent, [x == c, v == 0], [round_], answers(round_, [stays_round]))


@theorem
def linked():
    return joined([a_method.where([(c, 1)])], bent, start=[x == 1, v == 0],
                  always=[a1**2 + b1**2 - 1 == 0])
"""
"""A method that tells how the derivatives in the start of a spring go round, worked out, and a
joined that takes its ending as a fact, with c put in: a file to make said by hand."""


@pytest.fixture(scope="module")
def linked() -> Data:
    return written(LINKED)


def test_a_joined_takes_no_ending_of_a_said_tells_as_a_fact(linked: Data) -> None:
    """T-F20, as a file. With the tells made said (open, its blocks with no rate and no start), the
    link would carry a1^2 + b1^2 = 1 of the numbers it puts in, which a said block is not. The
    link carries only claims of what moves or is fixed, so it carries none, and that is what
    refuses first."""
    data = copy.deepcopy(linked)
    said_form(data["statements"][1])
    assert certificates.check(data).problems == [
        "linked: the endings share no claim from the start"
    ]


def test_a_lasts_cites_no_said_statement_and_takes_no_said_form(linked: Data) -> None:
    """A step of a lasts may use only a claim about every number: a said tells is refused by that
    rule first. A lasts with said derivatives in the start of its own is refused as it is read,
    as its rule reads no `in_start`."""
    told = copy.deepcopy(linked["statements"][1])
    said_form(told)
    lasted = copy.deepcopy(linked["statements"][0])
    lasted["proofs"][0].insert(0, ["use", 0, 0, [None] * len(lasted["atoms"]), [], []])
    data = {
        "format": linked["format"],
        "statements": [told, lasted],
        "theorems": [
            {"name": "a_method", "file": "", "shows": [0]},
            {"name": "stays_round", "file": "", "shows": [1]},
        ],
    }
    assert certificates.check(data).problems == [
        "stays_round: only a claim about every number or a checked row or start can be used at "
        "one moment"
    ]
    own = copy.deepcopy(linked["statements"][0])
    own["in_start"] = told["in_start"]
    alone = {
        "format": linked["format"],
        "statements": [own],
        "theorems": [{"name": "stays_round", "file": "", "shows": [0]}],
    }
    assert certificates.check(alone).problems == [
        "stays_round: a statement has a field that its rule does not read"
    ]


def test_a_split_whose_way_chooses_what_a_said_side_derives_is_refused() -> None:
    """T-F13. Where the shown way chooses a1 and b1 as `some` numbers, the said side is refused
    by `_moves_alike` first; with no said side, the ways differ."""
    data = written(FIXED_SIDES)
    control = copy.deepcopy(data)
    said_side(data, "when_up")
    for changed in (data, control):
        [number] = next(one["shows"] for one in changed["theorems"] if one["name"] == "either_way")
        statement = changed["statements"][number]
        a1, b1 = atom(statement, "a1"), atom(statement, "b1")
        statement["ways"][0]["some"] = [a1, b1]
        statement["fixed"] = [n for n in statement["fixed"] if n not in (a1, b1)]
    assert why(data) == MATCHED
    assert why(control) == "a side goes a way that is not one here"


QUESTION = """
x, x0 = unknown("x"), unknown("x0")
within = ending("it stays within 1", says(always=[1 - x**2 >= 0]))


@theorem
def it_keeps_within_one():
    return lasts([(x, -x**3)], always=[], never_falls=[1 - x**2 >= 0])


@theorem
def it_stays_within_one():
    with given(1 - x0**2 >= 0):
        return goes([(x, -x**3)], [x == x0], [within], by=answers(within, [it_keeps_within_one]))


@theorem
def is_it_within_one():
    with given(1 - x0**2 >= 0):
        return whether(
            lambda by: goes([(x, -x**3)], [x == x0], [within], by=by), yes=it_stays_within_one
        )


@theorem
def asked_of_each():
    with given(1 - x0**2 >= 0), stated("asked of each start within 1"):
        return whether(lambda by: goes([(x, -x**3)], [x == x0], [within], by=by))
"""
"""A motion that stays within 1, a question answered yes by it, and one that is open."""


def with_said_block(statement: Data, holder: Data) -> None:
    """Give a statement (or what it asks) derivatives in the start of x, said, by a new a1."""
    statement["atoms"].append({"name": "a1"})
    a1, x = len(statement["atoms"]) - 1, atom(statement, "x")
    holder["in_start"] = {
        "moves": [{"along": [[x, p((1, {}))]]}],
        "blocks": [[[1], [[x, a1]]]],
        "said": True,
    }


@pytest.fixture(scope="module")
def question() -> Data:
    return written(QUESTION)


@pytest.mark.parametrize("name", ["is_it_within_one", "asked_of_each"])
def test_a_question_asks_nothing_with_said_derivatives(question: Data, name: str) -> None:
    """T-F14. What a question asks is not open, answered or not, so the reader of its `goes`
    refuses a said form first, before the question's own refusal of any derivative in the start."""
    data = copy.deepcopy(question)
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == name)
    statement = data["statements"][number]
    with_said_block(statement, statement["asked"])
    assert why(data) == ONLY_OPEN


def test_a_said_goes_answers_no_question(question: Data) -> None:
    """T-F14. An open goes with said derivatives in the start is read, and the question that takes
    it for its side yes refuses it: it takes derivatives in the start."""
    data = copy.deepcopy(question)
    [number] = next(
        one["shows"] for one in data["theorems"] if one["name"] == "it_stays_within_one"
    )
    statement = data["statements"][number]
    with_said_block(statement, statement)
    del statement["by"]
    statement["open"] = "said"
    assert certificates.check(data).problems == [
        "is_it_within_one: a side yes says another thing: it takes a premise or derivatives in "
        "the start"
    ]


SAME_FOR_ALL = """
x, v, c, M = unknown("x"), unknown("v"), unknown("c"), unknown("M")
a1, b1 = unknown("a1"), unknown("b1")
bent = tangent([(x, v), (v, -x)], along=[(x, a1), (v, b1)], direction=[1, 0], said=True)


@theorem
def one_bound():
    with stated("one bound for the derivative in the start"):
        return same_for_all(
            [M], of=[(M, [c])],
            show=lambda: goes(bent, [x == c, v == 0],
                              [ending("it is near", says(always=[M - a1**2 >= 0]))]),
        )


@theorem
def two_claims():
    with stated("one bound for the derivatives in the start"):
        return same_for_all(
            [M], of=[(M, [c])],
            show=lambda: [
                tells(bent, [x == c, v == 0], [ending("near", says(always=[M - a1**2 >= 0]))]),
                tells(bent, [x == c, v == 0], [ending("slow", says(always=[M - b1**2 >= 0]))]),
            ],
        )
"""
"""A number M the same for every c, around a said goes, and around two said tells under one
choice (ADR 140)."""


@pytest.fixture(scope="module")
def same_for_all() -> Data:
    return written(SAME_FOR_ALL)


def test_a_number_the_same_for_all_is_made_of_no_said_block(same_for_all: Data) -> None:
    """T-F15. A chosen number made of a1, or a1 chosen, would read a derivative as a number that
    never changes: refused, as a block is not fixed."""
    for chosen in ("made of", "chosen"):
        data = copy.deepcopy(same_for_all)
        statement = data["statements"][0]
        big, c, a1 = atom(statement, "M"), atom(statement, "c"), atom(statement, "a1")
        statement["chosen"] = [[big, [a1]]] if chosen == "made of" else [[a1, [c]]]
        assert why(data) == "a number, and what it is made of, never change in the motion"
    data = copy.deepcopy(same_for_all)
    del data["statements"][0]["open"]
    del data["statements"][0]["inner"]["open"]
    assert why(data) == ONLY_OPEN


def test_said_derivatives_under_one_choice_are_open_in_each_claim(same_for_all: Data) -> None:
    """T-F19. Each claim under one choice is open with the one around it; one that is not is
    refused, and with none open, the said form is."""
    [lines] = opened(
        {
            **same_for_all,
            "statements": same_for_all["statements"][1:],
            "theorems": [{"name": "two_claims", "file": "", "shows": [0]}],
        }
    )
    assert lines.count("claim 1 of 2:") == 1
    data = copy.deepcopy(same_for_all)
    del data["statements"][1]["inner"][1]["inner"]["open"]
    assert data["statements"][1]["inner"][1]["inner"]["in_start"]["said"] is True
    assert why(data) == "the statement inside is open if the one around it is, and only then"
    data = copy.deepcopy(same_for_all)
    del data["statements"][1]["open"]
    for one in data["statements"][1]["inner"]:
        del one["inner"]["open"]
    assert why(data) == ONLY_OPEN


ROOTED = """
x, v, y, a1, b1 = (unknown(n) for n in ("x", "v", "y", "a1", "b1"))
V = field("V", "1", of=[y], order=4)
bent = tangent([(x, v * (1 + x**2) / sqrt(1 + x**2)), (v, -V(ARGUMENT))], along=[(x, a1), (v, b1)],
               direction=[1, 0], said=SAID)


@theorem
def it_is_a_number():
    with stated("it is a number"):
        return goes(bent, [x == 1, v == 0], [ending("it is", says(always=[a1**2 >= 0]))])
"""
"""A spring pushed by a field whose argument may be a root: the root's one over is in the rates."""


def test_a_field_whose_arguments_hold_a_root_is_refused_in_both_forms() -> None:
    """An over-refusal that ADR 155 keeps from ADR 125 (its "What is not done"): the next jet of a
    field at a root's argument has a value only where the root has one, which the walk does not
    know whatever is true, so the rates are said to have no derivative. The shown form refuses it
    in the same words; at a plain argument it is taken."""
    for said in ("True", "False"):
        program = ROOTED.replace("ARGUMENT", "sqrt(1 + x**2)").replace("SAID", said)
        assert refused(program) == tangents._MOTION_ITSELF
    data = written(ROOTED.replace("ARGUMENT", "x").replace("SAID", "True"))
    statement = stated(data)
    root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
    for one in statement["atoms"]:
        if "jet" in one:
            one["jet"]["arguments"][0][1] = p((1, {root: 1}))
    assert why(data) == tangents._MOTION_ITSELF


def test_the_prover_writes_no_fact_of_a_derivative_with_no_tangents() -> None:
    """The writer of a jet's fact, which only `ends` asks for through a jet step it makes for a
    derivative with tangents (review W8-T F1), refuses one with none in the checker's words, so
    that no later path can write a fact of a said derivative."""
    from totum import follow, unknown
    from totum.prover.core.unknowns import _alone
    from totum.prover.witness.at_the_end import _jet_as_made
    from totum.prover.witness.table import _Table

    y, v, s, y1, v1, a, b = (unknown(n) for n in ("y", "v", "s", "y1", "v1", "a", "b"))
    top = follow(
        "top",
        [(y, v), (v, -1), (s, 1)],
        of=[y1, v1],
        start=[(y, y1), (v, v1), (s, 0)],
        clock=s,
        until=-v >= 0,
    )
    name = _alone(top.end(y, by=v1)(a, b))
    assert name is not None
    with pytest.raises(ChemError) as refused_here:
        _jet_as_made(name, _Table())
    assert str(refused_here.value) == NEEDS_TANGENTS


# --- The direction of a said form (review W8 CodeRabbit). ---

ALONG = """
x, v, c, e = unknown("x"), unknown("v"), unknown("c"), unknown("e")
a1, b1 = unknown("a1"), unknown("b1")
spring = [(x, v), (v, -x)]
round_ = ending("it goes round", says(always=[a1**2 + b1**2 >= 0]))


@theorem
def it_goes_round():
    with GUARDstated("the derivative in the start goes round"):
        bent = tangent(spring, along=[(x, a1), (v, b1)], direction=[DIRECTION, 0], said=True)
        return RULE(bent, [x == c, v == 0], [round_])
"""
"""A spring whose start is moved along a direction that the test puts in, said."""


def along(direction: str, rule: str = "goes", guard: str = "") -> str:
    return (
        ALONG.replace("DIRECTION", direction)
        .replace("RULE", rule)
        .replace("GUARD", f"given({guard}), " if guard else "")
    )


SAID_DIRECTION = tangents._SAID_DIRECTION


@pytest.mark.parametrize(
    ("rule", "fixed"),
    [
        ("goes", "c, e never change"),
        ("tells", "c, e are exact numbers, fractions such as 3/7, and never change"),
    ],
)
def test_a_number_named_only_in_a_said_direction_never_changes(rule: str, fixed: str) -> None:
    """A said form writes no block starts, so a direction's numbers are named nowhere else: they
    are spoken of all the same, and fixed, as when the starts name them."""
    lines = opened(written(along("e", rule)))[0]
    assert fixed in lines
    assert any("after a start moved by h times (e, 0)" in line for line in lines)


@pytest.mark.parametrize("rule", ["goes", "tells"])
def test_a_said_direction_with_no_value_at_some_start_is_refused(rule: str) -> None:
    """One over c, with nothing to say that c is not 0: the blocks, which the words define along
    it, would have no value at c = 0. One over c is made where c != 0 is given, and used after
    that block. The prover refuses it in the checker's words."""
    program = along("d", rule).replace(
        "        bent = tangent(",
        "        with given(c != 0):\n            d = 1 / c\n        bent = tangent(",
    )
    assert refused(program) == SAID_DIRECTION


@pytest.mark.parametrize("guard", ["c != 0", "c > 0"])
def test_a_said_direction_over_what_is_given_not_0_is_taken(guard: str) -> None:
    lines = opened(written(along("1 / c", guard=guard)))[0]
    assert f"given: {guard}" in lines


def test_the_checker_alone_refuses_a_said_direction_with_no_value(spring_goes: Data) -> None:
    """The same, in a file changed by hand: a direction of one over c, with no given."""
    data = copy.deepcopy(spring_goes)
    statement = stated(data)
    statement["atoms"].append({"inverse": p((1, {atom(statement, "c"): 1}))})
    inverse = len(statement["atoms"]) - 1
    along_ = statement["in_start"]["moves"][0]["along"]
    along_[0][1] = p((1, {inverse: 1}))
    assert why(data) == SAID_DIRECTION


def test_a_number_the_same_for_all_may_be_named_only_in_a_said_direction() -> None:
    """A said form writes no block start `w == d`, which in a worked form names the numbers of d:
    `same_for_all` counts the directions of a said tangent among what `show` says, as the words
    print them, so M in the direction alone, once or in two claims under one choice, is named."""
    program = SAME_FOR_ALL.replace("direction=[1, 0]", "direction=[M, 0]")
    program = program.replace("M - a1**2 >= 0", "a1**2 >= 0").replace(
        "M - b1**2 >= 0", "b1**2 >= 0"
    )
    found = opened(written(program))
    assert len(found) == 2
    assert all(
        any("after a start moved by h times (M, 0)" in line for line in lines) for lines in found
    )
