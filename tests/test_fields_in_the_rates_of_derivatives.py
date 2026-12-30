"""Fields in the rates of derivatives in the start (ADR 138).

A `tangent` of rates that hold a field and its slopes: what `joined`, `tells` and `goes` say of
it, the order the field needs, and what the prover and the second checker refuse, each in the
other's words, in programs and in files changed by hand.
"""

import copy
import json
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import replace
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates import tangents
from totum.certificates.formulas import _next_jet, _unknowns
from totum.certificates.statement_reader import _read_statement
from totum.certificates.work import _Budget
from totum.checking.checker import check
from totum.prover.motions import tangents as prover_tangents
from totum.prover.witness.book import Book

Data = dict[str, Any]

HEAD = """
q, w, u, z, y, L, a, t, k = (unknown(n) for n in ("q", "w", "u", "z", "y", "L", "a", "t", "k"))
"""


def ran(program: str) -> Any:
    return check("from totum import *\n" + HEAD + dedent(program), "fields.totum.py")


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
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


def why(data: Data) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def refused(program: str) -> str:
    result = ran(program)
    assert not result.ok, "it was accepted"
    return str(result.problems[0].message)


def statement_of(data: Data, name: str) -> Data:
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: Data = data["statements"][number]
    return found


def jets(statement: Data) -> list[Data]:
    return [one for one in statement["atoms"] if "jet" in one]


TRIVIALLY = """
@theorem
def trivially():
    with given(k > 0):
        return show(k**2 > 0)
"""

# A swing in any potential V with |V''| <= 1 at every point, and its derivative in the starting
# angle. The rates hold V'; the rate of the derivative z holds V''; so V needs order 3.
SWING = """
V = field("V", "1", of=[y], order=3)
swing = tangent([(q, w), (w, -partial(V(q), q))], along=[(q, u), (w, z)], direction=[1, 0])
CURVED = everywhere([partial(partial(V(y), y), y) ** 2 <= 1], at=[y], example=[(V, y**2 / 2)])


@theorem
def kept():
    with CURVED:
        return lasts(swing, [u**2 + z**2 + 1 > 0])


@theorem
def the_derivative_in_the_start_angle():
    with CURVED:
        return joined([kept], swing, always=[u**2 + z**2 + 1 > 0])


@theorem
def stated_with_it():
    with CURVED:
        with stated("a claim about the derivative, open"):
            return goes(swing, [q == L, w == 0],
                        [ending("real", says(always=[u**2 + z**2 + 1 > 0]))])
"""


@pytest.fixture(scope="module")
def swing() -> Data:
    return written(SWING)


def test_a_swing_in_any_potential_has_its_derivative_in_the_start(swing: Data) -> None:
    assert said(swing)["the_derivative_in_the_start_angle"] == [
        "field V of (y) through order 3, defined at every point",
        "at every point y: -V(y) [jet y=2]**2 + 1 >= 0",
        "q changes at the rate w",
        "w changes at the rate -V(q) [jet y=1]",
        "u, z change at the rates that make them the derivatives that the line after the start "
        "says (the checker works them out from the rates above)",
        "at first: u - 1 == 0 and z == 0",
        "so, at each moment, these are derivatives at h = 0 of q, w at the same time after a start "
        "moved by h times (1, 0) from where it is, with all else as it was: u, z once in h",
        "so, from then on: u**2 + z**2 + 1 > 0",
    ]
    assert said(swing)["stated_with_it"][-1] == "from the start on: u**2 + z**2 + 1 > 0"


def test_the_rates_of_the_derivatives_hold_the_next_jets(swing: Data) -> None:
    statement = statement_of(swing, "the_derivative_in_the_start_angle")
    assert sorted(one["jet"]["index"] for one in jets(statement)) == [[1], [2], [2]]


# --- The order of the field, against the order of the derivatives. ---


def test_two_orders_need_the_field_of_order_four() -> None:
    program = """
V = field("V", "1", of=[y], order=ORDER)
u2, z2 = unknown("u2"), unknown("z2")
swing = tangent([(q, w), (w, -partial(V(q), q))], along=[(q, u, u2), (w, z, z2)], direction=[1, 0])

@theorem
def kept():
    return lasts(swing, [u2**2 + z2**2 + 1 > 0])

@theorem
def it():
    return joined([kept], swing, always=[u2**2 + z2**2 + 1 > 0])
"""
    assert refused(program.replace("ORDER", "3")) == (
        "derivatives of order 2 in the start need field V of order 4, one more than its "
        "derivatives in their rates: declare it so"
    )
    assert said(written(program.replace("ORDER", "4")))["it"][-1] == (
        "so, from then on: u2**2 + z2**2 + 1 > 0"
    )


CLOCK = """
V = field("V", "1", of=[y], order=ORDER)
u2 = unknown("u2")
sw = tangent([(q, -q + V(t)), (t, 1)], along=[(q, u, u2)], direction=[1])

@theorem
def kept():
    return lasts(sw, [u2**2 + 1 > 0])

@theorem
def it():
    return joined([kept], sw, always=[u2**2 + 1 > 0])
"""
EXCEEDS = "a partial derivative exceeds the field's declared order"


def test_a_field_at_a_clock_needs_its_order_and_that_of_the_derivatives() -> None:
    """t does not move with the start, but the checker differentiates V(t) along t as often as the
    derivatives' order (ADR 125's step 8), so V needs order 2 for two orders, as said first."""
    assert refused(CLOCK.replace("ORDER", "1")) == (
        "field V is at what the start does not move; derivatives of order 2 in the start still "
        "need it of order 2: declare it so"
    )
    written(CLOCK.replace("ORDER", "2"))


def test_the_checker_holds_a_field_at_a_clock_to_the_order_of_the_derivatives() -> None:
    """A file with V of order 1 at the clock and derivatives of order 2: no rate holds V'(t), so ADR
    112's rule does not see it, and step 8 is what refuses it, as it differentiates V(t) twice along
    t. V''(t), which the prover wrote for step 8, is renamed to another field, so that the atom
    reader, which refuses an index past the order, does not refuse it first."""
    forged = written(CLOCK.replace("ORDER", "2"))
    statement = statement_of(forged, "it")
    for one in jets(statement):
        if one["jet"]["index"] == [2]:
            one["jet"]["name"] = "Vt"
        else:
            one["jet"]["order"] = 1
    assert why(forged) == f"it: {EXCEEDS}"


def test_a_refusal_of_the_checker_s_change_comes_out_in_its_words(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The prover works out what step 8 needs with the checker's `_change`, which may refuse.
    `_ask_fields_of_order` says it first today; without it, the refusal is the checker's, in its
    own words, and not an exception that escapes."""
    monkeypatch.setattr(prover_tangents, "_ask_fields_of_order", lambda *args: None)
    assert refused(CLOCK.replace("ORDER", "1")) == EXCEEDS


def test_a_premise_about_the_field_is_used_at_the_state() -> None:
    """With V'' = 1 at every point, the derivative (u, z) keeps u^2 + z^2 = 1."""
    data = written("""
V = field("V", "1", of=[y], order=4)
swing = tangent([(q, w), (w, -partial(V(q), q))], along=[(q, u), (w, z)], direction=[1, 0])
UNIT = everywhere([partial(partial(V(y), y), y) - 1 == 0], at=[y], example=[(V, y**2 / 2)])

@theorem
def kept():
    with UNIT:
        return lasts(swing, always=[], never_falls=[u**2 + z**2 - 1 >= 0, 1 - u**2 - z**2 >= 0])

@theorem
def it():
    with UNIT:
        return joined([kept], swing, always=[u**2 + z**2 - 1 == 0])
""")
    assert said(data)["it"][-1] == "so, from then on: u**2 + z**2 - 1 == 0"


def test_a_field_of_a_field_and_a_field_of_two_arguments() -> None:
    data = written("""
P = field("P", "1", of=[a, t], order=3)
K = field("K", "1", of=[y], order=3)
H = K(P(q, w))
sw = tangent([(q, partial(H, w)), (w, -partial(H, q))], along=[(q, u), (w, z)], direction=[1, 0])

@theorem
def kept():
    return lasts(sw, [u**2 + z**2 + 1 > 0])

@theorem
def it():
    return joined([kept], sw, always=[u**2 + z**2 + 1 > 0])
""")
    assert said(data)["it"][2] == "q changes at the rate P(q, w) [jet t=1] * K(P(q, w)) [jet y=1]"


def test_a_moved_number_in_a_field_s_argument() -> None:
    """The field is among "all else as it was": one function, at an argument that moves."""
    data = written("""
V = field("V", "1", of=[y, t], order=3)
sw = tangent([(q, w), (w, -partial(V(q, L), q))], along=[(q, u), (w, z)], moving=L)

@theorem
def kept():
    return lasts(sw, [u**2 + z**2 + 1 > 0])

@theorem
def it():
    return joined([kept], sw, always=[u**2 + z**2 + 1 > 0], start=[q == a, w == 0])
""")
    assert said(data)["it"][-2] == (
        "so, at each moment, these are derivatives at h = 0 of q, w at the same time after a start "
        "q = a, w = 0 with L moved by h, in the rates and in that start, with all else as it was: "
        "u, z once in h"
    )


def test_a_field_chosen_by_numbers_the_same_for_all() -> None:
    data = written("""
U = field("U", "1", of=[y], order=3)
sw = tangent([(q, w), (w, -partial(U(q), q))], along=[(q, u), (w, z)], direction=[1, 0])

@theorem
def kept():
    return lasts(sw, [u**2 + z**2 + 1 > 0])

@theorem
def it():
    with given(k > 0):
        return same_for_all([(U, k * y**2 / 2)], of=[k], show=lambda: claimed_everywhere(
            [partial(partial(U(y), y), y) - k == 0], at=[y],
            show=lambda: joined([kept], sw, always=[u**2 + z**2 + 1 > 0])))
""")
    assert said(data)["it"][2] == (
        "there is a field U of (y) through order 3, made of k alone besides (y), defined at every "
        "point, with which at every point y: -k + U(y) [jet y=2] == 0, and all that follows is so"
    )


def test_a_stated_tells() -> None:
    data = written(
        """
V = field("V", "1", of=[y], order=3)
sw = tangent([(q, w), (w, -partial(V(q), q)), (t, 1)], along=[(q, u), (w, z)], direction=[1, 0])

@theorem
def it():
    with stated("a stated tells"):
        return tells(sw, [q == 0, w == 0, t == 0], [ending("real", says(always=[u**2 + 1 > 0]))])
"""
        + TRIVIALLY
    )
    assert "u, z change at the rates that make them the derivatives" in said(data)["it"][4]


# --- What stays refused, in the prover and in the checker, in the same words. ---

TIED = (
    "when a number is moved, what is taken for true of it names nothing else, as that would tie "
    "it to what is held"
)

TIED_GIVEN = """
V = field("V", "1", of=[y], order=3)
sw = tangent([(q, w), (w, -partial(V(q), q))], along=[(q, u), (w, z)], moving=L)

@theorem
def kept():
    return lasts(sw, [u**2 + z**2 + 1 > 0])

@theorem
def it():
    with given(V(L) == 0):
        return joined([kept], sw, always=[u**2 + z**2 + 1 > 0], start=[q == L, w == 0])
"""

TIED_THROUGHOUT = (
    """
V = field("V", "1", of=[y], order=3)
sw = tangent([(q, w), (w, -partial(V(q), q))], along=[(q, u), (w, z)], moving=L)

@theorem
def it():
    with stated("open"):
        return goes(sw, [q == L, w == 0], [ending("real", says(always=[u**2 + 1 > 0]))],
                    throughout=[V(L) > 0])
"""
    + TRIVIALLY
)


@contextmanager
def untied() -> Iterator[None]:
    """The checker's step 5 as it was before ADR 138, which saw a field only through the unknowns
    in its arguments: so that the prover writes the file that the checker is then given."""
    real = tangents._ask_nothing_tied

    def without_fields(atoms: Any, params: set[int], claims: Any) -> None:
        for _, of in claims:
            held = _unknowns(atoms, of)
            if held & params and not held <= params:
                real(atoms, params, [("==", of)])

    tangents._ask_nothing_tied = without_fields
    try:
        yield
    finally:
        tangents._ask_nothing_tied = real


@pytest.mark.parametrize("program", [TIED_GIVEN, TIED_THROUGHOUT], ids=["given", "throughout"])
def test_a_held_field_is_not_tied_to_the_moved_number(program: str) -> None:
    """`given: V(L) == 0` with L moved could be read as V chosen again with L, so that
    V(L + h) = 0: the field is held, as all else is. Refused as `given: c - L == 0` is."""
    assert refused(program) == TIED
    with untied():
        forged = written(program)
    name = "it"
    assert why(forged) == f"{name}: {TIED}"


MOVED = """
V = field("V", "1", of=[y], order=3)
sw = tangent([(q, w), (w, -partial(V(q), q))], along=[(q, u), (w, z)], moving=L)

@theorem
def kept():
    return lasts(sw, [u**2 + z**2 + 1 > 0])

@theorem
def it():
    return joined([kept], sw, always=[u**2 + z**2 + 1 > 0], start=[q == START, w == 0])
"""


def test_a_field_in_a_moved_start_is_refused_in_the_checker_s_words() -> None:
    """The rates take a field, a moved start not yet: the prover refuses it in the words that the
    checker gives a file with `q - V(L) == 0` at first."""
    assert refused(MOVED.replace("START", "V(L)")) == prover_tangents._MOVED_START
    forged = written(MOVED.replace("START", "L"))
    statement = statement_of(forged, "it")
    names = {one.get("name"): n for n, one in enumerate(statement["atoms"])}
    at_l = copy.deepcopy(next(one for one in statement["atoms"] if "jet" in one))
    dimension = at_l["jet"]["arguments"][0][0]
    at_l["jet"].update(index=[0], arguments=[[dimension, [["1", [[names["L"], 1]]]]]])
    statement["atoms"].append(at_l)
    field = len(statement["atoms"]) - 1
    [place] = [
        n
        for n, (_, of) in enumerate(statement["start"])
        if [names["L"], 1] in [pair for _, powers in of for pair in powers]
    ]
    statement["start"][place] = ["==", [["1", [[names["q"], 1]]], ["-1", [[field, 1]]]]]
    for one in statement["construction"]:
        if one[0] == "start" and one[1] == place:
            one[2] = [["atom", names["q"]], ["atom", field], ["neg", 1], ["+", 0, 2]]
    assert why(forged) == f"it: {prover_tangents._MOVED_START}"


def test_a_field_stays_out_of_a_definition_names_and_off_its_unknowns() -> None:
    """A definition's names keep their own kinds (ADR 136), which a wider predicate would loosen.
    Its rates take a field since ADR 146, but not one declared over the definition's own unknown:
    this test pinned the refusal of every field in a definition's rates before that record."""
    in_a_rate = (
        """
F = field("F", "1", of=[y], order=3)
s, v, h1, u1 = unknown("s"), unknown("v"), unknown("h1"), unknown("u1")
flight = follow("flight", [(y, v), (v, -1 + F(y)), (s, 1)], of=[u1, h1],
                start=[(y, h1), (v, u1), (s, 0)], clock=s, until=-y >= 0)

@theorem
def it():
    with stated("open"):
        return goes([(q, flight.end(s)(q, a))], [q == 1],
                    [ending("real", says(always=[q**2 + 1 > 0]))])
"""
        + TRIVIALLY
    )
    assert refused(in_a_rate) == (
        "a field's coordinate is no unknown or argument of a motion that defines numbers: name it "
        "apart"
    )
    in_a_name = (
        """
F = field("F", "1", of=[y], order=3)
s, v, h1, u1 = unknown("s"), unknown("v"), unknown("h1"), unknown("u1")
flight = follow("flight", [(y, v), (v, -1), (s, 1)], of=[u1, h1], start=[(y, h1), (v, u1), (s, 0)],
                clock=s, until=-y >= 0, names=[let("nF", F(y) + v)])

@theorem
def it():
    with given(a > 0):
        with stated("open"):
            return goes([(q, flight.end(s)(a, a))], [q == 1],
                        [ending("real", says(always=[q**2 + 1 > 0]))])
"""
        + TRIVIALLY
    )
    assert refused(in_a_name) == (
        "the name 'nF' of a motion is made of sums, products, roots, one over, waves, e, logs, "
        "atan and erf"
    )


def test_a_number_that_a_motion_defines_beside_a_field_is_still_refused() -> None:
    program = (
        """
F = field("F", "1", of=[y], order=3)
s, v, h1, u1, b = unknown("s"), unknown("v"), unknown("h1"), unknown("u1"), unknown("b")
flight = follow("flight", [(y, v), (v, -1), (s, 1)], of=[u1, h1], start=[(y, h1), (v, u1), (s, 0)],
                clock=s, until=-y >= 0)

@theorem
def it():
    with given(a > 0):
        with stated("open"):
            return goes(tangent([(w, 1), (z, flight.end(s)(w, a) + F(z))], along=[(w, b), (z, u)],
                                direction=[1, 0]),
                        [w == 0, z == 0], [ending("real", says(always=[z**2 + 1 > 0]))])
"""
        + TRIVIALLY
    )
    assert "needs its derivative in u1" in refused(program)


# --- Files changed by hand, checked by the second checker alone. ---


def forged_order(data: Data, name: str, order: int, only: int | None = None) -> Data:
    forged = copy.deepcopy(data)
    found = jets(statement_of(forged, name))
    for one in found if only is None else found[only : only + 1]:
        one["jet"]["order"] = order
    return forged


def test_the_order_is_read_as_declared(swing: Data) -> None:
    name = "the_derivative_in_the_start_angle"
    # Order 2 is enough for the meaning (V' is C^1), but every rate, the derivatives' too, needs
    # one order more than its fields (ADR 112): the stricter rule.
    assert why(forged_order(swing, name, 2)) == (
        f"{name}: a field in a rate needs one order more than the derivatives of it there"
    )
    assert why(forged_order(swing, name, 1)) == (
        f"{name}: a jet index exceeds the field's declared order or has an invalid count"
    )
    assert why(forged_order(swing, name, 5, only=1)) == (
        f"{name}: a field must keep the same declaration throughout a statement"
    )
    assert why(forged_order(swing, "stated_with_it", 2)) == (
        "stated_with_it: a field in a rate needs one order more than the derivatives of it there"
    )
    # A link from a lemma about the field of another order stands for another field.
    assert why(forged_order(swing, "kept", 4)) == (
        f"{name}: a field in a motion may stand only for the same field"
    )


@pytest.mark.parametrize("change", ["argument", "field"])
def test_the_rate_of_a_derivative_holds_the_next_jet_of_the_same_field(
    swing: Data, change: str
) -> None:
    forged = copy.deepcopy(swing)
    name = "the_derivative_in_the_start_angle"
    statement = statement_of(forged, name)
    [second] = [
        n
        for n, one in enumerate(statement["atoms"])
        if "jet" in one
        and one["jet"]["index"] == [2]
        and one["jet"]["arguments"][0][1][0][1]
        and statement["atoms"][one["jet"]["arguments"][0][1][0][1][0][0]].get("name") == "q"
    ]
    other = copy.deepcopy(statement["atoms"][second])
    if change == "argument":
        dimension, argument = other["jet"]["arguments"][0]
        other["jet"]["arguments"] = [[dimension, [*argument, ["1", []]]]]
    else:
        other["jet"]["name"] = "Vb"
    statement["atoms"].append(other)
    replaced = len(statement["atoms"]) - 1
    z = next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == "z")
    for rate in statement["rates"]:
        if rate[0] == z:
            rate[1] = [
                [c, [[replaced if a == second else a, p] for a, p in powers]]
                for c, powers in rate[1]
            ]
    assert why(forged) == (
        f"{name}: the rate of a derivative in the start is not the derivative of the rates along it"
    )


TWO_ARGUMENTS = """
P = field("P", "1", of=[a, t], order=3)
K = field("K", "1", of=[y], order=3)
H = K(P(q, w))
sw = tangent([(q, partial(H, w)), (w, -partial(H, q))], along=[(q, u), (w, z)], direction=[1, 0])

@theorem
def kept():
    return lasts(sw, [u**2 + z**2 + 1 > 0])

@theorem
def it():
    return joined([kept], sw, always=[u**2 + z**2 + 1 > 0])
"""
MOVED_IN_A_FIELD = """
V = field("V", "1", of=[y, t], order=3)
sw = tangent([(q, w), (w, -partial(V(q, L), q))], along=[(q, u), (w, z)], moving=L)

@theorem
def kept():
    return lasts(sw, [u**2 + z**2 + 1 > 0])

@theorem
def it():
    return joined([kept], sw, always=[u**2 + z**2 + 1 > 0], start=[q == a, w == 0])
"""


def indices(slots: int, order: int) -> Iterator[tuple[int, ...]]:
    """Every multi-index of `slots` counts whose sum is at most `order`."""
    if slots == 0:
        yield ()
        return
    for first in range(order + 1):
        for rest in indices(slots - 1, order - first):
            yield (first, *rest)


@pytest.mark.parametrize(
    ("program", "name"),
    [(SWING, "the_derivative_in_the_start_angle"), (TWO_ARGUMENTS, "it"), (MOVED_IN_A_FIELD, "it")],
    ids=["one argument", "two arguments and a field of a field", "a moved number in an argument"],
)
def test_the_budget_s_index_finds_each_jet_as_the_pass_does(program: str, name: str) -> None:
    """For every jet, at every index within its order in every slot, the index of ADR 125's budget
    gives what the pass over the atoms gives, also nothing, and nothing at other arguments."""
    statement = _read_statement(statement_of(written(program), name))
    atoms = tuple(statement.atoms)
    budget = _Budget(10**9, "too much", atoms)
    assert budget.atoms is not None
    found = 0
    for one in atoms:
        if one.jet is None:
            continue
        elsewhere = replace(one, members=tuple({**m, (): Fraction(7)} for m in one.members))
        # The program's fields have a finite order; `order` may be None since ADR 160.
        assert one.jet.order is not None
        for index in indices(len(one.jet.index), one.jet.order):
            here = _next_jet(budget.atoms, one, index, budget)
            assert here == _next_jet(atoms, one, index)
            found += here is not None
            assert _next_jet(budget.atoms, elsewhere, index, budget) is None
            assert _next_jet(atoms, elsewhere, index) is None
    assert found > len([one for one in atoms if one.jet is not None])
