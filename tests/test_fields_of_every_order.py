"""Fields of every order: `field(..., order=None)`, a smooth field (ADR 160).

Every rule asks a field's order only as "at least so much", so a field of every order meets each
ask; what stays capped is the index of each jet that a file writes, at most 32. These tests hold the
words of the three printers that say a field's order, one test for each reader of the order, the
prover's refusals, and each way in which a file changed by hand could make the second checker take
an order it should not, with its message. The examples are a decay, a swing, a turn, a spring.
"""

import ast
import copy
import json
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates.atoms import Atom, Jet, _at_least, _through
from totum.certificates.core import Refused
from totum.certificates.formulas import _change
from totum.checking.checker import check
from totum.prover.witness.book import Book

Data = dict[str, Any]
SOURCE = Path(__file__).parent.parent / "src" / "totum"


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "smooth.totum.py")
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


def problems(data: Data) -> list[str]:
    """Why the second checker refuses a file, each statement's first reason."""
    found: list[str] = certificates.check(data).problems
    assert found, "it was accepted"
    return found


def refused(program: str) -> str:
    """Why the prover refuses a program."""
    result = check("from totum import *\n" + dedent(program), "smooth.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def jets(statement: Data) -> list[Data]:
    """The jets of a statement, as the file writes them."""
    return [one["jet"] for one in statement["atoms"] if "jet" in one]


# A decay pushed by any smooth push of size at most 1: it stays in |x| < 2.
DECAY = """
x, y = unknown("x"), unknown("y")
F = field("F", "1", of=[y], order=None)


@theorem
def decays_under_any_smooth_small_push():
    with everywhere([F(y) ** 2 <= 1], at=[y], example=[(F, 0)]):
        return lasts([(x, -x + F(x))], [4 - x**2 > 0])
"""

# A swing in any smooth potential V with |V''| <= 1, and its derivative in the starting angle
# (ADR 138): the rates hold V', the rate of the derivative V''.
SWING = """
q, w, u, z, y = (unknown(n) for n in ("q", "w", "u", "z", "y"))
V = field("V", "1", of=[y], order=None)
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
"""

# A spring that gathers a smooth push over one turn (ADR 146): the definition holds the field.
TURN = """
x, u, m, s = unknown("x"), unknown("u"), unknown("m"), unknown("s")
x1, u1, q = unknown("x1"), unknown("u1"), unknown("q")
a, b, eps = unknown("a"), unknown("b"), unknown("eps")
F = field("F", "1", of=[q], order=None)
turn = follow(
    "turn", [(x, u), (u, -x), (m, F(x)), (s, 1)], of=[x1, u1],
    start=[(x, x1), (u, u1), (m, 0), (s, 0)], clock=s, at_time=2 * pi_angle,
)


@theorem
def the_mean_push_is_small():
    with given(eps > 0):
        with everywhere([F(q) ** 2 <= eps**2], at=[q], example=[(F, 0)]):
            with stated("the push gathered over one turn is at most 2 pi eps"):
                return goes(
                    [(a, 0), (b, 0)],
                    [eps > 0],
                    [ending("small", says(always=[
                        4 * pi_angle**2 * eps**2 - turn.end(m)(a, b) ** 2 >= 0]))],
                    example=[a == 1, b == 1, eps == 1],
                )
"""

# A spring that hardens, on the band |x| < 1, with a smooth chosen energy U (ADR 121).
BAND = """
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=None)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def an_energy_is_kept_on_the_band():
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

# A spring pushed by a smooth F with each partial through order 9 at most 1 (ADR 147).
NINE = """
x, v, y = unknown("x"), unknown("v"), unknown("y")
F = field("F", "1", of=[y], order=None)
SMALL = everywhere(
    [partials_at_most(F(y), of=[y], orders=(0, 9), bound=1)], at=[y], example=[(F, 0)]
)


@theorem
def spring():
    with SMALL:
        return lasts([(x, v), (v, -x + F(x))], always=[x**2 + v**2 + 1 > 0])
"""

# Two claims under one choice of U, with a smooth push D taken for true around them (ADR 140).
CHOICE = """
x, v, E, k, q, y, z = (unknown(n) for n in ("x", "v", "E", "k", "q", "y", "z"))
U = field("U", "1", of=[q], order=2)
D = field("D", "1", of=[q], order=None)
spring = [(x, v), (v, -k * x + D(x))]


@theorem
def one_shape_for_two_claims():
    with given(k > 0, 1 - k > 0):
        with everywhere([D(z) ** 2 <= 1], at=[z], example=[(D, 0)]):
            return same_for_all(
                [(U, k * q**2 / 2)],
                of=[k],
                show=lambda: [
                    lasts(spring, always=[U(x) ** 2 + 1 > 0]),
                    lasts(spring, always=[U(x) ** 2 + 2 > 0]),
                ],
            )
"""


@pytest.fixture(scope="module")
def swing() -> Data:
    return written(SWING)


# --- The words of each printer of a field's order (review A-S1). ---


def test_a_field_of_every_order_prints_so_and_is_written_as_null() -> None:
    """The printer of a field of a motion (`words._words`)."""
    data = written(DECAY)
    assert said(data)["decays_under_any_smooth_small_push"] == [
        "field F of (y) through every order, defined at every point",
        "at every point y: -F(y)**2 + 1 >= 0",
        "x changes at the rate -x + F(x)",
        "at first: -x**2 + 4 > 0",
        "so, from then on: -x**2 + 4 > 0",
    ]
    [statement] = data["statements"]
    assert {one["order"] for one in jets(statement)} == {None}


def test_a_chosen_field_of_every_order_prints_so() -> None:
    """The printer of a field that `same_for_all` chooses (`words._field_in_words`); its witness
    is a polynomial, which has every derivative."""
    assert said(written(BAND))["an_energy_is_kept_on_the_band"][2] == (
        "there is a field U of (q) through every order, made of k alone besides (q), defined at "
        "every point, with which at every point y with -y**2 + 1 > 0: -k * y - 4 * y**3 + U(y) "
        "[jet q=1] == 0, and all that follows is so"
    )


def test_under_one_choice_a_field_of_every_order_that_is_not_chosen_prints_so() -> None:
    """The printer of the fields that are not chosen, above several claims (ADR 140)."""
    lines = said(written(CHOICE))["one_shape_for_two_claims"]
    assert lines[2:4] == [
        "there is a field U of (q) through order 2, made of k alone besides (q), defined at every "
        "point, with which each of these 2 claims is so",
        "field D of (q) through every order, defined at every point",
    ]


def test_the_words_of_an_order() -> None:
    assert [_through(None), _through(0), _through(3)] == [
        "through every order",
        "through order 0",
        "through order 3",
    ]


# --- One test for each reader of a field's order. ---


def test_at_least_takes_every_order_and_compares_a_finite_one() -> None:
    assert _at_least(None, 0) and _at_least(None, 10**6)
    assert _at_least(3, 3) and not _at_least(3, 4) and _at_least(0, 0)


def test_a_field_of_every_order_is_in_a_rate() -> None:
    """`statement_reader` asks one order more of a field in a rate (ADR 112); `formulas._change`
    asks each next jet in the chain rule; the prover's `system` asks the same."""
    assert said(written(DECAY))["decays_under_any_smooth_small_push"][2] == (
        "x changes at the rate -x + F(x)"
    )


def test_a_field_of_every_order_is_in_the_rates_of_a_derivative_in_the_start() -> None:
    """`tangents` through `_change` (ADR 138), the prover's `motions.tangents`, and `placed`, as
    the joined claim cites the kept one about the same field."""
    lines = said(written(SWING))
    assert lines["kept"][0] == "field V of (y) through every order, defined at every point"
    assert lines["kept"][5] == "z changes at the rate -u * V(q) [jet y=2]"
    assert lines["the_derivative_in_the_start_angle"][0] == lines["kept"][0]


def test_a_definition_holds_a_field_of_every_order() -> None:
    """`follows` asks |i| + K of a field that a definition holds (ADR 146, 151), and its keys
    hold the order."""
    lines = said(written(TURN))["the_mean_push_is_small"]
    assert lines[0] == "field F of (q) through every order, defined at every point"
    assert lines[1].startswith("motion turn of (x1, u1): x changes at the rate u")


def test_a_bound_of_order_nine_of_a_field_of_every_order() -> None:
    """`bounded_partials._ask_template` asks |i| + b of a template's jet (ADR 147), and so does
    the prover's `bounds._ask_orders_of_fields`; the example is checked by its partials."""
    assert said(written(NINE))["spring"][:2] == [
        "field F of (y) through every order, defined at every point",
        "at every point y: F(y) and each of its partial derivatives in y through order 9 has a "
        "value, not above 1 and not below -1",
    ]


def test_the_chain_rule_at_the_index_cap_needs_the_next_jet() -> None:
    """Review A-S2: at index 32 of a field of every order, the next jet (33) is no atom a file may
    write, so the chain rule refuses as it does for any jet that is not there. Of a field of order
    3 at index 3 it refuses by the order."""
    plain = (0,) * 7
    for order, index, words in (
        (None, 32, "a field derivative needs the next jet at the same arguments"),
        (3, 3, "a partial derivative exceeds the field's declared order"),
    ):
        jet = Jet(((1, plain),), plain, order, (index,), plain)
        x: Any = {((0, 1),): Fraction(1)}
        atoms = [
            Atom("unknown", "x"),
            Atom("unknown", "y"),
            Atom("jet", "F", members=(x,), jet=jet),
        ]
        with pytest.raises(Refused, match=words):
            _change(atoms, {((2, 1),): Fraction(1)}, {0: {(): Fraction(1)}}, set())


JETS = ("jet", "mine", "there")
"""The names that a checker's `Jet` is read from, as `.order` (`placed` names two jets `mine` and
`there`); a prover's `Field` holds its order as `_order`. Other `.order`s are of definitions."""


def is_an_order(node: ast.AST) -> bool:
    """Whether a node is a field's order: a jet's `order`, or a prover field's `_order`."""
    return isinstance(node, ast.Attribute) and (
        node.attr == "_order"
        or (node.attr == "order" and any(name in ast.unparse(node.value) for name in JETS))
    )


class _OrderUses(ast.NodeVisitor):
    """Each use of a field's order that is not by its helpers (review A1-1): an ordered comparison
    with an order anywhere in it; `==` or `!=` with an order as a side; an order taken as true or
    false (in `and`, `or`, `not`, `if`, `while`, an `if` expression, `assert`); an order kept under
    another name; and a jet's order in an f-string. Module-level code too. `is None` is the one ask
    of an order that is not a helper's, and a declaration compared whole (a tuple with the order in
    it) is an exact match, as `placed` and `atom_reader` make."""

    helpers = frozenset({"_at_least", "_declarable", "_through"})

    def __init__(self, name: str) -> None:
        self.name = name
        self.found: list[str] = []

    def note(self, node: ast.AST) -> None:
        self.found.append(f"{self.name}:{getattr(node, 'lineno', 0)}")

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        if node.name not in self.helpers:
            self.generic_visit(node)

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        if node.name not in self.helpers:
            self.generic_visit(node)

    def visit_Compare(self, node: ast.Compare) -> None:
        sides = [node.left, *node.comparators]
        ordered = any(isinstance(op, ast.Lt | ast.LtE | ast.Gt | ast.GtE) for op in node.ops)
        equal = any(isinstance(op, ast.Eq | ast.NotEq) for op in node.ops)
        if (ordered and any(is_an_order(one) for side in sides for one in ast.walk(side))) or (
            equal and any(is_an_order(side) for side in sides)
        ):
            self.note(node)
        self.generic_visit(node)

    def visit_BoolOp(self, node: ast.BoolOp) -> None:
        if any(is_an_order(value) for value in node.values):
            self.note(node)
        self.generic_visit(node)

    def visit_UnaryOp(self, node: ast.UnaryOp) -> None:
        if isinstance(node.op, ast.Not) and is_an_order(node.operand):
            self.note(node)
        self.generic_visit(node)

    def tested(self, node: ast.If | ast.While | ast.IfExp | ast.Assert) -> None:
        if is_an_order(node.test):
            self.note(node)
        self.generic_visit(node)

    visit_If = visit_While = visit_IfExp = visit_Assert = tested

    def kept(self, node: ast.Assign | ast.AnnAssign | ast.NamedExpr) -> None:
        if node.value is not None and is_an_order(node.value):
            self.note(node)
        self.generic_visit(node)

    visit_Assign = visit_AnnAssign = visit_NamedExpr = kept

    def visit_FormattedValue(self, node: ast.FormattedValue) -> None:
        # A jet's order in words; the prover's own messages print a finite `_order`.
        value = node.value
        if isinstance(value, ast.Attribute) and value.attr == "order" and is_an_order(value):
            self.note(node)
        self.generic_visit(node)


def test_no_order_of_a_field_is_used_but_by_its_helpers() -> None:
    """Every rule asks a field's order only by `atoms._at_least`, and the reader caps it by
    `atom_reader._declarable` (ADR 160): no other use of a jet's or a field's order is in the
    checker or the prover, by the forms that `_OrderUses` finds, and no f-string prints a jet's
    order itself, which `_through` says. What it does not find is in ADR 160, section 3."""
    found = []
    for path in sorted(SOURCE.rglob("*.py")):
        walk = _OrderUses(path.name)
        walk.visit(ast.parse(path.read_text(encoding="utf-8")))
        found += walk.found
    assert found == []


def test_the_walk_finds_each_form_it_names() -> None:
    """The guard itself: each form it names is found, and the helpers' own and `is None` are not."""
    cases = {
        "def f(jet, n):\n    return n <= jet.order": 1,
        "def f(jet):\n    return jet.order == 0": 1,
        "def f(one):\n    return one.jet.order != 3": 1,
        "def f(jet):\n    if not jet.order:\n        pass": 1,
        "def f(jet):\n    return jet.order or 0": 1,
        "def f(jet):\n    return 1 if jet.order else 0": 1,
        "def f(field):\n    order = field._order": 1,
        "x = 1 if jet.order else 0": 1,
        "def f(mine):\n    return f'{mine.order}'": 1,
        "async def f(jet, n):\n    return n > jet.order": 1,
        "def f(jet):\n    return jet.order is None": 0,
        "def _at_least(order, needed):\n    return order is None or needed <= order": 0,
        "def f(mine, there):\n    return (mine.order, 1) == (there.order, 1)": 0,
        "def f(d, n):\n    return n <= d.order": 0,
    }
    for source, count in cases.items():
        walk = _OrderUses("case")
        walk.visit(ast.parse(source))
        assert len(walk.found) == count, source


# --- What the prover refuses, in its words. ---


@pytest.mark.parametrize("order", ["-1", '"every"', "True"])
def test_the_prover_refuses_an_order_that_is_neither_whole_nor_none(order: str) -> None:
    program = f"""
    @theorem
    def a_profile():
        x = unknown("x")
        F = field("F", "1", of=[x], order={order})
        return show(F(x) ** 2 >= 0)
    """
    assert refused(program) == (
        "give the field a nonnegative integer order, or None for a field of every order"
    )


def test_the_prover_refuses_a_derivative_past_the_index_cap() -> None:
    program = """
    @theorem
    def a_profile():
        x = unknown("x")
        F = field("F", "1", of=[x], order=None)
        slope = F(x)
        for _ in range(33):
            slope = partial(slope, x)
        return show(slope**2 >= 0)
    """
    assert refused(program) == (
        "a jet of a field of every order has an index of at most 32, so far"
    )


# --- What the second checker refuses in a file changed by hand, each in its words. ---


def test_refuses_a_jet_of_a_field_of_every_order_past_the_index_cap(swing: Data) -> None:
    """A-F1, review A-S2: asked as the jet is read, before its index is held to the order."""
    forged = copy.deepcopy(swing)
    jets(forged["statements"][0])[0]["index"] = [33]
    assert problems(forged)[0] == (
        "kept: a jet of a field of every order has an index of at most 32, so far"
    )


def test_refuses_two_declarations_of_one_field(swing: Data) -> None:
    """A-F2: one jet of V of order 3 and the rest of every order."""
    forged = copy.deepcopy(swing)
    jets(forged["statements"][0])[0]["order"] = 3
    assert problems(forged)[0] == (
        "kept: a field must keep the same declaration throughout a statement"
    )


@pytest.mark.parametrize("cited", [0, 1])
def test_refuses_a_cited_field_of_another_order(swing: Data, cited: int) -> None:
    """A-F3: the cited statement about V of order 3 for V of every order, and the reverse: a
    statement about every field of order 3 is not one about every smooth field, word for word."""
    forged = copy.deepcopy(swing)
    for one in jets(forged["statements"][cited]):
        one["order"] = 3
    assert problems(forged) == [
        "the_derivative_in_the_start_angle: a field in a motion may stand only for the same field"
    ]


@pytest.mark.parametrize("order", ["every", -1, 1.5, True])
def test_refuses_an_order_that_is_neither_whole_nor_null(swing: Data, order: object) -> None:
    """A-F4: today's words, for what is not a nonnegative whole number or null."""
    forged = copy.deepcopy(swing)
    for one in jets(forged["statements"][0]):
        one["order"] = order
    assert problems(forged)[0] == "kept: a field needs a nonnegative integer order"
