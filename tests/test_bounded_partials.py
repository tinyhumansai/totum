"""A bound on every partial derivative of order a to b at once (ADR 147).

`partials_at_most(f, of=[...], orders=(a, b), bound=B)` is one claim, `B - P >= 0`, with P the
largest size of those partial derivatives. These tests hold what it says, where it may be, how a
premise's example meets it, the steps `partial` and `all_partials`, and what the second checker
refuses in files written by hand, each in its words.
"""

import copy
import json
from collections.abc import Callable
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates import formulas, frees, points, polynomials, shapes, steps
from totum.certificates.atoms import Atom
from totum.certificates.core import Refused
from totum.checking.checker import check
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten

Data = dict[str, Any]

HEAD = """
x, v, y, z, c = unknown("x"), unknown("v"), unknown("y"), unknown("z"), unknown("c")
x1, x2 = unknown("x1"), unknown("x2")
F = field("F", "1", of=[y], order=4)
G = field("G", "1", of=[y, z], order=5)
"""


def ran(program: str) -> Any:
    return check("from totum import *\n" + HEAD + dedent(program), "bounds.totum.py")


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    for one in result.theorems:
        book.add(one)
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
    """Why a program is refused: by the prover, or by the second checker as its proof is written
    (`Book.add`, which asks the second checker's reader of each statement)."""
    result = ran(program)
    if not result.ok:
        return str(result.problems[0].message)
    book = Book()
    with pytest.raises(NotWritten) as caught:
        for one in result.theorems:
            book.add(one)
    return str(caught.value)


SPRING = """
SMALL = everywhere([partials_at_most(F(y), of=[y], orders=(0, 3), bound=1)], at=[y],
                   example=[(F, 0)])


@theorem
def spring():
    with SMALL:
        return lasts([(x, v), (v, -x + F(x))], always=[x**2 + v**2 + 1 > 0])
"""

SQUARE = """
SMALL = everywhere(
    [partials_at_most([G(y, z), c * G(y, z)], of=[y, z], orders=(1, 2), bound=4)],
    at=[y, z],
    where=[1 - y**2 >= 0, 1 - z**2 >= 0],
    example=[(G, y**2 / 4 + y * z / 4)],
)


@theorem
def pushed():
    with given(c**2 <= 1):
        with SMALL:
            return lasts([(x, v), (v, -x + G(x, v))], always=[x**2 + v**2 + 1 > 0])
"""

POTENTIAL = """
@theorem(example=[x1 == 1, x2 == 0])
def near_a_point_mass():
    with stated("the potential of a point mass is bounded with its partials away from it"):
        with given(x1**2 + x2**2 >= 1):
            return show(
                partials_at_most(1 / sqrt(x1**2 + x2**2), of=[x1, x2], orders=(0, 2), bound=6)
            )
"""


# --- What it says. ---


def test_a_bound_at_every_point_prints_as_the_conjunction_it_is() -> None:
    assert said(written(SPRING))["spring"] == [
        "field F of (y) through order 4, defined at every point",
        "at every point y: F(y) and each of its partial derivatives in y through order 3 has a "
        "value, not above 1 and not below -1",
        "x changes at the rate v",
        "v changes at the rate -x + F(x)",
        "at first: x**2 + v**2 + 1 > 0",
        "so, from then on: x**2 + v**2 + 1 > 0",
    ]


def test_a_bound_of_two_formulas_from_order_one_where_a_premise_holds() -> None:
    lines = said(written(SQUARE))["pushed"]
    assert lines[1] == (
        "at every point (y, z) with -y**2 + 1 >= 0 and -z**2 + 1 >= 0: each partial derivative "
        "of G(y, z) and c * G(y, z) in (y, z) of order 1 to 2 has a value, not above 4 and not "
        "below -4"
    )


def test_a_stated_show_of_a_bound_with_roots_and_division() -> None:
    lines = said(written(POTENTIAL))["near_a_point_mass"]
    assert lines[:2] == [
        "given: x1**2 + x2**2 - 1 >= 0",
        "so: (1 / (sqrt(x1**2 + x2**2))) and each of its partial derivatives in (x1, x2) through "
        "order 2 has a value, not above 6 and not below -6",
    ]


def test_an_example_is_checked_against_each_partial_of_the_bound() -> None:
    message = refused(
        """
        @theorem(example=[x1 == 1, x2 == 0])
        def too_small():
            with stated("a bound that fails at its example"):
                with given(x1**2 + x2**2 >= 1):
                    return show(partials_at_most(x1**3, of=[x1], orders=(0, 3), bound=5))
        """
    )
    assert "fails at its example" in message


def test_an_example_of_a_premise_meets_each_partial_in_its_range() -> None:
    message = refused(SQUARE.replace("y**2 / 4 + y * z / 4", "4 * y**2"))
    assert message.startswith("the example does not meet '4 - partials(")


def test_the_example_proofs_are_one_for_each_partial_and_one_for_the_bound_past_its_degree() -> (
    None
):
    statement = written(SPRING)["statements"][0]
    [[shown]] = statement["examples_shown"]
    # F = 0: the partial of order 0, twice, and the bound itself, as 3 > 0.
    assert len(shown["partials"]) == 3
    statement = written(SQUARE)["statements"][0]
    [[shown]] = statement["examples_shown"]
    # Each formula is quadratic: orders 1 and 2 in (y, z), 5 indices, twice, and no more.
    assert len(shown["partials"]) == 2 * 2 * 5


# --- Where it may be, and in what shape. ---


def test_a_bound_is_refused_in_what_is_given() -> None:
    assert refused(
        """
        @theorem
        def given_a_bound():
            with given(partials_at_most(x**2, of=[x], orders=(0, 1), bound=3)):
                return show(x**2 >= 0)
        """
    ).endswith(
        "a bound on partial derivatives is only in a claim of show, or in a claim of what holds "
        "at every point, so far"
    )


def test_a_bound_is_refused_in_what_a_motion_says() -> None:
    """By name, in the second checker's words (review R1), before its rate is asked."""
    assert (
        refused(
            """
        SMALL = everywhere([F(y) ** 2 <= 1], at=[y], example=[(F, 0)])

        @theorem
        def in_a_motion():
            with SMALL:
                return lasts(
                    [(x, v), (v, -x + F(x))],
                    always=[x**2 + v**2 + 1 > 0],
                    never_falls=[partials_at_most(x**2 + v**2, of=[x], orders=(0, 1), bound=9)],
                )
        """
        )
        == _NOWHERE_BUT
    )


def test_a_template_with_e_of_a_slot_is_refused_at_every_point() -> None:
    """The review's counterexample: with e^y, no field meets |e^y| <= 0, and an example of 0 for
    F would else meet it by one proof of 0 >= 0. The prover does not write e of a slot, so the
    file is changed by hand: a bound of e^ys + F(ys) in ys, of order 1, at most 0."""
    data = written(SPRING)
    statement = data["statements"][0]
    atoms = statement["atoms"]
    slot = next(n for n, one in enumerate(atoms) if one.get("name") == "y_slot")
    jet = next(n for n, one in enumerate(atoms) if "jet" in one and n > slot)
    place = next(n for n, one in enumerate(atoms) if "partials" in one)
    bound = atoms[place]
    atoms[place] = {"exp": [term(1, (slot, 1))]}
    bound["partials"]["formulas"] = [[term(1, (place, 1)), term(1, (jet, 1))]]
    bound["partials"]["orders"] = [1, 1]
    atoms.append(bound)
    statement["everywhere"][0]["claims"] = [[">=", [term(-1, (len(atoms) - 1, 1))]]]
    assert why(data).endswith(
        "a bound on partial derivatives at every point is of a polynomial in its slots and in jets "
        "of fields at polynomials of its slots, so far"
    )


def test_a_field_bounded_past_its_order_by_the_orders_asked() -> None:
    assert refused(
        """
        SMALL = everywhere([partials_at_most(F(y), of=[y], orders=(0, 5), bound=1)],
                           at=[y], example=[(F, 0)])

        @theorem
        def too_high():
            with SMALL:
                return lasts([(x, v), (v, -x + F(x))], always=[x**2 + v**2 + 1 > 0])
        """
    ).endswith(
        "a bound on partial derivatives of order 5 of field F needs it of order 5: declare it so"
    )


# --- Files written by hand. ---


def number(value: Fraction | int) -> list[Any]:
    return [[str(value), []]]


def term(value: Fraction | int, *factors: tuple[int, int]) -> list[Any]:
    return [str(value), [list(one) for one in factors]]


FRESH = (
    "the slots of a bound on partial derivatives are unknowns of it alone, in no other part of "
    "the statement, with no bound of their own"
)
SHAPE = "a bound on partial derivatives is claimed as B - partials(...) >= 0, with B free of it"
NOT_HERE = (
    "a bound on partial derivatives is only in a claim of show, or in a claim of what holds at "
    "every point, so far"
)

SLOT, BOUND = 1, 2
"""The atoms of `square_bound`: x, its slot, and P, the largest of |x^2|, |2x|, |2|."""

ATOMS = [
    {"name": "x"},
    {"name": "xs"},
    {
        "partials": {
            "slots": [SLOT],
            "of": [0],
            "orders": [0, 2],
            "formulas": [[term(1, (SLOT, 2))]],
            "at": [[term(1, (0, 1))]],
        }
    },
]

INSTANCES = [
    [term(2), term(-1, (0, 2))],
    [term(2), term(1, (0, 2))],
    [term(2), term(-2, (0, 1))],
    [term(2), term(2, (0, 1))],
    [],
    [term(4)],
]
"""2 - x^2, 2 + x^2, 2 - 2x, 2 + 2x, 2 - 2 and 2 + 2: what `all_partials` asks of P <= 2."""


def square_bound(instances: list[list[Any]] = INSTANCES) -> Data:
    """A statement that `2 - P >= 0`, shown from each of its partials, which it takes as given."""
    given = [[">=", one] for one in instances]
    steps = [["given", ">=", one, False] for one in instances]
    steps.append(["all_partials", BOUND, number(2)])
    data = {
        "format": 2,
        "theorems": [{"name": "square_bound", "file": "", "shows": [0]}],
        "statements": [
            {
                "rule": "numbers",
                "proofs": [steps],
                "given": given,
                "always": [[">=", [term(2), term(-1, (BOUND, 1))]]],
                "start": [],
                "throughout": [],
                "goal": [],
                "witness": [[0, "0"]],
                "atoms": copy.deepcopy(ATOMS),
            }
        ],
    }
    return add_normalized_construction(data)


def test_all_partials_shows_a_bound_from_each_partial() -> None:
    assert said(square_bound())["square_bound"][-1] == (
        "so: x**2 and each of its partial derivatives in x through order 2 has a value, not above "
        "2 and not below -2"
    )


def test_all_partials_asks_for_each_partial() -> None:
    assert why(square_bound(INSTANCES[:3] + INSTANCES[4:])).endswith(
        "a partial derivative of a bound is not shown"
    )


def test_all_partials_spends_its_count_before_it_lists_them() -> None:
    """Orders 0 to 32 in 40 slots are about 10^20 partials, refused before any is listed."""
    slots = list(range(1, 41))
    atoms: list[Data] = [{"name": "x"}, *({"name": f"s{n}"} for n in slots)]
    atoms.append(
        {
            "partials": {
                "slots": slots,
                "of": list(range(40)),
                "orders": [0, 32],
                "formulas": [[term(1, (1, 2))]],
                "at": [[term(1, (0, 1))]] * 40,
            }
        }
    )
    data = {
        "format": 2,
        "theorems": [{"name": "too_many", "file": "", "shows": [0]}],
        "statements": [
            {
                "rule": "numbers",
                "proofs": [[["all_partials", 41, number(2)]]],
                "given": [],
                "always": [[">=", [term(2), term(-1, (41, 1))]]],
                "start": [],
                "throughout": [],
                "goal": [],
                "witness": [],
                "atoms": atoms,
            }
        ],
    }
    assert "more work than its size allows" in why(add_normalized_construction(data))


def placed_on(bound_value: list[Any]) -> Data:
    """`square_bound`, and a statement that uses its claim with `bound_value` put in for P."""
    data = square_bound()
    constants = [[">=", one] for one in (number(2), number(2), number(2), number(2), [], number(4))]
    steps = [["given", ">=", one, False] for _, one in constants]
    into = [number(0), None, bound_value]
    steps.append(["use", 0, 0, into, list(range(6)), []])
    data["theorems"].append({"name": "used", "file": "", "shows": [1]})
    data["statements"].append(
        {
            "rule": "numbers",
            "proofs": [steps],
            "given": constants,
            "always": [[">=", [term(-1)]]],
            "start": [],
            "throughout": [],
            "goal": [],
            "witness": [],
            "atoms": [{"name": "q"}],
        }
    )
    return add_normalized_construction(data)


def test_a_bound_stands_only_for_the_same_bound_where_it_is_used() -> None:
    """The review's S2: with P := 3, `2 - P >= 0` would be `-1 >= 0`, and anything follows."""
    assert why(placed_on(number(3))).endswith(
        "a bound on partial derivatives stands only for the same bound at the arguments put in"
    )


@pytest.mark.parametrize(
    ("change", "words"),
    [
        (
            lambda s: s["always"].__setitem__(0, [">=", [term(-2), term(1, (BOUND, 1))]]),
            SHAPE,
        ),
        (
            lambda s: s["always"].__setitem__(0, [">=", [term(2), term(-2, (BOUND, 1))]]),
            SHAPE,
        ),
        (
            lambda s: s["always"].__setitem__(0, [">", [term(2), term(-1, (BOUND, 1))]]),
            SHAPE,
        ),
        (
            lambda s: s["given"].append([">=", [term(5), term(-1, (BOUND, 1))]]),
            NOT_HERE,
        ),
        (
            lambda s: s["given"].append([">=", [term(1, (SLOT, 2))]]),
            FRESH,
        ),
        (
            lambda s: s["atoms"][SLOT].__setitem__("above", "0"),
            FRESH,
        ),
        (
            lambda s: s["atoms"][BOUND]["partials"].__setitem__("orders", [2, 1]),
            "a bound on partial derivatives is of orders a to b, with 0 <= a <= b <= 32",
        ),
        (
            lambda s: s["atoms"][BOUND]["partials"].__setitem__("of", [0, 0]),
            "a bound on partial derivatives is in some of its slots, each once",
        ),
        (
            lambda s: s["atoms"][BOUND]["partials"].__setitem__("slots", [0]),
            FRESH,
        ),
        (
            lambda s: s["atoms"][BOUND]["partials"].__setitem__("formulas", [[term(1, (0, 2))]]),
            "the formulas of a bound on partial derivatives are made of its slots alone",
        ),
    ],
    ids=[
        "a lower bound",
        "twice the bound",
        "a strict bound",
        "in what is given",
        "a slot in what is given",
        "a slot with a bound",
        "orders backwards",
        "a slot twice",
        "a slot that is a member",
        "a template of another unknown",
    ],
)
def test_a_bound_written_by_hand_is_read_as_its_shape_says(change: Any, words: str) -> None:
    data = square_bound()
    statement = data["statements"][0]
    statement.pop("construction")
    change(statement)
    add_normalized_construction(data)
    assert why(data).endswith(words)


def test_a_bound_is_in_no_atom() -> None:
    data = square_bound()
    statement = data["statements"][0]
    statement.pop("construction")
    statement["atoms"].append({"root": [term(1, (BOUND, 1))]})
    add_normalized_construction(data)
    assert why(data).endswith("a bound on partial derivatives is in no atom: it is a claim's alone")


def test_a_bound_is_refused_in_a_rule_that_takes_none() -> None:
    data = square_bound()
    statement = data["statements"][0]
    statement["rule"] = "cases"
    assert why(data).endswith(
        "a bound on partial derivatives is only for a claim about numbers that `show` makes, and "
        "for what holds at every point of a motion of lasts, happens, hits, eventually, joined, "
        "tells, goes, so far"
    )


# --- The step `partial`. ---


def partial_from(index: list[Any], k: int = 0) -> Data:
    """`square_bound`, and a statement that uses its claim at x and shows `2 + x^2 >= 0` from it
    by the step `partial`, which gives B - D and then B + D."""
    data = square_bound()
    data["theorems"].append({"name": "from_the_bound", "file": "", "shows": [1]})
    steps = [["given", ">=", one, False] for one in INSTANCES]
    steps.append(["use", 0, 0, [[term(1, (0, 1))], None, [term(1, (2, 1))]], list(range(6)), []])
    steps.append(["partial", 6, k, index])
    other = copy.deepcopy(data["statements"][0])
    other.pop("construction")
    other["proofs"] = [steps]
    other["always"] = [[">=", [term(2), term(1, (0, 2))]]]
    data["statements"].append(other)
    return add_normalized_construction(data)


def test_a_partial_step_gives_one_conjunct_of_a_bound() -> None:
    assert said(partial_from([0]))["from_the_bound"][-1] == "so: x**2 + 2 >= 0"


@pytest.mark.parametrize(
    ("index", "k", "words"),
    [
        ([3], 0, "a partial derivative of a bound is of an order that it bounds"),
        ([0, 0], 0, "a partial derivative of a bound is a count for each slot that it is in"),
        ([0], 1, "a bound has no such formula"),
    ],
    ids=["past its order", "two slots", "no such formula"],
)
def test_a_partial_step_is_in_range(index: list[Any], k: int, words: str) -> None:
    assert why(partial_from(index, k)).endswith(words)


# --- Walks over atoms meet no kind that they do not know (review F5). ---


def test_every_walk_refuses_an_atom_of_a_kind_it_does_not_know() -> None:
    atoms = [Atom("unknown", "x"), Atom("zz", of={((0, 1),): Fraction(1)})]
    walks: list[Callable[[], object]] = [
        lambda: formulas._parts_reached(atoms, 1),
        lambda: polynomials._made_of(atoms, {((1, 1),): Fraction(1)}),
        lambda: frees._Frees(atoms).atom(1),
        lambda: shapes._Keys(atoms).atom(1),
        lambda: formulas._change(atoms, {((1, 1),): Fraction(1)}, {0: {(): Fraction(1)}}, set()),
        lambda: points._instance(atoms, {((1, 1),): Fraction(1)}, {}, lambda a, b: a == b),
        lambda: steps.Run(atoms, [])._let_exist({1}),
    ]
    for walk in walks:
        with pytest.raises(Refused, match="an atom of an unknown kind"):
            walk()


def test_a_bound_has_no_rate() -> None:
    data = square_bound()
    statement = certificates.statement_reader._read_statement(data["statements"][0])
    with pytest.raises(Refused, match="a bound on partial derivatives has no rate"):
        formulas._change(
            statement.atoms, {((BOUND, 1),): Fraction(1)}, {0: {(): Fraction(1)}}, set()
        )


def test_a_name_is_not_of_a_bound() -> None:
    data = square_bound()
    statement = data["statements"][0]
    statement["let"] = [["Q", [term(2), term(-1, (BOUND, 1))]]]
    assert why(data).endswith(
        "the name 'Q' is of a bound on partial derivatives, which no name stands for"
    )


# --- More of the guard, and the walks that a bound reaches. ---


@pytest.mark.parametrize(
    "rule",
    [
        "cases",
        "there_is",
        "refutes",
        "partials",
        "each_n",
        "encloses",
        "settles",
        "comes_back",
        "no_closed_orbit",
        "lasts_for",
    ],
)
def test_a_bound_is_in_the_atoms_of_no_rule_that_takes_none(rule: str) -> None:
    """Every walk over the whole list of atoms of these rules then meets none (review R2-1)."""
    data = square_bound()
    statement = data["statements"][0]
    statement["rule"] = rule
    if rule in ("there_is", "refutes", "encloses", "comes_back"):
        statement.pop("proofs")
    assert why(data).endswith(
        "a bound on partial derivatives is only for a claim about numbers that `show` makes, and "
        "for what holds at every point of a motion of lasts, happens, hits, eventually, joined, "
        "tells, goes, so far"
    )


def test_a_bound_is_refused_in_what_lasts_written_by_hand() -> None:
    """The prover refuses a bound in what a motion says by its rate; the second checker by its
    part, read from a file."""
    data = written(SPRING)
    statement = data["statements"][0]
    [claim] = statement["everywhere"][0]["claims"]
    statement["always"].append(claim)
    statement["start"].append(claim)
    assert why(data).endswith(NOT_HERE)


def test_a_bound_is_a_number_of_its_own_to_vanishes() -> None:
    """A difference in which a bound does not cancel is not zero, and is no refusal (R2-3)."""
    statement = certificates.statement_reader._read_statement(square_bound()["statements"][0])
    atoms = statement.atoms
    one: dict[Any, Fraction] = {((BOUND, 1),): Fraction(1)}
    assert not formulas._vanishes(atoms, polynomials._add(one, {(): Fraction(2)}, -1))
    assert formulas._vanishes(atoms, polynomials._add(one, one, -1))


def at_two_points() -> list[Atom]:
    """y, its slot, F at the slot, P of F at y, x, P of F at x: a premise's bound at two points."""
    from totum.certificates.atoms import Bound, Jet
    from totum.certificates.core import Polynomial

    y: Polynomial = {((0, 1),): Fraction(1)}
    s: Polynomial = {((1, 1),): Fraction(1)}
    x: Polynomial = {((4, 1),): Fraction(1)}
    plain = (0,) * 7
    jet = Jet(((0, plain),), plain, 4, (0,), plain)
    bound = Bound((1,), (0,), 0, 3, ({((2, 1),): Fraction(1)},), True)
    return [
        Atom("unknown", "y"),
        Atom("unknown", "ys"),
        Atom("jet", "F", members=(s,), jet=jet),
        Atom("partials", members=(y,), bound=bound),
        Atom("unknown", "x"),
        Atom("partials", members=(x,), bound=bound),
    ]


def test_a_premise_at_a_point_finds_its_bound_there() -> None:
    """At y := x the bound at y is the bound at x, found among the atoms, not left as it is (F3)."""
    atoms = at_two_points()
    claim = {(): Fraction(1), ((3, 1),): Fraction(-1)}
    same = lambda a, b: formulas._vanishes(atoms, polynomials._add(a, b, -1))  # noqa: E731
    found = points._instance(atoms, claim, {0: {((4, 1),): Fraction(1)}}, same)
    assert found == {(): Fraction(1), ((5, 1),): Fraction(-1)}
    with pytest.raises(Refused, match="needs a bound on partial derivatives that is not an atom"):
        points._instance(atoms, claim, {0: {((4, 2),): Fraction(1)}}, same)


def test_a_partial_is_rebuilt_at_the_members_by_finding_each_atom() -> None:
    from totum.certificates.bounded_partials import _rebuilt

    atoms = at_two_points()
    with pytest.raises(Refused, match="needs an atom at its members: write it"):
        _rebuilt(atoms, {((2, 1),): Fraction(1)}, {1: {((4, 1),): Fraction(1)}}, {1})


def test_the_walks_read_a_bound_by_its_members_and_key_it_by_its_template() -> None:
    """`_made_of`, `frees` and the keys go to a bound's members, and two bounds of one template
    at other members have other keys and one template key (F4, F5)."""
    atoms = at_two_points()
    p_at_y: dict[Any, Fraction] = {((3, 1),): Fraction(1)}
    assert polynomials._made_of(atoms, p_at_y) == {3, 0}
    assert frees._Frees(atoms).atom(3) == frozenset({0})
    keys = shapes._Keys(atoms)
    assert keys.atom(3) != keys.atom(5)
    bound_y, bound_x = atoms[3].bound, atoms[5].bound
    assert bound_y is not None and bound_x is not None
    assert shapes._template_key(atoms, bound_y) == shapes._template_key(atoms, bound_x)


# --- Round 3, the code review: what the second checker once took, and the checks that no test
# held (mutations M5-M36 of the review's runner). ---

PLAIN = [0, 0, 0, 0, 0, 0, 0]


def jet_atom(at: list[Any], coordinate: int, index: int = 0, name: str = "F") -> Data:
    """A jet of a field of one coordinate, of order 4, at a formula."""
    return {
        "jet": {
            "name": name,
            "coordinates": [[coordinate, PLAIN]],
            "dimension": PLAIN,
            "order": 4,
            "arguments": [[PLAIN, at]],
            "index": [index],
            "result_dimension": PLAIN,
        }
    }


def numbers(
    name: str, atoms: list[Any], given: list[Any], claim: list[Any], steps: list[Any], **more: Any
) -> Data:
    """One statement about numbers, written by hand."""
    found = {
        "rule": "numbers",
        "proofs": [steps],
        "given": given,
        "always": [claim],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": more.get("witness", []),
        "atoms": atoms,
    }
    return found | {"_name": name}


def file_of(*statements: Data) -> Data:
    """A file of statements, each its own theorem, with their constructions."""
    data = {
        "format": 2,
        "theorems": [
            {"name": one.pop("_name"), "file": "", "shows": [n]} for n, one in enumerate(statements)
        ],
        "statements": list(statements),
    }
    return add_normalized_construction(data)


def taken(*claims: list[Any], whole: bool = False) -> list[Any]:
    return [["given", ">=", one, whole] for one in claims]


def bound_of_f(slot: int, of_jets: list[int], member: int, orders: list[int]) -> Data:
    return {
        "partials": {
            "slots": [slot],
            "of": [0],
            "orders": orders,
            "formulas": [[term(1, (one, 1))] for one in of_jets],
            "at": [[term(1, (member, 1))]],
        }
    }


def f_shown() -> Data:
    """S1: |F(y)| <= 1 given, so the bound of F of order 0 at y is at most 1.
    Atoms: y, ys, F(ys), F(y), P."""
    atoms = [
        {"name": "y"},
        {"name": "ys"},
        jet_atom([term(1, (1, 1))], 0),
        jet_atom([term(1, (0, 1))], 0),
        bound_of_f(1, [2], 0, [0, 0]),
    ]
    given = [[term(1), term(-1, (3, 1))], [term(1), term(1, (3, 1))]]
    return numbers(
        "f_shown",
        atoms,
        [[">=", one] for one in given],
        [">=", [term(1), term(-1, (4, 1))]],
        [*taken(*given), ["all_partials", 4, number(1)]],
        witness=[[0, "0"], [3, "0"]],
    )


def used_with(into: list[Any], claim: list[Any], given: list[Any]) -> Data:
    """S2: u, y, ys, F(ys), F(y), F(2 y), P at y; it uses S1 with `into`, taking `given` for S1's
    given, then `partial` gives the order-0 conjunct of the bound carried over."""
    atoms = [
        {"name": "u"},
        {"name": "y"},
        {"name": "ys"},
        jet_atom([term(1, (2, 1))], 1),
        jet_atom([term(1, (1, 1))], 1),
        jet_atom([term(2, (1, 1))], 1),
        bound_of_f(2, [3], 1, [0, 0]),
    ]
    steps = [*taken(*given), ["use", 0, 0, into, [0, 1], []], ["partial", 2, 0, [0]]]
    # The witness: each unknown of what is given, and each jet with its argument x.
    witness = sorted({one for _, factors in given[0] for one, _ in factors})
    witness = sorted({*witness, *([1] if witness != [0] else [])})
    s2 = numbers(
        "used",
        atoms,
        [[">=", one] for one in given],
        claim,
        steps,
        witness=[[one, "0"] for one in witness],
    )
    return file_of(f_shown(), s2)


def test_a_jet_of_a_bounded_field_stands_only_for_the_same_jet_in_a_numbers_use() -> None:
    """The review's e1: with F(y) put in as u, the bound of F carried over would give F(y) >= -1 of
    every F. Its twin puts F(y) in as F(2 y), another jet of F: refused too."""
    p, y = [term(1, (6, 1))], [term(1, (1, 1))]
    for jet, value, words in (
        ([term(1, (0, 1))], 0, "a field in a motion may stand only for the same field"),
        ([term(1, (5, 1))], 5, "a field in a motion is put in at other arguments"),
    ):
        given = [[term(1), term(-1, (value, 1))], [term(1), term(1, (value, 1))]]
        data = used_with([y, None, None, jet, p], [">=", [term(1), term(1, (4, 1))]], given)
        assert why(data).endswith(words)


def test_a_jet_of_a_bounded_field_is_put_in_for_the_same_jet_and_found_at_the_members() -> None:
    """The positive twin: S1 used with F(y) put in as F(y); `partial` finds F(y) at the members
    among the atoms (`_at_members`' jet lookup), so S2 shows 1 + F(y) >= 0."""
    given = [[term(1), term(-1, (4, 1))], [term(1), term(1, (4, 1))]]
    into = [[term(1, (1, 1))], None, None, [term(1, (4, 1))], [term(1, (6, 1))]]
    data = used_with(into, [">=", [term(1), term(1, (4, 1))]], given)
    assert said(data)["used"][-1] == "so: F(y) + 1 >= 0"


def log_bound(*extra: Data, low: list[Any] | None = None) -> Data:
    """The review's e2: the bound of log in x of order 1, at most 1, at x <= -1 (or `low`)."""
    atoms = [
        {"name": "x"},
        {"name": "xs"},
        {"log": [term(1, (1, 1))]},
        {"inverse": [term(1, (1, 1))]},
        {"inverse": [term(1, (0, 1))]},
        {
            "partials": {
                "slots": [1],
                "of": [0],
                "orders": [1, 1],
                "formulas": [[term(1, (2, 1))]],
                "at": [[term(1, (0, 1))]],
            }
        },
        *extra,
    ]
    given = [
        low or [term(-1), term(-1, (0, 1))],
        [term(1), term(-1, (4, 1))],
        [term(1), term(1, (4, 1))],
    ]
    steps = [*taken(*given, whole=True), ["all_partials", 5, number(1)]]
    statement = numbers(
        "log_bound",
        atoms,
        [[">=", one] for one in given],
        [">=", [term(1), term(-1, (5, 1))]],
        steps,
    )
    statement["witness"] = [[0, "-1"]] if low is None else [[0, "1"]]
    return file_of(statement)


def test_a_bound_asks_its_formula_to_have_a_value_at_its_members() -> None:
    """The derivative of log(x) leaves the log out; the bound still asks log(x) to have a value
    there, so it is refused at x <= -1, with or without the atom log(x) (review B2)."""
    assert why(log_bound()).endswith(
        "a partial derivative of a bound needs an atom at its members: write it"
    )
    assert why(log_bound({"log": [term(1, (0, 1))]})).endswith(
        "a partial derivative of a bound may have no value"
    )


def test_a_bound_of_a_log_where_it_has_one() -> None:
    """Where log(x) is given a value (x > 0, and |1/x| <= 1), the bound is shown."""
    data = log_bound({"log": [term(1, (0, 1))]}, low=[term(-1), term(1, (0, 1))])
    statement = data["statements"][0]
    statement["given"].insert(0, [">", [term(1, (0, 1))]])
    steps = statement["proofs"][0]
    steps.insert(0, ["given", ">", [term(1, (0, 1))], False])
    steps.insert(1, ["exists", 6, 0])
    statement.pop("construction")
    add_normalized_construction(data)
    assert said(data)["log_bound"][-1] == (
        "so: each partial derivative of log(x) in x of order 1 has a value, not above 1 and not "
        "below -1"
    )


def test_a_bound_of_order_zero_prints_the_formula_alone() -> None:
    """Orders 0 to 0 say the formula itself, and no derivative (review B3)."""
    data = square_bound(INSTANCES[:2])
    statement = data["statements"][0]
    statement["atoms"][BOUND]["partials"]["orders"] = [0, 0]
    assert said(data)["square_bound"][-1] == "so: x**2 has a value, not above 2 and not below -2"


def test_all_partials_asks_that_the_bound_is_free_of_any() -> None:
    data = square_bound()
    data["statements"][0]["proofs"][0][-1][2] = [term(2), term(1, (BOUND, 1))]
    assert why(data).endswith(SHAPE)


def other_bound(template: list[Any], at: list[Any]) -> Data:
    """`square_bound`, and a statement that uses its claim with P put in as a bound here of
    `template` at `at`."""
    data = square_bound()
    atoms = [
        {"name": "x"},
        {"name": "xs"},
        {
            "partials": {
                "slots": [1],
                "of": [0],
                "orders": [0, 2],
                "formulas": [template],
                "at": [at],
            }
        },
    ]
    shown = [one for one in INSTANCES]
    steps = [
        *taken(*shown),
        ["use", 0, 0, [[term(1, (0, 1))], None, [term(1, (2, 1))]], list(range(6)), []],
    ]
    data["statements"].append(
        numbers(
            "other",
            atoms,
            [[">=", one] for one in shown],
            [">=", [term(2), term(-1, (2, 1))]],
            steps,
        )
        | {"witness": [[0, "0"]]}
    )
    data["theorems"].append({"name": data["statements"][-1].pop("_name"), "file": "", "shows": [1]})
    return add_normalized_construction(data)


@pytest.mark.parametrize(
    ("template", "at"),
    [
        ([term(1, (1, 2))], [term(1), term(1, (0, 1))]),
        ([term(4, (1, 2))], [term(1, (0, 1))]),
    ],
    ids=["at other members (M5)", "of another template (M6)"],
)
def test_a_bound_stands_for_no_other_bound(template: list[Any], at: list[Any]) -> None:
    assert why(other_bound(template, at)).endswith(
        "a bound on partial derivatives stands only for the same bound at the arguments put in"
    )


def test_the_last_branch_of_placed_takes_no_kind_it_does_not_know() -> None:
    """A kind that no reader knows, put in by `use`, is refused, not taken as an unknown (M15)."""
    from totum.certificates.placed import Placed
    from totum.certificates.statements import Statement

    found = [Atom("unknown", "x"), Atom("zz", of={((0, 1),): Fraction(1)})]
    other = Statement("numbers", found, [], [], [], [], [], {}, set())
    run = steps.Run([Atom("unknown", "q")], [])
    with pytest.raises(Refused, match="an atom of this kind is not put in for another value yet"):
        Placed(run, other, [[term(1, (0, 1))], [term(1, (0, 1))]])


def test_a_premise_at_a_point_finds_the_bound_of_its_own_template() -> None:
    """At y := x the bound of P's template at x, and not another bound at x (M14)."""
    atoms = at_two_points()
    other = atoms[5].bound
    assert other is not None
    atoms[5] = Atom("partials", members=atoms[5].members, bound=replace_orders(other, 0, 2))
    claim = {(): Fraction(1), ((3, 1),): Fraction(-1)}
    same = lambda a, b: formulas._vanishes(atoms, polynomials._add(a, b, -1))  # noqa: E731
    with pytest.raises(Refused, match="needs a bound on partial derivatives that is not an atom"):
        points._instance(atoms, claim, {0: {((4, 1),): Fraction(1)}}, same)


def replace_orders(bound: Any, least: int, most: int) -> Any:
    from dataclasses import replace

    return replace(bound, least=least, most=most)


def test_a_partial_step_is_of_an_order_the_bound_takes() -> None:
    """With orders 1 to 2, a partial of order 0 is refused (M18)."""
    data = square_bound([INSTANCES[2], INSTANCES[3], INSTANCES[4], INSTANCES[5]])
    data["statements"][0]["atoms"][BOUND]["partials"]["orders"] = [1, 2]
    assert said(data)
    data["theorems"].append({"name": "from_it", "file": "", "shows": [1]})
    other = copy.deepcopy(data["statements"][0])
    other.pop("construction")
    other["given"] = [[">=", one] for one in INSTANCES]
    other["proofs"] = [
        [
            *taken(*INSTANCES),
            ["use", 0, 0, [[term(1, (0, 1))], None, [term(1, (2, 1))]], [2, 3, 4, 5], []],
            ["partial", 6, 0, [0]],
        ]
    ]
    other["always"] = [[">=", [term(2), term(1, (0, 2))]]]
    data["statements"].append(other)
    add_normalized_construction(data)
    assert why(data).endswith("a partial derivative of a bound is of an order that it bounds")


def run_of_square() -> Any:
    statement = certificates.statement_reader._read_statement(square_bound()["statements"][0])
    run = steps.Run(statement.atoms, [])
    run.exist.add(BOUND)
    return run


def test_a_partial_step_is_of_an_upper_bound_alone() -> None:
    """`2 - P != 0` says nothing of a partial: refused (M29)."""
    from totum.certificates.bounded_partials import _partial

    run = run_of_square()
    run.facts.append(("!=", {(): Fraction(2), ((BOUND, 1),): Fraction(-1)}))
    with pytest.raises(Refused, match="a partial step is of a fact B - partials"):
        _partial(run, ["partial", 0, 0, [0]])


def test_a_partial_is_found_with_its_own_index_at_the_members() -> None:
    """F'(s) at s := x is F'(x), not F(x), which comes first among the atoms (M24)."""
    from totum.certificates.atoms import Jet
    from totum.certificates.bounded_partials import _rebuilt

    atoms = at_two_points()[:3]
    x: Any = {((3, 1),): Fraction(1)}
    slope = Jet(((0, PLAIN_TUPLE),), PLAIN_TUPLE, 4, (1,), PLAIN_TUPLE)
    value = Jet(((0, PLAIN_TUPLE),), PLAIN_TUPLE, 4, (0,), PLAIN_TUPLE)
    atoms += [
        Atom("unknown", "x"),
        Atom("jet", "F", members=(x,), jet=value),
        Atom("jet", "F", members=({((1, 1),): Fraction(1)},), jet=slope),
        Atom("jet", "F", members=(x,), jet=slope),
    ]
    found = _rebuilt(atoms, {((5, 1),): Fraction(1)}, {1: x}, {1})
    assert found == {((6, 1),): Fraction(1)}


PLAIN_TUPLE = (0,) * 7


def test_all_partials_asks_each_partial_and_each_member_to_have_a_value() -> None:
    """With 1/x not given a value, a bound of 1/xs at x, or of xs^2 at 1/x, is refused (M30, M31),
    though the facts about it are in the run."""
    from totum.certificates.bounded_partials import _all_partials
    from totum.certificates.core import Polynomial

    cases: list[tuple[Polynomial, Polynomial, str]] = [
        ({((2, 1),): Fraction(1)}, {((0, 1),): Fraction(1)}, "a partial derivative of a bound may"),
        (
            {((1, 2),): Fraction(1)},
            {((3, 1),): Fraction(1)},
            "the members of a bound may have no value",
        ),
    ]
    for template, member, words in cases:
        from totum.certificates.atoms import Bound

        atoms = [
            Atom("unknown", "x"),
            Atom("unknown", "xs"),
            Atom("inverse", of={((1, 1),): Fraction(1)}),
            Atom("inverse", of={((0, 1),): Fraction(1)}),
            Atom("partials", members=(member,), bound=Bound((1,), (0,), 0, 0, (template,), False)),
        ]
        run = steps.Run(atoms, [])
        at: Polynomial = (
            {((3, 1),): Fraction(1)}
            if member == {((0, 1),): Fraction(1)}
            else {((3, 2),): Fraction(1)}
        )
        for sign in (-1, 1):
            run.facts.append((">=", polynomials._add({(): Fraction(5)}, at, sign)))
        with pytest.raises(Refused, match=words):
            _all_partials(run, ["all_partials", 4, number(5)])


def bound_claimed_of_a_chosen_field() -> Data:
    """A file of `same_for_all` whose claimed premise is changed by hand into |U(y)| <= 1 for the
    chosen U, by the template U(ys). It is false: the witness is k q^2/2 + q^4 and the band
    |y| < 1, with only k > 0 given, so at k = 10, y = 0.9 U is above 1 (M36, review J-S1)."""
    from test_maps_known_to_exist import SHOWN

    result = check("from totum import *\n" + SHOWN, "band.totum.py")
    book = Book()
    for one in result.theorems:
        book.add(one)
    data: Data = json.loads(json.dumps(book.data()))
    [statement] = [one for one in data["statements"] if one["rule"] == "same_for_all"]
    atoms = statement["atoms"]
    jet = next(copy.deepcopy(one) for one in atoms if "jet" in one)
    jet["jet"]["arguments"][0][1] = [term(1, (len(atoms), 1))]
    jet["jet"]["index"] = [0]
    at_y = next(n for n, one in enumerate(atoms) if one.get("name") == "y")
    atoms += [{"name": "ys"}, jet, bound_template(len(atoms), len(atoms) + 1, at_y)]
    [claimed] = [one for one in statement["inner"]["everywhere"] if one["at"] == [at_y]]
    claimed["claims"] = [[">=", [term(1), term(-1, (len(atoms) - 1, 1))]]]
    return data


def test_a_bound_claimed_of_a_chosen_field_needs_a_proof_for_each_partial() -> None:
    """M36, (a) of review J-S1: changed since ADR 159, which shows a bound claimed of a chosen
    field from its witness. The file's proof of the claim is still a list of steps, which a bound
    no longer takes: it needs a proof for each partial derivative of the witness."""
    assert why(bound_claimed_of_a_chosen_field()).endswith(
        "a bound that is claimed of a chosen field needs a proof for each partial derivative of "
        "its witness in its range"
    )


def test_a_false_bound_claimed_of_a_chosen_field_is_refused() -> None:
    """M36, (b) of review J-S1: a proof list of the right count for the two goals, 1 - W(y) >= 0
    and 1 + W(y) >= 0, whose first proof does not end at the first goal, which is false at k = 10,
    y = 0.9. A file can hold no valid proof of a false goal, so this is what such a file can be;
    `test_the_prover_refuses_a_witness_that_misses_the_bound` holds that the prover refuses a false
    claimed bound."""
    data = bound_claimed_of_a_chosen_field()
    [statement] = [one for one in data["statements"] if one["rule"] == "same_for_all"]
    [[steps]] = statement["field_claimed"]
    statement["field_claimed"] = [[{"partials": [steps, steps]}]]
    assert why(data).endswith("a proof shows something else")


def bound_template(slot: int, formula: int, member: int) -> Data:
    return {
        "partials": {
            "slots": [slot],
            "of": [0],
            "orders": [0, 0],
            "formulas": [[term(1, (formula, 1))]],
            "at": [[term(1, (member, 1))]],
        }
    }


def exp_bound_used() -> Data:
    """A bound that is not of polynomials in jets (exp of its slot), shown, then used: it has a
    value in the user's run only as `use` gives it one (M34)."""
    atoms = [
        {"name": "x"},
        {"name": "xs"},
        {"exp": [term(1, (1, 1))]},
        {"exp": [term(1, (0, 1))]},
        {
            "partials": {
                "slots": [1],
                "of": [0],
                "orders": [0, 0],
                "formulas": [[term(1, (2, 1))]],
                "at": [[term(1, (0, 1))]],
            }
        },
    ]
    given = [[term(1), term(-1, (3, 1))], [term(1), term(1, (3, 1))]]
    s1 = numbers(
        "exp_shown",
        atoms,
        [[">=", one] for one in given],
        [">=", [term(1), term(-1, (4, 1))]],
        [*taken(*given, whole=True), ["all_partials", 4, number(1)]],
        witness=[[0, "-1"]],
    )
    s2 = copy.deepcopy(s1)
    s2["_name"] = "exp_used"
    s2["proofs"] = [
        [
            *taken(*given, whole=True),
            [
                "use",
                0,
                0,
                [[term(1, (0, 1))], None, None, [term(1, (3, 1))], [term(1, (4, 1))]],
                [0, 1],
                [],
            ],
            ["partial", 2, 0, [0]],
        ]
    ]
    s2["always"] = [[">=", [term(1), term(1, (3, 1))]]]
    return file_of(s1, s2)


def test_use_gives_a_bound_its_value() -> None:
    assert said(exp_bound_used())["exp_used"][-1] == "so: exp(x) + 1 >= 0"


def test_a_premise_bound_is_used_at_a_point_then_by_partial_in_a_proof_of_lasts() -> None:
    """`at_point` gives the premise's bound at x, and `partial` its order-0 conjunct, so 2 - F(x)
    > 0 at every state: a proof written by hand, as the prover takes neither step yet."""
    data = written(SPRING)
    statement = data["statements"][0]
    atoms = statement["atoms"]
    place = next(n for n, one in enumerate(atoms) if "partials" in one)
    at_x = copy.deepcopy(atoms[place])
    at_x["partials"]["at"] = [[term(1, (0, 1))]]
    atoms.append(at_x)
    f_x = next(
        n
        for n, one in enumerate(atoms)
        if "jet" in one and one["jet"]["arguments"][0][1] == [term(1, (0, 1))]
    )
    claim = [">", [term(2), term(-1, (f_x, 1))]]
    statement["always"] = [claim]
    statement["start"] = [claim]
    statement["proofs"] = [
        [
            ["at_point", 0, 0, [[term(1, (0, 1))]], []],
            ["partial", 0, 0, [0]],
            ["sum", ">", claim[1], [["1", [], []], ["1", [1], []]]],
        ]
    ]
    statement.pop("construction")
    add_normalized_construction(data)
    assert said(data)["spring"][-1] == "so, from then on: -F(x) + 2 > 0"


def test_a_field_may_be_named_partials() -> None:
    """The bound adds no word that a name may not be (review m1)."""
    result = ran(
        """
        partials = field("partials", "1", of=[y], order=2)

        @theorem
        def named_so():
            with everywhere([partials(y) ** 2 <= 1], at=[y], example=[(partials, 0)]):
                return lasts([(x, v), (v, -x + partials(x))], always=[x**2 + v**2 + 1 > 0])
        """
    )
    assert result.ok, [problem.message for problem in result.problems]


def test_a_bound_of_a_number_that_a_motion_defines_in_a_stated_show() -> None:
    """A template that holds a defined number, of order 1 in its argument w (ADR 119's order):
    the open goal of `test_defined_numbers_in_claims`, its claim made a bound, by hand."""
    from test_defined_numbers_in_claims import MEETS

    result = check("from totum import *\n" + MEETS, "meets.totum.py")
    book = Book()
    for one in result.theorems:
        book.add(one)
    found: Data = json.loads(json.dumps(book.data()))
    [theorem] = [one for one in found["theorems"] if one["name"] == "from_here_it_stays_below_h"]
    statement = found["statements"][theorem["shows"][0]]
    atoms = statement["atoms"]
    number = next(n for n, one in enumerate(atoms) if "follow" in one)
    p, w = (next(n for n, one in enumerate(atoms) if one.get("name") == name) for name in "pw")
    at_slots = copy.deepcopy(atoms[number])
    first = len(atoms)
    at_slots["follow"][2] = [[term(1, (first, 1))], [term(1, (first + 1, 1))]]
    atoms += [{"name": "ps"}, {"name": "ws"}, at_slots]
    atoms.append(
        {
            "partials": {
                "slots": [first, first + 1],
                "of": [1],
                "orders": [0, 1],
                "formulas": [[term(1, (first + 2, 1))]],
                "at": [[term(1, (p, 1))], [term(1, (w, 1))]],
            }
        }
    )
    statement["always"] = [[">=", [term(1, (0, 1)), term(-1, (first + 3, 1))]]]
    statement.pop("construction")
    data = add_normalized_construction(
        {
            "format": 2,
            "theorems": [{"name": "below_h", "file": "", "shows": [0]}],
            "statements": [statement],
        }
    )
    assert said(data)["below_h"][-1] == (
        "so: top.y(p, w) and each of its partial derivatives in w through order 1 has a value, "
        "not above H and not below -H"
    )
    # Of order 2, it is refused: a definition has order 1 (ADR 119).
    data["statements"][0]["atoms"][-1]["partials"]["orders"] = [0, 2]
    assert why(data).endswith(
        "a number that a motion defines has derivatives through order 1, so far: a bound on its "
        "partial derivatives is of order 1 at most"
    )


SWING = """
q, w, u, z, C, k = (unknown(n) for n in ("q", "w", "u", "z", "C", "k"))
V = field("V", "1", of=[y], order=4)
swing = tangent([(q, w), (w, -partial(V(q), q))], along=[(q, u), (w, z)], direction=[1, 0])
SMALL = everywhere([partials_at_most(partial(V(y), y), of=[y], orders=(0, 2), bound=k)], at=[y],
                   example=[(V, 0)])


@theorem
def the_swing_moves_with_its_start():
    with given(k > 0):
        with SMALL:
            with stated("a swing in a potential with bounded slopes moves little with its start"):
                return same_for_all([C], of=[k], show=lambda: goes(
                    swing, [q == 0, w == 0], [ending("near", says(always=[C - u**2 - z**2 >= 0]))]))


@theorem
def trivial():
    with given(k > 0):
        return show(k**2 > 0)
"""


def test_a_bound_of_slopes_beside_derivatives_in_the_start_in_same_for_all() -> None:
    """The c-3f62 form, small: a premise bounds a slope of the field through order 2, beside a
    tangent whose rates hold the field, inside `same_for_all`: it states (review M2)."""
    lines = said(written(SWING))["the_swing_moves_with_its_start"]
    assert lines[4] == (
        "at every point y: V(y) [jet y=1] and each of its partial derivatives in y through order 2 "
        "has a value, not above k and not below -k"
    )


def test_a_premise_example_needs_a_proof_of_each_partial() -> None:
    """One proof short of the example's partials is refused in words (J10, M35)."""
    data = written(SPRING)
    [[shown]] = data["statements"][0]["examples_shown"]
    shown["partials"].pop()
    assert why(data).endswith(
        "each partial derivative of the example in the range of a bound needs its proof, and B one "
        "more past the example's degree"
    )


def test_the_count_of_multi_indices_is_exact() -> None:
    """What is spent before listing is the count itself (M17)."""
    from totum.certificates.bounded_partials import _count, _indices

    for n, least, most in ((1, 1, 2), (2, 0, 2), (2, 1, 2), (3, 2, 4), (12, 0, 3)):
        assert _count(n, least, most) == len(list(_indices(n, least, most)))


def test_a_name_is_not_of_a_slot() -> None:
    data = square_bound()
    data["statements"][0]["let"] = [["Q", [term(1), term(1, (SLOT, 1))]]]
    assert why(data).endswith(
        "the name 'Q' is of a bound on partial derivatives, which no name stands for"
    )


def test_a_bound_is_the_same_bound_whatever_its_slots_are_named() -> None:
    """A template's slots are keyed by their place, so a statement that names them otherwise may
    use the bound (M25)."""
    data = other_bound([term(1, (1, 2))], [term(1, (0, 1))])
    data["statements"][1]["atoms"][1]["name"] = "xt"
    assert said(data)["other"][-1] == (
        "so: x**2 and each of its partial derivatives in x through order 2 has a value, not above "
        "2 and not below -2"
    )


# --- Numbers of a definition that holds another's numbers, or a field (ADR 145, 146). ---

HELD = (
    "a bound on partial derivatives is of a number of a motion that holds no number of another "
    "motion and no field, so far"
)

BOUNDED_DRIFT = """
C = unknown("C")


@theorem(example=[a == 1, b == 1, C == 1])
def bounded():
    with stated("the gathered time and its slope in the speed are at most C"):
        return show(partials_at_most(drift.end(z)(a, b), of=[b], orders=(0, 1), bound=C))
"""


def test_a_bound_is_of_no_number_of_a_definition_that_holds_another() -> None:
    """W5-J and W5-N met on one branch: the template of a bound may hold a number that a motion
    defines (class C), and that motion's rates may hold another's numbers (ADR 145). Nothing
    argues yet for the partials of such a number, so the prover and the second checker refuse it."""
    from test_definitions_inside_rates import TANGENTS, TOP

    result = check("from totum import *\n" + TOP + TANGENTS + BOUNDED_DRIFT, "held.totum.py")
    assert [one.message for one in result.problems][:1] == [HELD]


def test_a_bound_is_of_no_number_of_a_definition_that_holds_a_field() -> None:
    """The same of a definition whose rates hold a field of the statement (ADR 146)."""
    from test_fields_inside_a_definition import TURN

    program = TURN + BOUNDED_DRIFT.replace("drift.end(z)", "turn.end(m)")
    result = check("from totum import *\n" + program, "field.totum.py")
    assert [one.message for one in result.problems][:1] == [HELD]


def test_the_checker_refuses_a_template_of_a_number_of_a_definition_that_holds_another() -> None:
    """The second checker's own refusal, asked of the template of a bound built from the atoms of
    a statement with such a definition, as a file written by hand would hold it."""
    from dataclasses import replace

    from test_defined_numbers_in_claims import number_of
    from test_defined_numbers_in_claims import written as written_with_definitions
    from test_definitions_inside_rates import TANGENTS, TOP

    from totum.certificates.atoms import Bound
    from totum.certificates.bounded_partials import _ask_template
    from totum.certificates.polynomials import _atom
    from totum.certificates.statement_reader import _read_statement
    from totum.certificates.work import _Budget, _opened

    data = written_with_definitions(TOP + TANGENTS)
    told = data["statements"][number_of(data, "it_grows_with_the_speed")]
    with _opened(_Budget(10**9, "too much")):
        s = _read_statement(told)
        assert s.follows[1].holds == frozenset({"follow"})
        # The goal holds its derivative in w1; the bound is of the number itself.
        [outer] = [one for one in s.atoms if one.follow and one.follow.definition == 1]
        assert outer.follow is not None
        n = len(s.atoms)
        slots = [Atom("unknown", name="a_slot"), Atom("unknown", name="b_slot")]
        itself = replace(outer.follow, by=None, by_name="")
        at_slots = replace(outer, follow=itself, members=(_atom(n), _atom(n + 1)))
        atoms = [*s.atoms, *slots, at_slots]
        bound = Bound(slots=(n, n + 1), of=(1,), least=0, most=1, formulas=(_atom(n + 2),))
        with pytest.raises(Refused, match=HELD):
            _ask_template(atoms, bound, at_every_point=False, follows=s.follows)
        # Of a definition that holds none, it is taken.
        [inner] = [
            one
            for one in s.atoms
            if one.follow and one.follow.definition == 0 and one.follow.by is None
        ]
        atoms[-1] = replace(inner, members=(_atom(n), _atom(n + 1)))
        _ask_template(atoms, bound, at_every_point=False, follows=s.follows)


# --- With claims under one choice (W5-S) and events that choose (ADR 142). ---

UNDER_ONE_CHOICE = """
y, k, C = unknown("y"), unknown("k"), unknown("C")


@theorem(example=[k == 1, C == 3, y == 1])
def it():
    with given(k > 0, C > 0), stated("one bound for both"):
        return same_for_all([C], of=[k], show=lambda: [
            show(partials_at_most(k * y**2, of=[y], orders=(0, 2), bound=C)),
            show(partials_at_most(k * y, of=[y], orders=(0, 1), bound=C)),
        ])
"""

CHOOSING = """
x, s, k, c, p, y = (unknown(n) for n in ("x", "s", "k", "c", "p", "y"))
F = field("F", "1", of=[y], order=3)
tick = event(
    [(x, 0), (k, k + 1), (s, choose([(p >= 0, 1)], otherwise=0))],
    first=x - 1 >= 0,
    example=[x == 1, s == 1, k == 0, c == 1, p == 1],
)


@theorem
def the_side_follows_the_sign():
    with everywhere([partials_at_most(F(y), of=[y], orders=(0, 2), bound=1)], at=[y],
                    example=[(F, 0)]):
        return lasts(
            [(x, 1), (s, 0), (k, 0), (c, 1 + F(x) ** 2)],
            always=[k + 1 > 0],
            never_falls=[k >= 0, p * (2 * s - 1) >= 0],
            events=[tick],
            example=[x == 0, s == 1, k == 0, c == 0, p == 1],
        )
"""


def test_bounds_in_claims_under_one_choice_are_each_one_claim() -> None:
    """Each claim is checked as a statement of one claim (ADR 140), which may hold a bound."""
    result = check("from totum import *\n" + UNDER_ONE_CHOICE, "choice.totum.py")
    assert result.ok, [one.message for one in result.problems]
    book = Book()
    for one in result.theorems:
        book.add(one)
    assert said(json.loads(json.dumps(book.data())))["it"] == [
        "given: k > 0",
        "there is a number C, made of k alone, with which C > 0, and each of these 2 claims is so",
        "claim 1 of 2:",
        "so: y**2 * k and each of its partial derivatives in y through order 2 has a value, not "
        "above C and not below -C",
        "claim 2 of 2:",
        "so: y * k and each of its partial derivatives in y through order 1 has a value, not above "
        "C and not below -C",
    ]


def test_a_bound_at_every_point_holds_across_an_event_that_chooses() -> None:
    """What holds at every point does not depend on the moment, so each case of the event takes it
    as a flight does."""
    result = check("from totum import *\n" + CHOOSING, "choosing.totum.py")
    assert result.ok, [one.message for one in result.problems]
    book = Book()
    for one in result.theorems:
        book.add(one)
    lines = said(json.loads(json.dumps(book.data())))["the_side_follows_the_sign"]
    assert lines[1] == (
        "at every point y: F(y) and each of its partial derivatives in y through order 2 has a "
        "value, not above 1 and not below -1"
    )
    assert any(line.startswith("the event's case 1, if p >= 0 just before") for line in lines)


# --- A bound of a number that a motion defines, under same_for_all (review M1). ---


def _bounded_under_a_choice(statement: Data, number: int, p: int, w: int) -> list[Data]:
    """A claim of show `H - P >= 0`, P a bound of order 1 in w of the number of atom `number` at
    (p, w), written by hand into a copy of a statement of numbers with its definitions: alone,
    under `same_for_all([H], of=[p, w])`, and as both claims of two under that one choice. The
    statement around same_for_all holds no definitions; the one inside holds them (ADR 126)."""
    statement = copy.deepcopy(statement)
    atoms = statement["atoms"]
    first = len(atoms)
    at_slots = copy.deepcopy(atoms[number])
    at_slots["follow"][2] = [[term(1, (first, 1))], [term(1, (first + 1, 1))]]
    at_slots["follow"][3] = None
    atoms += [{"name": "ps"}, {"name": "ws"}, at_slots]
    # H is the statement's own, if it has one.
    H = next((n for n, one in enumerate(atoms) if one.get("name") == "H"), None)
    if H is None:
        H = len(atoms)
        atoms.append({"name": "H"})
    bound = {
        "slots": [first, first + 1],
        "of": [1],
        "orders": [0, 1],
        "formulas": [[term(1, (first + 2, 1))]],
        "at": [[term(1, (p, 1))], [term(1, (w, 1))]],
    }
    atoms.append({"partials": bound})
    statement["always"] = [[">=", [term(1, (H, 1)), term(-1, (len(atoms) - 1, 1))]]]
    statement.pop("construction", None)
    inner = {key: value for key, value in statement.items() if key != "atoms"}
    inner = add_normalized_construction({"statements": [inner]})["statements"][0]
    alone = add_normalized_construction(
        {
            "format": 2,
            "theorems": [{"name": "below_h", "file": "", "shows": [0]}],
            "statements": [copy.deepcopy(statement)],
        }
    )
    around: Data = {
        "rule": "same_for_all",
        "open": "one H",
        "inner": copy.deepcopy(inner),
        "chosen": [[H, [p, w]]],
        "given": [],
        "always": [],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "construction": [],
        "atoms": atoms,
    }
    one = {
        "format": 2,
        "theorems": [{"name": "below_h", "file": "", "shows": [0]}],
        "statements": [around],
    }
    two_claims = copy.deepcopy(around)
    two_claims.pop("witness")
    second = {key: value for key, value in copy.deepcopy(inner).items() if key != "follows"}
    two_claims["inner"] = [{"inner": copy.deepcopy(inner)}, {"inner": second}]
    two = {
        "format": 2,
        "theorems": [{"name": "below_h", "file": "", "shows": [0]}],
        "statements": [two_claims],
    }
    return [alone, one, two]


def test_a_bound_of_a_defined_number_is_read_under_a_choice() -> None:
    """The plain top.y(p, w) of `test_a_bound_of_a_number_that_a_motion_defines_in_a_stated_show`,
    with H chosen of (p, w), for one claim and for two: the statement around same_for_all holds
    the shared atoms but no definitions, and the statement inside asks the template."""
    from test_defined_numbers_in_claims import MEETS

    result = check("from totum import *\n" + MEETS, "meets.totum.py")
    book = Book()
    for one in result.theorems:
        book.add(one)
    found: Data = json.loads(json.dumps(book.data()))
    [theorem] = [one for one in found["theorems"] if one["name"] == "from_here_it_stays_below_h"]
    statement = found["statements"][theorem["shows"][0]]
    atoms = statement["atoms"]
    number = next(n for n, one in enumerate(atoms) if "follow" in one)
    p, w = (next(n for n, one in enumerate(atoms) if one.get("name") == name) for name in "pw")
    for data in _bounded_under_a_choice(statement, number, p, w):
        assert said(data)["below_h"][-1] == (
            "so: top.y(p, w) and each of its partial derivatives in w through order 1 has a "
            "value, not above H and not below -H"
        )


def test_a_bound_of_a_held_definition_is_refused_under_a_choice() -> None:
    """The same of drift.z, whose rates hold top.s (ADR 145): refused with the rule's own words,
    alone, for one claim and for two."""
    from test_defined_numbers_in_claims import number_of
    from test_defined_numbers_in_claims import written as written_with_definitions
    from test_definitions_inside_rates import TANGENTS, TOP

    data = written_with_definitions(TOP + TANGENTS)
    told = data["statements"][number_of(data, "it_grows_with_the_speed")]
    statement: Data = {
        "rule": "numbers",
        "open": "a bound of the gathered time",
        "given": [],
        "always": [],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "follows": told["follows"],
        "atoms": told["atoms"],
    }
    atoms = told["atoms"]
    number = next(n for n, one in enumerate(atoms) if "follow" in one and one["follow"][0] == 1)
    a, b = (next(n for n, one in enumerate(atoms) if one.get("name") == name) for name in "ab")
    for data in _bounded_under_a_choice(statement, number, a, b):
        assert why(data).endswith(HELD)


def test_two_bounds_alike_but_for_their_unit_are_two_bounds() -> None:
    """A bound is made once for what it is of (`_bounds`), so one in metres must not take the
    template of the same one without a unit: its example, checked by its partials, would then
    subtract a length from a number (review of PR 989)."""
    result = ran(
        """
        @theorem(example=[x == 0])
        def plain():
            with stated("x is at most 1 in size"):
                return show(partials_at_most(x, of=[x], orders=(0, 0), bound=1))

        @theorem(example=[x == 0])
        def in_metres():
            with stated("x metres is at most a metre in size"):
                return show(
                    partials_at_most(
                        x * quantity("1 m"), of=[x], orders=(0, 0), bound=quantity("1 m")
                    )
                )
        """
    )
    assert result.ok, [problem.message for problem in result.problems]


# --- What printing a bound may make (review of PR 989). ---


def ladder_bound(depth: int, formulas: int, claims: int, *, plain: bool) -> Data:
    """An open claim of show, `3 - P >= 0` said `claims` times, with P a bound of order 0 of
    `formulas` copies of one root of a ladder: each root is of 1 + r + r**2 for the root r below
    it, so its words are twice as long as those of the one below, and a file of a few hundred
    bytes says millions of characters. Its member is y, or 2 y if not `plain`."""
    atoms: list[Any] = [{"name": "y_slot"}, {"root": [term(1), term(1, (0, 2))]}]
    for _ in range(depth):
        below = len(atoms) - 1
        atoms.append({"root": [term(1), term(1, (below, 1)), term(1, (below, 2))]})
    top = len(atoms) - 1
    atoms.append({"name": "y"})
    member = [term(1 if plain else 2, (top + 1, 1))]
    bound = {"slots": [0], "of": [0], "orders": [0, 0], "at": [member]}
    bound["formulas"] = [[term(1, (top, 1))] for _ in range(formulas)]
    atoms.append({"partials": bound})
    claim = [">=", [term(3), term(-1, (top + 2, 1))]]
    statement = {
        "rule": "numbers",
        "open": "a long bound",
        "given": [],
        "always": [claim] * claims,
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "atoms": atoms,
    }
    theorems = [{"name": "long", "file": "", "shows": [0]}]
    return add_normalized_construction(
        {"format": 2, "theorems": theorems, "statements": [statement]}
    )


def test_a_bound_said_again_is_printed_once() -> None:
    """The words say a bound claimed twice once, so its words are not made twice: three copies
    of a bound of 9 million characters print, as one does, within the cap of 16 million."""
    words = said(ladder_bound(18, 1, 3, plain=False))["long"]
    assert sum(line.count("has a value, not above 3") for line in words) == 1


def test_the_formulas_of_a_bound_share_the_cap_of_its_statement(monkeypatch: Any) -> None:
    """Printed by their members, the formulas of a bound are printed in a list of atoms of their
    own: they share one print, and so the statement's cap, which refuses the words before it makes
    more of them than the cap and one formula, and before it joins them (`printing._text`)."""
    from totum.certificates import printing

    made: list[int] = []
    real = printing._formula_in_words

    def counted(*args: Any, **kwargs: Any) -> str:
        words = real(*args, **kwargs)
        made.append(len(words))
        return words

    monkeypatch.setattr(printing, "_formula_in_words", counted)
    assert why(ladder_bound(18, 10, 1, plain=True)).endswith(
        "the words of this statement would be longer than 16,000,000 characters"
    )
    assert len([size for size in made if size > 10**6]) <= 3


# Review R1: a bound is refused by name where no claim may hold one, in the checker's words.

_NOWHERE_BUT = (
    "a bound on partial derivatives is only in a claim of show, or in a claim of what holds at "
    "every point, so far"
)
_PLACES = """
q, a, b, u, uu, cu, u1, qq = (unknown(n) for n in ("q", "a", "b", "u", "uu", "cu", "u1", "qq"))
D = field("D", "1", of=[qq], order=3)
push = follow(
    "push", [(u, uu), (uu, -u + D(u)), (cu, 1)], of=[u1], start=[(u, u1), (uu, 0), (cu, 0)],
    clock=cu, at_time=1,
)
"""


@pytest.mark.parametrize(
    "template",
    ["sqrt(1 + q ** 2)", "sqrt(1 + push.end(u)(q) ** 2)"],
    ids=["a plain template", "a template whose motion holds a field"],
)
@pytest.mark.parametrize(
    "body",
    [
        "    with given(BOUND):\n        return show(q ** 2 >= 0)\n",
        '    with stated("x"):\n        return goes([(a, 0), (b, 0)], [b > 0], [ending("e", '
        "says(always=[BOUND]))], example=[a == 1, b == 1])\n",
        '    with stated("x"):\n        return tells([(a, 0), (b, 0)], [a == 0, b == 1], '
        '[ending("e", says(always=[BOUND]))])\n',
    ],
    ids=["given", "a way of goes", "an ending of tells"],
)
def test_a_bound_is_refused_by_name_where_no_claim_holds_one(body: str, template: str) -> None:
    """docs/specs/language/bounds.md: not in `given`, a motion's claims, a way of `goes` or an
    ending of `tells`, each refused by name, as the second checker refuses it. The prover took
    them and then could not write them; with a template that is not of class P it had refused
    them in other words as it made the bound (b46071e65)."""
    bound = f"partials_at_most({template}, of=[q], orders=(0, 1), bound=2)"
    program = _PLACES + "\n\n@theorem\ndef it():\n" + body.replace("BOUND", bound)
    result = ran(program)
    assert [one.message for one in result.problems][:1] == [_NOWHERE_BUT]


def test_a_refusal_kept_for_one_bound_is_not_given_to_another_alike() -> None:
    """A template whose root of F(y) cancels, `base + extra - extra`, has the same top as `base`,
    and keeps F's root among what it was made of: its refusal of F's order waits for where it is
    used. Made first and never used, it lent that refusal to the bound of `base` alone, which
    shares its key; each is its own bound now, and the valid one is shown as without it."""
    program = """
H = field("H", "1", of=[y], order=0)
base = sqrt(1 + y**2)
extra = sqrt(1 + H(y)**2)
UNUSED


@theorem(example=[y == 0, c == 2])
def it():
    with given(c > 0), stated("a bound"):
        return show(partials_at_most(base, of=[y], orders=(0, 1), bound=c))
"""
    alone = said(written(program.replace("UNUSED", "")))["it"]
    unused = "unused = partials_at_most(base + extra - extra, of=[y], orders=(0, 1), bound=c)"
    assert said(written(program.replace("UNUSED", unused)))["it"] == alone
    used = program.replace("UNUSED", "").replace(
        "show(partials_at_most(base,", "show(partials_at_most(base + extra - extra,"
    )
    assert [one.message for one in ran(used).problems] == [
        "a bound on partial derivatives of order 1 of field H needs it of order 1: declare it so"
    ]
