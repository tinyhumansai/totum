"""A field chosen after fields of the statement, said and not shown (ADR 157).

A spring of stiffness k is pushed by a force D, a field of the statement, which is small: D(y)^2 is
at most eps^2 at every point. For every such push there is a place Z(q) where the spring meets it,
`k Z(q) - D(Z(q)) == 0`: Z is made of the field D, k and eps. The words print D's line and what D
is taken to be before the line of what is chosen, so they read "for every D with ..., there is Z".
A shown `same_for_all` refuses it, and so does every file changed by hand that would make the
second checker read more than is so, with its words.
"""

import copy
import re
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest
from test_jets_of_defined_numbers import Data, named, problem, resting_words, statement_of, written

from totum import certificates
from totum.certificates import report
from totum.certificates.fields_chosen import _chosen_in_where
from totum.certificates.same_for_all import (
    _EXAMPLE_OUTSIDE,
    _GIVEN_OF_A_FIELD,
    _OUTSIDE_THE_LISTS,
)
from totum.certificates.statement_reader import _LISTS_A_CHOSEN_FIELD, _SAID_NOT_SHOWN

pytestmark = pytest.mark.xdist_group("fields_chosen_after_fields")

HEAD = """
k, eps, q, y, s, a, b, p, x0, C = (unknown(n) for n in "k eps q y s a b p x0 C".split())
N = integer("N")
D = field("D", "1", of=[y], order=2)
G = field("G", "1", of=[s], order=2)
Z = field("Z", "1", of=[q], order=1)
W = field("W", "1", of=[p], order=1)
SMALL = everywhere([D(y) ** 2 <= eps**2], at=[y], example=[(D, 0)])
CALM = everywhere([G(s) ** 2 <= eps**2], at=[s], example=[(G, 0)])


@theorem
def a_square_is_not_below_zero():
    return show(a**2 >= 0)
"""

WAY = (
    'goes([(a, 0), (b, 0)], [b > 0], [ending("e", says(always=[{claim}]))], '
    "example=[a == 1, b == 1, k == 1, eps == 1])"
)


def pushed(
    *,
    of: str = "[(Z, [k, eps, D])]",
    claim: str = "k * Z(q) - D(Z(q)) == 0",
    given: str = "k > 0, eps > 0",
    around: str = ", SMALL",
    chosen: str = "[Z]",
    way: str = "Z(a) ** 2 >= 0",
    head: str = HEAD,
) -> str:
    """A stated `same_for_all` of Z, made of what `of` says, with one claim, around a plain goes."""
    return head + (
        "\n\n@theorem\ndef it():\n"
        '    with stated("for every small push there is a place where the spring meets it"):\n'
        f"        with given({given}){around}:\n"
        f"            return same_for_all({chosen}, of={of}, show=lambda: claimed_everywhere(\n"
        f"                [{claim}], at=[q], show=lambda: {WAY.format(claim=way)}))\n"
    )


SPRING = pushed()
TWO = pushed(
    of="[(Z, [k, eps, D, G])]", claim="k * Z(q) - D(Z(q)) - G(Z(q)) == 0", around=", SMALL, CALM"
)
"""A spring pushed by D and damped by G: Z is made of both."""

LINE = (
    "there is a field Z of (q) through order 1, made of the field D, k, eps alone besides (q), "
    "defined at every point, with which at every point q: k * Z(q) - D(Z(q)) == 0, and all that "
    "follows is so"
)


@pytest.fixture(scope="module")
def spring() -> Data:
    return written(SPRING)


@pytest.fixture(scope="module")
def two() -> Data:
    return written(TWO)


def checker(data: Data, change: Callable[[Data], Any]) -> str:
    """What the second checker alone says of `it` in a copy of the file changed by `change`."""
    data = copy.deepcopy(data)
    change(statement_of(data, "it"))
    problems = certificates.check(data).problems
    found = [one.removeprefix("it: ") for one in problems if one.startswith("it: ")]
    assert found, f"it was accepted: {problems}"
    return found[0]


def jet_at(statement: Data, field: str, argument: int) -> int:
    """A new atom: the field of this name at the unknown `argument`, as its first atom is."""
    atoms = statement["atoms"]
    first = next(one for one in atoms if "jet" in one and one["jet"]["name"] == field)
    one = copy.deepcopy(first)
    one["jet"]["arguments"][0][1] = [["1", [[argument, 1]]]]
    atoms.append(one)
    return len(atoms) - 1


# The words.


def test_the_push_and_what_it_is_taken_to_be_print_before_the_place(spring: Data) -> None:
    assert resting_words(spring, "it") == [
        "field D of (y) through order 2, defined at every point",
        "k, eps never change",
        "given: k > 0 and eps > 0",
        "at every point y: eps**2 - D(y)**2 >= 0",
        LINE,
        "a changes at the rate 0",
        "b changes at the rate 0",
        "at first: b > 0",
        "for each motion from such a start, it goes one of these ways, which is then true of it:",
        "the way 'e' says that all of this is so",
        "from the start on: Z(a)**2 >= 0",
    ]


def test_the_list_holds_the_fields_by_name_in_the_file(spring: Data) -> None:
    statement = statement_of(spring, "it")
    assert statement["chosen_fields"] == [
        ["Z", [named(statement, "k"), named(statement, "eps"), "D"]]
    ]


def test_two_fields_print_by_name_whatever_order_the_list_has(two: Data) -> None:
    lines = resting_words(two, "it")
    assert lines[:6] == [
        "field D of (y) through order 2, defined at every point",
        "field G of (s) through order 2, defined at every point",
        "k, eps never change",
        "given: k > 0 and eps > 0",
        "at every point y: eps**2 - D(y)**2 >= 0",
        "at every point s: eps**2 - G(s)**2 >= 0",
    ]
    assert lines[6].startswith(
        "there is a field Z of (q) through order 1, made of the field D, the field G, k, eps alone "
        "besides (q)"
    )
    other = pushed(
        of="[(Z, [G, eps, D, k])]",
        claim="k * Z(q) - D(Z(q)) - G(Z(q)) == 0",
        around=", SMALL, CALM",
    )
    assert resting_words(written(other), "it") == lines


def test_a_whole_number_and_a_field_in_one_list() -> None:
    program = pushed(
        of="[(Z, [k, eps, N, D])]",
        claim="k * Z(q) - N * D(Z(q)) == 0",
        way="Z(a) ** 2 + N ** 2 >= 0",
    )
    lines = resting_words(written(program), "it")
    assert lines[0] == "N is a whole number"
    assert lines[1] == "field D of (y) through order 2, defined at every point"
    assert any(
        one.startswith(
            "there is a field Z of (q) through order 1, made of the field D, k, eps, N alone"
        )
        for one in lines
    )


def test_a_choice_whose_lists_hold_no_field_prints_as_before() -> None:
    """D is taken for true after the line of what is chosen, as before ADR 157."""
    program = pushed(of="[(Z, [k])]", claim="k * Z(q) ** 2 <= 1", way="Z(a) ** 2 + D(a) ** 2 >= 0")
    assert resting_words(written(program), "it") == [
        "k never changes",
        "given: k > 0",
        "there is a field Z of (q) through order 1, made of k alone besides (q), defined at every "
        "point, with which at every point q: -k * Z(q)**2 + 1 >= 0, and all that follows is so",
        "field D of (y) through order 2, defined at every point",
        "at every point y: eps**2 - D(y)**2 >= 0",
        "a changes at the rate 0",
        "b changes at the rate 0",
        "eps never changes",
        "given: eps > 0",
        "at first: b > 0",
        "for each motion from such a start, it goes one of these ways, which is then true of it:",
        "the way 'e' says that all of this is so",
        "from the start on: Z(a)**2 + D(a)**2 >= 0",
    ]


ONE_CHOICE = HEAD + (
    "\n\n@theorem\ndef it():\n"
    '    with stated("one place for every small push, of which two things are so"):\n'
    "        with given(k > 0, eps > 0), SMALL:\n"
    "            return same_for_all([Z], of=[(Z, [k, eps, D])], show=lambda: [\n"
    "                claimed_everywhere([k * Z(q) - D(Z(q)) == 0], at=[q], show=lambda: "
    + WAY.format(claim="Z(a) ** 2 >= 0")
    + "),\n"
    "                claimed_everywhere([k ** 2 * Z(q) ** 2 <= eps ** 2], at=[q], show=lambda: "
    + WAY.format(claim="Z(a) ** 2 + 1 >= 0")
    + "),\n"
    "            ])\n"
)


@pytest.fixture(scope="module")
def one_choice() -> Data:
    return written(ONE_CHOICE)


def test_under_one_choice_the_push_prints_once_above_the_claims(one_choice: Data) -> None:
    lines = resting_words(one_choice, "it")
    assert lines[:5] == [
        "field D of (y) through order 2, defined at every point",
        "k, eps never change",
        "given: k > 0 and eps > 0",
        "at every point y: eps**2 - D(y)**2 >= 0",
        "there is a field Z of (q) through order 1, made of the field D, k, eps alone besides (q), "
        "defined at every point, with which at every point q: k * Z(q) - D(Z(q)) == 0, and at "
        "every point q: -k**2 * Z(q)**2 + eps**2 >= 0, and each of these 2 claims is so",
    ]
    assert lines[5] == "claim 1 of 2:"
    assert not [one for one in lines[5:] if "D(y)" in one or one.startswith("field D")]


# What the second checker refuses, in files changed by hand.


def without_open(statement: Data) -> None:
    del statement["open"]
    inners = statement["inner"]
    for one in inners if isinstance(inners, list) else [inners]:
        one = one.get("inner", one)
        one.pop("open", None)


def test_a_shown_one_is_refused(spring: Data, one_choice: Data) -> None:
    assert checker(spring, without_open) == _SAID_NOT_SHOWN
    assert checker(one_choice, without_open) == _SAID_NOT_SHOWN


@pytest.mark.parametrize(
    ("members", "why"),
    [
        (["Z"], _LISTS_A_CHOSEN_FIELD),
        (["Q"], "a field in a list is not a field here"),
        (["D", "D"], "a list names a field twice"),
    ],
    ids=["a chosen field", "no field", "twice"],
)
def test_what_a_list_holds_of_fields(spring: Data, members: list[str], why: str) -> None:
    def change(statement: Data) -> None:
        statement["chosen_fields"][0][1] = [*statement["chosen_fields"][0][1][:2], *members]

    assert checker(spring, change) == why


def test_a_polynomial_is_made_of_no_field(spring: Data) -> None:
    def change(statement: Data) -> None:
        statement["chosen_fields"][0].append("polynomial")

    assert checker(spring, change) == "a polynomial is made of no field, so far"


def test_a_numbers_list_holds_no_field() -> None:
    program = pushed(
        chosen="[C, Z]", of="[(C, [k]), (Z, [k, eps, D])]", given="k > 0, eps > 0, C * k >= 1"
    )
    data = written(program.replace("eps == 1])", "eps == 1, C == 1])"))

    def change(statement: Data) -> None:
        statement["chosen"][0][1].append("D")

    assert checker(data, change) == (
        "a number is a plain unknown, and each that it is made of is a plain unknown or a whole "
        "number"
    )


CLAIMED = (
    "a premise at every point names what is chosen and what is not in its list: what is claimed "
    "of a field or a number names its list alone, and a premise about them and another thing is "
    "not taken yet"
)


def test_what_is_claimed_names_a_field_of_its_list_alone(spring: Data, two: Data) -> None:
    def no_d(statement: Data) -> None:
        statement["chosen_fields"][0][1].remove("D")

    def no_g(statement: Data) -> None:
        statement["chosen_fields"][0][1].remove("G")

    assert checker(spring, no_d) == CLAIMED
    assert checker(two, no_g) == CLAIMED


def test_a_field_of_another_chosen_fields_list_is_not_named() -> None:
    """W is made of k alone: a claim of W that names D, which only Z's list holds, is refused."""
    program = pushed(
        chosen="[Z, W]",
        of="[(Z, [k, eps, D]), (W, [k])]",
        way="Z(a) ** 2 + W(a) ** 2 >= 0",
    ).replace(
        "show=lambda: goes(",
        "show=lambda: claimed_everywhere([k * W(p) ** 2 <= 1], at=[p], show=lambda: goes(",
    )
    program = program.rstrip("\n") + ")\n"
    data = written(program)

    def change(statement: Data) -> None:
        at = jet_at(statement, "D", named(statement, "p"))
        premise = statement["inner"]["everywhere"][2]
        premise["claims"][0][1].append(["-1", [[at, 2]]])

    assert checker(data, change) == CLAIMED


@pytest.mark.parametrize("what", ["an unknown", "a field"])
def test_a_premise_of_the_lists_names_the_lists_alone(spring: Data, what: str) -> None:
    def change(statement: Data) -> None:
        if what == "an unknown":
            statement["chosen_fields"][0][1].remove(named(statement, "eps"))
            return
        at = jet_at(statement, "D", named(statement, "y"))
        statement["atoms"][at]["jet"]["name"] = "G"
        statement["inner"]["everywhere"][0]["claims"][0][1].append(["-1", [[at, 2]]])
        statement["inner"]["examples"].append(["G", []])

    assert checker(spring, change) == _OUTSIDE_THE_LISTS


def test_a_premise_of_the_lists_needs_its_example(spring: Data) -> None:
    def change(statement: Data) -> None:
        examples = statement["inner"]["examples"]
        examples[[name for name, _ in examples].index("D")][1] = [
            ["2", [[named(statement, "eps"), 1]]]
        ]

    assert checker(spring, change) == "a proof shows something else"


def given_d_at(statement: Data, at: int) -> None:
    """The first given, `k > 0`, made `D(k) > 0`, with its construction."""
    inner = statement["inner"]
    inner["given"][0] = [">", [["1", [[at, 1]]]]]
    [built] = [one for one in inner["construction"] if one[:2] == ["given", 0]]
    built[2] = [["normalized", inner["given"][0][1]]]


def test_a_given_names_no_field(spring: Data) -> None:
    def change(statement: Data) -> None:
        at = jet_at(statement, "D", named(statement, "k"))
        given_d_at(statement, at)

    assert checker(spring, change) == _GIVEN_OF_A_FIELD


NO_PREMISE = (
    pushed(around="")
    .replace(
        "show=lambda: claimed_everywhere(\n"
        "                [k * Z(q) - D(Z(q)) == 0], at=[q], show=lambda: ",
        "show=lambda: ",
    )
    .replace("Z(a) ** 2 >= 0", "Z(a) ** 2 + D(a) ** 2 >= 0")
)
NO_PREMISE = NO_PREMISE.rstrip("\n")[:-1] + "\n"


def test_a_given_names_no_field_where_nothing_is_taken_at_every_point() -> None:
    """With no premise at every point, only ADR 157's check refuses it."""
    data = written(NO_PREMISE)

    def change(statement: Data) -> None:
        at = jet_at(statement, "D", named(statement, "k"))
        given_d_at(statement, at)

    assert checker(data, change) == _GIVEN_OF_A_FIELD


def test_under_one_choice_each_claim_takes_the_same_of_the_push(one_choice: Data) -> None:
    def without(statement: Data) -> None:
        second = statement["inner"][1]["inner"]
        for key in ("everywhere", "examples_shown", "everywhere_defined"):
            del second[key][0]

    def elsewhere(statement: Data) -> None:
        statement["atoms"].append({"name": "y2"})
        y2 = len(statement["atoms"]) - 1
        at = jet_at(statement, "D", y2)
        premise = statement["inner"][1]["inner"]["everywhere"][0]
        premise["at"] = [y2]
        old = premise["claims"][0][1]
        premise["claims"][0][1] = [
            [c, [[at if n == jet_at_y else n, e] for n, e in m]] for c, m in old
        ]

    jet_at_y = next(
        n
        for n, one in enumerate(statement_of(one_choice, "it")["atoms"])
        if "jet" in one and one["jet"]["name"] == "D"
    )

    def one_more_point(statement: Data) -> None:
        statement["atoms"].append({"name": "y2"})
        statement["inner"][1]["inner"]["everywhere"][0]["at"].append(len(statement["atoms"]) - 1)

    why = "each claim under one choice has the same premises of the lists"
    assert checker(one_choice, without) == why
    assert checker(one_choice, elsewhere) == why
    assert checker(one_choice, one_more_point) == why


# C-B1: what D is taken to be prints before what is chosen, so its example and value rest on what
# is given of the lists alone. A prover changed to write them from all that is given (as for a
# premise after the line) makes files that the second checker refuses.


def all_given(monkeypatch: pytest.MonkeyPatch) -> None:
    """The prover with no premise of the lists: each example and value proof takes all that is
    given but the formulas, as before ADR 157."""
    import totum.language.choices as choices
    import totum.prover.witness.statements as statements

    monkeypatch.setattr(choices, "_premises_of_the_lists", lambda shown: [])
    monkeypatch.setattr(statements, "_premises_of_the_lists", lambda shown: [])


LEANS_ON_C = pushed(
    chosen="[C, Z]",
    of="[(C, [eps]), (Z, [k, eps, D])]",
    given="k > 0, C**2 + eps <= 0",
    around=", everywhere([D(y) ** 2 + eps <= 0], at=[y], example=[(D, 0)])",
    way="Z(a) ** 2 + C ** 2 >= 0",
).replace("eps == 1])", "eps == -1, C == 1])")
"""D's example needs eps <= 0, which only what is claimed of C says."""

LEANS_ON_THE_REST = (
    pushed(
        given="x0 > 0, k - x0 > 0",
        of="[(Z, [k, D])]",
        around=", everywhere([D(y) ** 2 < k], at=[y], example=[(D, 0)])",
        claim="k * Z(q) - D(Z(q)) == 0",
        way="Z(a) ** 2 + x0 ** 2 >= 0",
    )
    .replace("eps == 1])", "x0 == 1, k == 2])")
    .replace("k == 1, ", "")
)
"""D's example needs k > 0, which only the rest, of x0, says."""

VALUE_LEANS = (
    pushed(
        given="x0 > 0, k - x0 > 0",
        of="[(Z, [k, D])]",
        around=", everywhere([D(y) ** 2 * exp(2 * log(k)) <= 1], at=[y], example=[(D, 0)])",
        claim="k * Z(q) - D(Z(q)) == 0",
        way="Z(a) ** 2 + x0 ** 2 >= 0",
    )
    .replace("eps == 1])", "x0 == 1, k == 2])")
    .replace("k == 1, ", "")
)
"""That D's premise has a value needs k > 0, for its log, which only the rest says; its example
proof, of 1 >= 0, needs nothing."""

WHERE_SAYS_IT = (
    pushed(
        given="x0 > 0, k - x0 > 0",
        of="[(Z, [k, D])]",
        around=(
            ", everywhere([D(y) ** 2 * exp(2 * log(k)) <= 1], at=[y], where=[k - D(y) ** 2 > 0], "
            "example=[(D, 0)])"
        ),
        claim="k * Z(q) - D(Z(q)) == 0",
        way="Z(a) ** 2 + x0 ** 2 >= 0",
    )
    .replace("eps == 1])", "x0 == 1, k == 2])")
    .replace("k == 1, ", "")
)
"""As VALUE_LEANS, with k > D(y)^2 where it holds: its value rests on that, and the prover writes
it so, though the rest says k > 0 too."""


@pytest.mark.parametrize(
    ("program", "why"),
    [
        (LEANS_ON_C, "the example does not meet '- eps - D(y)^2 >= 0' at every point from what"),
        (LEANS_ON_THE_REST, "the example does not meet 'k - D(y)^2 > 0' at every point from what"),
        (VALUE_LEANS, "'1 >= 0' was made with log(k), which is not in it now, but has a value"),
    ],
    ids=["a claimed given", "the rest", "a value"],
)
def test_what_d_is_taken_to_be_rests_on_the_lists_alone(
    program: str, why: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    assert problem(program).startswith(why)
    with monkeypatch.context() as patched:
        all_given(patched)
        data = written(program)
    assert checker(data, lambda statement: None) == "a proof assumes what it may not"


def test_a_value_is_written_from_the_lists_and_where_alone() -> None:
    assert resting_words(written(WHERE_SAYS_IT), "it")[2] == (
        "at every point y with k - D(y)**2 > 0: -D(y)**2 * exp(2 * log(k)) + 1 >= 0"
    )


def test_the_prover_says_why_an_example_rests_on_the_lists_alone() -> None:
    assert problem(LEANS_ON_C) == (
        "the example does not meet '- eps - D(y)^2 >= 0' at every point from what is given of the "
        "lists alone, or that cannot be shown: what a field that a chosen field is made of is "
        "taken to be is said before what is chosen, so give it in `given` of the lists, or give "
        "fields with which it does"
    )


# With ADR 156: a number that a motion holding D defines, claimed of Z made of D.

PUSHES = (
    HEAD
    + """
u, uu, cu, u1 = (unknown(n) for n in ("u", "uu", "cu", "u1"))
push = follow(
    "push", [(u, uu), (uu, -u + D(u)), (cu, 1)], of=[u1], start=[(u, u1), (uu, 0), (cu, 0)],
    clock=cu, at_time=1,
)
r, rr, cr, r1 = (unknown(n) for n in ("r", "rr", "cr", "r1"))
avg = follow(
    "avg", [(r, push.end(u)(r)), (rr, 0), (cr, 1)], of=[r1], start=[(r, r1), (rr, 0), (cr, 0)],
    clock=cr, at_time=1,
)
"""
)


@pytest.mark.parametrize(
    "claim", ["push.end(u)(Z(q)) - Z(q) == 0", "avg.end(r)(Z(q)) - Z(q) == 0"], ids=["one", "two"]
)
def test_a_fixed_point_of_a_map_that_reads_d_is_made_of_d(claim: str) -> None:
    """The motion holds D, one or two definitions down: Z may read it, as D is in its list."""
    data = written(pushed(claim=claim, head=PUSHES))
    lines = resting_words(data, "it")
    assert lines[0] == "field D of (y) through order 2, defined at every point"
    assert lines[1].startswith("motion push of (u1)")
    assert any("made of the field D, k, eps alone" in one for one in lines)

    def no_d(statement: Data) -> None:
        statement["chosen_fields"][0][1].remove("D")

    assert checker(data, no_d) == (
        "what is claimed of what same_for_all chooses reads field D through motion push: a field "
        "that a motion holds is not read there, so far"
    )


# The prover asks what the checker asks, in its words.


@pytest.mark.parametrize(
    ("change", "why"),
    [
        (
            lambda p: p.replace(
                'with stated("for every small push there is a place where the spring meets it"):'
                "\n        with",
                "if True:\n        with",
            ).replace("same_for_all([Z]", "same_for_all([(Z, 0 * q)]"),
            _SAID_NOT_SHOWN,
        ),
        (lambda p: p.replace("[k, eps, D]", "[k, eps, Z]"), _LISTS_A_CHOSEN_FIELD),
        (lambda p: p.replace("[k, eps, D]", "[k, eps, D, D]"), "a list holds field D twice"),
        (
            lambda p: p.replace("of=[(Z", "polynomial=[Z], of=[(Z"),
            "a polynomial is made of no field, so far",
        ),
        (lambda p: p.replace("[k, eps, D]", "[k, D]"), _OUTSIDE_THE_LISTS),
        (
            lambda p: p.replace("[k, eps, D]", "[k, eps]"),
            "what is claimed at every point names field D, which `same_for_all` does not choose: "
            "take what is said of it for true around the word",
        ),
        (
            lambda p: p.replace(
                "same_for_all([Z], of=[(Z, [k, eps, D])]", "same_for_all([C, Z], of=[k, eps, D]"
            ).replace("k * Z(q) - D(Z(q)) == 0", "k * Z(q) - C * D(Z(q)) == 0"),
            "a number's list holds no field, so far",
        ),
        (
            lambda p: (
                p.replace(
                    'x0, C = (unknown(n) for n in "k eps q y s a b p x0 C".split())',
                    'C = (unknown(n) for n in "k eps q y s a b p C".split())\n'
                    'x0 = unknown("x0", above=0)',
                )
                .replace("[k, eps, D]", "[k, D]")
                .replace(
                    "given(k > 0, eps > 0), SMALL",
                    "given(k > 0), everywhere([D(y) > 0], at=[y], example=[(D, x0)])",
                )
                .replace("Z(a) ** 2 >= 0", "Z(a) ** 2 + x0 ** 2 >= 0")
                .replace("eps == 1])", "x0 == 1])")
            ),
            _EXAMPLE_OUTSIDE,
        ),
    ],
    ids=[
        "shown",
        "a chosen field",
        "twice",
        "polynomial",
        "outside",
        "unlisted",
        "a number",
        "an example outside",
    ],
)
def test_the_prover_refuses_what_the_checker_refuses(
    change: Callable[[str], str], why: str
) -> None:
    assert problem(change(SPRING)) == why


def test_the_prover_refuses_a_given_of_a_field() -> None:
    program = NO_PREMISE.replace(
        "with given(k > 0, eps > 0)", "with given(k > 0, eps > 0, D(k) > 0)"
    )
    assert problem(program) == _GIVEN_OF_A_FIELD


def test_one_list_for_fields_alone_may_hold_a_field() -> None:
    """`of=[k, eps, D]`, with no number: every chosen field is made of D."""
    data = written(SPRING.replace("of=[(Z, [k, eps, D])]", "of=[k, eps, D]"))
    assert resting_words(data, "it")[4] == LINE


def test_nothing_builds_on_it() -> None:
    program = SPRING + "\n\n@theorem\ndef user():\n    return show(a**2 >= 0, using=[it])\n"
    assert problem(program) == (
        "theorem 'it' says that there are numbers the same for all of what it shows, and `using` "
        "cannot build on that yet: there, a number would stand for any formula"
    )


# Work (ADR 129): what does not use it spends what it spent on feat/wave-8 3a11d8c03.

BEFORE = pushed(of="[(Z, [k])]", claim="k * Z(q) ** 2 <= 1", way="Z(a) ** 2 + D(a) ** 2 >= 0")


def test_a_choice_whose_lists_hold_no_field_spends_what_it_spent() -> None:
    """Units of each statement, as the base spends them (11,352 in all on both)."""
    assert [one.units for one in report(written(BEFORE))] == [736, 10616]


def test_with_no_field_in_a_list_a_given_of_a_field_prints_as_before() -> None:
    """Older than ADR 157, and left as it is: with no premise at every point a given may name a
    field, and prints above the line of what is chosen, before the field's line (review C-S1)."""
    data = written(NO_PREMISE.replace("[(Z, [k, eps, D])]", "[(Z, [k, eps])]"))

    def change(statement: Data) -> None:
        given_d_at(statement, jet_at(statement, "D", named(statement, "k")))

    data = copy.deepcopy(data)
    change(statement_of(data, "it"))
    lines = resting_words(data, "it")
    assert lines[:3] == [
        "k, eps never change",
        "given: D(k) > 0 and eps > 0",
        "there is a field Z of (q) through order 1, made of k, eps alone besides (q), defined at "
        "every point, with which all that follows is so",
    ]
    assert lines[3] == "field D of (y) through order 2, defined at every point"


def test_the_program_on_the_page_of_choices_prints_what_the_page_shows() -> None:
    page = (Path(__file__).parent.parent / "docs/specs/choices.md").read_text(encoding="utf-8")
    section = page.split("## A field made of fields of the statement")[1].split("\n## ")[0]
    [source] = re.findall(r"^```python totum\n(.*?)^```", section, re.M | re.S)
    [printed] = re.findall(r"^```text\n(.*?)^```", section, re.M | re.S)
    lines = resting_words(written(source), "a_rest_place_for_every_small_push")
    assert lines == printed.splitlines()


def test_the_example_of_a_field_of_the_lists_is_made_of_the_lists() -> None:
    """Its example is a polynomial in its coordinates and what the lists hold (review S1): then
    there is such a field for every value of the lists, as the words say."""
    program = pushed(given="k > 0, eps > 0, x0 > 0", way="Z(a) ** 2 + x0 ** 2 >= 0")
    data = written(program.replace("eps == 1])", "eps == 1, x0 == 1])"))

    def change(statement: Data) -> None:
        examples = statement["inner"]["examples"]
        examples[[name for name, _ in examples].index("D")][1] = [
            ["1", [[named(statement, "x0"), 1]]]
        ]

    assert checker(data, change) == _EXAMPLE_OUTSIDE


def test_the_example_of_a_field_of_the_lists_may_be_made_of_its_coordinates() -> None:
    program = pushed(
        around=", everywhere([D(y) ** 2 <= eps**2 * (1 + y**2)], at=[y], example=[(D, eps * y)])"
    )
    assert resting_words(written(program), "it")[3] == (
        "at every point y: eps**2 + eps**2 * y**2 - D(y)**2 >= 0"
    )


def test_where_may_name_a_field_of_the_lists_and_not_a_chosen_one() -> None:
    """ADR 162 lets `where` name what the lists hold, and a field of the lists is one of them
    (ADR 157): its points are fixed by the lists before Z is chosen. The prover took D in a claim
    and refused it in `where` as if it were chosen; the checker takes it, and both still refuse
    the chosen Z there."""
    program = pushed().replace("at=[q], show", "at=[q], where=[D(q) > 0], show")
    assert resting_words(written(program), "it")[4] == LINE.replace(
        "at every point q:", "at every point q with D(q) > 0:"
    )
    chosen = pushed().replace("at=[q], show", "at=[q], where=[Z(q) > 0], show")
    assert problem(chosen) == _chosen_in_where("Z")
