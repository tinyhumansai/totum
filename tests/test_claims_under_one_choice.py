"""Several claims under one choice: `same_for_all` whose `show` says a list of claims (ADR 140).

Each claim is checked as a one-claim `same_for_all` is, with the one atom table of the file, and
then every claim must give each number one formula and each field one witness, and give the
lists one list of what is given of them. The words print the choice once and then each claim. Each
way in which a file changed by hand could make the second checker print a false claim is refused
here, with its message.
"""

import copy
import json
import re
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest
from checker_alone import check_alone

from totum import certificates
from totum.certificates import report
from totum.checking.checker import check
from totum.prover.witness.book import Book


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "claims.totum.py")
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
    result = check("from totum import *\n" + dedent(program), "claims.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def statement_of(data: dict[str, Any], name: str) -> dict[str, Any]:
    """The statement that a theorem shows."""
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    found: dict[str, Any] = data["statements"][theorem["shows"][-1]]
    return found


def atom(statement: dict[str, Any], name: str) -> int:
    """The number of an unknown in the atoms of a statement."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


# ADR 110's spring, with one bound C for the place and, times k, for the speed.
SPRING = """
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
k = unknown("k", above=0)
C = unknown("C")
spring = [(x, v), (v, -k * x)]


@theorem
def it_keeps_its_energy():
    return lasts(spring, always=[], never_falls=[k * x0**2 + v0**2 - k * x**2 - v**2 >= 0])


@theorem
def one_bound_for_the_place_and_the_speed():
    return same_for_all(
        [(C, 1 + 1 / k)],
        of=[k],
        show=lambda: [
            joined(
                [it_keeps_its_energy], spring, start=[x == x0, v == v0],
                always=[C * (x0**2 + v0**2) - x**2 >= 0],
            ),
            joined(
                [it_keeps_its_energy], spring, start=[x == x0, v == v0],
                always=[C * k * (x0**2 + v0**2) - v**2 >= 0],
            ),
        ],
    )
"""

MOTION = [
    "x changes at the rate v",
    "v changes at the rate -x * k",
    "x0, v0 never change",
    "at first: x - x0 == 0 and v - v0 == 0",
]

SPRING_SAYS = [
    "k never changes",
    "given: k > 0",
    "there is a number C, made of k alone, with which each of these 2 claims is so",
    "claim 1 of 2:",
    *MOTION,
    "so, from then on: -x**2 + x0**2 * C + v0**2 * C >= 0",
    "claim 2 of 2:",
    *MOTION,
    "so, from then on: -v**2 + k * x0**2 * C + k * v0**2 * C >= 0",
]


@pytest.fixture(scope="module")
def spring() -> dict[str, Any]:
    """The bound for the place and for the speed, with C = 1 + 1/k."""
    return written(SPRING)


def test_two_claims_under_one_number_print_the_choice_once_and_each_claim(
    spring: dict[str, Any],
) -> None:
    assert said(spring)["one_bound_for_the_place_and_the_speed"] == SPRING_SAYS
    statement = statement_of(spring, "one_bound_for_the_place_and_the_speed")
    assert isinstance(statement["inner"], list) and len(statement["inner"]) == 2
    assert not {"choice", "defined", "claimed"} & statement.keys()


STATED = """
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
k = unknown("k", above=0)
C = unknown("C")
spring = [(x, v), (v, -k * x)]


@theorem
def one_bound_for_the_place_and_the_speed():
    with stated("one bound for the place and the speed"):
        return same_for_all(
            [C],
            of=[k],
            show=lambda: [
                tells(spring, [x == x0, v == v0], [
                    ending("it stays near", says(always=[C * (x0**2 + v0**2) - x**2 >= 0]))
                ]),
                tells(spring, [x == x0, v == v0], [
                    ending("it stays slow", says(always=[C * k * (x0**2 + v0**2) - v**2 >= 0]))
                ]),
            ],
        )


@theorem
def a_lemma():
    return show(k + 1 > 0)
"""


def test_a_stated_goal_of_two_claims_is_open_and_prints_each_claim() -> None:
    lines = said(written(STATED))["one_bound_for_the_place_and_the_speed"]
    assert (
        lines[2] == "there is a number C, made of k alone, with which each of these 2 claims is so"
    )
    assert lines.count("claim 1 of 2:") == 1 and lines.count("claim 2 of 2:") == 1


ONE = """
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
k = unknown("k", above=0)
C = unknown("C")
spring = [(x, v), (v, -k * x)]


@theorem
def it_keeps_its_energy():
    return lasts(spring, always=[], never_falls=[k * x0**2 + v0**2 - k * x**2 - v**2 >= 0])


@theorem
def one_bound_for_the_place():
    return same_for_all(
        [(C, 1 + 1 / k)],
        of=[k],
        show=lambda: joined(
            [it_keeps_its_energy], spring, start=[x == x0, v == v0],
            always=[C * (x0**2 + v0**2) - x**2 >= 0],
        ),
    )
"""


def test_one_claim_is_written_and_printed_as_before() -> None:
    data = written(ONE)
    statement = statement_of(data, "one_bound_for_the_place")
    assert isinstance(statement["inner"], dict)
    assert said(data)["one_bound_for_the_place"] == [
        *SPRING_SAYS[:2],
        "there is a number C, made of k alone, with which all that follows is so",
        *SPRING_SAYS[4:9],
    ]


# A drift pushed by the top of a free throw (a number that a motion defines, in the rates of goes,
# ADR 137), with a fixed point Z that only exists, and starts near it that stay near: two claims
# under one chosen field.
DRIFT = """
y, v, s = unknown("y"), unknown("v"), unknown("s")
y1, v1 = unknown("y1"), unknown("v1")
top = follow("top", [(y, v), (v, -1), (s, 1)], of=[y1, v1],
             start=[(y, y1), (v, v1), (s, 0)], clock=s, until=-v >= 0)

x, c, a, q, k = (unknown(n) for n in ("x", "c", "a", "q", "k"))
Z = field("Z", "1", of=[q], order=1)
rates = [(x, -x + top.end(s)(k, 1)), (k, 0), (c, 1)]
back = ending("it is back after one period", says(once=[x - Z(k) == 0], first=c - 1 >= 0))
near = ending("it stays near", says(always=[1 - (x - Z(k)) ** 2 >= 0]))


@theorem
def a_fixed_point_and_starts_near_it():
    with stated("the fixed point, and starts near it stay near"):
        return same_for_all(
            [Z], of=[],
            show=lambda: [
                goes(rates, [x == Z(k), c == 0, k == a], [back]),
                goes(rates, [(x - Z(k)) ** 2 <= 1, c == 0, k == a], [near]),
            ],
        )


@theorem
def a_lemma():
    with given(a > 0):
        return show(a + 1 > 0)
"""


@pytest.fixture(scope="module")
def drift() -> dict[str, Any]:
    return written(DRIFT)


def test_two_motions_share_one_chosen_field_and_one_definition(drift: dict[str, Any]) -> None:
    lines = said(drift)["a_fixed_point_and_starts_near_it"]
    assert lines[2] == (
        "there is a field Z of (q) through order 1, made of (q) alone, defined at every point, "
        "with "
        "which each of these 2 claims is so"
    )
    assert sum(line.startswith("motion top of") for line in lines) == 1
    assert lines.index("claim 1 of 2:") == 3
    statement = statement_of(drift, "a_fixed_point_and_starts_near_it")
    first, second = statement["inner"]
    assert "follows" in first["inner"] and "follows" not in second["inner"]


def test_refuses_a_later_claim_that_defines_numbers_of_its_own(drift: dict[str, Any]) -> None:
    """Each claim was read into the one table of atoms, and reading a claim's motions renames and
    keys the numbers they define in the whole table: so a later claim with motions of its own
    would make the numbers of the first claim another motion's, while its words still print the
    first. The motions are written once, in the first claim, and shared."""
    forged = copy.deepcopy(drift)
    statement = statement_of(forged, "a_fixed_point_and_starts_near_it")
    first, second = statement["inner"]
    fall = copy.deepcopy(first["inner"]["follows"])
    fall[0]["name"] = "fall"
    # The fall has twice the pull: v changes at the rate -2.
    v = atom(statement, "v")
    rates = fall[0]["rates"]
    [place] = [n for n, rate in enumerate(rates) if rate == [["-1", []]]]
    rates[place] = [["-2", []]]
    del v
    second["inner"]["follows"] = fall
    assert why(forged) == (
        "a_fixed_point_and_starts_near_it: the motions that define numbers of claims under one "
        "choice are written once, in the first claim"
    )


def test_refuses_claims_one_exact_and_one_not(drift: dict[str, Any]) -> None:
    """The line of what the lists hold is printed once, above the claims, and says they are
    fractions if a claim is `exact`: so a claim checked for fractions alone could be printed as if
    for every number. Every claim is `exact`, or none is."""
    forged = copy.deepcopy(drift)
    statement_of(forged, "a_fixed_point_and_starts_near_it")["inner"][1]["inner"]["exact"] = True
    assert why(forged) == f"a_fixed_point_and_starts_near_it: {ONE_KIND}"
    exact = DRIFT.replace("[near]),", "[near], exact=True),")
    assert refused(exact) == ONE_KIND


ONE_KIND = (
    "the claims under one choice are of one rule, all with `exact` or none, and all about a "
    "motion or none, so far: the words of what is chosen are said once, for all of them"
)


def test_refuses_claims_of_two_rules() -> None:
    two = SPRING.replace(
        """            joined(
                [it_keeps_its_energy], spring, start=[x == x0, v == v0],
                always=[C * k * (x0**2 + v0**2) - v**2 >= 0],
            ),""",
        """            lasts(spring, always=[], never_falls=[C * k - k >= 0]),""",
    )
    assert refused(two) == ONE_KIND


# Two numbers, each named by one claim only: a claim that does not name D is true whatever D is.
TWO_NUMBERS = (
    SPRING.replace("[(C, 1 + 1 / k)]", "[(C, 1 + 1 / k), (D, 1 + k)]")
    .replace('C = unknown("C")', 'C, D = unknown("C"), unknown("D")')
    .replace("C * k * (x0**2 + v0**2)", "D * (x0**2 + v0**2)")
)


def test_a_number_named_by_one_claim_alone_is_taken() -> None:
    lines = said(written(TWO_NUMBERS))["one_bound_for_the_place_and_the_speed"]
    assert lines[2] == (
        "there are numbers C, D, made of k alone, with which each of these 2 claims is so"
    )


def test_refuses_a_number_that_no_claim_names() -> None:
    unnamed = TWO_NUMBERS.replace("D * (x0**2 + v0**2)", "C * k * (x0**2 + v0**2)")
    assert refused(unnamed) == "no claim of `show` names D, beside its formula"


# The same, stated: no formula is given in each claim, so only the claims speak of the numbers.
# D, made of k and m, is named by the second claim alone, and m too.
STATED_TWO_NUMBERS = (
    STATED.replace('C = unknown("C")', 'C, D, m = unknown("C"), unknown("D"), unknown("m")')
    .replace("[C],\n            of=[k],", "[C, D],\n            of=[(C, [k]), (D, [k, m])],")
    .replace("C * k * (x0**2 + v0**2)", "D * m * (x0**2 + v0**2)")
)


def test_a_stated_number_named_by_one_claim_alone_is_taken() -> None:
    """A claim about a motion that does not speak of D, nor of m, is true whatever they are, so
    of the one chosen too. The checker asks that each number, and what it is made of, never
    change in each motion: the file says that they are fixed in the first claim too, and the
    words print each claim as it is, without them."""
    assert "of=[(C, [k]), (D, [k, m])]" in STATED_TWO_NUMBERS
    data = written(STATED_TWO_NUMBERS)
    lines = said(data)["one_bound_for_the_place_and_the_speed"]
    assert lines[2] == (
        "there are numbers C, made of k alone, and D, made of k, m alone, with which each of "
        "these 2 claims is so"
    )
    assert lines[0] == "k, m are exact numbers, fractions such as 3/7, and never change"
    exact = "x0, v0 are exact numbers, fractions such as 3/7, and never change"
    first = lines[lines.index("claim 1 of 2:") + 1 : lines.index("claim 2 of 2:")]
    assert first == [
        *MOTION[:2],
        exact,
        MOTION[3],
        "there is one method of exact steps, the same for every such start, that always stops and "
        "gives one of these answers, which is then true of each motion from that start",
        "the answer 'it stays near' says that all of this is so",
        "from the start on: -x**2 + x0**2 * C + v0**2 * C >= 0",
    ]
    assert lines.count(exact) == 2
    assert lines[-1] == "from the start on: -v**2 + x0**2 * D * m + v0**2 * D * m >= 0"
    statement = statement_of(data, "one_bound_for_the_place_and_the_speed")
    first, second = statement["inner"]
    assert {atom(statement, n) for n in ("C", "D", "k", "m")} <= set(first["inner"]["fixed"])
    assert {atom(statement, n) for n in ("C", "D", "k", "m")} <= set(second["inner"]["fixed"])


def test_the_checker_refuses_a_number_that_a_motion_does_not_fix() -> None:
    """Without D among what the first motion fixes, the checker could not tell that D is one
    number for all of it, and refuses, as for one claim."""
    data = written(STATED_TWO_NUMBERS)
    statement = statement_of(data, "one_bound_for_the_place_and_the_speed")
    first = statement["inner"][0]["inner"]
    first["fixed"].remove(atom(statement, "D"))
    assert why(data) == (
        "one_bound_for_the_place_and_the_speed: a number, and what it is made of, never change "
        "in the motion"
    )


def test_a_number_that_one_claim_binds_is_refused_though_another_names_it() -> None:
    """A claim that speaks of D as a number of its own way does not have D fixed: so it is
    refused, as a number that moves is, though the other claim names D."""
    bound = STATED_TWO_NUMBERS.replace(
        'ending("it stays near", says(always=[C * (x0**2 + v0**2) - x**2 >= 0]))',
        'ending("it stays near", says(always=[C * (x0**2 + v0**2) - x**2 >= 0, '
        "D * (x0**2 + v0**2) - x**2 >= 0], for_each=[D]))",
    )
    assert bound != STATED_TWO_NUMBERS
    assert refused(bound) == (
        "D moves, or is where something settles, in what `show` says, so it is not one number "
        "of `same_for_all`, nor what one is made of"
    )


# A number that a claim uses only as what an integral runs over, or as the axis of a field: there
# it is another number at each point. The prover refuses it in the checker's words, with one claim
# and with several.
INTEGRAL = " + integral(D**2, [(D, 1)], D, 0, 1)"
AXIS = ", Z(x) ** 2 >= 0"
NEAR = "C * (x0**2 + v0**2) - x**2 >= 0"
STATED_ONE_NUMBER = """
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
k = unknown("k", above=0)
D = unknown("D")
Z = field("Z", "1", of=[D], order=1)
spring = [(x, v), (v, -k * x)]


@theorem
def one_bound_for_the_speed():
    with stated("one bound for the speed"):
        return same_for_all(
            [D],
            of=[k],
            show=lambda: tells(spring, [x == x0, v == v0], [
                ending("it stays slow", says(always=[D * (x0**2 + v0**2) - v**2 >= 0]))
            ]),
        )


@theorem
def a_lemma():
    return show(k + 1 > 0)
"""
BOUND_INSIDE = [
    (
        STATED_TWO_NUMBERS.replace(NEAR, NEAR[:-5] + INTEGRAL + " >= 0"),
        "one_bound_for_the_place_and_the_speed",
        "a number, or what it is made of, runs inside an integral",
    ),
    (
        STATED_TWO_NUMBERS.replace(
            "spring = [", 'Z = field("Z", "1", of=[D], order=1)\nspring = ['
        ).replace(NEAR, NEAR + AXIS),
        "one_bound_for_the_place_and_the_speed",
        "a number, or what it is made of, is an axis of a field",
    ),
    (
        STATED_ONE_NUMBER.replace("- v**2 >= 0", "- v**2" + INTEGRAL + " >= 0"),
        "one_bound_for_the_speed",
        "a number, or what it is made of, runs inside an integral",
    ),
    (
        STATED_ONE_NUMBER.replace("- v**2 >= 0", "- v**2 >= 0" + AXIS),
        "one_bound_for_the_speed",
        "a number, or what it is made of, is an axis of a field",
    ),
]


@pytest.mark.parametrize(("program", "name", "message"), BOUND_INSIDE)
def test_a_number_inside_an_integral_or_on_an_axis_is_refused_in_the_checkers_words(
    program: str, name: str, message: str, monkeypatch: Any
) -> None:
    assert INTEGRAL in program or AXIS in program
    assert refused(program) == message
    # Without the prover's refusal, the checker refuses the file it writes, in the same words.
    import totum.language.choices as choices

    monkeypatch.setattr(choices, "_ask_not_bound_inside", lambda said, top: None)
    assert why(written(program)) == f"{name}: {message}"


# A proof of two claims, where the list of C holds m, which neither its formula nor any claim
# speaks of: m never changes in either motion, and C is made of k and m alone, which is true.
UNUSED_MEMBER = SPRING.replace('C = unknown("C")', 'C, m = unknown("C"), unknown("m")').replace(
    "of=[k],", "of=[(C, [k, m])],"
)


def test_a_member_of_a_list_that_nothing_speaks_of_is_fixed_in_each_motion() -> None:
    assert "of=[(C, [k, m])]" in UNUSED_MEMBER
    data = written(UNUSED_MEMBER)
    lines = said(data)["one_bound_for_the_place_and_the_speed"]
    assert lines[:3] == [
        "k, m never change",
        "given: k > 0",
        "there is a number C, made of k, m alone, with which each of these 2 claims is so",
    ]
    assert lines[3:] == SPRING_SAYS[3:]
    statement = statement_of(data, "one_bound_for_the_place_and_the_speed")
    for each in statement["inner"]:
        assert atom(statement, "m") in each["inner"]["fixed"]


def splice(first: dict[str, Any], second: dict[str, Any], name: str) -> dict[str, Any]:
    """Two files of one claim each, alike but for a formula or a witness, as one file of two
    claims under one choice, in the first one's atoms: as a file changed by hand would be."""
    one, other = statement_of(first, name), statement_of(second, name)
    assert one["atoms"] == other["atoms"]
    proofs = ("choice", "defined", "claimed", "field_choice", "field_claimed")
    spliced = copy.deepcopy(first)
    statement = statement_of(spliced, name)
    statement["inner"] = [
        {
            "inner": copy.deepcopy(each["inner"]),
            **{k: copy.deepcopy(each[k]) for k in proofs if k in each},
        }
        for each in (one, other)
    ]
    for key in proofs:
        statement.pop(key, None)
    return spliced


def test_two_files_of_one_claim_spliced_are_one_file_of_two(spring: dict[str, Any]) -> None:
    """The splice itself is taken, when the two files give one formula."""
    data = written(ONE)
    assert said(splice(data, data, "one_bound_for_the_place"))["one_bound_for_the_place"][2] == (
        "there is a number C, made of k alone, with which each of these 2 claims is so"
    )


def test_refuses_two_formulas_for_one_number() -> None:
    """Each claim alone is true with its own formula; together they need one."""
    data = written(ONE)
    other = written(ONE.replace("[(C, 1 + 1 / k)]", "[(C, 2 + 1 / k)]"))
    assert why(splice(data, other, "one_bound_for_the_place")) == (
        "one_bound_for_the_place: each claim under one choice gives a number the same formula"
    )


BAND = """
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def an_energy_is_kept_on_the_band():
    with given(k > 0):
        return same_for_all(
            [(U, {witness})],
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


def test_refuses_two_witnesses_for_one_field() -> None:
    data = written(BAND.format(witness="k * q**2 / 2 + q**4"))
    other = written(BAND.format(witness="k * q**2 / 2 + q**4 + 1"))
    assert why(splice(data, other, "an_energy_is_kept_on_the_band")) == (
        "an_energy_is_kept_on_the_band: each claim under one choice gives a field the same witness"
    )


def test_refuses_claims_with_different_givens_of_the_lists() -> None:
    """Each claim could have its own example, and the two lists none at once: `k > 1` in one and
    `k < 1` in the other. So what is given of the lists is one list for all, shown or stated."""
    above = written(STATED.replace("    with stated(", "    with given(k > 1), stated(", 1))
    below = written(STATED.replace("    with stated(", "    with given(k < 1), stated(", 1))
    name = "one_bound_for_the_place_and_the_speed"
    spliced = copy.deepcopy(above)
    statement = statement_of(spliced, name)
    statement["inner"][1] = copy.deepcopy(statement_of(below, name)["inner"][1])
    assert statement["atoms"] == statement_of(below, name)["atoms"]
    assert why(spliced) == f"{name}: each claim under one choice is given the same of the lists"


def test_refuses_a_list_of_one_claim(spring: dict[str, Any]) -> None:
    forged = copy.deepcopy(spring)
    statement = statement_of(forged, "one_bound_for_the_place_and_the_speed")
    statement["inner"].pop()
    assert why(forged) == (
        "one_bound_for_the_place_and_the_speed: several claims under one choice are two or more: "
        "write one as the statement inside"
    )


def test_refuses_proofs_around_the_claims(spring: dict[str, Any]) -> None:
    forged = copy.deepcopy(spring)
    statement = statement_of(forged, "one_bound_for_the_place_and_the_speed")
    statement["choice"] = statement["inner"][0]["choice"]
    assert why(forged) == (
        "one_bound_for_the_place_and_the_speed: the proofs of claims under one choice are in each "
        "claim, and not around them"
    )


def test_refuses_a_claim_with_a_field_it_does_not_read(spring: dict[str, Any]) -> None:
    forged = copy.deepcopy(spring)
    statement_of(forged, "one_bound_for_the_place_and_the_speed")["inner"][1]["chosen"] = []
    assert why(forged) == (
        "one_bound_for_the_place_and_the_speed: a claim under one choice has a field that is not "
        "read"
    )


def test_refuses_a_claim_that_names_a_given_of_another(spring: dict[str, Any]) -> None:
    forged = copy.deepcopy(spring)
    statement = statement_of(forged, "one_bound_for_the_place_and_the_speed")
    second = statement["inner"][1]
    second["choice"][0][1] = len(second["inner"]["given"])
    assert why(forged) == (
        "one_bound_for_the_place_and_the_speed: a formula of a number names no given of its own"
    )


def stated_numbers() -> dict[str, Any]:
    """The stated goal of two claims about one number, with no proof."""
    return written(
        NUMBERS.format(
            example="(example=[k == 1, C == 2])",
            around='with stated("one number for two claims"):\n        ',
            chosen="C",
        )
    )


def test_refuses_a_claim_that_is_not_open_when_the_rest_is() -> None:
    forged = stated_numbers()
    del statement_of(forged, "one_number_for_two_claims")["inner"][1]["inner"]["open"]
    assert why(forged) == (
        "one_number_for_two_claims: the statement inside is open if the one around it is, and only "
        "then"
    )


@pytest.mark.parametrize("stated", [False, True])
def test_refuses_a_claim_that_says_nothing(stated: bool) -> None:
    """Its claim and the construction of it are taken out, shown or stated."""
    forged = (
        stated_numbers()
        if stated
        else written(NUMBERS.format(example="", around="", chosen="(C, 1 + 1 / k)"))
    )
    second = statement_of(forged, "one_number_for_two_claims")["inner"][1]["inner"]
    second["always"] = []
    second["construction"] = [one for one in second["construction"] if one[0] != "always"]
    if "proofs" in second:
        second["proofs"] = []
    assert why(forged) == "one_number_for_two_claims: it says nothing"


# What is claimed of Z at every point, said around both claims: it is in each, and printed once.
CLAIMED = DRIFT.replace(
    """            show=lambda: [
                goes(rates, [x == Z(k), c == 0, k == a], [back]),
                goes(rates, [(x - Z(k)) ** 2 <= 1, c == 0, k == a], [near]),
            ],""",
    """            show=lambda: claimed_everywhere(
                [4 - Z(r) ** 2 >= 0],
                at=[r],
                show=lambda: [
                    goes(rates, [x == Z(k), c == 0, k == a], [back]),
                    goes(rates, [(x - Z(k)) ** 2 <= 1, c == 0, k == a], [near]),
                ],
            ),""",
).replace("Z = field(", 'r = unknown("r")\nZ = field(')


def test_a_claimed_premise_around_the_claims_is_in_each_and_printed_once() -> None:
    data = written(CLAIMED)
    lines = said(data)["a_fixed_point_and_starts_near_it"]
    assert lines[2] == (
        "there is a field Z of (q) through order 1, made of (q) alone, defined at every point, "
        "with "
        "which at every point r: -Z(r)**2 + 4 >= 0, and each of these 2 claims is so"
    )
    first, second = statement_of(data, "a_fixed_point_and_starts_near_it")["inner"]
    assert first["inner"]["everywhere"] == second["inner"]["everywhere"]


def test_refuses_a_point_of_what_is_claimed_in_another_claim() -> None:
    """A point binds in the line of what is chosen, above both claims, so no other claim may speak
    of it, even where its premise is claimed around one claim alone."""
    apart = (
        DRIFT.replace(
            """                goes(rates, [x == Z(k), c == 0, k == a], [back]),""",
            """                claimed_everywhere(
                    [4 - Z(r) ** 2 >= 0],
                    at=[r],
                    show=lambda: goes(rates, [x == Z(k), c == 0, k == a], [back]),
                ),""",
        )
        .replace(
            """goes(rates, [(x - Z(k)) ** 2 <= 1, c == 0, k == a], [near]),""",
            """goes(rates, [(x - Z(k)) ** 2 <= 1, c == 0, k == a, r == a], [near]),""",
        )
        .replace("Z = field(", 'r = unknown("r")\nZ = field(')
    )
    assert refused(apart) == (
        "a point of what is claimed at every point is in another claim under one choice"
    )


def test_the_checker_refuses_a_point_of_what_is_claimed_in_another_claim() -> None:
    """The same, in a file changed by hand: the point is a fixed number of the other claim."""
    alone = DRIFT.replace(
        """                goes(rates, [x == Z(k), c == 0, k == a], [back]),""",
        """                claimed_everywhere(
                    [4 - Z(r) ** 2 >= 0],
                    at=[r],
                    show=lambda: goes(rates, [x == Z(k), c == 0, k == a], [back]),
                ),""",
    ).replace("Z = field(", 'r = unknown("r")\nZ = field(')
    data = written(alone)
    statement = statement_of(data, "a_fixed_point_and_starts_near_it")
    statement["inner"][1]["inner"]["fixed"].append(atom(statement, "r"))
    assert why(data) == (
        "a_fixed_point_and_starts_near_it: a point of what is claimed at every point is in another "
        "claim under one choice"
    )


def test_a_file_of_many_claims_and_many_atoms_stays_within_its_work(
    alone: Path, drift: dict[str, Any]
) -> None:
    """Each claim walks the whole table of atoms, which the claims share: so the claims are at
    most 32, and the walks a small multiple of one statement's (ADR 129). Thirty-two claims over a
    table of 20,000 atoms are checked within the time of a check; thirty-three are refused."""
    forged = copy.deepcopy(drift)
    statement = statement_of(forged, "a_fixed_point_and_starts_near_it")
    statement["atoms"] += [{"name": f"w{n}"} for n in range(20_000)]
    statement["inner"] += [copy.deepcopy(statement["inner"][1]) for _ in range(30)]
    found = check_alone(alone, forged, seconds=3, megabytes=300)
    assert not found["problems"] and found["resting"] == 1
    statement["inner"].append(copy.deepcopy(statement["inner"][1]))
    found = check_alone(alone, forged, seconds=3, megabytes=300)
    assert found["problems"] == [
        "a_fixed_point_and_starts_near_it: there are more than 32 claims under one choice"
    ]


ALONE = DRIFT.replace(
    """                goes(rates, [x == Z(k), c == 0, k == a], [back]),""",
    """                claimed_everywhere(
                    [4 - Z(r) ** 2 >= 0],
                    at=[r],
                    show=lambda: goes(rates, [x == Z(k), c == 0, k == a], [back]),
                ),""",
).replace("Z = field(", 'r = unknown("r")\nZ = field(')


def test_a_name_over_what_one_claim_binds_is_refused() -> None:
    """The point r of what is claimed in the first claim binds in the line of what is chosen: a
    name (ADR 124), printed above it, may not stand for a formula of r."""
    data = written(ALONE)
    statement = statement_of(data, "a_fixed_point_and_starts_near_it")
    r, x = atom(statement, "r"), atom(statement, "x")
    statement["let"] = [["A", [["1", [[r, 1], [x, 1]]]]]]
    assert why(data) == (
        "a_fixed_point_and_starts_near_it: the name 'A' stands for a formula of r, which the words "
        "bind after its line; write it out where it is bound"
    )


def test_every_walk_of_the_statement_inside_goes_through_inside() -> None:
    """With several claims `inner` is None, so a reader that reads only `inner` refuses or reads
    nothing (ADR 140). These are the places of the checker that read `inner` of a statement
    itself, each of which is about one claim, or asks for several first."""
    import ast

    folder = Path(certificates.__file__).parent
    found = set()
    for path in sorted(folder.glob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for function in ast.walk(tree):
            if isinstance(function, ast.FunctionDef | ast.AsyncFunctionDef):
                for node in ast.walk(function):
                    if isinstance(node, ast.Attribute) and node.attr == "inner":
                        found.add(f"{path.name}:{function.name}")
    assert found == ALLOWED_INNER, sorted(found ^ ALLOWED_INNER)


def test_every_reader_of_what_the_prover_said_inside_is_known() -> None:
    """The same of the language and the prover: with several claims a `Shown` has no `inner` and
    holds them in `under_one_choice`, so each reader of `Shown.inner` is one that runs on one
    claim, or asks for several first (ADR 140)."""
    import ast

    root = Path(__file__).parent.parent / "src/totum"
    found = set()
    for folder in ("language", "prover", "checking"):
        for path in sorted((root / folder).rglob("*.py")):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            for function in ast.walk(tree):
                if isinstance(function, ast.FunctionDef | ast.AsyncFunctionDef):
                    for node in ast.walk(function):
                        if isinstance(node, ast.Attribute) and node.attr == "inner":
                            found.add(f"{path.relative_to(root)}:{function.name}")
    assert found == ALLOWED_PROVER_INNER, sorted(found ^ ALLOWED_PROVER_INNER)


ALLOWED_PROVER_INNER = {
    # What is claimed of what is chosen, of one claim: `same_for_all` calls it on each.
    "language/choices.py:_claimed_premises",
    # The examples and what is only stated: each reads `under_one_choice` first.
    "language/theorems.py:check_once",
    "language/theorems.py:theorem",
    # What is given of the lists, of one claim: the writer and `_claimed` call it on each.
    "prover/core/placement.py:_numbers_givens",
    # The premises of the lists of one claim (ADR 157), none where `inner` is None; and the check
    # that each claim takes the same, which reads the `inner` of each claim's own part.
    "prover/core/placement.py:_premises_of_the_lists",
    "language/choices.py:_ask_same_premises_of_the_lists",
    # The examples of the fields of the lists of one claim: `same_for_all` calls it on each.
    "language/choices.py:_ask_lists_of_fields",
    # The atoms that a statement says: several claims are walked first, each in turn.
    "prover/witness/book.py:_say",
    # The writer of one claim, which the writer of several calls on each.
    "prover/witness/statements.py:_one_claim",
    # Not a statement: the `inner` of a window and of a step of a proof.
    "prover/witness/writer.py:_from_window",
    "prover/witness/writer.py:increase",
}


ALLOWED_INNER = {
    # The driver: "it says nothing", and the open path, each of which asks for several claims.
    "driver.py:_check",
    "driver.py:_checked",
    # Chosen fields, of one claim (a view of several).
    "fields_chosen.py:_ask_premises_claimed",
    "fields_chosen.py:_check_claimed_premises",
    "fields_chosen.py:_check_field_choice",
    # The rule, of one claim, and what several share (`_ask_one_choice`).
    "same_for_all.py:_ask_defined_numbers",
    "same_for_all.py:_ask_formula",
    "same_for_all.py:_ask_hypotheses_keep_a_value",
    # The premises of the lists of one claim (ADR 157), asked by `_ask_numbers`, and under one
    # choice compared claim by claim, each view's own `inner`.
    "same_for_all.py:_ask_lists_of_fields",
    "same_for_all.py:premises",
    "same_for_all.py:_ask_moves",
    "same_for_all.py:_ask_numbers",
    "same_for_all.py:_ask_one_choice",
    "same_for_all.py:_check_one_claim",
    "same_for_all.py:_check_open_claim",
    "same_for_all.py:_moves",
    "same_for_all.py:_named",
    # The reader.
    "statement_reader.py:_read_chosen_fields",
    "statement_reader.py:_read_claims_under_one_choice",
    "statement_reader.py:_read_parts",
    # The one walk of every statement inside.
    "statements.py:_inside",
    # The words: the dispatch, one claim, and several.
    "words.py:_claims_under_one_choice_words",
    "words.py:_in_words",
    "words.py:_numbers_givens",
    "words.py:_premises_split",
    "words.py:_premises_of_the_lists",
    "words.py:_same_for_all_words",
    # The budget's own `inner`, which is not a statement.
    "work.py:__init__",
    "work.py:_said",
    "work.py:_within",
}


def test_the_prover_refuses_more_than_32_claims() -> None:
    many = DRIFT.replace(
        """            show=lambda: [
                goes(rates, [x == Z(k), c == 0, k == a], [back]),
                goes(rates, [(x - Z(k)) ** 2 <= 1, c == 0, k == a], [near]),
            ],""",
        "            show=lambda: [goes(rates, [x == Z(k), c == 0, k == a], [back])"
        " for _ in range(33)],",
    )
    assert refused(many) == "there are more than 32 claims under one choice"


def test_the_program_on_the_page_of_choices_prints_what_the_page_shows() -> None:
    page = (Path(__file__).parent.parent / "docs/specs/choices.md").read_text(encoding="utf-8")
    section = page.split("## Several claims under one choice")[1].split("\n## ")[0]
    [source] = re.findall(r"^```python totum\n(.*?)^```", section, re.M | re.S)
    [printed] = re.findall(r"^```text\n(.*?)^```", section, re.M | re.S)
    assert said(written(source))["one_bound_for_the_place_and_the_speed"] == printed.splitlines()


NUMBERS = """
k = unknown("k", above=0)
C = unknown("C")


@theorem{example}
def one_number_for_two_claims():
    {around}return same_for_all(
        [{chosen}],
        of=[k],
        show=lambda: [show(C * k - 1 >= 0), show(C - 1 > 0)],
    )
"""


def test_a_shown_statement_of_two_claims_prints_the_open_ones_text() -> None:
    """The formula of a number is a given of each claim, which the words leave out: so a proof
    prints the text of the goal that was stated before it (ADR 71), line for line."""
    shown = said(written(NUMBERS.format(example="", around="", chosen="(C, 1 + 1 / k)")))
    stated = said(
        written(
            NUMBERS.format(
                example="(example=[k == 1, C == 2])",
                around='with stated("one number for two claims"):\n        ',
                chosen="C",
            )
        )
    )
    lines = shown["one_number_for_two_claims"]
    assert lines == stated["one_number_for_two_claims"][: len(lines)]
    assert lines[1:] == [
        "there is a number C, made of k alone, with which each of these 2 claims is so",
        "claim 1 of 2:",
        "so: k * C - 1 >= 0",
        "claim 2 of 2:",
        "so: C - 1 > 0",
    ]


# --- With the other pieces of wave 5. ---

PASTS = """
x, c, k, C, N = unknown("x"), unknown("c"), unknown("k"), unknown("C"), unknown("N")
tick = [(x, k), (c, 1)]
near = ending("it is near", says(always=[x <= C]))
far = ending("it is not far below", says(always=[x >= -C]))
PAST = says(once=[-c - N > 0], for_each=[N], sure=True)


@theorem
def it():
    with given(k > 0, C > 0), stated("one number, for every such motion"):
        return same_for_all([C], of=[k], show=lambda: [
            goes(tick, [x == 0, c == 0], [near], throughout=[x <= 1], before=[PAST]),
            goes(tick, [x == 0, c == 0], [far], throughout=[x <= 1]),
        ])
"""
"""Two claims under one choice, the first with a past (ADR 141): each claim is checked as a claim
of its own, so the past is the first one's alone."""

NESTED = """
y, v, s = unknown("y"), unknown("v"), unknown("s")
y1, v1 = unknown("y1"), unknown("v1")
top = follow(
    "top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)], clock=s,
    until=-v >= 0,
)
p, w, z, c, p1, w1 = (unknown(n) for n in ("p", "w", "z", "c", "p1", "w1"))
a, b, C = unknown("a"), unknown("b"), unknown("C")
drift = follow(
    "drift", [(p, 0), (w, 0), (z, top.end(s)(p, w)), (c, 1)], of=[p1, w1],
    start=[(p, p1), (w, w1), (z, 0), (c, 0)], clock=c, at_time=1,
)


@theorem
def the_gathered_time():
    with given(C > 0), stated("one number, for both sides"):
        return same_for_all([C], of=[], show=lambda: [
            goes([(a, 0), (b, 0)], [b > 0],
                 [ending("below", says(always=[drift.end(z)(a, b) - top.end(s)(a, b) <= C]))],
                 example=[a == 1, b == 1, C == 1]),
            goes([(a, 0), (b, 0)], [b > 0],
                 [ending("above", says(always=[top.end(s)(a, b) - drift.end(z)(a, b) <= C]))],
                 example=[a == 1, b == 1, C == 1]),
        ])
"""
"""Two claims under one choice, each with a number of a definition whose rates hold another's
(ADR 145). The second takes the keys that the first worked out (`_check_definitions(keyed=True)`),
inner and outer."""

WITH_EVENTS = """
x, k, c, C = unknown("x"), unknown("k"), unknown("c"), unknown("C")
tick = event([(x, 0), (k, k + 1)], first=x - 1 >= 0)
rates = [(x, 1), (k, 0), (c, 1)]
keeps_up = ending("the count keeps up", says(always=[k + C - c >= 0]))
stays = ending("the count is not below zero", says(always=[k + C >= 0]))


@theorem
def it():
    with given(C > 0), stated("asked"):
        return same_for_all([C], of=[], show=lambda: [
            goes(rates, [x == 0, k == 0, c == 0], [keeps_up], events=[tick]),
            goes(rates, [x == 0, k == 0, c == 0], [stays], events=[tick]),
        ])
"""


def test_a_claim_under_one_choice_may_have_a_past_of_its_own() -> None:
    lines = said(written(PASTS))["it"]
    header = next(n for n, line in enumerate(lines) if line.startswith("for each motion through"))
    second = lines.index("claim 2 of 2:")
    assert lines.index("claim 1 of 2:") < header < second
    assert not any(line.startswith("for each motion through") for line in lines[second:])
    assert not any(line.startswith("before:") for line in lines[second:])


def test_claims_under_one_choice_share_a_definition_that_holds_another() -> None:
    lines = said(written(NESTED))["the_gathered_time"]
    # Each definition prints once, above the claims, with the inner first.
    tops = [n for n, line in enumerate(lines) if line.startswith("motion top of")]
    drifts = [n for n, line in enumerate(lines) if line.startswith("motion drift of")]
    assert len(tops) == len(drifts) == 1 and tops[0] < drifts[0] < lines.index("claim 1 of 2:")
    assert lines[lines.index("claim 2 of 2:") - 1] == (
        "from the start on: C - drift.z(a, b) + top.s(a, b) >= 0"
    )
    assert lines[-1] == "from the start on: C + drift.z(a, b) - top.s(a, b) >= 0"


def test_no_claim_under_one_choice_is_a_goes_with_an_event(monkeypatch: Any) -> None:
    """Each claim is held to what one claim is: a choice could make the level of a number alone
    (ADR 143), so the prover and the second checker refuse it of any claim of the list."""
    from totum.language import choices

    refusal = "numbers the same for all are not around a `goes` with an event, so far"
    assert refused(WITH_EVENTS) == refusal
    monkeypatch.setattr(choices, "_ask_no_event_inside", lambda inner: None)
    assert why(written(WITH_EVENTS)) == "it: " + refusal


STATED_ONE = NUMBERS.format(
    example="(example=[k == 1, C == 2])",
    around='with stated("one number"):\n        ',
    chosen="C",
).replace(
    "show=lambda: [show(C * k - 1 >= 0), show(C - 1 > 0)]", "show=lambda: show(C * k - 1 >= 0)"
)


@pytest.mark.parametrize(
    ("program", "units"),
    [
        (ONE, [4418, 19370]),
        # 145 more than before ADR 162, which looks again through the `where` of what is claimed.
        (BAND.format(witness="k * q**2 / 2 + q**4"), [23883]),
        (STATED_ONE, [798]),
    ],
    ids=["shown", "a field", "stated"],
)
def test_one_claim_spends_what_it_spent_before(program: str, units: list[int]) -> None:
    """The units of work of each statement of one claim, shown, with a field, or stated, as before
    several claims could be said (ADR 129, 140): what only several claims, or a polynomial mark,
    need is asked and charged only where they are."""
    assert [one.units for one in report(written(program))] == units
