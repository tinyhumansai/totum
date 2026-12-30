"""Numbers that a motion defines, at arguments that hold fields, said and not shown (ADR 156).

`drift` follows a spring pushed by a wave of phase w1 for one unit of time from x1: `drift.end(x)`
is the map from one unit to the next. `top` follows a ball thrown up from y1 at speed v1 until it
stops rising. `push` follows a spring pushed by a force D, a field (ADR 146), and `avg` gathers
`push`'s numbers (ADR 145). In a stated `same_for_all`, what is claimed of a chosen field Z may
hold such a number at Z's value: `drift.x(Z(q), q) - Z(q) == 0` says that Z(q) is a place the
spring comes back to. Its value is claimed, and the words say so. A shown `same_for_all` refuses
it, and so does every file changed by hand that would make the second checker read more than is
so, with its words. The prover also writes a stated `show` of such a number with no instance at
its example, as no case can work it out.
"""

import copy
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
from test_jets_of_defined_numbers import Data, named, problem, ran, resting_words, written

from totum import certificates
from totum.certificates import report
from totum.certificates.bounded_partials import _AT_EVERY_POINT, _ONE_ORDER
from totum.certificates.claimed_values import _NOT_AT_POLYNOMIALS, _SAID_NOT_SHOWN
from totum.certificates.core import Refused
from totum.certificates.fields_chosen import _chosen_in_where
from totum.certificates.premises import _check_premises
from totum.certificates.statement_reader import _read_statement
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten

pytestmark = pytest.mark.xdist_group("defined_numbers_at_field_arguments")

SPRINGS = """
y, v, s, y1, v1 = (unknown(n) for n in ("y", "v", "s", "y1", "v1"))
dy, dv, ey, ev = (unknown(n) for n in ("dy", "dv", "ey", "ev"))
top = follow(
    "top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)], clock=s,
    until=-v >= 0, along=[(y1, [(y, dy), (v, dv)]), (v1, [(y, ey), (v, ev)])],
)
x, w, c, x1, w1, dx, dw = (unknown(n) for n in ("x", "w", "c", "x1", "w1", "dx", "dw"))
drift = follow(
    "drift", [(x, -x + sin(w)), (w, 1), (c, 1)], of=[x1, w1], start=[(x, x1), (w, w1), (c, 0)],
    clock=c, at_time=1, along=[(x1, [(x, dx), (w, dw)])],
)
u, uu, cu, u1, qq = (unknown(n) for n in ("u", "uu", "cu", "u1", "qq"))
D = field("D", "1", of=[qq], order=3)
push = follow(
    "push", [(u, uu), (uu, -u + D(u)), (cu, 1)], of=[u1], start=[(u, u1), (uu, 0), (cu, 0)],
    clock=cu, at_time=1,
)
r, rr, cr, r1 = (unknown(n) for n in ("r", "rr", "cr", "r1"))
avg = follow(
    "avg", [(r, push.end(u)(r)), (rr, 0), (cr, 1)], of=[r1], start=[(r, r1), (rr, 0), (cr, 0)],
    clock=cr, at_time=1,
)
yy, vv, t, h1 = unknown("yy"), unknown("vv"), unknown("t"), unknown("h1")
fall = follow(
    "fall", [(yy, vv), (vv, -1), (t, 1)], of=[h1], start=[(yy, h1), (vv, 0), (t, 0)], clock=t,
    until=-yy >= 0,
)
h, ww, th, cc, h2, w2 = (unknown(n) for n in ("h", "ww", "th", "cc", "h2", "w2"))
turns = follow(
    "turns", [(h, 0), (ww, 0), (th, ww * fall.end(t)(h)), (cc, 1)], of=[h2, w2],
    start=[(h, h2), (ww, w2), (th, 0), (cc, 0)], clock=cc, at_time=1,
)
a, b, q, p, k, C = (unknown(n) for n in ("a", "b", "q", "p", "k", "C"))
Z = field("Z", "1", of=[q], order=3)
W = field("W", "1", of=[p, q], order=3)


@theorem
def a_square_is_not_below_zero():
    return show(a**2 >= 0)
"""

WAY = (
    'goes([(a, 0), (b, 0)], [b > 0], [ending("e", says(always=[{claim}]))], '
    "example=[a == 1, b == 1])"
)


def chosen(claims: str, *, at: str = "q", where: str = "", way: str = "Z(a) ** 2 >= 0") -> str:
    """A stated `same_for_all` of Z with these claims at every point, around a plain `goes`."""
    held = f", where=[{where}]" if where else ""
    return SPRINGS + (
        "\n\n@theorem\ndef it():\n"
        '    with stated("there is such a place"):\n'
        "        return same_for_all([Z], of=[], show=lambda: claimed_everywhere(\n"
        f"            [{claims}], at=[{at}]{held},\n"
        f"            show=lambda: {WAY.format(claim=way)}))\n"
    )


CYCLE = chosen("drift.end(x)(Z(q), q) - Z(q) == 0, 1 - drift.end(x, by=x1)(Z(q), q) ** 2 > 0")
"""A cycle of the pushed spring: Z(q) comes back after one unit, and it attracts."""

LAUNCH = chosen("top.end(y)(Z(q), q) - 2 * Z(q) == 0", where="q > 0")
"""A launch height Z(q) from which a ball thrown at speed q rises to twice it."""

UNDONE = chosen("W(drift.end(x)(p, q), q) - p == 0", at="p, q", way="W(a, b) ** 2 >= 0").replace(
    "same_for_all([Z]", "same_for_all([W]"
)
"""W undoes the one-unit map at each phase: a chosen field at such a number."""

ONE_TURN = chosen("turns.end(th)(Z(q), q) - 1 == 0")
"""A height from which a ball falls for as long as a wheel spinning at q takes to turn once: a
number of a definition that holds another's numbers (ADR 145)."""

TWO_CLAIMS = SPRINGS + (
    "\n\n@theorem\ndef it():\n"
    '    with stated("one place, of which two things are so"):\n'
    "        return same_for_all([Z], of=[], show=lambda: [\n"
    "            claimed_everywhere([Z(q) ** 2 <= 1], at=[q], show=lambda: "
    + WAY.format(claim="Z(a) ** 2 <= 1")
    + "),\n"
    "            claimed_everywhere([drift.end(x)(Z(q), q) - Z(q) == 0], at=[q], show=lambda: "
    + WAY.format(claim="Z(a) ** 2 >= 0")
    + "),\n        ])\n"
)
"""Two claims under one choice (ADR 140): the second claims the number."""

BASE = SPRINGS + (
    "\n\n@theorem\ndef it():\n"
    '    with stated("there are C and Z with which the springs come back"):\n'
    "        return same_for_all([C, Z], of=[], show=lambda: claimed_everywhere(\n"
    "            [Z(q) ** 2 <= 1], at=[q], show=lambda: claimed_everywhere(\n"
    "                [C ** 2 + p ** 2 >= 0], at=[p], show=lambda: "
    + WAY.format(
        claim="drift.end(x)(Z(a), a) - Z(a) == 0, avg.end(r)(Z(a)) - Z(a) == 0, C ** 2 >= 0"
    )
    + ")))\n"
)
"""Claims of no such number, about a chosen number C and field Z, around a `goes` whose way reads
`drift`, `push` and `avg` at Z's value (ADR 126): the file that the forged ones below change."""

LISTED = SPRINGS + (
    "\n\n@theorem\ndef it():\n"
    '    with stated("there is a bounded place"):\n'
    "        return same_for_all([Z], of=[k], show=lambda: claimed_everywhere(\n"
    "            [Z(q) ** 2 - k ** 2 <= 0], at=[q], show=lambda: "
    + WAY.format(claim="drift.end(x)(Z(a), a) - Z(a) + k ** 2 >= 0")
    + "))\n"
)
"""A field made of k, which its claim reads: a list number to take a log of."""

THE_LINE = "there is a field Z of (q) through order 3, made of (q) alone, defined at every point"


def line_of(lines: list[str], start: str) -> str:
    [found] = [one for one in lines if one.startswith(start)]
    return found


@pytest.fixture(scope="module")
def cycle() -> Data:
    return written(CYCLE)


@pytest.fixture(scope="module")
def base() -> Data:
    return written(BASE)


@pytest.fixture(scope="module")
def listed() -> Data:
    return written(LISTED)


def test_a_place_the_spring_comes_back_to_is_claimed_with_its_value(cycle: Data) -> None:
    """Each number of `drift` in what is claimed is said to have a value, once, in atom order,
    before the claims: what `everywhere_defined` does not show is printed."""
    assert line_of(resting_words(cycle, "it"), "there is") == (
        f"{THE_LINE}, with which at every point q: drift.x(Z(q), q) and drift.x(Z(q), q) "
        "[jet x1=1] have a value, and -Z(q) + drift.x(Z(q), q) == 0 and -drift.x(Z(q), q) "
        "[jet x1=1]**2 + 1 > 0, and all that follows is so"
    )


def test_the_second_checker_by_itself_prints_the_same(cycle: Data, tmp_path: Path) -> None:
    path = tmp_path / "cycle.json"
    path.write_text(json.dumps(cycle))
    done = subprocess.run(
        [sys.executable, "-m", "totum.certificates", str(path)], capture_output=True, text=True
    )
    assert done.returncode == 0, done.stdout + done.stderr
    assert "drift.x(Z(q), q) and drift.x(Z(q), q) [jet x1=1] have a value, and" in done.stdout


@pytest.mark.parametrize(
    ("program", "start", "said"),
    [
        (
            LAUNCH,
            "there is",
            f"{THE_LINE}, with which at every point q with q > 0: top.y(Z(q), q) has a value, "
            "and -2 * Z(q) + top.y(Z(q), q) == 0, and all that follows is so",
        ),
        (
            UNDONE,
            "there is",
            "there is a field W of (p, q) through order 3, made of (p, q) alone, defined at every "
            "point, with which at every point (p, q): drift.x(p, q) has a value, and -p + "
            "W(drift.x(p, q), q) == 0, and all that follows is so",
        ),
        (
            ONE_TURN,
            "there is",
            f"{THE_LINE}, with which at every point q: turns.th(Z(q), q) has a value, and "
            "turns.th(Z(q), q) - 1 == 0, and all that follows is so",
        ),
        (
            TWO_CLAIMS,
            "there is",
            f"{THE_LINE}, with which at every point q: -Z(q)**2 + 1 >= 0, and at every point q: "
            "drift.x(Z(q), q) has a value, and -Z(q) + drift.x(Z(q), q) == 0, and each of these "
            "2 claims is so",
        ),
    ],
    ids=["where it holds", "a field at the number", "of a nested definition", "under one choice"],
)
def test_each_form_is_said_with_the_value_it_claims(program: str, start: str, said: str) -> None:
    """A jet of a chosen field at such a number is left out of the clause with the number, which
    is said in it; a number that a definition's rates hold is not in the premise, so not in it."""
    assert line_of(resting_words(written(program), "it"), start) == said


def test_a_premise_without_one_prints_as_before(base: Data) -> None:
    assert line_of(resting_words(base, "it"), "there are") == (
        "there are a number C, the same for all of this, and a field Z of (q) through order 3, "
        "made of (q) alone, defined at every point, with which at every point q: -Z(q)**2 + 1 "
        ">= 0, and at every point p: C**2 + p**2 >= 0, and all that follows is so"
    )


# Files changed by hand, each checked by the second checker alone.


def inner_of(data: Data) -> tuple[Data, Data]:
    [statement] = [one for one in data["statements"] if one["rule"] == "same_for_all"]
    return statement, statement["inner"]


def added(statement: Data, atom: Data) -> int:
    statement["atoms"].append(atom)
    return len(statement["atoms"]) - 1


def one(atom: int, power: int = 1, times: str = "1") -> list[Any]:
    return [times, [[atom, power]]]


def jet_of(statement: Data, name: str, at: int) -> int:
    """The jet of a field with no derivative at one unknown, added if it is not there."""
    for n, atom in enumerate(statement["atoms"]):
        jet = atom.get("jet")
        plain = bool(jet) and not any(jet["index"])
        if plain and jet["name"] == name and jet["arguments"][0][1] == [one(at)]:
            return n
    raise AssertionError(f"no {name} at {at}")


def number_of(statement: Data, motion: str, *arguments: list[Any], by: Any = None) -> int:
    """A number of a motion of the statement, its first unknown, at these arguments, added."""
    inner = statement["inner"]
    [place] = [n for n, d in enumerate(inner["follows"]) if d["name"] == motion]
    return added(statement, {"follow": [place, 0, list(arguments), by]})


def claimed_as(data: Data, place: int, change: Any, kind: str = "==") -> str:
    """Why the second checker refuses the file with premise `place` claiming `change(statement)`
    == 0, or "accepted"."""
    data = copy.deepcopy(data)
    statement, inner = inner_of(data)
    inner["everywhere"][place]["claims"] = [[kind, change(statement)]]
    problems = certificates.check(data).problems
    return problems[0].removeprefix("it: ") if problems else "accepted"


def at_z(statement: Data) -> list[Any]:
    return [one(jet_of(statement, "Z", named(statement, "q")))]


def at_q(statement: Data) -> list[Any]:
    return [one(named(statement, "q"))]


def drift_at_z(statement: Data) -> int:
    return number_of(statement, "drift", at_z(statement), at_q(statement))


THROUGH_PUSH = (
    "what is claimed of what same_for_all chooses reads field D through motion push: a field that "
    "a motion holds is not read there, so far"
)


def test_a_number_claimed_in_a_file_changed_by_hand_is_said_with_its_value(base: Data) -> None:
    data = copy.deepcopy(base)
    statement, inner = inner_of(data)
    number = drift_at_z(statement)
    gap = [one(number), one(jet_of(statement, "Z", named(statement, "q")), 1, "-1")]
    inner["everywhere"][0]["claims"] = [["==", gap]]
    assert "drift.x(Z(q), q) has a value, and" in line_of(resting_words(data, "it"), "there are")


@pytest.mark.parametrize(
    ("place", "made"),
    [
        (0, lambda s: [one(number_of(s, "push", at_z(s)))]),
        (1, lambda s: [one(number_of(s, "push", [one(named(s, "p"))])), one(named(s, "C"))]),
        (0, lambda s: [one(number_of(s, "avg", at_z(s)))]),
        (0, lambda s: [one(number_of(s, "drift", [one(number_of(s, "avg", at_z(s)))], at_q(s)))]),
    ],
    ids=["of a field", "of a number alone", "one motion down", "inside another's arguments"],
)
def test_what_is_claimed_reads_no_field_through_a_motion(base: Data, place: int, made: Any) -> None:
    """D-F4, D-F4b, D-F5: the field's line prints after the line of what is chosen, so the words
    would say that it is the same for every such field. The walk goes through each motion whose
    numbers a motion holds, from each number of the premise, at any depth, and is asked of what
    is claimed of a chosen number alone too (review D-S2)."""
    assert claimed_as(base, place, made) == THROUGH_PUSH


def shown(data: Data) -> Data:
    """The file with its `same_for_all` shown: no longer open, with a witness 0 for Z and its
    premise. What is claimed has no proof: the checker refuses it before it asks for one."""
    data = copy.deepcopy(data)
    statement, inner = inner_of(data)
    del statement["open"], inner["open"]
    point = added(statement, {"name": "q9"})
    jet = copy.deepcopy(statement["atoms"][jet_of(statement, "Z", named(statement, "q"))])
    jet["jet"]["arguments"][0][1] = [one(point)]
    inner["everywhere"].append(
        {"at": [point], "where": [], "claims": [["==", [one(added(statement, jet))]]]}
    )
    inner["examples_shown"].append([])
    inner["everywhere_defined"].append([])
    statement["choice"] = []
    statement["field_choice"] = [[[], len(inner["everywhere"]) - 1]]
    statement["defined"], statement["claimed"], statement["field_claimed"] = [], [], []
    return data


AVERAGED = chosen("Z(q) ** 2 <= 1", way="avg.end(r)(Z(a)) - Z(a) == 0")
"""A field alone, around a way that reads `avg` and `push` at its value (ADR 126)."""


def test_a_shown_same_for_all_claims_no_such_number(cycle: Data) -> None:
    """D-F1: no step gives the number a value at a witness, so it is said and not shown. A field
    read through a motion is refused first, as that is asked first (review D-N1)."""
    assert certificates.check(shown(cycle)).problems == [f"it: {_SAID_NOT_SHOWN}"]
    pushed = claimed_as(shown(written(AVERAGED)), 0, lambda s: [one(number_of(s, "push", at_z(s)))])
    assert pushed == THROUGH_PUSH


def test_only_a_stated_one_takes_it_where_the_premises_are_checked(cycle: Data) -> None:
    """The check of the premises of a shown `same_for_all` takes no such number either, whatever
    is asked before it: `stated` comes from the open statement's check alone."""
    statement, _ = inner_of(shown(cycle))
    read = _read_statement(statement)
    assert read.inner is not None
    with pytest.raises(Refused) as refused:
        _check_premises(read.inner, statement["inner"], [], open_ones={0})
    assert str(refused.value) == (
        "a premise at every point is a polynomial in unknowns, whole numbers and fields, with e "
        "to a power or a log of fixed numbers alone"
    )


TWO_AVERAGED = TWO_CLAIMS.replace(
    "Z(a) ** 2 >= 0]", "Z(a) ** 2 >= 0, avg.end(r)(Z(a)) - Z(a) == 0]"
)
"""Two claims under one choice whose second way reads `avg` and `push` at Z's value."""


def views_of(data: Data) -> tuple[Data, list[Data]]:
    [statement] = [one for one in data["statements"] if one["rule"] == "same_for_all"]
    return statement, statement["inner"]


def test_each_claim_under_one_choice_asks_it() -> None:
    """Review N4: a field read through a motion in the second claim's premise, and the number in
    the first claim's premise of a shown choice, each refused in that claim (ADR 140). A shown
    later claim is reached only once the first has its proofs, so the first one holds it."""
    data = written(TWO_AVERAGED)
    statement, views = views_of(data)
    second = views[1]["inner"]
    pushed = number_of_in(statement, views[0]["inner"], "push", at_z(statement))
    second["everywhere"][0]["claims"] = [
        ["==", [one(pushed), one(jet_of(statement, "Z", named(statement, "q")), 1, "-1")]]
    ]
    assert certificates.check(data).problems == [f"it: {THROUGH_PUSH}"]

    data = written(TWO_AVERAGED)
    statement, views = views_of(data)
    del statement["open"]
    point = added(statement, {"name": "q9"})
    jet = copy.deepcopy(statement["atoms"][jet_of(statement, "Z", named(statement, "q"))])
    jet["jet"]["arguments"][0][1] = [one(point)]
    witness = added(statement, jet)
    for view in views:
        inner = view["inner"]
        del inner["open"]
        inner["everywhere"].append({"at": [point], "where": [], "claims": [["==", [one(witness)]]]})
        inner["examples_shown"].append([])
        inner["everywhere_defined"].append([])
        view["choice"], view["field_choice"] = [], [[[], len(inner["everywhere"]) - 1]]
        view["defined"], view["claimed"], view["field_claimed"] = [], [], []
    first = views[0]["inner"]
    drift = number_of_in(statement, first, "drift", at_z(statement), at_q(statement))
    first["everywhere"][0]["claims"] = [["==", [one(drift)]]]
    assert certificates.check(data).problems == [f"it: {_SAID_NOT_SHOWN}"]


def number_of_in(statement: Data, inner: Data, motion: str, *arguments: list[Any]) -> int:
    """`number_of` with the definitions of another statement inside, which claims under one
    choice share with the first."""
    [place] = [n for n, d in enumerate(inner["follows"]) if d["name"] == motion]
    return added(statement, {"follow": [place, 0, list(arguments), None]})


def test_a_hypothesis_holds_no_such_number(base: Data) -> None:
    """D-F2: a premise that names nothing chosen is taken for true, and keeps its words."""
    data = copy.deepcopy(base)
    statement, inner = inner_of(data)
    point = added(statement, {"name": "q8"})
    number = number_of(statement, "drift", [one(point)], [one(point)])
    inner["everywhere"].append({"at": [point], "where": [], "claims": [["==", [one(number)]]]})
    inner["examples_shown"].append([[]])
    inner["everywhere_defined"].append([])
    assert certificates.check(data).problems == [
        "it: a premise at every point is a polynomial in unknowns, whole numbers and fields, with "
        "e to a power or a log of fixed numbers alone"
    ]


@pytest.mark.parametrize(
    ("number", "why"),
    [
        (
            lambda s: number_of(s, "drift", at_z(s), [one(named(s, "b"))]),
            "a premise at every point names what is chosen and what is not in its list: what is "
            "claimed of a field or a number names its list alone, and a premise about them and "
            "another thing is not taken yet",
        ),
        (
            lambda s: number_of(s, "drift", at_z(s), [one(named(s, "C"))]),
            "what is claimed of the numbers has one inside a root, a division, or another atom, "
            "so far: write each as a plain factor",
        ),
    ],
    ids=["a number not in the list", "a chosen number inside"],
)
def test_its_arguments_name_the_lists_alone(base: Data, number: Any, why: str) -> None:
    """D-F3, D-F6: as of any atom of what is claimed (ADR 121, 110)."""
    assert claimed_as(base, 0, lambda s: [one(number(s))]) == why


@pytest.mark.parametrize(
    "made",
    [
        lambda s: [one(added(s, {"inverse": [one(drift_at_z(s), 2), ["1", []]]}))],
        lambda s: [one(added(s, {"root": [one(drift_at_z(s), 2), ["1", []]]})), ["-2", []]],
        lambda s: [one(added(s, {"sin": [one(drift_at_z(s))]}))],
        lambda s: [
            one(
                number_of(
                    s,
                    "drift",
                    [one(added(s, {"root": [one(jet_of(s, "Z", 3), 2), ["1", []]]}))],
                    at_q(s),
                )
            )
        ],
    ],
    ids=["one over it", "a root of it", "a wave of it", "a root inside it"],
)
def test_such_a_number_is_in_a_polynomial_at_polynomials(base: Data, made: Any) -> None:
    """D-F8: around and inside it, a polynomial, so that a value is asked of these numbers alone."""
    assert claimed_as(base, 0, made) == _NOT_AT_POLYNOMIALS


def test_where_holds_no_such_number(base: Data) -> None:
    """D-F9. A motion's number at Z in the `where` of a claimed premise names the chosen field Z,
    so ADR 162 refuses it first, before the rule that `where` is a polynomial: the prover gives
    the same words (`_chosen_in_where`), so the two checkers still agree."""
    data = copy.deepcopy(base)
    statement, inner = inner_of(data)
    inner["everywhere"][0]["where"] = [[">", [one(drift_at_z(statement))]]]
    assert certificates.check(data).problems == ["it: " + _chosen_in_where("Z")]


def a_log_of_k(statement: Data) -> int:
    return added(statement, {"log": [one(named(statement, "k"))]})


@pytest.mark.parametrize(
    ("made", "why"),
    [
        (
            lambda s: [one(drift_at_z(s)), one(a_log_of_k(s))],
            "a premise at every point may have no value where it holds: show that each of its "
            "parts has one, from what is given and where it holds",
        ),
        (
            lambda s: [one(drift_at_z(s)), one(jet_at(s, [one(a_log_of_k(s))]))],
            "a premise at every point may have no value where it holds: show that each of its "
            "parts has one, from what is given and where it holds",
        ),
        (
            lambda s: [one(jet_at(s, [one(drift_at_z(s)), one(a_log_of_k(s))]))],
            _NOT_AT_POLYNOMIALS,
        ),
    ],
    ids=["a log beside it", "a field at a log beside it", "a field at it and a log"],
)
def test_only_such_numbers_and_the_fields_at_them_go_without_a_value(
    listed: Data, made: Any, why: str
) -> None:
    """D-F7, review D-N2: log(k) with nothing given of k has no value at k <= 0, and is asked as
    before, also inside a jet beside the number; a jet at the number holds nothing else."""
    assert claimed_as(listed, 0, made) == why


def jet_at(statement: Data, argument: list[Any]) -> int:
    jet = copy.deepcopy(statement["atoms"][jet_of(statement, "Z", named(statement, "q"))])
    jet["jet"]["arguments"][0][1] = argument
    return added(statement, jet)


NO_TANGENTS = CYCLE.replace(", along=[(x1, [(x, dx), (w, dw)])]", "")
"""The cycle with no tangents of `drift`: its first derivative in x1 at Z(q) is said (ADR 155)."""

SAID_JET_LINES = [
    "motion drift of (x1, w1): x changes at the rate -x + sin(w), w changes at the rate 1, c "
    "changes at the rate 1 (its clock); at first: x - x1 == 0 and w - w1 == 0 and c == 0; it ends "
    "at the moment c is 1",
    "drift.x, drift.w, drift.c of (x1, w1) are x, w, c at that moment; each has a value only where "
    "1 is above 0, and the motion goes on until that moment",
    "[jet x1=1] after a number of drift is its derivative in its argument x1, with the moment at "
    "which the motion ends moving too, and it has a value wherever the number does",
    f"{THE_LINE}, with which at every point q: drift.x(Z(q), q) and drift.x(Z(q), q) [jet x1=1] "
    "have a value, and -Z(q) + drift.x(Z(q), q) == 0 and -drift.x(Z(q), q) [jet x1=1]**2 + 1 > 0, "
    "and all that follows is so",
]


def without_tangents(data: Data) -> Data:
    """The file with the tangents of `drift` taken away, and its tangent unknowns with them."""
    data = copy.deepcopy(data)
    _, inner = inner_of(data)
    [drift] = inner["follows"]
    for part in ("unknowns", "rates", "start"):
        drift[part] = drift[part][:3]
    del drift["tangents"]
    return data


def test_a_first_derivative_with_no_tangents_is_said_in_what_a_stated_one_claims(
    cycle: Data,
) -> None:
    """D-F10, with W8-T (ADR 155, Half A): the claimed premise is in the open statement inside a
    stated `same_for_all`, so the derivative at Z(q) is said with no tangents. Its meaning needs
    none: the number is C^1 wherever it has a value. The jet line says that, and the clause says
    that it has a value at Z(q), as with tangents; only their lines are gone. The prover writes it
    with no `along`, and the second checker takes the file changed by hand in the same words."""
    lines = resting_words(written(NO_TANGENTS), "it")
    assert lines[:4] == SAID_JET_LINES
    forged = without_tangents(cycle)
    assert certificates.check(forged).problems == []
    assert resting_words(forged, "it")[:4] == SAID_JET_LINES


def not_written(program: str) -> str:
    """Why the second checker refuses a theorem that the prover proved, as the prover writes it."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    with pytest.raises(NotWritten) as refused:
        for one in result.theorems:
            book.add(one)
    return str(refused.value)


def test_a_name_over_the_argument_of_such_a_derivative_is_refused() -> None:
    """The jet line moves x1 after the motion's lines, with no line of tangents (ADR 136, 155):
    a name over a formula of x1 in the start is refused, as with tangents, also when the derivative
    is only in the second claim under one choice; a name over w1 is printed."""
    message = (
        "the name 'X' stands for a formula of x1, in which motion drift is differentiated after "
        "the name's line; write it out where it is"
    )
    named_x1 = 'start=[(x, let("X", x1 + x1**2)), (w, w1)'
    assert not_written(NO_TANGENTS.replace("start=[(x, x1), (w, w1)", named_x1)) == message
    second = TWO_CLAIMS.replace(", along=[(x1, [(x, dx), (w, dw)])]", "").replace(
        "[drift.end(x)(Z(q), q) - Z(q) == 0]", "[drift.end(x, by=x1)(Z(q), q) - Z(q) == 0]"
    )
    assert line_of(resting_words(written(second), "it"), "there is") == (
        f"{THE_LINE}, with which at every point q: -Z(q)**2 + 1 >= 0, and at every point q: "
        "drift.x(Z(q), q) [jet x1=1] has a value, and -Z(q) + drift.x(Z(q), q) [jet x1=1] == 0, "
        "and each of these 2 claims is so"
    )
    assert not_written(second.replace("start=[(x, x1), (w, w1)", named_x1)) == message
    named_w1 = NO_TANGENTS.replace(
        "start=[(x, x1), (w, w1)", 'start=[(x, x1), (w, let("Y", w1**2 + w1))'
    )
    assert "Y stands for w1 + w1**2" in resting_words(written(named_w1), "it")


def test_a_first_derivative_with_no_tangents_is_refused_in_a_shown_same_for_all(
    cycle: Data,
) -> None:
    """Shown, the statement inside is not open, so the second checker refuses the missing
    tangents as it reads the motion, before it asks what is claimed (item 4). The prover asks the
    tangents first too, in its words for them."""
    assert certificates.check(shown(without_tangents(cycle))).problems == [
        "it: a derivative in an argument needs the derivatives of the motion in it: give them"
    ]
    program = NO_TANGENTS.replace(
        'with stated("there is such a place"):\n        return same_for_all([Z]',
        "if True:\n        return same_for_all([(Z, 0 * q)]",
    )
    assert problem(program) == (
        "a derivative in x1 needs the derivatives of the motion in it: give them in `along`, as "
        "along=[(x1, [(x, dx), ...])]"
    )
    with_tangents = CYCLE.replace(
        'with stated("there is such a place"):\n        return same_for_all([Z]',
        "if True:\n        return same_for_all([(Z, 0 * q)]",
    )
    assert problem(with_tangents) == _SAID_NOT_SHOWN


def test_a_second_derivative_needs_a_motion_of_order_two(base: Data) -> None:
    """D-F11: as anywhere (ADR 149)."""
    made = lambda s: [one(number_of(s, "drift", at_z(s), at_q(s), by=[2, 0]))]  # noqa: E731
    assert claimed_as(base, 0, made) == (
        "a derivative of order 2 of a number of a motion of order 1: declare order=2"
    )


# The prover, in the checker's words.


@pytest.mark.parametrize(
    ("claims", "why"),
    [
        ("push.end(u)(Z(q)) - Z(q) == 0", THROUGH_PUSH),
        ("avg.end(r)(Z(q)) - Z(q) == 0", THROUGH_PUSH),
        ("1 / (drift.end(x)(Z(q), q) ** 2 + 1) - Z(q) == 0", _NOT_AT_POLYNOMIALS),
        ("sqrt(drift.end(x)(Z(q), q) ** 2 + 1) - 2 <= 0", _NOT_AT_POLYNOMIALS),
        ("sin(drift.end(x)(Z(q), q)) - Z(q) == 0", _NOT_AT_POLYNOMIALS),
        ("drift.end(x)(Z(q), sqrt(q ** 2 + 1)) - Z(q) == 0", _NOT_AT_POLYNOMIALS),
        ("sqrt(push.end(u)(Z(q)) ** 2 + 1) - 2 <= 0", THROUGH_PUSH),
        ("drift.end(x)(Z(q) / (q ** 2 + 1), q) - Z(q) == 0", _NOT_AT_POLYNOMIALS),
        ("drift.end(x)(Z(q / (q ** 2 + 1)), q) - Z(q) == 0", _NOT_AT_POLYNOMIALS),
        ("Z(drift.end(x)(Z(q), q) / (q ** 2 + 1)) - Z(q) == 0", _NOT_AT_POLYNOMIALS),
    ],
    ids=[
        "a field through a motion",
        "one motion down",
        "one over it",
        "a root of it",
        "a wave of it",
        "a root inside it",
        "through a motion under a root",
        "one over inside it",
        "one over inside a jet inside it",
        "one over inside a jet at it",
    ],
)
def test_the_prover_refuses_what_the_checker_refuses(claims: str, why: str) -> None:
    assert problem(chosen(claims)) == why


def test_the_prover_names_such_a_number_at_what_is_not_in_the_list() -> None:
    """D-F3 in the prover: it names the number, as before W8-D, where the checker refuses the file
    in its words for any atom."""
    assert problem(chosen("drift.end(x)(Z(q), b) - Z(q) == 0")) == (
        "what is claimed at every point names drift.x(Z(q), b), which is not in the list of what "
        "it is claimed of, nor one of its points"
    )
    assert problem(chosen("drift.end(x)(Z(q), exp(b)) - Z(q) == 0")) == (
        "what is claimed at every point names drift.x(Z(q), exp(b)), which is not in the list of "
        "what it is claimed of, nor one of its points"
    )


def test_the_prover_refuses_e_to_a_list_number_inside_it_in_the_checkers_words() -> None:
    """e to the power of k, which the list holds, in an argument: the checker refuses it by the
    shape of item 1, and so does the prover."""
    program = chosen("drift.end(x)(Z(q), exp(k)) - Z(q) == 0").replace(
        "same_for_all([Z], of=[]", "same_for_all([Z], of=[k]"
    )
    assert problem(program) == _NOT_AT_POLYNOMIALS


def test_the_prover_refuses_a_chosen_number_under_a_function_of_it() -> None:
    """A chosen number C under a root of such a number, as the checker refuses it of any atom."""
    program = chosen(
        "sqrt(drift.end(x)(Z(q), q) ** 2 + C ** 2) - 2 <= 0", way="C ** 2 + Z(a) ** 2 >= 0"
    ).replace("same_for_all([Z]", "same_for_all([C, Z]")
    assert problem(program) == (
        "what is claimed of the numbers has one inside a root, a division, or another atom, so "
        "far: write each as a plain factor"
    )


def test_the_prover_refuses_it_in_a_shown_same_for_all() -> None:
    program = chosen("drift.end(x)(Z(q), q) ** 2 >= 0").replace(
        'with stated("there is such a place"):\n        return same_for_all([Z]',
        "if True:\n        return same_for_all([(Z, 0 * q)]",
    )
    assert problem(program) == _SAID_NOT_SHOWN


# Work (ADR 129): what does not use it spends what it spent before W8-D, on feat/wave-7.


@pytest.mark.parametrize(
    ("program", "units"), [(BASE, [736, 30487]), (LISTED, [736, 15780])], ids=["base", "listed"]
)
def test_a_claim_without_such_a_number_spends_what_it_spent(program: str, units: list[int]) -> None:
    """Units of each statement, as feat/wave-7 b46071e65 spends them: what only such a number
    needs is looked for only in what a stated one claims, and walked only where one is."""
    assert [one.units for one in report(written(program))] == units


# D2: the prover writes a stated `show` of such a number with no instance at its example.

TOP_OF_ORDER = """
y, v, s, y1, v1 = (unknown(n) for n in ("y", "v", "s", "y1", "v1"))
dy, dv, ey, ev = (unknown(n) for n in ("dy", "dv", "ey", "ev"))
top = follow(
    "top", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, y1), (v, v1), (s, 0)], clock=s,
    until=-v >= 0, order={top}, along=[(y1, [(y, dy), (v, dv)]), (v1, [(y, ey), (v, ev)])],
)
a, b, q, B = (unknown(n) for n in ("a", "b", "q", "B"))
F = field("F", "1", of=[q], order={field})


@theorem
def a_square_is_not_below_zero():
    return show(a**2 >= 0)


@theorem{example}
def it():
{around}    with stated("thrown from F(a) at speed b, the top {what}"):
{around}        with given(b > 0, B > 0):
{around}            return show({claim})
"""

ABOVE = "top.end(y)(F(a), b) - F(a) >= 0"
BENDS = "partials_at_most(top.end(y)(F(a), b), of=[a, b], orders=(0, {most}), bound=B)"
PREMISE = "    with everywhere([F(q) ** 2 <= 1], at=[q], example=[(F, 0)]):\n"


def at_a_field(
    claim: str, *, top: int = 1, field: int = 3, example: str = "", premise: bool = False
) -> str:
    return TOP_OF_ORDER.format(
        top=top,
        field=field,
        example=example,
        around="    " if premise else "",
        what="is above F(a)" if claim == ABOVE else "bends little",
        claim=claim,
    ).replace("def it():\n    ", "def it():\n" + (PREMISE if premise else "") + "    ")


def test_a_claim_at_a_field_needs_no_instance() -> None:
    """No case works out a number at a field's value, and no `meets` can show one, as `ends` takes
    no field: so a stated claim of one needs no checked instance, as ADR 152 says of a number that
    no `meets` can serve. Without a premise this is ADR 152's path, which (b') does not touch."""
    lines = resting_words(written(at_a_field(ABOVE)), "it")
    assert lines[-1] == "so: -F(a) + top.y(F(a), b) >= 0"


def test_a_bound_at_a_field_meets_the_orders_of_its_atoms() -> None:
    """Each jet that reaches a slot, F(a_slot), needs |i| + b <= r, and the number itself b <= K
    (ADR 147, 149, 151): through order 3, F and `top` of order 3 are taken, and each of order 2 is
    refused, by the prover and by the second checker alone in a file changed by hand."""
    program = at_a_field(BENDS.format(most=3), top=3)
    data = written(program)
    assert resting_words(data, "it")[-1] == (
        "so: top.y(F(a), b) and each of its partial derivatives in (a, b) through order 3 has a "
        "value, not above B and not below -B"
    )
    assert problem(at_a_field(BENDS.format(most=3), top=3, field=2)) == (
        "a bound on partial derivatives of order 3 of field F needs it of order 3: declare it so"
    )
    assert problem(at_a_field(BENDS.format(most=3), top=2)) == (
        "a bound on partial derivatives of order 3 of a number of motion top needs a motion of "
        "order 3: declare it so"
    )

    def of_order_two(change: Any) -> str:
        changed = copy.deepcopy(data)
        [statement] = [one for one in changed["statements"] if one.get("open")]
        change(statement)
        problems = certificates.check(changed).problems
        assert problems, "it was accepted"
        return problems[0].removeprefix("it: ")

    def field_of_order_two(statement: Data) -> None:
        for atom in statement["atoms"]:
            if "jet" in atom:
                atom["jet"]["order"] = 2

    def top_of_order_two(statement: Data) -> None:
        statement["follows"][0]["order"] = 2

    assert of_order_two(field_of_order_two) == (
        "a bound on partial derivatives of order 3 of field F needs it of order 3: declare it so"
    )
    assert of_order_two(top_of_order_two) == (
        "a bound on partial derivatives of order 3 of a number of motion top needs a motion of "
        "order 3: declare it so"
    )


@pytest.mark.parametrize("claim", [ABOVE, BENDS.format(most=1)], ids=["above", "a bound"])
def test_under_a_premise_rests_on_the_example_rule_of_b_prime(claim: str) -> None:
    """Under a premise at every point, a stated claim's example still meets what is given, and a
    goal that no case can work out is skipped there: the rule of feat/wave-7's tip, b46071e65
    ((b'), ADR 153 part 2), which D2 widens to a number at a field. If (b') is dropped, the prover
    refuses these at the example, and this test changes with it (ADR 156)."""
    program = at_a_field(claim, example="(example=[a == 0, b == 1, B == 1])", premise=True)
    lines = resting_words(written(program), "it")
    assert "at every point q: -F(q)**2 + 1 >= 0" in lines


def test_a_formula_argument_without_a_field_still_asks_meets() -> None:
    """D2 is for an argument that holds a field: a claim of the top from (a + b, b) still needs
    its checked instance, and `meets` is asked at the example that is given."""
    claim = BENDS.format(most=1).replace("F(a)", "a + b")
    assert problem(at_a_field(claim).replace("the top bends", "it bends")) == (
        "unproved theorem 'it' speaks of unknowns but has no checked instance; give one with "
        "`@theorem(example=[x == 2, ...])`"
    )
    program = at_a_field(claim, example="(example=[a == 0, b == 1, B == 1])")
    assert problem(program.replace("the top bends", "it bends")) == (
        "theorem 'it' fails at its example: the example a = 0, b = 1, B = 1, as no theorem of "
        "`meets` shows it there"
    )


# What states on feat/wave-7 already (design probes d1-d3, d6, d8, d12), pinned.


@pytest.mark.parametrize(
    ("claim", "said"),
    [
        ("top.end(y)(a + k**2 * b, b) - a >= 0", "-a + top.y(a + b * k**2, b) >= 0"),
        ("top.end(y)(Z(a), b) - Z(a) >= 0", "-Z(a) + top.y(Z(a), b) >= 0"),
        ("drift.end(x)(Z(a), a) - Z(a) == 0", "-Z(a) + drift.x(Z(a), a) == 0"),
        ("1 - drift.end(x, by=x1)(Z(a), a) ** 2 > 0", "-drift.x(Z(a), a) [jet x1=1]**2 + 1 > 0"),
        (
            "top.end(y)(drift.end(x)(a, a), b) - drift.end(x)(a, a) >= 0",
            "-drift.x(a, a) + top.y(drift.x(a, a), b) >= 0",
        ),
    ],
    ids=["at a formula", "at a field", "at a chosen field", "a jet there", "at another number"],
)
def test_a_way_says_such_a_number_as_before(claim: str, said: str) -> None:
    """In a way of a stated `goes`, ADR 126 took these before W8-D, and the words say no clause."""
    program = chosen("Z(q) ** 2 <= 1", way=claim).replace(
        "[(a, 0), (b, 0)]", "[(a, 0), (b, 0), (k, 0)]"
    )
    lines = resting_words(written(program), "it")
    assert lines[-1] == f"from the start on: {said}"
    assert line_of(lines, "there is").endswith(
        "at every point q: -Z(q)**2 + 1 >= 0, and all that follows is so"
    )


def test_the_program_on_the_page_of_choices_prints_what_the_page_shows() -> None:
    page = (Path(__file__).parent.parent / "docs/specs/choices.md").read_text(encoding="utf-8")
    section = page.split("## A number that a motion defines, at what is chosen")[1]
    [source] = re.findall(r"^```python totum\n(.*?)^```", section, re.M | re.S)
    [printed] = re.findall(r"^```text\n(.*?)^```", section, re.M | re.S)
    lines = resting_words(written(source), "a_cycle_of_the_pushed_spring")
    assert lines == printed.splitlines()


# With J3 (ADR 159): a bound that is claimed of what is chosen.

CLAIMED_BOUND = chosen(
    "partials_at_most(Z(q), of=[q], orders=(0, 1), bound=1)",
    way="drift.end(x)(Z(a), a) - Z(a) == 0",
)
"""A bound of Z alone, claimed, around a way that reads `drift` at Z's value: the file that the
forged ones below change."""


@pytest.fixture(scope="module")
def claimed_bound() -> Data:
    return written(CLAIMED_BOUND)


def a_bound_of(statement: Data, make: Any, most: int) -> int:
    """A bound through order `most` of what `make(statement, slot, Z(slot))` adds, in a slot of
    its own, as the prover writes one."""
    [old] = [one for one in statement["atoms"] if "partials" in one]
    [old_slot] = old["partials"]["slots"]
    slot = added(statement, {"name": "s_slot"})
    field = copy.deepcopy(statement["atoms"][jet_of(statement, "Z", old_slot)])
    field["jet"]["arguments"][0][1] = [one(slot)]
    template = make(statement, slot, added(statement, field))
    bound = copy.deepcopy(old)
    bound["partials"].update(slots=[slot], formulas=[[one(template)]], orders=[0, most])
    return added(statement, bound)


def drift_at(statement: Data, *arguments: int, by: Any = None) -> int:
    return added(statement, {"follow": [0, 0, [[one(a)] for a in arguments], by]})


def z_at_drift(statement: Data, slot: int, field: int) -> int:
    jet = copy.deepcopy(statement["atoms"][field])
    jet["jet"]["arguments"][0][1] = [one(drift_at(statement, slot, slot))]
    return added(statement, jet)


def claimed_bound_of(data: Data, make: Any, most: int) -> list[str]:
    """What the second checker says of the file with its claim made the bound of `make`."""
    data = copy.deepcopy(data)
    statement, inner = inner_of(data)
    bound = a_bound_of(statement, make, most)
    inner["everywhere"][0]["claims"] = [[">=", [["1", []], one(bound, times="-1")]]]
    problems = certificates.check(data).problems
    return problems or [line_of(resting_words(data, "it"), "there is")]


def test_a_bound_of_z_alone_in_a_slot_of_its_own_is_said_as_before(claimed_bound: Data) -> None:
    """The control of the forged files below: the bound in a fresh slot prints as the prover's."""
    assert claimed_bound_of(claimed_bound, lambda s, slot, z: z, 1) == [
        f"{THE_LINE}, with which at every point q: Z(q) and each of its partial derivatives in q "
        "through order 1 has a value, not above 1 and not below -1, and all that follows is so"
    ]


@pytest.mark.parametrize(
    ("make", "most", "tangents"),
    [
        (lambda s, slot, z: drift_at(s, z, slot), 1, True),
        (lambda s, slot, z: drift_at(s, z, slot), 0, True),
        (lambda s, slot, z: drift_at(s, z, slot, by=0), 0, True),
        (lambda s, slot, z: drift_at(s, z, slot, by=0), 0, False),
        (z_at_drift, 0, True),
    ],
    ids=[
        "the number at Z",
        "through order 0",
        "a first derivative there",
        "said with no tangents",
        "Z at the number",
    ],
)
def test_a_bound_claimed_of_what_is_chosen_holds_no_such_number(
    claimed_bound: Data, make: Any, most: int, tangents: bool
) -> None:
    """W8-D with J3: what a stated same_for_all claims may hold such a number, and a bound, but
    not such a number in a bound's template. A bound at every point is of a polynomial in its
    slots and in jets of fields at polynomials of them (ADR 147), so the second checker refuses
    the template whatever its order, as it reads the atom, before W8-D's clause: the partials of
    such a number have a value only where it does, which is not said there (ADR 159, what is not
    done). So also with W8-T's first derivative with no tangents."""
    data = claimed_bound if tangents else without_tangents(claimed_bound)
    assert claimed_bound_of(data, make, most) == [f"it: {_AT_EVERY_POINT}"]


@pytest.mark.parametrize(
    "template",
    [
        "drift.end(x)(Z(q), q)",
        "Z(drift.end(x)(q, q))",
        "drift.end(x)(q, q) + Z(q)",
        "sqrt(1 + Z(q) ** 2)",
    ],
)
def test_the_prover_refuses_such_a_template_in_what_is_claimed(template: str) -> None:
    """The prover asks it too, in the checker's words, before it writes the file: it had taken
    the program and failed to write it ("no proof was found that a part of a formula has a
    value")."""
    program = chosen(f"partials_at_most({template}, of=[q], orders=(0, 0), bound=1)")
    assert problem(program) == _AT_EVERY_POINT


def test_the_prover_refuses_a_template_that_is_no_polynomial_at_every_point() -> None:
    """The root cause is older than W8-D and J3: the prover never asked a bound in a premise at
    every point for a template of polynomials and jets (ADR 147), and a wave of a point there
    was left to the writer too."""
    program = SPRINGS + (
        "\n\n@theorem\ndef it():\n"
        '    with stated("a bound at every point"):\n'
        "        with everywhere([partials_at_most(sin(q), of=[q], orders=(0, 0), bound=1)], "
        "at=[q]):\n"
        '            return goes([(a, 0), (b, 0)], [b > 0], [ending("e", says(always=[a ** 2 '
        ">= 0]))])\n"
    )
    assert problem(program) == _AT_EVERY_POINT


def test_a_chosen_field_of_every_order_holds_such_a_number_as_one_of_order_three() -> None:
    """W8-D with W8-A (ADR 160): items 1 to 5 ask no order of the chosen field, its second
    derivative is asked by `_at_least`, and its order prints as every order. With W8-T, the
    derivative of the number there is said with no tangents, in the same words."""
    every = 'Z = field("Z", "1", of=[q], order=None)'
    program = chosen(
        "drift.end(x)(Z(q), q) - Z(q) == 0, 1 - partial(partial(Z(q), q), q) ** 2 >= 0, "
        "1 - drift.end(x, by=x1)(Z(q), q) ** 2 > 0"
    ).replace('Z = field("Z", "1", of=[q], order=3)', every)
    assert every in program
    for each in (program, program.replace(", along=[(x1, [(x, dx), (w, dw)])]", "")):
        assert line_of(resting_words(written(each), "it"), "there is") == (
            "there is a field Z of (q) through every order, made of (q) alone, defined at every "
            "point, with which at every point q: drift.x(Z(q), q) and drift.x(Z(q), q) [jet x1=1] "
            "have a value, and -Z(q) + drift.x(Z(q), q) == 0 and -Z(q) [jet q=2]**2 + 1 >= 0 and "
            "-drift.x(Z(q), q) [jet x1=1]**2 + 1 > 0, and all that follows is so"
        )


SIZED = "partials_at_most(Z(q), of=[q], orders=(0, 1), bound=NUMBER ** 2 + 1)"
"""A bound of Z claimed with a motion's number at Z for its size (review F3)."""


@pytest.mark.parametrize(
    ("number", "tangents", "printed"),
    [
        ("drift.end(x)(Z(q), q)", True, "drift.x(Z(q), q)"),
        ("drift.end(x, by=x1)(Z(q), q)", False, "drift.x(Z(q), q) [jet x1=1]"),
    ],
    ids=["the number", "its first derivative with no tangents"],
)
def test_a_motions_number_may_be_the_size_of_a_claimed_bound(
    claimed_bound: Data, number: str, tangents: bool, printed: str
) -> None:
    """W8-D with J3 (review F3): the size of a bound is outside its template, so it is a part of
    what is claimed, which may hold such a number (ADR 156), with W8-T's derivative too. The clause
    says that it has a value at each point, and the bound is not above it. The prover writes it,
    the second checker takes the file changed by hand in the same words, and a shown one is
    refused as any such number is: by item 4, or by its tangents first."""
    program = chosen(SIZED.replace("NUMBER", number))
    if not tangents:
        program = program.replace(", along=[(x1, [(x, dx), (w, dw)])]", "")
    said = (
        f"{THE_LINE}, with which at every point q: {printed} has a value, and Z(q) and each of its "
        f"partial derivatives in q through order 1 has a value, not above {printed}**2 + 1 and not "
        f"below -{printed}**2 - 1, and all that follows is so"
    )
    assert line_of(resting_words(written(program), "it"), "there is") == said
    data = copy.deepcopy(claimed_bound if tangents else without_tangents(claimed_bound))
    statement, inner = inner_of(data)
    [bound] = [one for one in statement["atoms"] if "partials" in one]
    field = copy.deepcopy(statement["atoms"][jet_of(statement, "Z", bound["partials"]["slots"][0])])
    field["jet"]["arguments"][0][1] = at_q(statement)
    at = [one(added(statement, field))]
    size = number_of(statement, "drift", at, at_q(statement), by=None if tangents else 0)
    [[kind, claim]] = inner["everywhere"][0]["claims"]
    inner["everywhere"][0]["claims"] = [[kind, [*claim, one(size, 2)]]]
    assert line_of(resting_words(data, "it"), "there is") == said
    assert certificates.check(shown(data)).problems == [
        f"it: {_SAID_NOT_SHOWN}"
        if tangents
        else "it: a derivative in an argument needs the derivatives of the motion in it: give them"
    ]


# Review F4: a first derivative in a bound's template, refused first as the checker refuses it.

FIRST_JET_BOUND = "partials_at_most(drift.end(x, by=x1)(Z(q), q), of=[q], orders=(0, 0), bound=1)"
NO_ALONG = ", along=[(x1, [(x, dx), (w, dw)])]"
TANGENT_WORDS = (
    "a derivative in x1 needs the derivatives of the motion in it: give them in `along`, as "
    "along=[(x1, [(x, dx), ...])]"
)


def as_shown(program: str) -> str:
    """A stated same_for_all of Z made shown, with the witness 0 * q."""
    made = program.replace(
        'with stated("there is such a place"):\n        return same_for_all([Z]',
        "if True:\n        return same_for_all([(Z, 0 * q)]",
    )
    assert made != program
    return made


@pytest.mark.parametrize(
    ("stated", "tangents", "words"),
    [
        (True, True, _AT_EVERY_POINT),
        (True, False, _AT_EVERY_POINT),
        (False, True, _AT_EVERY_POINT),
        (False, False, TANGENT_WORDS),
    ],
    ids=["stated", "stated with no tangents", "shown", "shown with no tangents"],
)
def test_a_first_derivative_in_a_claimed_template_is_refused_as_the_checker_refuses_it(
    claimed_bound: Data, stated: bool, tangents: bool, words: str
) -> None:
    """The checker asks a template at every point to be a polynomial before it asks the order of
    a motion's number in it, and a shown statement's tangents as it reads the motion, before
    either: so does the prover. It said `_ONE_ORDER` as it made the bound, and in a shown one with
    no tangents that changed with W8-T from the tangent words of b46071e65."""
    program = chosen(FIRST_JET_BOUND)
    program = program if stated else as_shown(program)
    program = program if tangents else program.replace(NO_ALONG, "")
    assert problem(program) == words
    data = claimed_bound if tangents else without_tangents(claimed_bound)
    data = copy.deepcopy(data)
    statement, inner = inner_of(data)
    bound = a_bound_of(statement, lambda s, slot, z: drift_at(s, z, slot, by=0), 0)
    inner["everywhere"][0]["claims"] = [[">=", [["1", []], one(bound, times="-1")]]]
    if not stated:
        [old] = [one for one in statement["atoms"] if "partials" in one][:1]
        field = copy.deepcopy(
            statement["atoms"][jet_of(statement, "Z", old["partials"]["slots"][0])]
        )
        field["jet"]["arguments"][0][1] = at_q(statement)
        added(statement, field)
        data = shown(data)
    checker = (
        _AT_EVERY_POINT
        if words == _AT_EVERY_POINT
        else ("a derivative in an argument needs the derivatives of the motion in it: give them")
    )
    assert certificates.check(data).problems == [f"it: {checker}"]


def test_the_tangents_of_a_template_are_asked_before_the_rest_of_what_is_claimed() -> None:
    """Shown, with no tangents, the checker refuses them as it reads the motion, before it asks
    what is claimed of the lists: so the prover asks them before it names b, which is not in the
    list of what is claimed."""
    program = as_shown(chosen(f"{FIRST_JET_BOUND}, b ** 2 >= 0")).replace(NO_ALONG, "")
    assert problem(program) == TANGENT_WORDS


EVERYWHERE_JET = SPRINGS + (
    "\n\n@theorem\ndef it():\n"
    '    with stated("a bound at every point"):\n'
    "        with everywhere([partials_at_most(drift.end(x, by=x1)(q, q), of=[q], orders=(0, 0), "
    "bound=1)], at=[q]):\n"
    '            return goes([(a, 0), (b, 0)], [b > 0], [ending("e", says(always=[a ** 2 '
    ">= 0]))])\n"
)


@pytest.mark.parametrize(
    ("stated", "tangents", "words"),
    [
        (True, True, _AT_EVERY_POINT),
        (True, False, _AT_EVERY_POINT),
        (False, True, _AT_EVERY_POINT),
        (False, False, TANGENT_WORDS),
    ],
    ids=["stated", "stated with no tangents", "shown", "shown with no tangents"],
)
def test_a_first_derivative_in_a_template_at_every_point_is_refused_as_a_template(
    stated: bool, tangents: bool, words: str
) -> None:
    """In a plain premise at every point too, the template is asked first (ADR 147), after the
    tangents of a statement that is shown."""
    program = (
        EVERYWHERE_JET
        if stated
        else EVERYWHERE_JET.replace('with stated("a bound at every point"):', "if True:")
    )
    program = program if tangents else program.replace(NO_ALONG, "")
    assert problem(program) == words


SHOWN_JET = SPRINGS + (
    '\nF = field("F", "1", of=[p], order=3)\n\n\n@theorem\ndef it():\n'
    '    with stated("a bound"):\n'
    "        return show(partials_at_most(drift.end(x, by=BY)(F(a), b), of=[a], orders=(0, 0), "
    "bound=1))\n"
)
"""A bound in a claim of `show` of a motion's number at a field's value, which needs no instance
(ADR 156, D2): the prover writes it with `by=None`, and a file changed by hand makes it a first
derivative."""


@pytest.mark.parametrize(
    ("stated", "tangents", "words"),
    [
        (True, True, _ONE_ORDER),
        (True, False, _ONE_ORDER),
        (False, True, _ONE_ORDER),
        (False, False, TANGENT_WORDS),
    ],
    ids=["stated", "stated with no tangents", "shown", "shown with no tangents"],
)
def test_a_first_derivative_in_a_template_of_show_is_refused_by_its_order(
    stated: bool, tangents: bool, words: str
) -> None:
    """In a claim of `show` a template may hold a motion's number (class C), so its order is
    what the checker asks, after the tangents of a shown statement: the prover asks the same in
    the same order, and the second checker the file changed by hand."""
    program = SHOWN_JET.replace("BY", "x1")
    program = program if stated else program.replace('with stated("a bound"):', "if True:")
    program = program if tangents else program.replace(NO_ALONG, "")
    assert problem(program) == words
    data = written(SHOWN_JET.replace("BY", "None"))
    [statement] = [one for one in data["statements"] if "open" in one]
    for atom in statement["atoms"]:
        if "follow" in atom:
            atom["follow"][3] = 0
    if not stated:
        del statement["open"]
    if not tangents:
        [drift] = statement["follows"]
        for part in ("unknowns", "rates", "start"):
            drift[part] = drift[part][:3]
        del drift["tangents"]
    checker = (
        _ONE_ORDER
        if words == _ONE_ORDER
        else ("a derivative in an argument needs the derivatives of the motion in it: give them")
    )
    assert certificates.check(data).problems == [f"it: {checker}"]
