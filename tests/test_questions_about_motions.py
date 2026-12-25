"""Questions about a motion: `whether` around `goes`, answered yes, or no by a point (ADR 132).

Each example is proved, and checked again by the second checker, with the words that it prints.
Each refusal is made by the prover, which checks the question as the file will have it, and by the
second checker, which is given a file that was written and then changed.
"""

import copy
import dataclasses
import json
import shutil
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest
from test_bounded_work import checked_alone

from totum import certificates
from totum.certificates.motion_questions import _COMPARED, _NOT_ASKED
from totum.certificates.rules_methods import _ending_key
from totum.certificates.shapes import _Keys
from totum.certificates.statements import Ending, Moment, Says, Statement
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# The examples are proved once, in one process, for all the tests that change them.
pytestmark = pytest.mark.xdist_group("questions_about_motions")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "questions.totum.py")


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


def said(data: Data) -> dict[str, list[str]]:
    """What the second checker prints for each theorem, which shows one statement."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    found = {name: lines for name, [lines] in checked.theorems}
    found |= {name: lines for name, [lines], _ in checked.resting}
    return found


def number_of(data: Data, name: str) -> int:
    """The number of the one statement that a theorem shows."""
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: int = number
    return found


def forged(data: Data, name: str, change: Callable[[Data], None]) -> str:
    """The first problem of a copy of the file, in which the statement of a theorem was changed."""
    data = copy.deepcopy(data)
    change(data["statements"][number_of(data, name)])
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


# --- A puck that starts behind a mark crosses it by the time 2. ---

PUCK = """
x, w, a, c = unknown("x"), unknown("w"), unknown("a"), unknown("c")
behind = ending("it stays behind the mark", says(always=[1 - x >= 0]))
failing = [fails("moment", claim=0, deadline=2)]
crossed = other_side([behind], failing, clock=c)


@theorem
def it_gets_past_one_and_a_half():
    with given(w == 1):
        return hits(x - 3 / 2, [(x, w), (c, 1)], rising_by=1, clock=c, deadline=2)


@theorem
def it_crosses():
    with given(w == 1, a == 0):
        return goes(
            [(x, w), (c, 1)],
            [x == 0, c == 0],
            [crossed],
            by=answers(crossed, [it_gets_past_one_and_a_half]),
        )


@theorem
def it_goes_on_until_two():
    with given(w == 1, a == 0):
        return lasts_for(
            2,
            [(x, w), (c, 1)],
            clock=c,
            box=[(x, 0, 2)],
            at_end=[c >= 2],
            never_falls=[x - c >= 0, c - x >= 0, c >= 0],
        )


@theorem
def a_puck_crosses_the_mark():
    with given(1 - a >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == a], [behind], by=by),
            no=fails_at(
                [(w, 1), (a, 0), (x, 0)],
                clock=c,
                fails=failing,
                shown_by=it_crosses,
                lasting=it_goes_on_until_two,
            ),
        )


@theorem
def does_it_stay_behind():
    with stated("asked of every puck behind the mark"):
        with given(1 - a >= 0):
            return whether(lambda by: goes([(x, w)], [x == a], [behind], by=by))
"""

ASKED = [
    "the question, whether all that follows, up to the answer, is so",
    "x changes at the rate w",
    "w, a never change",
    "given: -a + 1 >= 0",
    "at first: x - a == 0",
    "for each motion from such a start, it goes one of these ways, which is then true of it:",
    "the way 'it stays behind the mark' says that all of this is so",
    "from the start on: -x + 1 >= 0",
]

# --- A puck that does not move gets past no mark, and so past no mark for good. ---

STILL = """
x, w, a, c, h = unknown("x"), unknown("w"), unknown("a"), unknown("c"), unknown("h")
N, T = unknown("N"), unknown("T")
past = ending("it gets past every mark for good", says(once=[x > N], always=[x > N], for_each=[N]))
moving = [(x, w), (c, 1)]


@theorem
def it_stays_put():
    with given(w == 0):
        return lasts(moving, always=[], never_falls=[x >= 0, -x >= 0])


@theorem
def it_goes_on_for_ever():
    with given(w == 0, a == 0, h > 0):
        return lasts_for(
            h, moving, clock=c, box=[(x, 0, 0)], at_end=[c >= h],
            never_falls=[x >= 0, -x >= 0, c >= 0],
        )
"""

AGAIN = (
    STILL
    + """
again = [fails("again", claim=0, each=[(N, 1)], after=T)]
back = other_side([past], again, clock=c)


@theorem
def the_clock_gets_past_each_time():
    return happens(c - T > 0, moving, counts_down=T + 1 - c, by=1)


@theorem
def it_is_never_past_one():
    with given(w == 0, a == 0):
        return goes(
            moving, [x == 0, c == 0], [back],
            by=answers(back, [it_stays_put, the_clock_gets_past_each_time]),
        )


@theorem
def not_every_puck_gets_away():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == a], [past], by=by),
            no=fails_at(
                [(w, 0), (a, 0), (x, 0)], clock=c, fails=again,
                shown_by=it_is_never_past_one, lasting=it_goes_on_for_ever,
            ),
        )
"""
)

NEVER_ASKED = """

@theorem
def not_every_puck_gets_past():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == a], [gets_past], by=by),
            no=fails_at(
                [(w, 0), (a, 0), (x, 0)], clock=c, fails=never,
                shown_by=it_is_never_past, lasting=LASTING,
            ),
        )
"""

NEVER = (
    STILL
    + """
gets_past = ending("it gets past the mark", says(once=[x > 1]))
never = [fails("never", claim=0)]
held = other_side([gets_past], never, clock=c)


@theorem
def it_is_never_past():
    with given(w == 0, a == 0):
        return goes(moving, [x == 0, c == 0], [held], by=answers(held, [it_stays_put]))
"""
    + NEVER_ASKED.replace("LASTING", "it_goes_on_for_ever")
)

# --- A motion that keeps x^2 <= 1 from x0^2 <= 1. ---

WITHIN = """
x, x0 = unknown("x"), unknown("x0")
within = ending("it stays within 1", says(always=[1 - x**2 >= 0]))


@theorem
def it_keeps_within_one():
    return lasts([(x, -x**3)], always=[], never_falls=[1 - x**2 >= 0])


@theorem
def it_stays_within_one():
    with given(1 - x0**2 >= 0):
        return whether(
            lambda by: goes([(x, -x**3)], [x == x0], [within], by=by),
            yes=answers(within, [it_keeps_within_one]),
        )
"""


@pytest.fixture(scope="module")
def puck() -> Data:
    return written(PUCK)


@pytest.fixture(scope="module")
def still() -> Data:
    return written(AGAIN)


@pytest.fixture(scope="module")
def never() -> Data:
    return written(NEVER)


@pytest.fixture(scope="module")
def within() -> Data:
    return written(WITHIN)


def test_a_question_answered_no_prints_what_is_asked_and_the_point(puck: Data) -> None:
    assert said(puck)["a_puck_crosses_the_mark"] == [
        *ASKED,
        "answer: no, as the motion from the point w = 1, a = 0, x = 0 meets all that is given and "
        "assumed, and goes none of these ways",
    ]


def test_a_question_that_is_open_prints_the_same_words_up_to_the_answer(puck: Data) -> None:
    assert said(puck)["does_it_stay_behind"] == ASKED


def test_a_question_answered_yes_prints_its_answer_last(within: Data) -> None:
    lines = said(within)["it_stays_within_one"]
    assert lines[0] == "the question, whether all that follows, up to the answer, is so"
    assert lines[-1] == "answer: yes, all of it is so"
    assert "from the start on: -x**2 + 1 >= 0" in lines


@pytest.mark.parametrize("fixture", ["still", "never"])
def test_a_way_that_waits_fails_for_a_motion_that_goes_on_for_ever(
    fixture: str, request: pytest.FixtureRequest
) -> None:
    data: Data = request.getfixturevalue(fixture)
    name = "not_every_puck_gets_away" if fixture == "still" else "not_every_puck_gets_past"
    assert said(data)[name][-1] == (
        "answer: no, as the motion from the point w = 0, a = 0, x = 0 meets all that is given and "
        "assumed, and goes none of these ways"
    )


# --- Two claims that each come true, but never together: `never_when`. ---

APART = """
x, y, c, h = unknown("x"), unknown("y"), unknown("c"), unknown("h")
moving = [(x, 1), (y, -1), (c, 1)]
ahead = ending("it gets ahead while it is up", says(once=[x - 1 > 0, y > 0]))
apart = [fails("never_when", claim=1)]
down = other_side([ahead], apart, clock=c)


@theorem
def it_stays_down():
    return lasts(moving, always=[], never_falls=[-y >= 0])


@theorem
def it_is_never_up_when_ahead():
    return goes(moving, [x == 0, y == 0, c == 0], [down], by=answers(down, [it_stays_down]))


@theorem
def it_goes_on_for_ever():
    with given(h > 0):
        return lasts_for(
            h, moving, clock=c, box=[(x, 0, h), (y, -h, 0)], at_end=[c >= h],
            never_falls=[x - c >= 0, c - x >= 0, y + c >= 0, -y - c >= 0, c >= 0],
        )


@theorem
def it_is_never_both_and_then_at_two():
    then = ending(
        "it gets ahead while it is up and then to two",
        says(once=[x - 1 > 0, y > 0], then=[moment(first=x - 2 >= 0, once=[x - 2 == 0])]),
    )
    return whether(
        lambda by: goes([(x, 1), (y, -1)], [x == 0, y == 0], [then], by=by),
        no=fails_at(
            [(x, 0), (y, 0)], clock=c, fails=[fails("never_when", moment=0, claim=1)],
            shown_by=it_is_never_up_when_ahead, lasting=it_goes_on_for_ever,
        ),
    )


@theorem
def it_is_never_both():
    return whether(
        lambda by: goes([(x, 1), (y, -1)], [x == 0, y == 0], [ahead], by=by),
        no=fails_at(
            [(x, 0), (y, 0)], clock=c, fails=apart,
            shown_by=it_is_never_up_when_ahead, lasting=it_goes_on_for_ever,
        ),
    )
"""

# --- What is so at the moments of `when` fails at one of them: `moment` on a claim of `so`. ---

AT_SOME = """
x, y, c = unknown("x"), unknown("y"), unknown("c")
moving = [(x, 1), (y, -1), (c, 1)]
up = ending("it is up whenever it is ahead", says(so=[y > 0], when=[x - 1 > 0]))
once_down = [fails("moment", claim=0, deadline=2)]
down = other_side([up], once_down, clock=c)


@theorem
def it_stays_down():
    return lasts(moving, always=[], never_falls=[-y >= 0])


@theorem
def it_gets_ahead():
    return hits(x - 3 / 2, moving, rising_by=1, clock=c, deadline=2)


@theorem
def it_is_down_when_ahead():
    return goes(
        moving, [x == 0, y == 0, c == 0], [down], by=answers(down, [it_stays_down, it_gets_ahead])
    )


@theorem
def it_goes_on_until_two():
    return lasts_for(
        2, moving, clock=c, box=[(x, 0, 2), (y, -2, 0)], at_end=[c >= 2],
        never_falls=[x - c >= 0, c - x >= 0, y + c >= 0, -y - c >= 0, c >= 0],
    )


@theorem
def it_is_not_up_whenever_ahead():
    return whether(
        lambda by: goes([(x, 1), (y, -1)], [x == 0, y == 0], [up], by=by),
        no=fails_at(
            [(x, 0), (y, 0)], clock=c, fails=once_down,
            shown_by=it_is_down_when_ahead, lasting=it_goes_on_until_two,
        ),
    )
"""

# --- The first moment of something comes, and what is said of it fails there: `first`. ---

FIRST = """
x, w, c = unknown("x"), unknown("w"), unknown("c")
moving = [(x, w), (c, 1)]
fast = ending("it is fast when it gets to one", says(first=x - 1 >= 0, once=[w - 2 >= 0]))
slow = [fails("first", claim=0, deadline=2)]
there = other_side([fast], slow, clock=c)


@theorem
def it_gets_to_one():
    with given(w == 1):
        return hits(x - 1, moving, rising_by=1, clock=c, deadline=2)


@theorem
def it_is_slow_there():
    with given(w == 1):
        return goes(
            moving, [x == 0, c == 0], [there], by=answers(there, [[it_gets_to_one], []])
        )


@theorem
def it_goes_on_until_two():
    with given(w == 1):
        return lasts_for(
            2, moving, clock=c, box=[(x, 0, 2)], at_end=[c >= 2],
            never_falls=[x - c >= 0, c - x >= 0, c >= 0],
        )


@theorem
def not_each_is_fast():
    with given(w > 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [fast], by=by),
            no=fails_at(
                [(w, 1), (x, 0)], clock=c, fails=slow,
                shown_by=it_is_slow_there, lasting=it_goes_on_until_two,
            ),
        )
"""


@pytest.mark.parametrize(
    ("program", "name"),
    [
        (APART, "it_is_never_both"),
        (APART, "it_is_never_both_and_then_at_two"),
        (FIRST, "not_each_is_fast"),
        (AT_SOME, "it_is_not_up_whenever_ahead"),
    ],
)
def test_the_other_side_of_more_forms_is_shown(program: str, name: str) -> None:
    assert said(written(program))[name][-1].startswith("answer: no, as the motion from the point ")


# --- What the second checker asks of a side yes. ---


def side_of(data: Data, name: str) -> Data:
    """The statement that the answer of a question names."""
    question = data["statements"][number_of(data, name)]
    found: Data = data["statements"][question["answer"]["statement"]]
    return found


def test_a_side_yes_cut_shorter_says_less_and_is_refused(within: Data) -> None:
    """A "goes" that is cut where x^2 <= 1 fails shows its way from that alone, and says nothing
    of the motions that the question asks of."""
    data = copy.deepcopy(within)
    side = side_of(data, "it_stays_within_one")
    [cut] = copy.deepcopy(side["ways"][0]["says"][0]["always"])
    side["throughout"] = [cut]
    side["construction"].append(["throughout", 0, [["normalized", cut[1]]]])
    problems = certificates.check(data).problems
    assert problems == [
        "it_stays_within_one: a side yes says another thing: it is cut where something else fails"
    ]


@pytest.mark.parametrize(
    ("field", "value", "why"),
    [
        ("start", [], "it starts elsewhere"),
        ("given", [], "it is given something else"),
        ("exact", True, "it speaks of fractions alone, or not"),
    ],
)
def test_a_question_asks_every_field_that_the_words_read(
    within: Data, field: str, value: Any, why: str
) -> None:
    def change(statement: Data) -> None:
        asked = statement["asked"]
        asked[field] = value
        asked["construction"] = [one for one in asked["construction"] if one[0] != field]

    message = forged(within, "it_stays_within_one", change)
    assert message == f"it_stays_within_one: a side yes says another thing: {why}"


def test_each_field_of_a_statement_is_compared_or_not_read_by_the_words() -> None:
    """A field added later has to be placed in one of the two lists, and so is asked of a side."""
    names = {one.name for one in dataclasses.fields(Statement)}
    assert names == _COMPARED | _NOT_ASKED
    assert not _COMPARED & _NOT_ASKED


_SAYS_CHANGED: dict[str, Any] = {
    "each": {1},
    "goal": [(">=", {((0, 1),): Fraction(1)})],
    "always": [(">", {((0, 1),): Fraction(1)})],
    "by": ({((2, 1),): Fraction(1)}, {(): Fraction(2)}),
    "first": (">=", {((0, 1),): Fraction(1)}),
    "moments": [Moment([(">=", {((0, 1),): Fraction(1)})])],
    "so": [(">", {((0, 1),): Fraction(1)})],
    "when": [("==", {((0, 1),): Fraction(1)})],
    "sure": True,
}
"""For each field of a part, a value that it does not have in the part below."""


def test_each_field_of_a_part_and_an_ending_is_in_its_key() -> None:
    """Two ways are one only if every field of every part is: a field added later fails here
    until `_ending_key` holds it."""
    atoms = [certificates.Atom("unknown", name) for name in ("x", "N", "c")]
    keys = _Keys(atoms)
    plain = Says(set(), [], [(">=", {((0, 1),): Fraction(-1)})])
    assert {one.name for one in dataclasses.fields(Says)} == set(_SAYS_CHANGED)
    base = _ending_key(keys, Ending("e", set(), [plain]))
    for name, value in _SAYS_CHANGED.items():
        part = dataclasses.replace(plain, **{name: value})
        assert _ending_key(keys, Ending("e", set(), [part])) != base, name
    assert {one.name for one in dataclasses.fields(Ending)} == {"name", "some", "says"}
    assert _ending_key(keys, Ending("f", set(), [plain])) != base
    assert _ending_key(keys, Ending("e", {1}, [plain])) != base


# --- What the second checker asks of a side no. ---


def _answer(change: Callable[[Data], None]) -> Callable[[Data], None]:
    def changed(statement: Data) -> None:
        change(statement["answer"])

    return changed


def _point_at(atom: int, value: str) -> Callable[[Data], None]:
    def change(answer: Data) -> None:
        answer["point"] = [[n, value if n == atom else v] for n, v in answer["point"]]

    return change


def _set(word: str, value: Any) -> Callable[[Data], None]:
    def change(answer: Data) -> None:
        answer["fails"][0][word] = value

    return change


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (
            _point_at(1, "2"),
            "the motion from the point is another one: it is given more than the point",
        ),
        (
            _point_at(2, "2"),
            "the point does not meet all that is given and the start",
        ),
        (
            lambda answer: answer["point"].pop(),
            "a point gives each unknown that is fixed or moves a value, and no other",
        ),
        (
            _set("deadline", [["3", []]]),
            "the motion from the point goes another way than the other side of the question",
        ),
        (_set("deadline", [["1", [[3, 1]]]]), "a deadline is made of what is fixed"),
        (_set("form", "never"), "only a part that fails at a moment may fail by a deadline"),
        (_set("claim", 1), "a part has no such claim"),
        (
            lambda answer: answer.__setitem__("clock", 0),
            "the clock, and each number of a way that fails again, is a fresh unknown with no "
            "bound",
        ),
        (
            lambda answer: answer.__setitem__("lasting", answer["statement"]),
            "how long the motion goes on is shown by `lasts_for`",
        ),
        (
            lambda answer: answer.__setitem__("fails", []),
            "the other side fails one part of each way",
        ),
    ],
)
def test_the_checker_forms_the_other_side_and_refuses_another(
    puck: Data, change: Callable[[Data], None], message: str
) -> None:
    assert forged(puck, "a_puck_crosses_the_mark", _answer(change)) == (
        f"a_puck_crosses_the_mark: {message}"
    )


def test_a_horizon_that_is_not_for_ever_does_not_hold_a_way_that_waits(still: Data) -> None:
    """With `h - 1 > 0` given too, h is no longer any time above zero: the motion is shown to go on
    only for some time, and a way that waits may come after it."""
    data = copy.deepcopy(still)
    question = data["statements"][number_of(data, "not_every_puck_gets_away")]
    lasting = data["statements"][question["answer"]["lasting"]]
    [h] = [n for n, atom in enumerate(lasting["atoms"]) if atom.get("name") == "h"]
    lasting["given"].append([">", [["1", [[h, 1]]], ["-1", []]]])
    last = len(lasting["given"]) - 1
    lasting["construction"].append(["given", last, [["normalized", lasting["given"][-1][1]]]])
    assert certificates.check(data).problems == [
        "not_every_puck_gets_away: how long it goes on is told of other numbers"
    ]


def _with_let(statement: Data) -> None:
    statement["asked"]["let"] = [["Room", [["1", [[0, 1]]]]]]


def _own_start(statement: Data) -> None:
    statement["start"] = copy.deepcopy(statement["asked"]["start"])
    statement["construction"].append(["start", 0, [["normalized", statement["start"][0][1]]]])


def _open_asked(statement: Data) -> None:
    statement["asked"]["open"] = "what is asked"


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (_with_let, "names are given to the question, whose words they print"),
        (_open_asked, "what a question asks has no proof, and is not open itself"),
        (
            lambda statement: statement["asked"].__setitem__("rule", "tells"),
            "a statement has a field that its rule does not read",
        ),
        (_own_start, "a question about a motion says all that it asks in what it asks"),
    ],
)
def test_the_checker_asks_what_a_question_about_a_motion_is(
    puck: Data, change: Callable[[Data], None], message: str
) -> None:
    assert forged(puck, "a_puck_crosses_the_mark", change) == f"a_puck_crosses_the_mark: {message}"


# --- The prover refuses what the second checker refuses, in its words. ---


def test_the_prover_refuses_a_deadline_after_how_long_it_goes_on() -> None:
    program = (
        PUCK.replace("deadline=2)]", "deadline=3 / 2)]")
        .replace("lasts_for(\n            2,", "lasts_for(\n            1,")
        .replace("box=[(x, 0, 2)]", "box=[(x, 0, 1)]")
        .replace("deadline=2)", "deadline=3 / 2)")
    )
    program = program.replace("at_end=[c >= 2]", "at_end=[c >= 1]")
    assert problem(program) == "a deadline is after the time that the motion goes on for"


def test_the_prover_refuses_a_way_that_needs_a_motion_that_goes_on_for_ever() -> None:
    """A motion shown to go on until the time 1 may end after it, and then it may get past."""
    program = (
        NEVER[: NEVER.index(NEVER_ASKED[:20])]
        + """

@theorem
def it_goes_on_until_one():
    with given(w == 0, a == 0):
        return lasts_for(
            1, moving, clock=c, box=[(x, 0, 0)], at_end=[c >= 1],
            never_falls=[x >= 0, -x >= 0, c >= 0],
        )
"""
        + NEVER_ASKED.replace("LASTING", "it_goes_on_until_one")
    )
    assert problem(program) == (
        "the other side needs a motion that goes on for ever: show how long it goes on with a "
        "time of its own, given above zero"
    )


def test_the_prover_refuses_another_way_than_the_other_side() -> None:
    program = PUCK.replace("[crossed],\n", "[ending('it gets far', says(once=[x >= 1]))],\n")
    program = program.replace("by=answers(crossed,", "by=answers(_far,")
    program = program.replace(
        "crossed = other_side([behind], failing, clock=c)\n",
        "crossed = other_side([behind], failing, clock=c)\n"
        "_far = ending('it gets far', says(once=[x >= 1]))\n",
    ).replace("[ending('it gets far', says(once=[x >= 1]))],\n", "[_far],\n")
    assert problem(program) == (
        "the motion from the point goes another way than the other side of the question"
    )


@pytest.mark.parametrize(
    ("asked", "message"),
    [
        (
            "goes([(x, w), (c, 1)], [x == a, c == 0], "
            "[ending('soon', says(once=[x >= 1], by=(c, 2)))], by=by)",
            "a part of a way with a deadline has no other side yet",
        ),
        (
            "show(x >= 0) and by is None",
            "a question about a motion asks how it goes: its function of `by` says one `goes`",
        ),
    ],
)
def test_the_prover_refuses_a_question_that_has_no_other_side_yet(asked: str, message: str) -> None:
    program = (
        PUCK[: PUCK.index("@theorem\ndef a_puck")]
        + f"""
@theorem
def it():
    with stated("asked"):
        return whether(lambda by: {asked})
"""
    )
    found = problem(program)
    assert found == message or found.endswith(message)


def test_the_other_side_copies_no_assumption_of_moments_one_after_another() -> None:
    """What is assumed is copied into the other side as written, and no assumption has moments one
    after another: `other_side` refuses one at once, in the checker's words."""
    later = "says(once=[x >= 1], always=[x >= 0], then=[moment(once=[x >= 2])])"
    program = (
        PUCK[: PUCK.index("@theorem")]
        + f"crossed_later = other_side([behind], failing, clock=c, assuming=[{later}])\n"
    )
    assert problem(program) == "an assumption has no moments one after another, so far"


# --- What the function of `by` shows is the question's alone, even when it fails after it. ---

AFTER_AN_ERROR = (
    WITHIN
    + """

@theorem
def it_stays_within_one_after_all():
    with given(1 - x0**2 >= 0):
        try:
            whether(
                lambda by: [goes([(x, -x**3)], [x == x0], [within], by=by), FAILS],
                yes=answers(within, [it_keeps_within_one]),
            )
        except Exception:
            pass
        return goes([(x, -x**3)], [x == x0], [within], by=answers(within, [it_keeps_within_one]))


@theorem
def it_stays_within_one_again():
    with given(1 - x0**2 >= 0):
        return whether(
            lambda by: goes([(x, -x**3)], [x == x0], [within], by=by),
            yes=it_stays_within_one_after_all,
        )
"""
)


@pytest.mark.parametrize("fails", ["1 / 0", "by is None or 1 / 0"], ids=["asked", "yes"])
def test_a_theorem_that_goes_on_after_its_question_fails_shows_only_its_own_goes(
    fails: str,
) -> None:
    """The function fails after its `goes`: as it states what is asked, or as it shows the side
    yes. What it showed is not the theorem's, so the theorem shows one `goes`, with no statement
    left open for the question, and a later question takes it for its side yes."""
    data = written(AFTER_AN_ERROR.replace("FAILS", fails))
    shown = data["statements"][number_of(data, "it_stays_within_one_after_all")]
    assert shown["rule"] == "goes" and "open" not in shown
    assert said(data)["it_stays_within_one_again"][-1] == "answer: yes, all of it is so"


# --- Hostile files, each checked by the checker's folder alone, in a process of its own. ------


@pytest.fixture(scope="module")
def alone(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The checker's folder, copied where nothing else of Totum is."""
    folder = tmp_path_factory.mktemp("checker")
    shutil.copytree(
        Path(certificates.__file__).parent,
        folder / "certificates",
        ignore=shutil.ignore_patterns("__pycache__"),
    )
    return folder


def _heavy_point(data: Data, terms: int, power: int, value: str) -> Data:
    """The question of the puck, with what it asks given one claim of `terms` powers of w at the
    point, where w is `value`: what is asked has no proof, so a file may give it any claim."""
    data = copy.deepcopy(data)
    question = data["statements"][number_of(data, "a_puck_crosses_the_mark")]
    asked = question["asked"]
    heavy = [[str(n + 1), [[1, power - n]]] for n in range(terms)]
    asked["given"].append([">=", heavy])
    asked["construction"].append(["given", len(asked["given"]) - 1, [["normalized", heavy]]])
    point = question["answer"]["point"]
    question["answer"]["point"] = [[n, value if n == 1 else v] for n, v in point]
    return data


def test_a_point_of_a_power_too_large_is_refused_at_once(alone: Path, puck: Data) -> None:
    """w^1000 at w = 3^200 has about 317,000 bits, past the cap of every exact number (ADR 128).
    Measured: 0.01 s and 35 MB."""
    data = _heavy_point(puck, 1, 1000, str(3**200))
    problems, _, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert problems == [
        "a_puck_crosses_the_mark: an exact bound would need more than 131,072 bits; write smaller "
        "numbers, lower powers, or formulas that nest less deep"
    ]


def test_many_large_powers_at_a_point_are_refused_within_the_allowance(
    alone: Path, puck: Data
) -> None:
    """Sixty powers of w near 1000 at w = 2^120, each under the cap of an exact number, in a file
    of a few kilobytes: the work of the products is charged, and runs out of the allowance of the
    statement. Measured: 0.01 s and 28 MB."""
    data = _heavy_point(puck, 60, 1000, str(2**120))
    problems, _, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert problems == [
        "a_puck_crosses_the_mark: the statement asks for more work than its size allows: "
        "5,000,000 and 10,000 for each byte of it; write its proof in more, smaller steps"
    ]


# --- More forms, and what has no other side yet. ---

THEN_NEVER = (
    STILL
    + """
stays_past = ending("it gets past one and stays", says(once=[x > 1], always=[x > 1]))
then_never = [fails("then_never", claim=0, then=0)]
short = other_side([stays_past], then_never, clock=c)


@theorem
def it_is_short_from_the_start():
    with given(w == 0, a == 0):
        return goes(moving, [x == 0, c == 0], [short], by=answers(short, [it_stays_put]))


@theorem
def not_every_puck_stays_past():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == a], [stays_past], by=by),
            no=fails_at(
                [(w, 0), (a, 0), (x, 0)], clock=c, fails=then_never,
                shown_by=it_is_short_from_the_start, lasting=it_goes_on_for_ever,
            ),
        )
"""
)


def test_then_never_is_shown_from_the_start_on() -> None:
    lines = said(written(THEN_NEVER))["not_every_puck_stays_past"]
    assert lines[-1].startswith("answer: no, as the motion from the point w = 0, a = 0, x = 0 ")


@pytest.mark.parametrize(
    ("way", "message"),
    [
        (
            "says(first=x - 1 >= 0, once=[x >= 1], up_to=[x >= 0])",
            "a part of a way whose first moment is by a deadline, or says what is so up to it, has "
            "no other side yet",
        ),
        (
            "says(once=[x >= 1], so=[x >= 1], when=[x >= 2])",
            "a part of a way that says what is so at the moments of `when` after a moment has no "
            "other side yet",
        ),
    ],
)
def test_a_way_that_has_no_other_side_yet_is_refused(way: str, message: str) -> None:
    program = f"""
x, w = unknown("x"), unknown("w")


@theorem
def it():
    with stated("asked"):
        return whether(lambda by: goes([(x, w)], [x == 0], [ending("it", {way})], by=by))
"""
    assert problem(program) == message


NAMED = """
x, w, a, N = unknown("x"), unknown("w"), unknown("a"), unknown("N")


@theorem
def named():
    room = let(NAME, FORMULA)
    with stated("asked"):
        with given(1 - a >= 0):
            return whether(lambda by: goes([(x, w)], [x == a], [WAY], by=by))
"""


def test_a_name_in_a_question_stands_for_its_formula_at_each_moment() -> None:
    program = NAMED.replace("NAME", '"room"').replace("FORMULA", "1 - x")
    program = program.replace("WAY", 'ending("it stays behind", says(always=[room >= 0]))')
    lines = said(written(program))["named"]
    assert lines[:3] == [
        "each name stands for its formula at each moment",
        "room stands for -x + 1",
        "the question, whether all that follows, up to the answer, is so",
    ]
    assert "from the start on: room >= 0" in lines


def test_a_name_over_a_number_of_a_way_is_refused() -> None:
    program = NAMED.replace("NAME", '"far"').replace("FORMULA", "x - N")
    way = 'ending("it gets far", says(once=[room > 0], always=[room > 0], for_each=[N]))'
    assert problem(program.replace("WAY", way)) == (
        "the name 'far' stands for a formula of N, which the words bind after its line; write it "
        "out where it is bound"
    )


# --- A cut that the motion from the point is not cut at. ---

CUT = """
x, w, a, c = unknown("x"), unknown("w"), unknown("a"), unknown("c")
behind = ending("it stays behind the mark", says(always=[1 - x >= 0]))
failing = [fails("moment", claim=0, deadline=3 / 2)]
crossed = other_side([behind], failing, clock=c)


@theorem
def it_gets_past_five_quarters():
    with given(w == 1):
        return hits(x - 5 / 4, [(x, w), (c, 1)], rising_by=1, clock=c, deadline=3 / 2)


@theorem
def it_crosses_uncut():
    with given(w == 1, a == 0):
        return goes(
            [(x, w), (c, 1)], [x == 0, c == 0], [crossed], throughout=[x + 1 > 0],
            by=answers(crossed, [it_gets_past_five_quarters]),
        )


@theorem
def it_is_not_cut():
    with given(w == 1, a == 0):
        return lasts_for(
            3 / 2, [(x, w), (c, 1)], clock=c, box=[(x, 0, 3 / 2)], at_end=[c >= 3 / 2],
            KEEPS
        )


@theorem
def a_puck_crosses_uncut():
    with given(1 - a >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == a], [behind], throughout=[x + 1 > 0], by=by),
            no=fails_at(
                [(w, 1), (a, 0), (x, 0)], clock=c, fails=failing,
                shown_by=it_crosses_uncut, lasting=it_is_not_cut,
            ),
        )
"""


def test_how_long_it_goes_on_keeps_what_holds_at_every_moment() -> None:
    """The motion from the point is cut where x + 1 > 0 fails, and H keeps that claim itself."""
    keeps = "always=[x + 1 > 0], never_falls=[x - c >= 0, c - x >= 0, c >= 0],"
    lines = said(written(CUT.replace("KEEPS", keeps)))["a_puck_crosses_uncut"]
    assert "at every moment: x + 1 > 0" in lines
    assert lines[-1].startswith("answer: no, as the motion from the point w = 1, a = 0, x = 0 ")


def test_a_claim_not_below_zero_does_not_keep_a_cut_above_zero() -> None:
    """x + 1 >= 0 holds at x = -1, where the cut x + 1 > 0 ends a motion: keeping it does not keep
    the motion from being cut."""
    keeps = "never_falls=[x - c >= 0, c - x >= 0, c >= 0, x + 1 >= 0],"
    assert problem(CUT.replace("KEEPS", keeps)) == (
        "how long it goes on does not keep each claim of what holds at every moment"
    )


def test_a_point_gives_a_whole_unknown_a_whole_value() -> None:
    from totum.certificates.motion_questions import _point

    asked = Statement("goes", [certificates.Atom("whole", "n")], [], [], [], [], [], {}, {0})
    with pytest.raises(certificates.Refused) as refused:
        _point(asked, [[0, "1/2"]])
    assert str(refused.value) == "the point gives a whole unknown a value that is not whole"
