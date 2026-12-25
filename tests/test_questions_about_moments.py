"""Questions about a motion whose ways speak of moments (ADRs 130, 132, 133).

What a question asks may say what is so at moments one after another, at the first moment of
something, or at the moments of `when`, for each of a number, and may assume that a moment comes
(`sure`). Each other side of such a way is proved, and checked again by the second checker, with
the words that it prints. Each refusal is made by the prover, and by the second checker of a file
that was written and then changed, with the helpers of `test_questions_about_motions.py`.
"""

import copy
import shutil
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from test_bounded_work import checked_alone
from test_questions_about_motions import Data, forged, number_of, problem, said, written

from totum import certificates
from totum.certificates.statements import Ending, Moment, Says, Statement

# The examples are proved once, in one process, for all the tests that change them.
pytestmark = pytest.mark.xdist_group("questions_about_motions")


# --- Moments one after another, each of their rows (ADR 130). ---

CHAINS = """
x, w, c, h = unknown("x"), unknown("w"), unknown("c"), unknown("h")
moving = [(x, w), (c, 1)]
later = ending(
    "it is fast at two",
    says(first=x - 1 >= 0, once=[x - 1 == 0], then=[moment(first=x - 2 >= 0, once=[w - 2 >= 0])]),
)
last = ending("it stays below two", says(first=x - 1 >= 0, once=[x - 1 == 0], always=[2 - x >= 0]))
waited = ending(
    "it gets fast later",
    says(first=x - 1 >= 0, once=[x - 1 == 0], then=[moment(once=[w - 2 >= 0])]),
)
after = ending("it is fast past one", says(first=x - 1 >= 0, after=True, once=[w - 2 >= 0]))
comes = ending("it gets to one", says(first=x - 1 >= 0, comes=True, once=[x - 1 == 0]))

later_fails = [fails("first", moment=1, claim=0)]
last_fails = [fails("moment", claim=0)]
waited_fails = [fails("never", moment=1, claim=0)]
after_fails = [fails("first", moment=0, claim=0, deadline=2)]
comes_fails = [fails("never", moment=0)]
later_side = other_side([later], later_fails, clock=c)
last_side = other_side([last], last_fails, clock=c)
waited_side = other_side([waited], waited_fails, clock=c)
after_side = other_side([after], after_fails, clock=c)
comes_side = other_side([comes], comes_fails, clock=c)


@theorem
def it_gets_to_one():
    with given(w == 1):
        return hits(x - 1, moving, rising_by=1)


@theorem
def it_gets_to_two():
    with given(w == 1):
        return hits(x - 2, moving, rising_by=1)


@theorem
def it_gets_past_two():
    with given(w == 1):
        return hits(x - 5 / 2, moving, rising_by=1)


@theorem
def it_gets_past_one_by_two():
    with given(w == 1):
        return hits(x - 3 / 2, moving, rising_by=1, clock=c, deadline=2)


@theorem
def it_stays_put():
    with given(w == 0):
        return lasts(moving, always=[], never_falls=[x >= 0, -x >= 0])


@theorem
def it_goes_on():
    with given(w == 1, h > 0):
        return lasts_for(
            h, moving, clock=c, box=[(x, 0, h)], at_end=[c >= h],
            never_falls=[x - c >= 0, c - x >= 0, c >= 0],
        )


@theorem
def it_goes_on_until_two():
    with given(w == 1):
        return lasts_for(
            2, moving, clock=c, box=[(x, 0, 2)], at_end=[c >= 2],
            never_falls=[x - c >= 0, c - x >= 0, c >= 0],
        )


@theorem
def it_stays_on():
    with given(w == 0, h > 0):
        return lasts_for(
            h, moving, clock=c, box=[(x, 0, 0)], at_end=[c >= h],
            never_falls=[x >= 0, -x >= 0, c >= 0],
        )


@theorem
def slow_at_two():
    with given(w == 1):
        return goes(moving, [x == 0, c == 0], [later_side],
                    by=answers(later_side, [[it_gets_to_one], [it_gets_to_two], []]))


@theorem
def past_two():
    with given(w == 1):
        return goes(moving, [x == 0, c == 0], [last_side],
                    by=answers(last_side, [[it_gets_to_one], [it_gets_past_two], []]))


@theorem
def never_fast():
    with given(w == 1):
        return goes(moving, [x == 0, c == 0], [waited_side],
                    by=answers(waited_side, [[[it_gets_to_one], []]]))


@theorem
def slow_past_one():
    with given(w == 1):
        return goes(moving, [x == 0, c == 0], [after_side],
                    by=answers(after_side, [[it_gets_past_one_by_two], [[], []]]))


@theorem
def never_at_one():
    with given(w == 0):
        return goes(moving, [x == 0, c == 0], [comes_side], by=answers(comes_side, [it_stays_put]))


@theorem
def not_fast_at_two():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [later], by=by),
            no=fails_at(
                [(w, 1), (x, 0)], clock=c, fails=later_fails,
                shown_by=slow_at_two, lasting=it_goes_on,
            ),
        )


@theorem
def not_below_two():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [last], by=by),
            no=fails_at(
                [(w, 1), (x, 0)], clock=c, fails=last_fails,
                shown_by=past_two, lasting=it_goes_on,
            ),
        )


@theorem
def not_fast_later():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [waited], by=by),
            no=fails_at(
                [(w, 1), (x, 0)], clock=c, fails=waited_fails,
                shown_by=never_fast, lasting=it_goes_on,
            ),
        )


@theorem
def not_fast_past_one():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [after], by=by),
            no=fails_at(
                [(w, 1), (x, 0)], clock=c, fails=after_fails,
                shown_by=slow_past_one, lasting=it_goes_on_until_two,
            ),
        )


@theorem
def not_at_one():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [comes], by=by),
            no=fails_at(
                [(w, 0), (x, 0)], clock=c, fails=comes_fails,
                shown_by=never_at_one, lasting=it_stays_on,
            ),
        )


@theorem
def fast_at_two_when_fast():
    with given(w >= 2):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [later], by=by),
            yes=answers(later, [[], [], []]),
        )
"""


@pytest.fixture(scope="module")
def chains() -> Data:
    return written(CHAINS)


_NO_FROM = "answer: no, as the motion from the point "


@pytest.mark.parametrize(
    "name",
    ["not_fast_at_two", "not_below_two", "not_fast_later", "not_fast_past_one", "not_at_one"],
)
def test_each_row_of_moments_one_after_another_is_shown(chains: Data, name: str) -> None:
    assert said(chains)[name][-1].startswith(_NO_FROM)


def test_a_question_of_moments_one_after_another_is_answered_yes(chains: Data) -> None:
    lines = said(chains)["fast_at_two_when_fast"]
    assert lines[-3:] == [
        "if at some moment, at the start or later, x - 1 >= 0, then at the first such moment: "
        "x - 1 == 0",
        "then, if at some moment, at that one or later, x - 2 >= 0, then at the first such "
        "moment: w - 2 >= 0",
        "answer: yes, all of it is so",
    ]


def _moment_of(statement: Data, number: int) -> Data:
    found: Data = statement["asked"]["ways"][0]["says"][0]["moments"][number]
    return found


def _flip_after(statement: Data) -> None:
    _moment_of(statement, 1)["after"] = True


def _other_goal(statement: Data) -> None:
    _moment_of(statement, 0)["goal"][0][0] = ">="


def test_a_forged_yes_of_moments_one_after_another_is_refused(chains: Data) -> None:
    """The side yes is a chain of first moments, each from the one before: one after another
    in what is asked, or with another claim at a moment, is another way."""
    for change in (_flip_after, _other_goal):
        assert forged(chains, "fast_at_two_when_fast", change) == (
            "fast_at_two_when_fast: a side yes says another thing: it goes other ways"
        )


@pytest.mark.parametrize(
    "name",
    ["not_fast_at_two", "not_below_two", "not_fast_later", "not_fast_past_one", "not_at_one"],
)
def test_a_forged_yes_that_names_the_motion_from_the_point_is_refused(
    chains: Data, name: str
) -> None:
    def yes(statement: Data) -> None:
        statement["answer"] = {"side": "yes", "statement": statement["answer"]["statement"]}

    assert forged(chains, name, yes) == f"{name}: a side yes says another thing: it moves otherwise"


def _entry(word: str, value: Any) -> Callable[[Data], None]:
    def change(statement: Data) -> None:
        if value is None:
            del statement["answer"]["fails"][0][word]
        else:
            statement["answer"]["fails"][0][word] = value

    return change


def _waited_first(statement: Data) -> None:
    """The first moment, a first moment no longer: some moment that a link waits for."""
    del _moment_of(statement, 0)["first"]


def _never_at_the_first(statement: Data) -> None:
    """`never` at a first moment that does not say that it comes."""
    statement["answer"]["fails"][0] = {"part": 0, "form": "never", "moment": 0}


def _start_on_the_level(statement: Data) -> None:
    """What is asked starts on the level of its first moment after the start, and rises."""
    asked = statement["asked"]
    asked["start"] = [["==", [["1", [[0, 1]]], ["-1", []]]]]
    asked["construction"] = [one for one in asked["construction"] if one[0] != "start"]
    asked["construction"].append(["start", 0, [["normalized", asked["start"][0][1]]]])
    statement["answer"]["point"] = [
        [n, "1" if n == 0 else v] for n, v in statement["answer"]["point"]
    ]


_OTHER_WAY = "the motion from the point goes another way than the other side of the question"


@pytest.mark.parametrize(
    ("name", "change", "message"),
    [
        ("not_fast_at_two", _entry("moment", 0), _OTHER_WAY),
        ("not_fast_at_two", _waited_first, None),
        (
            "not_below_two",
            _entry("moment", 0),
            "a first moment fails as `first`, or as `never` if it comes",
        ),
        (
            "not_fast_later",
            _entry("form", "never_when"),
            "`never_when` after moments one after another has no other side yet: nothing says "
            "what is so at the moments of `when` after them",
        ),
        ("not_fast_later", _waited_first, None),
        (
            "not_fast_past_one",
            _start_on_the_level,
            "at the point, the formula of a first moment after the start is not below zero, nor "
            "zero and falling: there may be no first such moment",
        ),
        ("not_fast_past_one", _entry("deadline", [["3", []]]), _OTHER_WAY),
        (
            "not_fast_at_two",
            _never_at_the_first,
            "only a moment that comes, and not one after another, fails as `never`",
        ),
        ("not_at_one", _entry("claim", 0), "the `never` of a moment that comes fails no claim"),
    ],
)
def test_a_forged_no_of_moments_one_after_another_is_refused(
    chains: Data, name: str, change: Callable[[Data], None], message: str | None
) -> None:
    """With no message: the moment before the failing one is some moment that a link waits for,
    and the other side would fail only the one that its link chose."""
    from totum.certificates.motion_questions import _IN_TURN

    assert forged(chains, name, change) == f"{name}: {message or _IN_TURN}"


# --- A hostile file, checked by the checker's folder alone, in a process of its own. ------------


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


def test_a_question_of_moments_one_after_another_is_refused_within_its_allowance(
    alone: Path, chains: Data
) -> None:
    """Sixteen first moments, each with thirty claims of twenty terms, in 250 KB: the other side
    copies each moment before the failing one, and is compared with the way of the motion from
    the point by its keys, each charged. Measured: 0.27 s and 45 MB."""
    data = copy.deepcopy(chains)
    question = data["statements"][number_of(data, "not_fast_at_two")]
    heavy = [[">=", [[str(k + 1), [[0, k + 1], [1, 1]]] for k in range(20)]] for _ in range(30)]
    level = [["1", [[0, 1]]], ["-1", []]]
    question["asked"]["ways"][0]["says"][0]["moments"] = [
        {"goal": heavy, "first": [">=", level]} for _ in range(16)
    ]
    question["answer"]["fails"][0]["moment"] = 15
    problems, _, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert problems == [f"not_fast_at_two: {_OTHER_WAY}"]


# --- A first moment of g == 0 that the motion from the point is past already. ---

ABOVE = """
x, w, a, c, h = unknown("x"), unknown("w"), unknown("a"), unknown("c"), unknown("h")
moving = [(x, w), (c, 1)]
slow = ending("it is fast when it is at one", says(WAY))
failing = [fails("first", FAILS)]
side = other_side([slow], failing, clock=c)


@theorem
def the_other_side_stated():
    with stated("the motion from the point goes the other side"):
        with given(w == 1, a == 2):
            return goes(moving, [x == 2, c == 0], [side])


@theorem
def it_goes_on():
    with given(w == 1, a == 2, h > 0):
        return lasts_for(
            h, moving, clock=c, box=[(x, 2, 2 + h)], at_end=[c >= h],
            never_falls=[x - 2 - c >= 0, 2 + c - x >= 0, c >= 0],
        )


@theorem
def it_goes_on_a_while():
    with given(w == 1, a == 2):
        return lasts_for(
            1, moving, clock=c, box=[(x, 2, 3)], at_end=[c >= 1],
            never_falls=[x - 2 - c >= 0, 2 + c - x >= 0, c >= 0],
        )


@theorem
def not_fast_at_one():
    with given(a - 2 >= 0, w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == a], [slow], by=by),
            no=fails_at(
                [(w, 1), (a, 2), (x, 2)], clock=c, fails=failing,
                shown_by=the_other_side_stated, lasting=LASTING,
            ),
        )
"""

_ALONE_FIRST = ("first=x - 1 == 0, once=[w - 2 >= 0]", "claim=0", "it_goes_on")
_IN_A_CHAIN = (
    "first=x - 1 == 0, once=[w - 2 >= 0], then=[moment(first=x - 2 >= 0, once=[w - 3 >= 0])]",
    "moment=0, claim=0, deadline=0",
    "it_goes_on_a_while",
)
_ABOVE_THE_LEVEL = (
    "at the point, the formula of a first moment with == is above zero: the motion may never "
    "come back to it"
)


def _above(way: str, failing: str, lasting: str) -> str:
    return ABOVE.replace("WAY", way).replace("FAILS", failing).replace("LASTING", lasting)


@pytest.mark.parametrize("parts", [_ALONE_FIRST, _IN_A_CHAIN])
def test_a_first_moment_of_equality_is_below_its_level_at_the_point(
    parts: tuple[str, str, str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """x = 2 + t never comes back to x == 1, so what is asked holds of every motion from a >= 2,
    and the stated way of the motion from the point says nothing of the first moment at which
    x == 1. Only a proof of it would ask x <= 1 at the start: so the point is asked it."""
    program = _above(*parts)
    assert problem(program) == _ABOVE_THE_LEVEL
    monkeypatch.setattr("totum.motions.questions._as_the_checker_says", lambda question: None)
    data = written(program)
    monkeypatch.undo()
    assert certificates.check(data).problems == [f"not_fast_at_one: {_ABOVE_THE_LEVEL}"]


# --- The prover refuses a chain that has no other side in the checker's words. ---

SHAPES = """
x, w, c, h = unknown("x"), unknown("w"), unknown("c"), unknown("h")
moving = [(x, w), (c, 1)]
asked_way = ending("the way", WAY)
failing = [FAILS]
side = other_side([asked_way], failing, clock=c)
"""

_A_FIRST_BY = "says(once=[x - 1 >= 0], by=(c, 2), then=[moment(first=x - 3 >= 0, once=[w >= 3])])"
_A_WAITED_FIRST = (
    "says(first=x - 1 >= 0, once=[x - 1 == 0], "
    "then=[moment(once=[w - 2 >= 0]), moment(first=x - 3 >= 0, once=[w - 3 >= 0])])"
)
_EQUAL_FIRST = (
    "says(first=x - 1 == 0, once=[w - 1 >= 0], then=[moment(first=x - 3 >= 0, once=[w >= 3])])"
)
_EQUAL_LATER = (
    "says(first=x - 1 >= 0, once=[w - 1 >= 0], then=[moment(first=x - 3 == 0, once=[w >= 3])])"
)


@pytest.mark.parametrize(
    ("way", "failing", "message"),
    [
        (_A_FIRST_BY, 'fails("first", moment=1, claim=0)', "_FIRST_BY_OR_UP_TO"),
        (_A_WAITED_FIRST, 'fails("first", moment=2, claim=0)', "_IN_TURN"),
        (_A_WAITED_FIRST, 'fails("never", moment=2, claim=0)', "_IN_TURN"),
        (_EQUAL_FIRST, 'fails("first", moment=1, claim=0)', "_EQUAL_COMES"),
        (_EQUAL_LATER, 'fails("first", moment=1, claim=0)', "_EQUAL_COMES"),
        (_EQUAL_LATER, 'fails("first", moment=2, claim=0)', "_NO_MOMENT"),
    ],
)
def test_the_prover_refuses_a_chain_with_no_other_side_in_the_checker_words(
    way: str, failing: str, message: str
) -> None:
    from totum.certificates import motion_questions

    program = SHAPES.replace("WAY", way).replace("FAILS", failing)
    assert problem(program) == getattr(motion_questions, message)


_THERE_ONLY = "a field of a failing part is there only when it says something"


@pytest.mark.parametrize(
    ("name", "word", "value"),
    [("not_below_two", "moment", None), ("not_fast_at_two", "each", [])],
)
def test_a_failing_part_has_one_form_in_a_file(
    chains: Data, name: str, word: str, value: Any
) -> None:
    """A field that says nothing is left out, as the prover writes it: `moment` of null would be
    what is so from the last moment on, as no `moment` is, and `each` of none is no `each`."""
    assert forged(chains, name, _entry(word, value) if value is not None else _null(word)) == (
        f"{name}: {_THERE_ONLY}"
    )


def _null(word: str) -> Callable[[Data], None]:
    def change(statement: Data) -> None:
        statement["answer"]["fails"][0][word] = None

    return change


@pytest.mark.parametrize("in_a_chain", [False, True])
def test_never_when_takes_no_number_that_a_motion_defines_in_the_rest(in_a_chain: bool) -> None:
    """The rest of what comes is the `when` of the other side, which takes no such number, by
    its own part or as the first moment of a chain."""
    from totum.certificates.atoms import Follow
    from totum.certificates.motion_questions import _failing

    x: certificates.Polynomial = {((0, 1),): Fraction(1)}
    defined: certificates.Polynomial = {((2, 1),): Fraction(1)}
    atoms = [
        certificates.Atom("unknown", "x"),
        certificates.Atom("unknown", "c"),
        certificates.Atom("follow", "d.x", follow=Follow(0, 0), members=(x,)),
    ]
    goal = [(">", x), (">", defined)]
    if in_a_chain:
        later = Moment([(">=", x)], (">=", x))
        part = Says(set(), [], [], moments=[Moment(goal), later])
    else:
        part = Says(set(), goal, [])
    asked = Statement("goes", atoms, [], [], [], [], [], {0: {(): Fraction(1)}}, set())
    entry = {"part": 0, "form": "never_when", "claim": 0, **({"moment": 0} if in_a_chain else {})}
    with pytest.raises(certificates.Refused) as refused:
        _failing(asked, atoms, 1, None, Ending("e", set(), [part]), set(), entry, [])
    assert str(refused.value) == (
        "`never_when` takes no number that a motion defines in the rest of what comes, as `when` "
        "takes none"
    )


@pytest.mark.parametrize("in_a_chain", [False, True])
def test_a_first_moment_that_fails_is_of_a_formula_with_a_value_at_every_moment(
    in_a_chain: bool,
) -> None:
    """With g = 1 / (x - 1) and x = t, g >= 0 holds from t = 1 on, but not at t = 1, where g has
    no value: there is no first such moment. A stated way of the motion from the point that says
    g >= 0 comes, and what is so at its first moment, would be true, and so would what is asked.
    Only a proof that g has a value at every moment would refuse it, so the other side takes a
    polynomial of unknowns alone."""
    from totum.certificates.motion_questions import _FIRST_WITH_A_VALUE, _failing

    x: certificates.Polynomial = {((0, 1),): Fraction(1)}
    over: certificates.Polynomial = {((2, 1),): Fraction(1)}
    atoms = [
        certificates.Atom("unknown", "x"),
        certificates.Atom("unknown", "c"),
        certificates.Atom("inverse", of={((0, 1),): Fraction(1), (): Fraction(-1)}),
    ]
    goal = [(">", x)]
    if in_a_chain:
        later = Moment([(">=", x)], (">=", x))
        part = Says(set(), [], [], moments=[Moment(goal, (">=", over)), later])
    else:
        part = Says(set(), goal, [], first=(">=", over))
    asked = Statement("goes", atoms, [], [], [], [], [], {0: {(): Fraction(1)}}, set())
    entry = {"part": 0, "form": "first", "claim": 0, **({"moment": 0} if in_a_chain else {})}
    with pytest.raises(certificates.Refused) as refused:
        _failing(asked, atoms, 1, None, Ending("e", set(), [part]), set(), entry, [])
    assert str(refused.value) == _FIRST_WITH_A_VALUE


# --- A formula of `each` that takes away a division of what is asked. ---

TAKEN_AWAY = """
x, w, c, h, T = unknown("x"), unknown("w"), unknown("c"), unknown("h"), unknown("T")
moving = [(x, w), (c, 1)]
odd = ending("it is fast when it gets there", WAY)
failing = [FAILS]
side = other_side([odd], failing, clock=c)


@theorem
def the_other_side():
    with stated("the motion from the point goes the other side"):
        with given(w == 1):
            return goes(moving, [x == 0, c == 0], [side])


@theorem
def it_goes_on():
    with given(w == 1, h > 0):
        return lasts_for(
            h, moving, clock=c, box=[(x, 0, h)], at_end=[c >= h],
            never_falls=[x - c >= 0, c - x >= 0, c >= 0],
        )


@theorem
def not_fast():
    with given(w >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [odd], by=by),
            no=fails_at(
                [(w, 1), (x, 0)], clock=c, fails=failing,
                shown_by=the_other_side, lasting=it_goes_on,
            ),
        )
"""

_AT_FIRST = (
    "says(first=x - 2 + T**2 * x >= 0, once=[w - 2 - T**2 >= 0], for_each=[T])",
    'fails("first", claim=0, each=[(T, 0)])',
)
_COPIED = (
    "says(first=x - 2 + T**2 * x >= 0, once=[w - 1 + T**2 >= 0], "
    "then=[moment(first=x - 3 >= 0, once=[w - 2 - T**2 >= 0])], for_each=[T])",
    'fails("first", moment=1, claim=0, each=[(T, 0)])',
)
_IN_WHEN = (
    "says(so=[w - 2 - T**2 >= 0], when=[x - 2 + T**2 * x == 0], for_each=[T])",
    'fails("moment", claim=0, each=[(T, 0)])',
)


def _first_of(part: Data) -> list[Any]:
    found: list[Any] = part["first"]
    return found


def _first_of_the_first(part: Data) -> list[Any]:
    found: list[Any] = part["moments"][0]["first"]
    return found


def _first_when(part: Data) -> list[Any]:
    found: list[Any] = part["when"][0]
    return found


@pytest.mark.parametrize(
    ("parts", "where", "kind", "message"),
    [
        (_AT_FIRST, _first_of, "inverse", "_FIRST_WITH_A_VALUE"),
        (_AT_FIRST, _first_of, "log", "_FIRST_WITH_A_VALUE"),
        (_COPIED, _first_of_the_first, "inverse", "_TAKEN_AWAY"),
        (_IN_WHEN, _first_when, "inverse", "_TAKEN_AWAY"),
    ],
)
def test_a_formula_of_each_takes_away_no_atom_of_what_is_asked(
    parts: tuple[str, str], where: Callable[[Data], list[Any]], kind: str, message: str
) -> None:
    """The prover writes x - 2 + T^2 x; the file is changed so that T^2 x is T^2 / (x - 2), or
    T^2 log(x - 2). Then what is asked has no value at x = 2 for any T, and no first moment, or no
    moment of `when`, so the way says nothing and the question holds. With T := 0 the other side
    would be x - 2, which has a value there: so a formula that takes away an atom is refused. A
    first moment of the other side's own is asked first to be of a polynomial, as it is asked."""
    from totum.certificates import motion_questions

    way, failing = parts
    data = written(TAKEN_AWAY.replace("WAY", way).replace("FAILS", failing))
    question = data["statements"][number_of(data, "not_fast")]
    names = [atom.get("name") for atom in question["atoms"]]
    x, t = names.index("x"), names.index("T")
    question["atoms"].append({kind: [["1", [[x, 1]]], ["-2", []]]})
    made = len(question["atoms"]) - 1
    claim = where(question["asked"]["ways"][0]["says"][0])
    claim[1] = [
        [number, [[t, 2], [made, 1]]]
        if sorted(monomial) == [[x, 1], [t, 2]]
        else [number, monomial]
        for number, monomial in claim[1]
    ]
    assert certificates.check(data).problems == [f"not_fast: {getattr(motion_questions, message)}"]


def test_a_formula_of_each_that_cancels_a_term_is_refused() -> None:
    """With the way's numbers put in, a claim keeps each atom that may have no value: 1 / x + T / x
    with T := -1 would be 0, which has a value at x = 0, where the asked claim has none."""
    from totum.certificates.motion_questions import _TAKEN_AWAY, _failing

    cancels: certificates.Polynomial = {((3, 1),): Fraction(1), ((2, 1), (3, 1)): Fraction(1)}
    atoms = [certificates.Atom("unknown", name) for name in ("x", "c", "T")]
    atoms.append(certificates.Atom("inverse", of={((0, 1),): Fraction(1)}))
    part = Says({2}, [], [(">=", cancels)])
    asked = Statement("goes", atoms, [], [], [], [], [], {0: {(): Fraction(1)}}, set())
    entry = {"part": 0, "form": "moment", "claim": 0, "each": [[2, [["-1", []]]]]}
    with pytest.raises(certificates.Refused) as refused:
        _failing(asked, atoms, 1, None, Ending("e", set(), [part]), set(), entry, [])
    assert str(refused.value) == _TAKEN_AWAY


# --- A formula of `each` may take away what has a value everywhere. ---

BEHIND_A_MARK = """
x, w, a, c, N = unknown("x"), unknown("w"), unknown("a"), unknown("c"), unknown("N")
behind = ending("it stays behind a mark", says(always=[1 + N * a - x >= 0], for_each=[N]))
failing = [fails("moment", claim=0, deadline=2, each=[(N, 0)])]
crossed = other_side([behind], failing, clock=c)


@theorem
def it_gets_past_one_and_a_half():
    with given(w == 1):
        return hits(x - 3 / 2, [(x, w), (c, 1)], rising_by=1, clock=c, deadline=2)


@theorem
def it_crosses():
    with given(w == 1, a == 0):
        return goes(
            [(x, w), (c, 1)], [x == 0, c == 0], [crossed],
            by=answers(crossed, [it_gets_past_one_and_a_half]),
        )


@theorem
def it_goes_on_until_two():
    with given(w == 1, a == 0):
        return lasts_for(
            2, [(x, w), (c, 1)], clock=c, box=[(x, 0, 2)], at_end=[c >= 2],
            never_falls=[x - c >= 0, c - x >= 0, c >= 0],
        )


@theorem
def the_question():
    with given(1 - a >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [behind], by=by),
            no=fails_at(
                [(w, 1), (a, 0), (x, 0)], clock=c, fails=failing,
                shown_by=it_crosses, lasting=it_goes_on_until_two,
            ),
        )
"""

PAST_A_MARK = """
x, w, a, c, h, N, T = (unknown(n) for n in ("x", "w", "a", "c", "h", "N", "T"))
moving = [(x, w), (c, 1)]
gets = ending("it gets past a mark", WAY)
failing = [FAILS]
held = other_side([gets], failing, clock=c)


@theorem
def it_stays_put():
    with given(w == 0, a == 0):
        return lasts(moving, always=[], never_falls=[x >= 0, -x >= 0])


@theorem
def the_clock_gets_past_each_time():
    return happens(c - T > 0, moving, counts_down=T + 1 - c, by=1)


@theorem
def it_goes_on_for_ever():
    with given(w == 0, a == 0, h > 0):
        return lasts_for(
            h, moving, clock=c, box=[(x, 0, 0)], at_end=[c >= h],
            never_falls=[x >= 0, -x >= 0, c >= 0],
        )


@theorem
def it_is_held():
    with given(w == 0, a == 0):
        return goes(moving, [x == 0, c == 0], [held], by=answers(held, PROOFS))


@theorem
def the_question():
    with given(w >= 0, a >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == 0], [gets], by=by),
            no=fails_at(
                [(w, 0), (a, 0), (x, 0)], clock=c, fails=failing,
                shown_by=it_is_held, lasting=it_goes_on_for_ever,
            ),
        )
"""

_FOR_GOOD = "says(once=[x - N * a > 0], always=[x - N * a > 0], for_each=[N])"


@pytest.mark.parametrize(
    ("way", "failing", "proofs"),
    [
        (
            "says(once=[x - 1 - N * a > 0], for_each=[N])",
            'fails("never", claim=0, each=[(N, 0)])',
            "[it_stays_put]",
        ),
        (
            _FOR_GOOD,
            'fails("again", claim=0, each=[(N, 0)], after=T)',
            "[it_stays_put, the_clock_gets_past_each_time]",
        ),
        (_FOR_GOOD, 'fails("then_never", claim=0, then=0, each=[(N, 0)])', "[it_stays_put]"),
    ],
)
def test_a_formula_of_each_may_take_away_what_has_a_value_everywhere(
    way: str, failing: str, proofs: str
) -> None:
    """With N := 0 the fixed number a is taken away: it has a value everywhere, as plain unknowns
    do, so the claim of the other side has a value exactly where the asked one has."""
    program = PAST_A_MARK.replace("WAY", way).replace("FAILS", failing).replace("PROOFS", proofs)
    assert said(written(program))["the_question"][-1].startswith(_NO_FROM)


def test_a_moment_on_always_may_take_away_what_has_a_value_everywhere() -> None:
    assert said(written(BEHIND_A_MARK))["the_question"][-1].startswith(_NO_FROM)


def test_an_atom_that_holds_a_number_of_each_is_not_taken_away_with_it() -> None:
    """T^2 / (x - 2 - T), with T := 0: the atom holds T, which cannot be put in for there, and it
    may have no value, so it is kept, and the claim refused."""
    from totum.certificates.motion_questions import _TAKEN_AWAY

    way, failing = _IN_WHEN
    data = written(TAKEN_AWAY.replace("WAY", way).replace("FAILS", failing))
    question = data["statements"][number_of(data, "not_fast")]
    names = [atom.get("name") for atom in question["atoms"]]
    x, t = names.index("x"), names.index("T")
    question["atoms"].append({"inverse": [["1", [[x, 1]]], ["-2", []], ["-1", [[t, 1]]]]})
    made = len(question["atoms"]) - 1
    claim = question["asked"]["ways"][0]["says"][0]["when"][0]
    claim[1] = [
        [number, [[t, 2], [made, 1]]]
        if sorted(monomial) == [[x, 1], [t, 2]]
        else [number, monomial]
        for number, monomial in claim[1]
    ]
    assert certificates.check(data).problems == [f"not_fast: {_TAKEN_AWAY}"]


# --- What is asked assumes that a moment comes (`sure`). ---

SURE = """
x, w, t, c, h = unknown("x"), unknown("w"), unknown("t"), unknown("c"), unknown("h")
moving = [(x, w), (t, 1), (c, 1)]
there = says(once=[t - 1 >= 0], sure=True)
behind = ending("it stays behind the mark", says(always=[1 - x >= 0]))
failing = [fails("moment", claim=0, deadline=2)]
crossed = other_side([behind], failing, clock=c, assuming=[there], sure=SURE_E)


@theorem
def it_gets_to_one():
    return hits(t - 1, moving, rising_by=1, clock=c, deadline=2)


@theorem
def it_gets_past_one_and_a_half():
    with given(w == 1):
        return hits(x - 3 / 2, moving, rising_by=1, clock=c, deadline=2)


@theorem
def it_crosses():
    with given(w == 1):
        return goes(
            moving, [x == 0, t == 0, c == 0], [crossed],
            by=answers(crossed, [[it_gets_to_one], [it_gets_past_one_and_a_half]]),
        )


@theorem
def it_goes_on_until_two():
    with given(w == 1):
        return lasts_for(
            2, moving, clock=c, box=[(x, 0, 2), (t, 0, 2)], at_end=[c >= 2],
            never_falls=[x - c >= 0, c - x >= 0, t - c >= 0, c - t >= 0, c >= 0],
        )


@theorem
def a_puck_that_gets_to_one_crosses():
    with given(w >= 0):
        return whether(
            lambda by: goes(
                [(x, w), (t, 1)], [x == 0, t == 0], [behind], assuming=[there], by=by
            ),
            no=fails_at(
                [(w, 1), (x, 0), (t, 0)], clock=c, fails=failing, sure=SURE_E,
                shown_by=it_crosses, lasting=it_goes_on_until_two,
            ),
        )
"""


def test_a_moment_that_is_assumed_to_come_comes_by_a_deadline() -> None:
    """The motion from the point gets to t = 1 by c = 2, and goes on past it, so it meets what is
    assumed, `sure` and all."""
    lines = said(written(SURE.replace("SURE_E", "[(0, 0, 2)]")))["a_puck_that_gets_to_one_crosses"]
    assert lines[-1].startswith(_NO_FROM)


def test_a_moment_assumed_to_come_with_no_deadline_needs_a_motion_for_ever() -> None:
    """With `sure` dropped and no deadline, the other side's assumption is "t >= 1 comes, unless
    the motion ends first", which a motion that ends after c = 2 and before t = 1 would meet, and
    the `sure` one not: so it needs a motion that goes on for ever."""
    program = SURE.replace("SURE_E", "()").replace(
        "return hits(t - 1, moving, rising_by=1, clock=c, deadline=2)",
        "return hits(t - 1, moving, rising_by=1)",
    )
    assert problem(program) == (
        "the other side needs a motion that goes on for ever: show how long it goes on with a "
        "time of its own, given above zero"
    )


def test_a_moment_assumed_to_come_after_the_horizon_is_refused() -> None:
    """A deadline of 3 for t = 1, with a motion shown to go on only to 2: the motion may end
    before the moment, and the assumption not. The failing part keeps its deadline of 2, so only
    the copy of what is assumed is past the horizon."""
    program = SURE.replace("SURE_E", "[(0, 0, 3)]").replace(
        "return hits(t - 1, moving, rising_by=1, clock=c, deadline=2)",
        "return hits(t - 1, moving, rising_by=1, clock=c, deadline=3)",
    )
    assert problem(program) == "a deadline is after the time that the motion goes on for"


TRUE_BUT_ANSWERED_NO = """
x, t, c, a = unknown("x"), unknown("t"), unknown("c"), unknown("a")
moving = [(x, 1), (t, 1), (c, 1)]
there = says(once=[t - 5 >= 0], sure=True)
early = ending("it is early", says(always=[1 / 4 - t >= 0]))
failing = [fails("moment", claim=0, deadline=1 / 2)]
gone = other_side([early], failing, clock=c, assuming=[there], sure=[(0, 0, 6)])


@theorem
def it_gets_to_five():
    return hits(t - 5, moving, rising_by=1, clock=c, deadline=6)


@theorem
def it_gets_past_a_third():
    return hits(t - 1 / 3, moving, rising_by=1, clock=c, deadline=1 / 2)


@theorem
def it_is_late():
    with given(a == 0):
        return goes(
            moving, [x == 0, t == 0, c == 0], [gone], throughout=[1 - x > 0],
            by=answers(gone, [[it_gets_to_five], [it_gets_past_a_third]]),
        )


@theorem
def it_goes_on_to_a_half():
    with given(a == 0):
        return lasts_for(
            1 / 2, moving, clock=c, box=[(x, 0, 1), (t, 0, 1)], at_end=[c >= 1 / 2],
            always=[1 - x > 0],
            never_falls=[x - c >= 0, c - x >= 0, t - c >= 0, c - t >= 0, c >= 0],
        )


@theorem
def is_it_early():
    with given(a >= 0):
        return whether(
            lambda by: goes(
                [(x, 1), (t, 1)], [x == a, t == 0], [early], throughout=[1 - x > 0],
                assuming=[there], by=by,
            ),
            no=fails_at(
                [(a, 0), (x, 0), (t, 0)], clock=c, fails=failing, sure=[(0, 0, 6)],
                shown_by=it_is_late, lasting=it_goes_on_to_a_half,
            ),
        )
"""


def test_a_true_question_is_not_answered_no_by_a_moment_assumed_past_the_horizon() -> None:
    """Each motion ends before t = 1, where 1 - x > 0 fails, so none gets to t >= 5, which is
    assumed to come: the way is said of no motion, and the question is true. The answer no copies
    the assumption by a deadline of 6, which `hits` shows of a motion that is gone by then; the
    horizon is 1/2, so the copy says nothing of the motion from the point, and is refused."""
    assert problem(TRUE_BUT_ANSWERED_NO) == (
        "a deadline is after the time that the motion goes on for"
    )


@pytest.fixture(scope="module")
def sure_by_two() -> Data:
    return written(SURE.replace("SURE_E", "[(0, 0, 2)]"))


def _sure_entries(change: Callable[[list[Data]], None]) -> Callable[[Data], None]:
    def changed(statement: Data) -> None:
        change(statement["answer"]["sure"])

    return changed


def _not_sure(statement: Data) -> None:
    del statement["asked"]["assuming"][0]["says"][0]["sure"]


def _written_false(where: str) -> Callable[[Data], None]:
    def changed(statement: Data) -> None:
        statement["asked"][where][0]["says"][0]["sure"] = False

    return changed


def _no_entries(value: object) -> Callable[[Data], None]:
    def changed(statement: Data) -> None:
        statement["answer"]["sure"] = value

    return changed


_ANSWER_THERE_ONLY = "a field of an answer is there only when it says something"


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (_not_sure, "a deadline is for a moment that is assumed to come"),
        (
            _sure_entries(lambda found: found.append(dict(found[0]))),
            "a moment that is assumed to come takes one deadline",
        ),
        (
            _sure_entries(lambda found: found[0].__setitem__("deadline", [])),
            "a deadline of a moment that is assumed to come is above zero at the point",
        ),
        (_no_entries([]), _ANSWER_THERE_ONLY),
        (_no_entries(None), _ANSWER_THERE_ONLY),
        (_written_false("assuming"), "a field of an ending is there only when it is so"),
        (_written_false("ways"), "a field of an ending is there only when it is so"),
        (
            _sure_entries(lambda found: found[0].__setitem__("part", 1)),
            "there is no such assumption",
        ),
        (
            # F shows the way with a deadline of 2, so the way with 3 is not the one it shows.
            _sure_entries(lambda found: found[0].__setitem__("deadline", [["3", []]])),
            "the motion from the point goes another way than the other side of the question",
        ),
    ],
)
def test_a_forged_deadline_of_a_moment_assumed_to_come_is_refused(
    sure_by_two: Data, change: Callable[[Data], None], message: str
) -> None:
    name = "a_puck_that_gets_to_one_crosses"
    assert forged(sure_by_two, name, change) == f"{name}: {message}"


def test_the_deadlines_of_two_moments_assumed_to_come_are_taken_in_either_order() -> None:
    """The entries of `sure` are keyed by their assumption and part, as the pairs of the point
    are by their unknown: each order says one thing, and each is taken."""
    program = (
        SURE.replace("SURE_E", "[(1, 0, 2), (0, 0, 2)]")
        .replace(
            "there = says(once=[t - 1 >= 0], sure=True)",
            "there = says(once=[t - 1 >= 0], sure=True)\n"
            "half = says(once=[t - 1 / 2 >= 0], sure=True)",
        )
        .replace("assuming=[there]", "assuming=[there, half]")
        .replace(
            "by=answers(crossed, [[it_gets_to_one], [it_gets_past_one_and_a_half]]),",
            "by=answers(\n                crossed,\n"
            "                [[it_gets_to_one], [it_gets_to_one], [it_gets_past_one_and_a_half]],\n"
            "            ),",
        )
    )
    data = written(program)
    name = "a_puck_that_gets_to_one_crosses"
    entries = data["statements"][number_of(data, name)]["answer"]["sure"]
    assert [(one["assumption"], one["part"]) for one in entries] == [(1, 0), (0, 0)]
    entries.reverse()
    assert certificates.check(data).problems == []


def test_a_moment_assumed_to_come_for_each_of_a_number_takes_no_deadline() -> None:
    from totum.certificates.motion_questions import _sure_deadlines

    atoms = [certificates.Atom("unknown", name) for name in ("t", "N", "c")]
    part = Says({1}, [(">=", {((0, 1),): Fraction(1), ((1, 1),): Fraction(-1)})], [], sure=True)
    asked = Statement("goes", atoms, [], [], [], [], [], {0: {(): Fraction(1)}}, set())
    asked.assumed = [Ending("", set(), [part])]
    with pytest.raises(certificates.Refused) as refused:
        _sure_deadlines(asked, atoms, 2, [{"assumption": 0, "part": 0, "deadline": [["2", []]]}])
    assert str(refused.value) == (
        "a moment that is assumed to come for each of a number takes no deadline: it needs a "
        "motion that goes on for ever"
    )
