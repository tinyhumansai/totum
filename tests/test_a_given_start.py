"""What is given about what moves is about the start, and a motion has to be able to start there.

`with given(x > 0):` around a motion from x = -1 makes a theorem that rests on both, and no motion
starts so. Anything would follow. Each word that follows a motion refuses it, as `given` refuses
what can never be true.
"""

import json
from textwrap import dedent, indent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

HEAD = """
x, v, t = unknown("x"), unknown("v"), unknown("t")
p, n = unknown("p", above=0), unknown("n", above=0)
last, margin = unknown("last"), unknown("margin", above=0)
"""


def ran(body: str, more: str = "") -> Result:
    program = dedent(HEAD) + dedent(more) + "\n@theorem\ndef it():\n" + indent(dedent(body), "    ")
    return check(program, "start.totum.py")


def problem(body: str, more: str = "") -> str:
    result = ran(body, more)
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def proved(body: str, more: str = "") -> None:
    """It passes, and the second checker accepts what it wrote."""
    result = ran(body, more)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems


NOTHING = "A theorem about such a start would be about no motion at all"
STAYS = """
@theorem
def stays():
    return lasts([(x, -1)], always=[x < 0])
"""


@pytest.mark.parametrize(
    ("given", "word", "what"),
    [
        ("x > 0", "reaches([(x, x)], start=[x == -1], goal=x == -2, within=10)", "`start`"),
        ("x > 0", "reaches([(x, 1)], start=[x >= -2, x <= -1], goal=x >= 1, within=4)", "`start`"),
        ("x > 0", "encloses([(x, -1)], start=[x == -1], time=1, goal=[x < -1])", "`start`"),
        ("x > 0", "lasts([(x, -1)], always=[x < -1])", "`always`"),
        (
            "x > 0",
            "happens(x <= -5, [(x, -1)], counts_down=x + 5, by=1, throughout=[x < 0])",
            "`throughout`",
        ),
        ("x > 0", "hits(x, [(x, 1)], rising_by=1)", "`throughout`, and the level below zero"),
        (
            "x > 0",
            "settles(x, [(x, 0)], at=last, within=margin, never_below=-10, "
            "throughout=[x < 0, x >= -10])",
            "`throughout`",
        ),
        ("x > 0", "joined([stays], [(x, -1)], start=[x < -1], always=[x < 0])", "`start`"),
        ("x >= 1", "repeats([(x, x + 1)], start=[(x, 0)], keeps=[x >= 0])", "`start`"),
    ],
)
def test_a_motion_that_cannot_start_where_it_is_given_is_refused(
    given: str, word: str, what: str
) -> None:
    found = problem(f"with given({given}):\n    return {word}", STAYS)
    assert found.startswith(f"no state was found at the start that meets all claims of {what}")
    assert f"all that is given ('{given.replace('x >= 1', '- 1 + x >= 0')}')" in found or (
        "all that is given ('x > 0')" in found
    )
    assert NOTHING in found


@pytest.mark.parametrize(
    "word",
    [
        "reaches([(p, -1)], start=[p == -1], goal=p == -2, within=3)",
        "encloses([(x, -1)], start=[x == -1, p == -1], time=1, goal=[x < p])",
        "repeats([(n, n + 1)], start=[(n, 0)], keeps=[n >= 0])",
    ],
)
def test_a_start_below_the_bound_of_an_unknown_is_refused(word: str) -> None:
    found = problem(f"return {word}")
    assert "and what each unknown is above" in found
    assert NOTHING in found


@pytest.mark.parametrize(
    "body",
    [
        # What is given holds at the start: here x stays where the root has a value.
        """
        with given(x >= 0):
            return reaches([(x, sqrt(x) + 1)], start=[x == 1], goal=x == 2, within=3)
        """,
        # The middle of the box is not above 1, but part of the box is.
        """
        with given(x > 1):
            return reaches([(x, 1)], start=[x >= 0, x <= 2], goal=x > 2, within=4)
        """,
        """
        with given(x >= 0):
            return lasts([(x, 1)], always=[x > -1])
        """,
        """
        with given(x > 0):
            return encloses([(x, 1)], start=[x == 1], time=1, goal=[x > 1])
        """,
        """
        with given(x >= 0):
            return repeats([(x, x + 1)], start=[(x, 0)], keeps=[x >= 0])
        """,
    ],
)
def test_what_is_given_and_true_at_the_start_is_still_accepted(body: str) -> None:
    proved(body)


# A drift toward k, and starts at the value of a field Z at k. The search draws the field's value
# at k as any number, so it finds a start; an example of a motion's start names that value as the
# example of `given` names one (ADR 152).
FIELD = """
c, k, q = unknown("c"), unknown("k"), unknown("q")
Z = field("Z", "1", of=[q], order=1)
near = ending("it stays near", says(always=[1 - (x - Z(k)) ** 2 >= 0]))


@theorem
def a_lemma():
    return show(k**2 + 1 > 0)
"""
FIELD_START = "goes([(x, -x + k), (k, 0), (c, 1)], [x == Z(k), c == 0], [near]{example})"
NO_START = (
    "no state was found at the start that meets all claims of `start` and `throughout`, all that "
    "is given, and what each unknown is above. A theorem about such a start would be about no "
    "motion at all. If there is one, name it with example=[x == 2, ...]"
)


@pytest.mark.parametrize(
    "word",
    [
        FIELD_START,
        # Chosen by `same_for_all`, the field is the same in the start.
        f"same_for_all([Z], of=[], show=lambda: {FIELD_START})",
    ],
)
def test_a_start_at_a_fields_value_is_met_only_by_an_example_that_names_it(word: str) -> None:
    """An example that gives no number for Z(k) names no case, and no start is found: this was a
    KeyError, then a refusal that an example cannot name a field's value, which ADR 152 lifts. An
    example that names Z(k) is read so, and a start it does not meet is refused."""
    example = ", example=[x == 1, c == 0, k == 1]"
    found = problem(f'with stated("near"):\n    return {word.format(example=example)}', FIELD)
    assert found == NO_START
    named = ", example=[x == 1, c == 0, k == 1, Z(k) == 1]"
    proved(f'with stated("near"):\n    return {word.format(example=named)}', FIELD)
    wrong = ", example=[x == 2, c == 0, k == 1, Z(k) == 1]"
    assert problem(f'with stated("near"):\n    return {word.format(example=wrong)}', FIELD) == (
        NO_START
    )
    proved(f'with stated("near"):\n    return {word.format(example="")}', FIELD)


def test_a_start_with_a_bound_on_partials_and_an_example_is_refused_in_words() -> None:
    """A bound on partial derivatives (ADR 147) in the start, with an example or without: it is
    refused by name, in the checker's words, before the example is read, as a bound is only in a
    claim of `show` or of what holds at every point (review R1 of wave 8: the prover used to find
    the start and leave the file unwritten, or say that the example cannot name the bound)."""
    start = "[partials_at_most(x, of=[k], orders=(0, 0), bound=1), c == 0]"
    way = '[ending("small", says(always=[x**2 <= k**2]))]'
    word = f"goes([(x, -x), (c, 1)], {start}, {way}{{example}})"
    words = (
        "a bound on partial derivatives is only in a claim of show, or in a claim of what holds at "
        "every point, so far"
    )
    for example in (", example=[x == 0, c == 0, k == 1]", ""):
        assert (
            problem(f'with stated("small"):\n    return {word.format(example=example)}', FIELD)
            == words
        )
