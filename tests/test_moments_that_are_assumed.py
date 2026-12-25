"""What `goes` assumes to come: `says(once=[...], sure=True)`, for a motion that may end first."""

import copy
import json
import re
import shutil
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest
from test_bounded_work import checked_alone

from totum import certificates
from totum.certificates.atoms import Atom
from totum.certificates.core import Claim
from totum.certificates.polynomials import _atom
from totum.certificates.rules_methods import _ending_key
from totum.certificates.shapes import _Keys
from totum.certificates.statements import Ending, Says
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

type Data = dict[str, Any]

# A puck slides from the edge of a table of length L, and the motion is cut where the table ends.
PUCK = """
x, t = unknown("x"), unknown("t")
w, L = unknown("w"), unknown("L")
N, T, R = unknown("N"), unknown("T"), unknown("R")
slide = [(x, w), (t, 1)]
begin = [x == 0, t == 0]
one = [x == 0, t == 0, w == 1, L == 6]
still_on = says(once=[t >= 5], sure=True)
then = ending("the table is long enough then", says(once=[L - 5 * w >= 0]))
long = ending("the table is long enough", says(always=[L - 5 * w >= 0]))


@theorem
def it_slides_at_w():
    return lasts(slide, always=[], never_falls=[x - w * t >= 0, w * t - x >= 0])
"""

SHOWN = """

@theorem
def it():
    with given(w >= 0):
        return goes(slide, begin, [then], assuming=[still_on], throughout=[L - x >= 0],
                    by=answers(then, [it_slides_at_w, still_on]), example=one)
"""

# The same, split by a comparison of the fixed numbers. Each side has the same assumption.
SPLIT = """

@theorem
def when_fast():
    with given(w >= 0, w > 1):
        return goes(slide, begin, [then], assuming=[still_on], throughout=[L - x >= 0],
                    by=answers(then, [it_slides_at_w, still_on]),
                    example=[x == 0, t == 0, w == 2, L == 16])


@theorem
def when_slow():
    with given(w >= 0, w <= 1):
        return goes(slide, begin, [then], assuming=[still_on], throughout=[L - x >= 0],
                    by=answers(then, [it_slides_at_w, still_on]), example=one)


@theorem
def it():
    with given(w >= 0):
        return goes(slide, begin, [then], assuming=[still_on], throughout=[L - x >= 0],
                    by=either_fixed(w > 1, when_fast, when_slow), example=one)
"""

# A split by the whole life of a claim: the checker makes what each side assumes beside `still_on`.
EITHER = """

near, past = says(always=[x <= 1]), says(once=[x > 1])


@theorem
def when_near():
    with given(w >= 0):
        return goes(slide, begin, [then], assuming=[still_on, near], throughout=[L - x >= 0],
                    by=answers(then, [it_slides_at_w, still_on]), example=one)


@theorem
def when_past():
    with given(w >= 0):
        return goes(slide, begin, [then], assuming=[still_on, past], throughout=[L - x >= 0],
                    by=answers(then, [it_slides_at_w, still_on]), example=one)


@theorem
def it():
    with given(w >= 0):
        return goes(slide, begin, [then], assuming=[still_on], throughout=[L - x >= 0],
                    by=either(x <= 1, when_near, when_past), example=one)
"""

# A clock, for a moment that is assumed to come before one that the joined has reached.
CLOCK = """
t = unknown("t")
tick = [(t, 1)]
soon = says(once=[t <= 1], sure=True)
early = ending("it is early", says(once=[t <= 1]))
late = ending("it is late", says(once=[t >= 5]))


@theorem
def it_gets_late():
    return happens(t >= 5, tick, counts_down=5 - t, by=1)


@theorem
def and_stays_late():
    return lasts(tick, always=[], never_falls=[t >= 5])


@theorem
def early_way():
    return goes(tick, [t == 0], [early], assuming=[soon], by=answers(early, [soon]))


@theorem
def late_way():
    so = answers(late, [it_gets_late, and_stays_late])
    return goes(tick, [t == 0], [late], assuming=[soon], by=so)
"""

IN_A_WAY = (
    "a way of goes, or an ending of tells, says that a moment comes only unless the motion ends "
    "first, so far: `sure` is for what goes assumes"
)
OF_NOTHING = "`sure` says that the moment of `once` comes: say in `once` what is so then"
CHOSEN = (
    "a moment that is assumed to come names no number that is chosen: a choice could put it past "
    "the end of every motion, and the goal would say nothing"
)


def ran(program: str) -> Result:
    return check(dedent(program), "moments.totum.py")


def problem(program: str) -> str:
    found = ran(program).problems
    assert found, "it was accepted"
    return found[0].message


def written(program: str) -> Data:
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: Data = json.loads(json.dumps(book.data()))
    assert certificates.check(data).problems == []
    return data


def said(data: Data, name: str = "it") -> list[str]:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    shown = {one: lines for one, [lines] in checked.theorems}
    shown |= {one: lines for one, [lines], _ in checked.resting}
    return shown[name]


def why(data: Data) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


def statement(data: Data, name: str = "it") -> Data:
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == name)
    found: Data = data["statements"][number]
    return found


def put_the_chosen_number(data: Data) -> None:
    """Put the chosen number C in for the fixed k in what is assumed of the motion, by hand."""
    told = statement(data)
    names = [one.get("name") for one in told["atoms"]]
    k, c = names.index("k"), names.index("C")

    def put(of: Data) -> Data:
        changed: Data = json.loads(json.dumps(of).replace(f"[{k}, 1]", f"[{c}, 1]"))
        return changed

    part = told["inner"]["assuming"][0]["says"][0]
    part["goal"] = put(part["goal"])
    for one in told["atoms"]:
        if "exp" in one:
            one["exp"] = put(one["exp"])


def stated(assuming: str, ways: str = "[long]", throughout: str = "[L - x >= 0]") -> str:
    return PUCK + dedent(f"""

        @theorem
        def it():
            with given(w >= 0), stated("each such puck goes this way"):
                return goes(slide, begin, {ways}, assuming=[{assuming}],
                            throughout={throughout}, example=one)
        """)


@pytest.fixture(scope="module")
def shown() -> Data:
    return written(PUCK + SHOWN)


# --- What it says. ---


def test_a_motion_that_ends_first_is_not_spoken_of() -> None:
    """For w = L = 1 the puck falls off at t = 1. Without `sure` it would be spoken of, and this
    goal would be false."""
    assert said(written(stated("still_on"))) == [
        "x changes at the rate w",
        "t changes at the rate 1",
        "w, L never change",
        "given: w >= 0",
        "at every moment: -x + L >= 0",
        "at first: x == 0 and t == 0",
        "for each motion from such a start that goes as follows:",
        "assumed: all of this is so",
        "the motion gets to a moment, at the start or later, at which: t - 5 >= 0",
        "each such motion goes one of these ways, which is then true of it:",
        "the way 'the table is long enough' says that all of this is so",
        "from the start on: -5 * w + L >= 0",
    ]


def test_the_proof_is_that_of_the_same_claim_without_it(shown: Data) -> None:
    """Fewer motions are spoken of, and what is shown of more is so of them: no step reads it."""
    before = written(PUCK.replace(", sure=True", "") + SHOWN)
    now = copy.deepcopy(shown)
    part = statement(now)["assuming"][0]["says"][0]
    assert part.pop("sure") is True
    assert now == before
    lines = said(shown)
    assert "the motion gets to a moment, at the start or later, at which: t - 5 >= 0" in lines
    assert lines[-1] == "at the start or later, unless the motion ends first: -5 * w + L >= 0"


def test_without_it_nothing_is_written_and_the_words_are_as_before() -> None:
    data = written(stated("says(once=[t >= 5]), says(once=[t >= 6], sure=False)"))
    assert '"sure"' not in json.dumps(statement(data)["assuming"])
    lines = said(data)
    assert "at the start or later, unless the motion ends first: t - 5 >= 0" in lines
    assert "at the start or later, unless the motion ends first: t - 6 >= 0" in lines


def test_the_words_with_numbers_of_the_assumption() -> None:
    each = "says(once=[t > N], always=[x > N], for_each=[N], sure=True)"
    lines = said(written(stated(each)))
    assert (
        "for each number N the motion gets to a moment, at the start or later, at which: "
        "t - N > 0" in lines
    )
    assert "from that moment on, for that N: x - N > 0" in lines
    two = "says(once=[t > N, x > T], always=[t > N, x > T], for_each=[N, T], sure=True)"
    lines = said(written(stated(two)))
    assert (
        "for all numbers N and T the motion gets to a moment, at the start or later, at which: "
        "t - N > 0 and x - T > 0" in lines
    )
    assert "from that moment on, for those N and T: t - N > 0 and x - T > 0" in lines
    some = 'ending("one", says(once=[t > R], sure=True), some=[R])'
    lines = said(written(stated(some)))
    at = lines.index("assumed: there is a number R with which all of this is so")
    assert lines[at + 1] == (
        "the motion gets to a moment, at the start or later, at which: t - R > 0"
    )


def test_a_split_keeps_what_is_assumed_to_come() -> None:
    line = "the motion gets to a moment, at the start or later, at which: t - 5 >= 0"
    assert line in said(written(PUCK + SPLIT))
    assert line in said(written(PUCK + EITHER))


# --- What the prover refuses, in the checker's words. ---


def test_it_is_for_what_is_assumed_alone() -> None:
    way = 'ending("it gets there", says(once=[t >= 5], sure=True))'
    assert IN_A_WAY in problem(stated("still_on", ways=f"[{way}]"))
    program = PUCK + dedent(f"""

        @theorem
        def it():
            with stated("a method tells it"):
                return tells(slide, [x == 0, t == 0], [{way}], example=one)
        """)
    assert IN_A_WAY in problem(program)


@pytest.mark.parametrize(
    ("part", "words"),
    [
        ("says(always=[t >= 0], sure=True)", OF_NOTHING),
        ("says(once=[t >= 5], sure=1)", "`sure` is True or False, and not 1"),
        ("says(once=[t >= 5], sure='yes')", "`sure` is True or False, and not 'yes'"),
        ("says(once=[t >= 5], by=(t, 6), sure=True)", "an assumption has no `by` and no `first`"),
        ("says(once=[t >= 5], first=t >= 5, sure=True)", "an assumption has no `by` and no"),
    ],
)
def test_what_a_part_with_it_has_to_be(part: str, words: str) -> None:
    assert words in problem(stated(part))


# x rises from 0, so the way "x > 0 from the start on" is false of it at the start.
RISES = """
x, t = unknown("x"), unknown("t")
above = ending("it is above zero", says(always=[x > 0]))
later = says(ASSUMED)


@theorem
def it():
    return goes([(x, 1), (t, 1)], [x == 0, t == 0], [above], assuming=[later],
                by=answers(above, [later]))
"""
IN_TURN = "an assumption has no moments one after another, so far"


@pytest.mark.parametrize(
    "assumed",
    [
        "once=[x >= 1], always=[x > 0], then=[moment(once=[x >= 2])]",
        "first=x >= 1, once=[x >= 1], always=[x > 0]",
        "first=x >= 1, after=True, once=[x >= 1], always=[x > 0]",
        "first=x >= 1, once=[x >= 1], up_to=[x >= 0], always=[x > 0]",
        "first=x >= 1, once=[x >= 1], comes=True, always=[x > 0]",
        "once=[x >= 1], by=(t, 2), always=[x > 0], then=[moment(once=[x >= 2])]",
    ],
    ids=["then", "first_and_always", "after", "up_to", "comes", "by_and_then"],
)
def test_an_assumption_has_no_moments_one_after_another(assumed: str) -> None:
    """Each is a part with moments one after another, whose `always` is so from the last of them
    on. A link that takes an assumption knows only its `once` and its `always`, so it would take
    x > 0 from the start on, and show a false way. It is refused, in the checker's words, before
    anything is shown, and so are `by` and `first` that are said in its first moment."""
    assert problem(RISES.replace("ASSUMED", assumed)) == IN_TURN
    assert problem(stated(f"says({assumed})")) == IN_TURN


@pytest.mark.parametrize("split", [SPLIT, EITHER], ids=["either_fixed", "either"])
@pytest.mark.parametrize("missing", ["side", "here"])
def test_a_side_assumes_the_same_moment_in_the_same_way(split: str, missing: str) -> None:
    head, _, last = split.rpartition("@theorem")
    weak = "says(once=[t >= 5])"
    if missing == "side":
        head = head.replace("still_on", "weak", 2)
    else:
        last = last.replace("still_on", "weak")
    program = PUCK + f"weak = {weak}\n" + head + "@theorem" + last
    assert "assumes something else than this side" in problem(program)


SAME = """
x, t, y = unknown("x"), unknown("t"), unknown("y")
k, C = unknown("k"), unknown("C")
tick = [(x, k), (t, 1)]
near = ending("it is near", says(always=[x <= C]))


@theorem
def it():
    with given(k > 0, C > 0), stated("one number, for every such motion"):
        return same_for_all([C], of=[k], show=lambda: goes(
            tick, [x == 0, t == 0], [near], throughout=[x <= 1],
            assuming=[says(once=[MOMENT], sure=True)]))
"""


@pytest.mark.parametrize("moment", ["t >= C", "t >= k * C", "t >= exp(C)", "t >= 1, t >= C"])
def test_a_moment_that_is_assumed_to_come_names_no_chosen_number(moment: str) -> None:
    program = SAME.replace("MOMENT", moment)
    assert CHOSEN in problem(program)
    # A moment that may not come is taken, as before, and the checker takes it too.
    plain = program.replace(", sure=True", "")
    assert '"sure"' not in json.dumps(written(plain))
    # It is asked of each assumption, and not of the first alone.
    one = f"says(once=[{moment}], sure=True)"
    assert CHOSEN in problem(program.replace(one, f"says(once=[t >= k]), {one}"))


@pytest.mark.parametrize("sure", [", sure=True", ""])
def test_a_claim_of_a_chosen_number_alone_is_said_in_given(sure: str) -> None:
    """The prover asks in the checker's order: this advice comes before that on the moment."""
    program = SAME.replace("MOMENT", "C >= 1").replace(", sure=True", sure)
    assert "names a number and nothing that moves" in problem(program)
    data = written(SAME.replace("MOMENT", "k >= 1").replace(", sure=True", sure))
    put_the_chosen_number(data)
    assert "names a number and nothing that moves" in why(data)


# A field that is chosen, and one that every motion here is for.
FIELDS = """
x, t, a, q, k = (unknown(n) for n in ("x", "t", "a", "q", "k"))
W, F = field("W", "1", of=[q], order=1), field("F", "1", of=[q], order=1)
drift = [(x, W(x) + F(x)), (t, 1)]
far = ending("it is far", says(always=[x + W(x) >= 0]))


@theorem
def it():
    with given(k > 0), stated("one field, for every such motion"):
        return same_for_all([W], of=[k], show=lambda: goes(
            drift, [x == a, t == 0], [far], assuming=[says(once=[MOMENT], sure=True)]))
"""


@pytest.mark.parametrize("moment", ["t >= W(0)", "t >= W(x)", "t >= F(W(x))"])
def test_a_moment_that_is_assumed_to_come_names_no_chosen_field(moment: str) -> None:
    program = FIELDS.replace("MOMENT", moment)
    assert CHOSEN in problem(program)
    data = written(program.replace(", sure=True", ""))
    assert "the motion gets" not in "".join(said(data))
    statement(data)["inner"]["assuming"][0]["says"][0]["sure"] = True
    assert why(data) == CHOSEN
    # A field that is not chosen may say when the moment is.
    assert "the motion gets to" in "".join(said(written(FIELDS.replace("MOMENT", "t >= F(x)"))))


def test_a_moment_of_what_is_not_chosen_is_taken_inside_the_same_for_all() -> None:
    lines = said(written(SAME.replace("MOMENT", "t >= k")))
    assert "the motion gets to a moment, at the start or later, at which: -k + t >= 0" in lines


# --- What the checker refuses of a written file. ---


def test_the_checker_takes_it_in_an_assumption_alone(shown: Data) -> None:
    data = copy.deepcopy(shown)
    statement(data)["ways"][0]["says"][0]["sure"] = True
    assert why(data) == IN_A_WAY


def test_the_checker_takes_it_in_no_ending_of_a_method() -> None:
    data = written(
        PUCK
        + dedent("""
        there = ending("it gets there", says(once=[t >= 5]))


        @theorem
        def it():
            with stated("a method tells it"):
                return tells(slide, [x == 0, t == 0], [there], example=one)
        """)
    )
    statement(data)["endings"][0]["says"][0]["sure"] = True
    assert why(data) == IN_A_WAY


ONE_FORM = "a field of an ending is there only when it is so"


@pytest.mark.parametrize("value", [False, 1, 0, "yes", "", None, [], {}])
def test_the_checker_reads_it_only_as_true(shown: Data, value: object) -> None:
    """`sure` is written only when it is true, so a part has one form in a file: `false`, or
    anything but true, is refused where it is written."""
    data = copy.deepcopy(shown)
    statement(data)["assuming"][0]["says"][0]["sure"] = value
    assert why(data) == ONE_FORM


@pytest.mark.parametrize("where", ["ways", "assuming"])
def test_the_checker_refuses_it_written_false(shown: Data, where: str) -> None:
    data = copy.deepcopy(shown)
    statement(data)[where][0]["says"][0]["sure"] = False
    assert why(data) == ONE_FORM


def test_the_checker_asks_what_is_so_at_the_moment(shown: Data) -> None:
    data = copy.deepcopy(shown)
    part = statement(data)["assuming"][0]["says"][0]
    part["always"], part["goal"] = part["goal"], []
    assert why(data) == OF_NOTHING


@pytest.mark.parametrize("field", ["by", "first"])
def test_the_checker_takes_no_deadline_and_no_first_moment_beside_it(
    shown: Data, field: str
) -> None:
    data = copy.deepcopy(shown)
    part = statement(data)["assuming"][0]["says"][0]
    kind, of = part["goal"][0]
    part[field] = [kind, of] if field == "first" else [of, of]
    assert why(data) == "an assumption has no deadline and no first moment, so far"


@pytest.mark.parametrize("split", [SPLIT, EITHER], ids=["either_fixed", "either"])
def test_the_checker_matches_the_sides_with_it(split: str) -> None:
    program = written(PUCK + split)
    sides = [one["name"] for one in program["theorems"] if one["name"].startswith("when")]
    assert len(sides) == 2
    for name in ("it", *sides):
        data = copy.deepcopy(program)
        del statement(data, name)["assuming"][0]["says"][0]["sure"]
        assert why(data) == "a side assumes something else"
    if split is EITHER:
        # What the checker makes of the claim for a side is not assumed to come.
        data = copy.deepcopy(program)
        statement(data, "when_past")["assuming"][1]["says"][0]["sure"] = True
        assert why(data) == "a side assumes something else"


def test_what_an_ending_says_has_a_key_of_its_own() -> None:
    """A split matches its sides by these keys, so no two that say other things have one key."""
    atoms = [Atom("unknown", name) for name in ("x", "t", "N")]
    x, t, n = (_atom(k) for k in range(3))
    some: Claim = (">=", x)
    other: Claim = (">", x)
    parts = [
        Says(set(), [some], []),
        Says(set(), [other], []),
        Says(set(), [], [some]),
        Says(set(), [], [other]),
        Says(set(), [some], [some]),
        Says({2}, [some], []),
        Says(set(), [some], [], by=(t, n)),
        Says(set(), [some], [], by=(t, x)),
        Says(set(), [some], [], by=(x, n)),
        Says(set(), [some], [], first=some),
        Says(set(), [some], [], first=other),
        Says(set(), [some], [], sure=True),
        Says({2}, [some], [], sure=True),
    ]
    keys = _Keys(atoms)
    found = [_ending_key(keys, Ending("it", set(), [part])) for part in parts]
    assert len(set(found)) == len(parts)
    # Each part has the same entries in the same order, whatever it says.
    for _, _, says in found:
        assert isinstance(says, tuple)
        [part] = says
        # Six, with what is so at the moments of `when` last (ADR 131).
        assert [entry[0] for entry in part] == ["each", "goal", "always", "moment", "sure", "so"]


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


@pytest.mark.parametrize("many", [1, 3000])
def test_a_file_with_many_moments_is_read_in_a_short_time(
    alone: Path, shown: Data, many: int
) -> None:
    """Each copy of the assumption is read and printed in its turn. Measured with 3,000 copies, in
    300 KB: 0.07 s and 39 MB."""
    data = copy.deepcopy(shown)
    told = statement(data)
    told["assuming"] = [copy.deepcopy(told["assuming"][0]) for _ in range(many)]
    problems, taken, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert (problems, taken) == ([], 2)


def test_many_moments_at_a_deep_chain_of_a_chosen_number_are_refused_in_a_short_time(
    alone: Path,
) -> None:
    """A hundred parts assumed to come, each at the top of a chain of 4,000 atoms, exp(...exp(C)),
    of the chosen number C, in 117 KB. What is so at them is walked once for all the parts when the
    moment is asked, and it is refused before any words are printed. Measured: 0.48 s and 36 MB.
    The claims of each part are read on their own, as in any `goes`, so the time grows with the
    parts times the depth: 1,000 such parts take 4.2 s, nearly all of it in reading them, which
    the flag does not change."""
    data = written(SAME.replace("MOMENT", "t >= exp(k)"))
    put_the_chosen_number(data)
    told = statement(data)
    atoms = told["atoms"]
    top = bottom = next(n for n, one in enumerate(atoms) if "exp" in one)
    for _ in range(4000):
        atoms.append({"exp": [["1", [[top, 1]]]]})
        top = len(atoms) - 1
    assuming = told["inner"]["assuming"][0]
    [part] = assuming["says"]
    part["goal"] = json.loads(json.dumps(part["goal"]).replace(f"[{bottom}, 1]", f"[{top}, 1]"))
    assuming["says"] = [copy.deepcopy(part) for _ in range(100)]
    problems, _, _ = checked_alone(alone, data, seconds=2, megabytes=100)
    assert problems == [f"it: {CHOSEN}"]


def test_a_part_with_two_faults_is_refused_for_its_numbers_first(shown: Data) -> None:
    data = copy.deepcopy(shown)
    part = statement(data)["ways"][0]["says"][0]
    part["goal"][0][0] = "~"
    assert why(data) == "a claim is of no known kind"
    part["each"] = [0, 0]
    assert why(data) == "an ending names a number twice"


def test_a_moment_assumed_to_come_is_not_used_after_the_joined_has_waited() -> None:
    """It may come before one that was reached: t <= 1, and then t >= 5."""
    data = written(CLOCK)
    early, late = statement(data, "early_way"), statement(data, "late_way")
    assert early["atoms"] == late["atoms"]
    [mine], [theirs] = early["by"]["says"], late["by"]["says"]
    early["ways"][0]["says"][0]["goal"] += late["ways"][0]["says"][0]["goal"]
    mine["links"] = [*theirs["links"], *mine["links"]]
    mine["proofs"] += theirs["proofs"]
    assert why(data) == "a proof assumes what it may not"


def test_a_way_from_the_start_on_takes_nothing_from_the_moment(shown: Data) -> None:
    """L - 5 w >= 0 is so of each motion that is spoken of, but no rule may say so from the
    moment alone: the same proof would show it of the pucks that fall off."""
    data = copy.deepcopy(shown)
    part = statement(data)["ways"][0]["says"][0]
    part["goal"], part["always"] = [], part["goal"]
    assert why(data) == "it has to say what it waits for, and to wait for what it says"
    always = PUCK + SHOWN.replace("then", "long")
    assert problem(always) == (
        "for the answer 'the table is long enough': that is shown only from a later moment on, and "
        "it has to be so from the start on"
    )


@pytest.mark.parametrize("moment", ["t >= k", "t >= exp(k)"])
def test_the_checker_asks_that_no_choice_moves_the_moment(moment: str) -> None:
    """A file that puts the chosen number in for the fixed one, in the moment alone."""
    data = written(SAME.replace("MOMENT", moment))
    put_the_chosen_number(data)
    assert why(data) == CHOSEN


def test_with_two_faults_both_name_the_moment_first() -> None:
    """A first moment of the chosen number alone, and a moment assumed to come at it. Each is
    refused alone; with both, the prover and the checker give the words of the moment first."""
    first = SAME.replace("says(always=[x <= C])", "says(once=[x <= C], first=FIRST)")
    lone = first.replace("FIRST", "C - 1 >= 0").replace("MOMENT", "t >= k")
    assert "says which moment is the first" in problem(lone)
    assert problem(first.replace("FIRST", "C - 1 >= 0").replace("MOMENT", "t >= C")) == CHOSEN
    data = written(first.replace("FIRST", "x - 1 >= 0").replace("MOMENT", "t >= k"))
    told = statement(data)
    names = [one.get("name") for one in told["atoms"]]
    x, c = names.index("x"), names.index("C")
    way = told["inner"]["ways"][0]["says"][0]
    way["first"] = json.loads(json.dumps(way["first"]).replace(f"[{x}, 1]", f"[{c}, 1]"))
    assert why(data).startswith("the first moment of something that names a number")
    put_the_chosen_number(data)
    assert why(data) == CHOSEN


def test_the_line_on_the_page_is_what_the_checker_prints() -> None:
    page = (Path(__file__).parents[1] / "docs/specs/goes.md").read_text(encoding="utf-8")
    [line] = re.findall(r"^the motion gets to a moment, .*$", page, re.M)
    assert line in said(written(stated("still_on")))
