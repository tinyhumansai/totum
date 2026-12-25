"""What a part of an ending or a way says at the moments at which something is so: `so` and `when`.

Each example is proved, and checked again by the second checker, with the words that it prints.
Each refusal is made by the prover and by the second checker, which is given a file that was
written and then changed.
"""

import copy
import json
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# The examples are proved once, in one process, for all the tests that change them.
pytestmark = pytest.mark.xdist_group("said_at_some_moments")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "moments.totum.py")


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
    return {name: lines for name, [lines] in checked.theorems}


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


def part_of(statement: Data, way: int = 0) -> Data:
    """The one part of a way of a "goes", or of an ending of a "tells"."""
    [part] = statement["ways" if statement["rule"] == "goes" else "endings"][way]["says"]
    found: Data = part
    return found


# --- At each crossing of the bottom moving right, a swing has the energy of its start. ---

SWING = """
x, v, k, u = unknown("x"), unknown("v"), unknown("k"), unknown("u")
swing = [(x, v), (v, -k * x)]
crossing = ending(
    "it has the energy of the start at each crossing",
    says(so=[v**2 - u**2 == 0, v != 0], when=[x == 0, v > 0]),
)


@theorem
def its_energy_lasts():
    return lasts(
        swing, always=[], never_falls=[v**2 + k * x**2 - u**2 >= 0, u**2 - v**2 - k * x**2 >= 0]
    )


@theorem
def at_each_crossing():
    return goes(swing, [x == 0, v == u], [crossing], by=answers(crossing, [its_energy_lasts]))


@theorem
def it_is_told():
    why = answers(crossing, [its_energy_lasts])
    return tells(swing, start=[x == 0, v == u], endings=[crossing], method=why)
"""

# --- After a slide gets past a mark, it is past it at each moment at which it is near it. ---

SLIDE = """
y, w, a, N, R = unknown("y"), unknown("w"), unknown("a"), unknown("N"), unknown("R")
slide = [(y, w)]
near = ending(
    "it is past each mark near it",
    says(once=[y > N], so=[y - N > 0], when=[y - N - 1 <= 0], for_each=[N]),
)
stays = ending("it stays behind a mark", says(always=[y <= R]), some=[R])


@theorem
def it_gets_past():
    with given(w > 0):
        return happens(y > N, slide, counts_down=N + 1 - y, by=w)


@theorem
def and_stays_past():
    with given(w > 0):
        return lasts(slide, always=[y > N])


@theorem
def it_stays_behind():
    with given(w <= 0):
        return lasts(slide, always=[], never_falls=[y <= R])


@theorem
def when_it_leaves():
    with given(w > 0):
        why = answers(near, [it_gets_past, and_stays_past])
        return goes(slide, [y == a], [near, stays], by=why)


@theorem
def when_it_stays():
    with given(w <= 0):
        return goes(slide, [y == a], [stays], by=answers(stays, [it_stays_behind], some=[(R, a)]))


@theorem
def each_goes_one_way():
    split = either_fixed(w > 0, when_it_leaves, when_it_stays)
    return goes(slide, [y == a], [near, stays], by=split)
"""

# --- w = -(t - 1)^2 and x = -1: `abs` says less than `when` where w only touches zero. ---

TOUCH = """
t, x = unknown("t"), unknown("x")
clock = [(t, 1)]
w = -(t - 1) ** 2
by_abs = ending("it is so by abs", says(always=[-w + x + abs(-w - x) >= 0]))
above = ending("it is so where w is above zero", says(so=[x >= 0], when=[w > 0]))


@theorem
def it_is_so_by_abs():
    with given(x == -1):
        return goes(clock, [t == 0], [by_abs], by=answers(by_abs, []))


@theorem
def it_is_so_where_w_is_above_zero():
    with given(x == -1):
        return goes(clock, [t == 0], [above], by=answers(above, []))
"""


@pytest.fixture(scope="module")
def swinging() -> Data:
    return written(SWING)


@pytest.fixture(scope="module")
def sliding() -> Data:
    return written(SLIDE)


@pytest.fixture(scope="module")
def touching() -> Data:
    return written(TOUCH)


_CROSSING = [
    "x changes at the rate v",
    "v changes at the rate -x * k",
    "k, u never change",
    "at first: x == 0 and v - u == 0",
    "for each motion from such a start, it goes one of these ways, which is then true of it:",
    "the way 'it has the energy of the start at each crossing' says that all of this is so",
    "from the start on, at each moment at which x == 0 and v > 0: v**2 - u**2 == 0 and v != 0",
]


def test_a_way_says_what_is_so_at_each_moment_at_which_its_when_is(swinging: Data) -> None:
    """The proof of each claim of `so` takes `when` for true, and what the energy says from the
    start on: with x = 0, v^2 is u^2, and v > 0 is not 0."""
    assert said(swinging)["at_each_crossing"] == _CROSSING


def test_an_answer_of_a_method_says_it_too(swinging: Data) -> None:
    lines = said(swinging)["it_is_told"]
    assert lines[2] == "k, u are exact numbers, fractions such as 3/7, and never change"
    assert lines[-2:] == [
        "the answer 'it has the energy of the start at each crossing' says that all of this is so",
        _CROSSING[-1],
    ]


def test_after_a_moment_it_is_said_from_that_moment_on_for_that_number(sliding: Data) -> None:
    lines = said(sliding)["each_goes_one_way"]
    assert lines[4:8] == [
        "the way 'it is past each mark near it' says that all of this is so",
        "for each number N there is a moment, at the start or later, unless the motion ends "
        "first: y - N > 0",
        "from that moment on, for that N, at each moment at which -y + N + 1 >= 0: y - N > 0",
        "the way 'it stays behind a mark' says that there is a number R with which all of this "
        "is so",
    ]


def test_the_file_writes_so_and_when_only_in_a_part_that_has_them(sliding: Data) -> None:
    statement = sliding["statements"][number_of(sliding, "each_goes_one_way")]
    assert set(part_of(statement, 0)) == {"each", "goal", "always", "so", "when"}
    assert set(part_of(statement, 1)) == {"each", "goal", "always"}


# --- Where `when` only touches zero, `abs` says less. ---


def test_abs_says_the_same_as_when_only_where_its_comparison_is_above_zero(
    touching: Data,
) -> None:
    """max(-w, x) >= 0 holds at every moment, and so does "where w > 0, x >= 0", as w > 0 at no
    moment. But "where w >= 0, x >= 0" fails at t = 1, where w = 0 and x = -1."""
    lines = said(touching)
    assert lines["it_is_so_by_abs"][-1].startswith("from the start on: -2 * t + t**2 + x + sqrt(")
    assert lines["it_is_so_where_w_is_above_zero"][-1] == (
        "from the start on, at each moment at which 2 * t - t**2 - 1 > 0: x >= 0"
    )
    touches = TOUCH.replace("when=[w > 0]", "when=[w >= 0]")
    assert problem(touches) == (
        "for the answer 'it is so where w is above zero': cannot show 'x >= 0' here, and it is "
        "what is to be shown; it fails for x = -1, t = 1"
    )


def test_the_checker_refuses_where_w_only_touches_zero(touching: Data) -> None:
    """The proof that w > 0 at no moment shows nothing once `when` is w >= 0."""

    def touches(statement: Data) -> None:
        [when] = part_of(statement)["when"]
        when[0] = ">="

    assert forged(touching, "it_is_so_where_w_is_above_zero", touches) == (
        "it_is_so_where_w_is_above_zero: a proof assumes what it may not"
    )


# --- What a proof of `so` may take for true. ---


def test_a_claim_of_so_is_not_shown_from_the_start(swinging: Data) -> None:
    """x == 0 is so at the start, and not at every moment at which v > 0."""

    def at_the_start(statement: Data) -> None:
        part_of(statement)["when"].pop(0)

    assert forged(swinging, "at_each_crossing", at_the_start) == (
        "at_each_crossing: a proof assumes what it may not"
    )


def test_a_claim_of_so_is_not_shown_from_what_is_so_at_the_moment_reached(sliding: Data) -> None:
    """y > N is so at the moment that `happens` gives, and from it on only by the `lasts`."""
    leaves = SLIDE.replace("[it_gets_past, and_stays_past]", "[it_gets_past]")
    assert problem(leaves) == (
        "for the answer 'it is past each mark near it': cannot show 'y - N > 0' here, and it is "
        "what is to be shown; it fails for y = -1000, N = -1/2, w = 1/5"
    )

    def only_then(statement: Data) -> None:
        statement["by"]["says"][0]["links"].pop()

    assert forged(sliding, "when_it_leaves", only_then) == (
        "when_it_leaves: a proof assumes what it may not"
    )


# --- `so` and `when` go together, and are what a way is matched by. ---


@pytest.mark.parametrize(
    ("says", "message"),
    [
        (
            "says(so=[x >= 0])",
            "`so` and `when` go together, and neither is empty: say what is so, and at which "
            "moments, as in says(so=[v**2 - E == 0], when=[x == 0])",
        ),
        (
            "says(always=[x >= 0], when=[x >= 1])",
            "`so` and `when` go together, and neither is empty: say what is so, and at which "
            "moments, as in says(so=[v**2 - E == 0], when=[x == 0])",
        ),
        (
            "says(once=[x >= 1], first=x - 1 >= 0, so=[x >= 0], when=[x >= 1])",
            "with `first`, nothing is said in `so`, as the first moment of something says what "
            "is so then: say in `once` what is so at that moment",
        ),
        (
            "says(once=[x >= 1], then=[moment(once=[x >= 2])], so=[x >= 0], when=[x >= 1])",
            "with moments one after another, nothing is said at the moments of `when`, so far",
        ),
    ],
)
def test_the_prover_asks_so_and_when_together(says: str, message: str) -> None:
    assert problem(f'x = unknown("x")\n{says}') == message


def test_the_prover_takes_no_assumption_with_so() -> None:
    program = SWING.replace(
        "[crossing], by=answers(crossing, [its_energy_lasts]))",
        "[crossing], assuming=[crossing.parts[0]], by=answers(crossing, [its_energy_lasts]))",
    )
    assert problem(program) == (
        "an assumption says nothing only at the moments of `when`, so far: what a way takes for "
        "true of it is so at every moment from one on"
    )


def _drop(word: str) -> Callable[[Data], None]:
    def change(statement: Data) -> None:
        del part_of(statement)[word]

    return change


def _empty(word: str) -> Callable[[Data], None]:
    def change(statement: Data) -> None:
        part_of(statement)[word] = []

    return change


def _with_first(statement: Data) -> None:
    part = part_of(statement)
    part["goal"], part["first"] = [part["when"][0]], part["when"][0]


def _assumed(statement: Data) -> None:
    statement["assuming"] = [{"some": [], "says": [copy.deepcopy(part_of(statement))]}]


def _in_a_chain(statement: Data) -> None:
    """Moments one after another, whose joined has no proof of what is so at those moments."""
    part = part_of(statement)
    part["moments"] = [{"goal": [part["when"][0]]}, {"goal": [part["when"][1]]}]


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (_drop("when"), "`so` and `when` go together, and neither is empty"),
        (_drop("so"), "`so` and `when` go together, and neither is empty"),
        (_empty("so"), "`so` and `when` go together, and neither is empty"),
        (_empty("when"), "`so` and `when` go together, and neither is empty"),
        (_with_first, "the first moment of something says what is so then"),
        (_assumed, "an assumption says nothing only at the moments of `when`, so far"),
        (
            _in_a_chain,
            "with moments one after another, nothing is said at the moments of `when`, so far",
        ),
    ],
)
def test_the_checker_reads_so_and_when_together(
    swinging: Data, change: Callable[[Data], None], message: str
) -> None:
    assert forged(swinging, "at_each_crossing", change) == f"at_each_crossing: {message}"


def test_a_part_with_neither_and_both_empty_is_refused_too(swinging: Data) -> None:
    """So that a part has one form in a file, and one key."""

    def both_empty(statement: Data) -> None:
        part = part_of(statement)
        part["so"] = part["when"] = []
        part["always"] = [[">=", [["1", [[0, 2]]]]]]

    assert forged(swinging, "at_each_crossing", both_empty) == (
        "at_each_crossing: `so` and `when` go together, and neither is empty"
    )


def test_a_side_of_a_split_says_the_same_at_the_same_moments(sliding: Data) -> None:
    """The ways of the split are matched with those of its sides by `so` and `when` too."""

    def other_moments(statement: Data) -> None:
        [when] = part_of(statement)["when"]
        when[0] = ">"

    def none(statement: Data) -> None:
        part = part_of(statement)
        del part["so"], part["when"]
        part["always"] = [[">=", [["1", []]]]]

    for change in (other_moments, none):
        assert forged(sliding, "each_goes_one_way", change) == (
            "each_goes_one_way: a side goes a way that is not one here"
        )
    for says in ("so=[y - N > 0], when=[y - N - 2 <= 0]", "always=[y - N > 0]"):
        other = f"other = ending(near.name, says(once=[y > N], {says}, for_each=[N]))\n"
        program = SLIDE.replace("stays = ending(", f"{other}stays = ending(").replace(
            "[near, stays], by=split", "[other, stays], by=split"
        )
        assert problem(program) == (
            "theorem 'when_it_leaves' may go ending('it is past each mark near it'), which is not "
            "among `ways` here"
        )


# --- Numbers the same for all: `when` names what moves, and keeps a value whatever they are. ---

SAME = """
x, c = unknown("x"), unknown("c")
there = ending("it is there", says(so=[x - c >= 0], when=[x - c >= 0, WHEN]))


@theorem
def it():
    return same_for_all(
        [(c, 0)], of=[], show=lambda: goes([(x, 1)], [x == -1], [there], by=answers(there, []))
    )
"""

_CHOSEN_INSIDE = (
    "a root, one over something, a log, or another atom that may have no value, in the rates or "
    "in what is taken for true of the motion, is of a number or a field that is chosen: a bad "
    "choice would leave it no value, and the statement would say nothing. Say it in what is shown"
)


def inner_part(data: Data) -> Data:
    """The one part of the one way of the "goes" inside the last statement."""
    [part] = data["statements"][-1]["inner"]["ways"][0]["says"]
    found: Data = part
    return found


def test_a_when_of_numbers_the_same_for_all_alone_is_refused() -> None:
    """With a bad choice of c, `c >= 1` would be so at no moment, and the way would say nothing."""
    assert problem(SAME.replace("WHEN", "c >= 1")) == (
        "'- 1 + c >= 0' is a `when`, which is taken for true at its own moments, and names a "
        "number and nothing that moves: say it in a `given` around `same_for_all`, where it is "
        "claimed and shown"
    )
    data = written(SAME.replace("WHEN", "x - c >= 0"))
    atoms = data["statements"][-1]["atoms"]
    [c] = [n for n, one in enumerate(atoms) if one.get("name") == "c"]
    inner_part(data)["when"][1] = [">=", [["1", [[c, 1]]], ["-1", []]]]
    problems = certificates.check(data).problems
    assert problems == [
        "it: a `when`, which is taken for true at its own moments, names a number and nothing "
        "that moves: say it in `given`, where it is claimed and shown"
    ]


def test_a_when_that_a_choice_may_leave_with_no_value_is_refused(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """1 / (c^2 + 1) has a value for every c, but only a square is read as written."""
    program = SAME.replace("WHEN", "x - 1 / (c**2 + 1) >= 0")
    assert problem(program) == _CHOSEN_INSIDE
    from totum.language import theorems

    monkeypatch.setattr(theorems, "_losing_a_value", lambda *_: None)
    data = written(program)
    monkeypatch.undo()
    assert certificates.check(data).problems == [f"it: {_CHOSEN_INSIDE}"]


# --- A hostile proof of `so`, in a process of its own. ---

_RUN = """
import json, resource, sys, time
sys.path.insert(0, sys.argv[1])
import certificates
began = time.process_time()
with open(sys.argv[2], encoding="utf-8") as source:
    checked = certificates.check(json.load(source))
took = time.process_time() - began
# Linux keeps the parent's high-water mark in ru_maxrss across fork and exec, so a process
# started from a large test worker would report the worker's memory. VmHWM is this process's own.
try:
    with open("/proc/self/status", encoding="ascii") as status:
        peak = next(int(line.split()[1]) * 1024 for line in status if line.startswith("VmHWM:"))
except OSError:
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak *= 1 if sys.platform == "darwin" else 1024
print(json.dumps({"problems": checked.problems, "seconds": took, "peak": peak}))
"""
"""Check one file with the checker's folder alone, and say what it refused, its CPU time, and the
most memory that the process held."""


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


def checked_alone(alone: Path, data: Data) -> list[str]:
    """What the checker alone refuses of a file, in a process of its own, which it refuses within
    2 s of CPU and 100 MB."""
    path = alone / "hostile.json"
    path.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    run = [sys.executable, "-I", "-c", _RUN, str(alone), str(path)]
    done = subprocess.run(run, capture_output=True, text=True, check=True, timeout=120)
    found = json.loads(done.stdout)
    assert found["seconds"] < 2, found
    assert found["peak"] < 100 * 2**20, found
    problems: list[str] = found["problems"]
    return problems


def _term(number: int, *powers: tuple[int, int]) -> list[Any]:
    return [str(number), [list(one) for one in powers]]


def cleared(squares: int, power: int) -> Data:
    """A way whose `so` is r^power u >= 0 at the moments at which r^(power - 2) p u >= 0, with r
    the root of p, a sum of squares. Its proof takes `when` for true and ends, so the checker asks
    whether the two are the same, and clears r by powers of p."""
    u, root, ys = 1, 2 + squares, range(2, 2 + squares)
    atoms: list[Data] = [{"name": "t"}, {"name": "u"}]
    atoms += [{"name": f"y{n}"} for n in ys]
    atoms.append({"root": [_term(1, (y, 2)) for y in ys]})
    so = [">=", [_term(1, (u, 1), (root, power))]]
    when = [">=", [_term(1, (u, 1), (y, 2), (root, power - 2)) for y in ys]]
    part = {"each": [], "goal": [], "always": [], "so": [so], "when": [when]}
    proof = {"at_once": True, "links": [], "limits": [], "proofs": [[["given", *when, True]]]}
    statement = {
        "rule": "goes",
        "rates": [[0, [["1", []]]]],
        "fixed": [1, *ys],
        "ways": [{"name": "it is cleared", "some": [], "says": [part]}],
        "given": [],
        "always": [],
        "start": [["==", [_term(1, (0, 1))]]],
        "throughout": [],
        "goal": [],
        "construction": [["start", 0, [["atom", 0], ["number", "0"], ["+", 0, 1]]]],
        "witness": [],
        "atoms": atoms,
        "by": {"way": 0, "some": [], "value": [], "says": [proof]},
    }
    return {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": [0]}],
        "statements": [statement],
    }


def test_a_proof_of_so_that_clears_a_root_by_its_powers_is_refused_at_once(alone: Path) -> None:
    """With no budget, the comparison of r^16 u with r^14 p u, p a sum of 21 squares, took 13 s of
    CPU and 586 MB, and was refused only by the cap on the terms of a formula. With two squares it
    is taken."""
    assert checked_alone(alone, cleared(2, 20)) == []
    assert checked_alone(alone, cleared(21, 16)) == [
        "t: a root is cleared by powers of what it is the root of: write a square of the root as "
        "what the root is of; the statement asks for more work than its size allows: 5,000,000 "
        "and 10,000 for each byte of it; write its proof in more, smaller steps"
    ]
