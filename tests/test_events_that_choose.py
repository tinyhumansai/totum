"""Events whose step chooses, by guards, what it makes of an unknown (ADR 142).

`choose([(guard, formula)], otherwise=formula)` is the step of an unknown at an event: the formula
of the first guard that is true just before the event, or `otherwise`. The checker holds each case
to its own proofs, with that case's guard and the other side of each guard before it. Each way in
which the second checker could be made to accept more is tried on a file that the prover wrote,
and has to be refused with its message.
"""

import copy
import json
import re
from collections.abc import Iterator
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import ChemError, certificates, choose, event, unknown
from totum.certificates.statement_reader import _read_statement
from totum.checking.checker import check
from totum.checking.evidence import gather
from totum.prover import nothing_given
from totum.prover.witness.book import Book

PICK = """
x, s, k, c, p = unknown("x"), unknown("s"), unknown("k"), unknown("c"), unknown("p")
tick = event(
    [(x, 0), (k, k + 1), (s, choose([(p >= 0, 1)], otherwise=0))],
    first=x - 1 >= 0,
    example=[x == 1, s == 1, k == 0, c == 1, p == 1],
)


@theorem
def the_side_follows_the_sign():
    return lasts(
        [(x, 1), (s, 0), (k, 0), (c, 1)],
        always=[k + 1 > 0],
        never_falls=[k >= 0, k + 1 + x - c >= 0, p * (2 * s - 1) >= 0],
        events=[tick],
        example=[x == 0, s == 1, k == 0, c == 0, p == 1],
    )
"""

THREE = """
x, s, p, q = unknown("x"), unknown("s"), unknown("p"), unknown("q")
tick = event(
    [(x, 0), (s, choose([(p >= 0, 2), (q > 0, 1)], otherwise=0))],
    first=x - 1 >= 0,
    example=[x == 1, s == 0, p == 1, q == 1],
)


@theorem
def three_cases():
    return lasts(
        [(x, 1), (s, 0)],
        always=[],
        never_falls=[s >= 0, 2 - s >= 0],
        events=[tick],
        example=[x == 0, s == 0, p == 1, q == 1],
    )
"""

MAY = """
x, v, s, p = unknown("x"), unknown("v"), unknown("s"), unknown("p")
turn = event(
    [(v, -v), (s, choose([(p >= 0, 1)], otherwise=0))],
    when=[x == 0],
    example=[x == 0, v == 1, s == 0, p == 1],
)


@theorem
def a_turn_that_may_happen():
    return lasts(
        [(x, v), (v, 0), (s, 0)],
        always=[],
        never_falls=[v**2 >= 1, v**2 <= 1, s >= 0, 1 - s >= 0],
        events=[turn],
        example=[x == 0, v == 1, s == 0, p == 1],
    )
"""


@pytest.fixture
def _inside_a_claim(request: pytest.FixtureRequest) -> Iterator[None]:
    """`given` and `lasts` are refused outside a claim, so a test may be the body of one."""
    with gather("a test", request.function.__code__), nothing_given():
        yield


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "choose.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def said(data: dict[str, Any]) -> dict[str, list[str]]:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return {name: lines for name, [lines] in checked.theorems}


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


def refused(program: str) -> str:
    result = check("from totum import *\n" + dedent(program), "choose.totum.py")
    assert not result.ok
    return result.problems[0].message


@pytest.fixture(scope="module")
def pick() -> dict[str, Any]:
    return written(PICK)


def _event(data: dict[str, Any]) -> dict[str, Any]:
    found: dict[str, Any] = data["statements"][-1]["events"][0]
    return found


def _changed(data: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    forged = copy.deepcopy(data)
    return forged, _event(forged)


# --- What is printed. ---


def test_the_side_follows_the_sign_of_p_at_each_tick(pick: dict[str, Any]) -> None:
    assert said(pick)["the_side_follows_the_sign"] == [
        "x changes at the rate 1",
        "s changes at the rate 0",
        "k changes at the rate 0",
        "c changes at the rate 1",
        "p never changes",
        "at the first moment after the start at which x - 1 >= 0, and at the first after each"
        " event, an event happens, and at no other: x becomes 0, k becomes k + 1, and what else it"
        " makes, as each case below says",
        "the event's case 1, if p >= 0 just before it: s becomes 1",
        "the event's case 2, if no case before it is so: s becomes 0",
        "if events pile up at a moment, nothing is said from that moment on",
        "at first: k + 1 > 0 and k >= 0 and x + k - c + 1 >= 0 and 2 * s * p - p >= 0 and -x + 1"
        " > 0",
        "so, from then on: k + 1 > 0 and k >= 0 and x + k - c + 1 >= 0 and 2 * s * p - p >= 0",
    ]


def test_a_later_case_says_that_no_case_before_it_is_so() -> None:
    lines = said(written(THREE))["three_cases"]
    assert lines[3:7] == [
        "at the first moment after the start at which x - 1 >= 0, and at the first after each"
        " event, an event happens, and at no other: x becomes 0, and what else it makes, as each"
        " case below says",
        "the event's case 1, if p >= 0 just before it: s becomes 2",
        "the event's case 2, if no case before it is so, and q > 0 just before it: s becomes 1",
        "the event's case 3, if no case before it is so: s becomes 0",
    ]


def test_an_event_that_may_happen_may_choose_too() -> None:
    lines = said(written(MAY))["a_turn_that_may_happen"]
    assert lines[4:7] == [
        "at each event, if x == 0 just before it: v becomes -v, and what else it makes, as each"
        " case below says",
        "the event's case 1, if p >= 0 just before it: s becomes 1",
        "the event's case 2, if no case before it is so: s becomes 0",
    ]


def test_the_evidence_names_each_formula_that_may_be_chosen() -> None:
    result = check("from totum import *\n" + dedent(PICK))
    [evidence] = result.evidence
    assert (
        "the event 'x -> 0, k -> 1 + k, s -> one of 1 or 0' happens at the first moment at which"
        " '- 1 + x >= 0', after the start and after each event, and at no other moment"
    ) in evidence.assumed


def test_the_file_writes_one_entry_of_proofs_for_each_case(pick: dict[str, Any]) -> None:
    one = _event(pick)
    assert sorted(one) == ["cases", "choose", "first", "steps", "value", "when", "witness"]
    assert [sorted(case) for case in one["cases"]] == [["leaves", "proofs"]] * 2
    assert len(one["choose"]["guards"]) == 1 and len(one["choose"]["steps"][0][1]) == 2


def test_a_reader_that_takes_an_event_for_steps_and_when_fails_at_once(
    pick: dict[str, Any],
) -> None:
    """Each event is a `Jump` with the whole steps of each case, so an old reader cannot skip a
    chosen unknown as one that the event leaves alone."""
    atoms = pick["statements"][-1]
    statement = _read_statement(atoms)
    [jump] = statement.events
    assert len(jump.cases) == 2 and all(1 in case for case in jump.cases)
    with pytest.raises(TypeError):
        [(_, _)] = statement.events  # type: ignore[misc]


# --- What the second checker refuses. ---


def test_a_case_without_its_proofs_is_refused(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    del one["cases"][1]
    assert why(forged) == "an event that chooses has proofs for each of its cases"


def test_the_proofs_of_one_case_do_not_show_another(pick: dict[str, Any]) -> None:
    """Case 1's proofs take p >= 0, which case 2 may not take."""
    forged, one = _changed(pick)
    one["cases"][1] = copy.deepcopy(one["cases"][0])
    assert why(forged) == "a proof assumes what it may not"


def test_the_proofs_of_a_case_are_held_to_its_own_steps(pick: dict[str, Any]) -> None:
    """Case 1's proofs put in s = 1, and the file now says that case 1 makes s = 2."""
    forged, one = _changed(pick)
    one["choose"]["steps"][0][1][0] = [["2", []]]
    assert why(forged) == "an event makes another state"


def test_a_case_may_not_take_the_guard_of_another(pick: dict[str, Any]) -> None:
    """Case 2's proof that p (2 s - 1) >= 0 after it needs -p > 0, the other side of the guard.
    With the guard turned round, case 2 is where p > 0, and its proof takes what it may not."""
    forged, one = _changed(pick)
    one["choose"]["guards"][0][0] = ">"
    one["choose"]["guards"][0][1] = [["-1", [[4, 1]]]]
    assert why(forged) == "a proof assumes what it may not"


def test_a_guard_is_a_claim_with_at_least_or_above(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    one["choose"]["guards"][0][0] = "=="
    assert why(forged) == "a guard is a claim with >= or >"


def test_a_guard_of_an_unknown_that_may_be_any_number_is_refused(pick: dict[str, Any]) -> None:
    """An unknown that has no rate and is not fixed need not have a value just before the event,
    as the limit of the flight. Here p is no longer fixed."""
    forged, _ = _changed(pick)
    forged["statements"][-1]["fixed"] = []
    assert why(forged) == "an unknown has no rate, and is not said to be fixed"


def test_a_chosen_unknown_has_a_formula_for_each_case(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    one["choose"]["steps"][0][1].pop()
    assert why(forged) == "a choice gives each unknown it chooses for one formula for each case"


def test_an_unknown_is_shared_or_chosen_not_both(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    one["steps"].append([1, [["1", []]]])
    assert why(forged) == "an event changes an unknown twice"


def test_a_choice_that_makes_one_state_in_every_case_chooses_nothing(
    pick: dict[str, Any],
) -> None:
    forged, one = _changed(pick)
    one["choose"]["steps"][0][1][1] = one["choose"]["steps"][0][1][0]
    assert why(forged) == "a choice whose cases all make the same state chooses nothing"


def test_a_choice_has_at_most_eight_guards(pick: dict[str, Any]) -> None:
    """Case i takes i facts, so the facts of all cases grow with the square of the guards."""
    forged, one = _changed(pick)
    one["choose"]["guards"] *= 9
    one["choose"]["steps"][0][1] = [[["1", []]]] * 9 + [[]]
    assert why(forged) == "a choice of an event has from 1 to 8 guards"


def test_an_event_that_chooses_has_no_proofs_outside_its_cases(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    one["proofs"] = one["cases"][0]["proofs"]
    assert why(forged) == "an event that chooses has its proofs in its cases"


def test_an_event_that_does_not_choose_has_no_cases(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    del one["choose"]
    assert why(forged) == "only an event that chooses has cases"


def test_a_case_has_no_field_that_is_not_read(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    one["cases"][0]["guess"] = []
    assert why(forged) == "a case of an event has a field not read"


def test_a_choice_names_only_unknowns_of_the_statement(pick: dict[str, Any]) -> None:
    forged, one = _changed(pick)
    one["choose"]["steps"][0][0] = 99
    assert why(forged) == "there is no such unknown"


# --- What the prover refuses. ---


@pytest.mark.usefixtures("_inside_a_claim")
@pytest.mark.parametrize("guard", ["x == 0", "x != 0"])
def test_a_guard_has_another_side_that_the_next_case_takes(guard: str) -> None:
    x = unknown("x")
    claim = {"x == 0": x == 0, "x != 0": x != 0}[guard]
    with pytest.raises(ChemError, match="a guard of `choose` is one comparison with >=, <="):
        choose([(claim, 1)], otherwise=0)


@pytest.mark.usefixtures("_inside_a_claim")
def test_choose_takes_pairs_of_a_guard_and_a_formula() -> None:
    with pytest.raises(ChemError, match="`choose` takes pairs of a guard and a formula"):
        choose([], otherwise=0)


@pytest.mark.usefixtures("_inside_a_claim")
def test_choose_takes_at_most_eight_guards() -> None:
    x = unknown("x")
    with pytest.raises(ChemError, match="`choose` takes at most 8 guards"):
        choose([(x >= n, n) for n in range(9)], otherwise=0)


@pytest.mark.usefixtures("_inside_a_claim")
def test_every_choice_of_one_event_has_the_same_guards() -> None:
    x, s, r, p = unknown("x"), unknown("s"), unknown("r"), unknown("p")
    with pytest.raises(ChemError, match="every `choose` of one event has the same guards"):
        event(
            [
                (s, choose([(p >= 0, 1)], otherwise=0)),
                (r, choose([(p > 0, 1)], otherwise=0)),
            ],
            first=x - 1 >= 0,
        )


@pytest.mark.usefixtures("_inside_a_claim")
def test_an_unknown_is_not_both_shared_and_chosen() -> None:
    x, s, p = unknown("x"), unknown("s"), unknown("p")
    with pytest.raises(ChemError, match="s has two steps"):
        event([(s, 0), (s, choose([(p >= 0, 1)], otherwise=0))], first=x - 1 >= 0)


def test_a_guard_with_a_root_is_refused_by_the_prover() -> None:
    program = PICK.replace("choose([(p >= 0, 1)]", "choose([(sqrt(p**2 + 1) >= 1, 1)]")
    assert refused(program).startswith(
        "a guard of `choose` is a polynomial of plain unknowns, so far, so that it has a value"
    )


def test_a_case_whose_guard_is_needed_but_missing_is_not_shown() -> None:
    """Without the guard, the step s -> 1 does not keep p (2 s - 1) >= 0 where p < 0."""
    program = PICK.replace(
        "choose([(p >= 0, 1)], otherwise=0)", "choose([(p >= 0, 1)], otherwise=1)"
    )
    assert refused(program).startswith("'2 s p - p >= 0' is not kept by the event")


# --- Every reader of an event is one of these. ---

_READERS = {
    "endings.py": 1,
    "events_in_goes.py": 7,
    "extremes.py": 2,
    "follow_steps.py": 1,
    "lets.py": 1,
    "motion_questions.py": 1,
    "premises.py": 1,
    "rounds.py": 2,
    "rules_goes.py": 1,
    "rules_joined.py": 2,
    "rules_methods.py": 4,
    "rules_motion.py": 2,
    "same_for_all.py": 2,
    "statement_reader.py": 13,
    "stretches.py": 9,
    "words.py": 3,
}
"""How many times each module of `certificates/` names the events of a statement or of a file.
A new reader of events has to be added here, and so looked at for the cases of ADR 142."""


def test_every_reader_of_events_is_listed() -> None:
    folder = Path(certificates.__file__).parent
    found = {}
    for module in sorted(folder.glob("*.py")):
        count = len(re.findall(r"\.events\b|[\"']events[\"']", module.read_text()))
        if count:
            found[module.name] = count
    assert found == _READERS


_PROVER_READERS = {
    "prover/__init__.py": 4,
    "prover/core/placement.py": 1,
    "prover/events.py": 4,
    "prover/motion.py": 4,
    "prover/motions/extremes.py": 2,
    "prover/motions/lasting.py": 2,
    "prover/motions/stretch.py": 7,
    "prover/witness/book.py": 3,
    "prover/witness/motions.py": 3,
    "prover/witness/paths.py": 3,
    "prover/witness/statements.py": 2,
    "motions/comebacks.py": 1,
    "motions/goes.py": 1,
    "motions/goes_events.py": 4,
    "motions/joins.py": 6,
    # One more since ADR 157: `_ask_lists_of_fields` reads `same_for_all`'s `chosen`, the lists of
    # its numbers, and no event.
    "language/choices.py": 8,
}
"""How many times each module of the prover, of `motions/` and of `language/` names the events of
what it shows or the unknowns that an event chooses for (the code review's n-1). The prover's
`Jump` keeps the shared steps and the chosen ones apart, so each reader of `steps` has to read
`chosen` too, or the cases: a new reader is looked at for that."""


def test_every_reader_of_events_in_the_prover_is_listed() -> None:
    root = Path(certificates.__file__).parents[1]
    found = {}
    for folder in ("prover", "motions", "language"):
        for module in sorted((root / folder).rglob("*.py")):
            count = len(re.findall(r"\.events\b|\.chosen\b", module.read_text()))
            if count:
                found[str(module.relative_to(root))] = count
    assert found == _PROVER_READERS


SAME_PICK = """
t, n, s, L, C = unknown("t"), unknown("n"), unknown("s"), unknown("L", above=0), unknown("C")
again = event(
    [(t, 0), (n, n + 1), (s, choose([(C - 1 >= 0, 1)], otherwise=0))],
    first=t - L >= 0,
    example=[t == 1, n == 0, s == 0, L == 1, C == 2],
)


@theorem
def one_bound():
    return same_for_all(
        [(C, L + 1)],
        of=[L],
        show=lambda: lasts(
            [(t, 1), (n, 0), (s, 0)],
            always=[],
            never_falls=[n >= 0, t >= 0, s >= 0, 1 - s >= 0],
            events=[again],
            example=[t == 0, n == 0, s == 0, L == 1, C == 2],
        ),
    )
"""


def test_a_guard_of_numbers_the_same_for_all_alone_is_refused() -> None:
    """A guard of the chosen number alone, `C - 1 >= 0`, would let a choice pick the case."""
    assert refused(SAME_PICK).startswith("'- 1 + C >= 0' is taken for true at every moment")
    data = written(SAME_PICK.replace("C - 1 >= 0", "C - 1 + t - t**2 >= 0"))
    inner = data["statements"][-1]["inner"]
    c = next(n for n, one in enumerate(data["statements"][-1]["atoms"]) if one.get("name") == "C")
    inner["events"][0]["choose"]["guards"] = [[">=", [["1", [[c, 1]]], ["-1", []]]]]
    assert why(data) == (
        "what is taken for true at every moment, at first, or at an event names a number and "
        "nothing that moves: say it in `given`, where it is claimed and shown"
    )


def test_the_page_shows_what_its_program_prints() -> None:
    page = (Path(__file__).parents[1] / "docs/specs/every-case/lasts.md").read_text(
        encoding="utf-8"
    )
    part = page.split("## Events that choose", 1)[1].split("\n## ", 1)[0]
    [program] = re.findall(r"^```python totum\n(.*?)^```", part, re.M | re.S)
    [shown] = re.findall(r"^```text\n(.*?)^```", part, re.M | re.S)
    lines = said(written(program))["the_side_follows_the_sign"]
    assert all(line in lines for line in shown.splitlines())


# --- With a definition whose rates hold another's numbers (ADR 145; review m2). ---

NESTED_COUNT = """
x, k, q, g = unknown("x"), unknown("k"), unknown("q"), unknown("g")
tick = event([(x, 0), (k, choose([(g >= 0, k + 1)], otherwise=k + 2))], first=x - 1 >= 0,
             example=[x == 1, k == 0, g == 1, a == 1, b == 1])


@theorem
def counts():
    with given(b > 0):
        return lasts([(x, 1), (k, 0), (q, drift.end(z)(a, b))], always=[k + 1 > 0],
                     never_falls=[k >= 0], events=[tick],
                     example=[x == 0, k == 0, q == 0, g == 1, a == 1, b == 1])
"""


def test_the_rates_of_a_motion_with_a_choosing_event_may_hold_a_nested_number() -> None:
    """The rates of a `lasts` whose event chooses hold drift.z, whose own rates hold top.s: the
    rates are read as wave 4 reads a defined number in them (ADR 120), and each case keeps k >= 0.
    A claim that the event does not keep is refused."""
    from test_definitions_inside_rates import DRIFT, TOP

    lines = said(written(TOP + DRIFT + NESTED_COUNT))["counts"]
    assert "q changes at the rate drift.z(a, b)" in lines
    assert "the event's case 1, if g >= 0 just before it: k becomes k + 1" in lines
    assert "the event's case 2, if no case before it is so: k becomes k + 2" in lines
    assert lines[-1] == "so, from then on: k + 1 > 0 and k >= 0"
    false = NESTED_COUNT.replace("never_falls=[k >= 0]", "never_falls=[k >= 0, -k >= 0]")
    assert refused(TOP + DRIFT + false).startswith("'- k >= 0' is not kept by the event")


def test_an_event_takes_its_steps_from_what_gives_them_once() -> None:
    """Its steps are gone through for the plain ones and again for those that choose: a one-shot
    iterator gives both passes the same pairs, as a list does."""
    x, s, p = unknown("x"), unknown("s"), unknown("p")
    pairs = [(x, 0), (s, choose([(p >= 0, 1)], otherwise=0))]
    listed = event(pairs, first=x - 1 >= 0)
    once = event(iter(pairs), first=x - 1 >= 0)
    assert (dict(once.steps), dict(once.chosen)) == (dict(listed.steps), dict(listed.chosen))
    assert once.guards == listed.guards and len(once.guards) == 1


def test_every_choose_of_an_event_may_share_a_guard_of_a_unit() -> None:
    """Two guards p >= 0 with p in metres are one: their difference is a zero in metres. A guard of
    another unit is another guard, and is refused as one, not by a sum of two units."""
    p, s, t, k = unknown("p", "m"), unknown("s"), unknown("t"), unknown("k")
    shared = event(
        [(s, choose([(p >= 0 * p, 1)], otherwise=0)), (t, choose([(p >= 0 * p, 2)], otherwise=0))],
        first=s - 1 >= 0,
    )
    assert len(shared.guards) == 1 and len(shared.chosen) == 2
    with pytest.raises(ChemError, match="every `choose` of one event has the same guards"):
        event(
            [
                (s, choose([(p >= 0 * p, 1)], otherwise=0)),
                (t, choose([(k >= 0, 2)], otherwise=0)),
            ],
            first=s - 1 >= 0,
        )
