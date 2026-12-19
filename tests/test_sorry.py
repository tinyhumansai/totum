"""Proofs that are not finished: what may stand in for a step, and who hears about it."""

from functools import partial
from pathlib import Path
from textwrap import dedent

import pytest

from totum import ChemError, sorry, theorem
from totum.checker import Result, check, run
from totum.cli import main

HEADER = "from totum import *\n\n"
PLAN = '''
@theorem
def every_escape_is_found():
    """If a body is thrown out, some step shows it."""
    return 1 + 1 == 2 and sorry("the digits kept have to grow with the steps")


@theorem
def staying_together_can_be_proved():
    return sorry("only known for two equal masses")


@theorem
def every_fate_is_found():
    return every_escape_is_found() and staying_together_can_be_proved()


@theorem
def one_is_one():
    return 1 == 1
'''


def checked(body: str) -> Result:
    result = check(HEADER + dedent(body))
    assert result.problems == []
    return result


def messages(body: str) -> list[str]:
    return [problem.message for problem in check(HEADER + dedent(body)).problems]


def test_a_theorem_with_a_missing_step_passes_and_says_so() -> None:
    result = checked(PLAN)
    rests = {
        theorem.name: [gap.why for gap in theorem.evidence.sorry] for theorem in result.theorems
    }
    digits, masses = (
        "the digits kept have to grow with the steps",
        "only known for two equal masses",
    )
    assert rests == {
        "every_escape_is_found": [digits],
        "staying_together_can_be_proved": [masses],
        "every_fate_is_found": [digits, masses],
        "one_is_one": [],
    }
    assert [(gap.line, gap.claim) for gap in result.unproved] == [
        (7, "theorem 'every_escape_is_found'"),
        (12, "theorem 'staying_together_can_be_proved'"),
    ]


def test_what_can_be_computed_still_decides() -> None:
    """The steps beside a missing one are checked, so a wrong plan is found early."""
    assert messages("@theorem\ndef wrong():\n    return sorry('later') and 1 + 1 == 3") == [
        "theorem 'wrong' is false"
    ]


def test_filling_the_gap_clears_everything_above_it() -> None:
    filled = PLAN.replace('sorry("only known for two equal masses")', "2 > 1")
    above = checked(filled).theorems[2]
    assert [gap.claim for gap in above.evidence.sorry] == ["theorem 'every_escape_is_found'"]


def test_an_assertion_can_have_a_missing_step() -> None:
    result = checked("assert sorry('look this up') and 1 < 2")
    assert [gap.why for gap in result.unproved] == ["look this up"]


def test_one_gap_in_a_loop_is_one_gap() -> None:
    body = "@theorem\ndef all_cases():\n    return all(sorry('a bound') for _ in range(5))"
    assert len(checked(body).unproved) == 1


def test_citing_a_theorem_passes_on_all_that_it_rests_on() -> None:
    result = checked(
        """
        @theorem
        def weighed():
            return measured("2.0(1)", "a scale") > 1

        @theorem
        def again():
            return weighed()
        """
    )
    assert [claim.evidence.measured for claim in result.theorems] == [True, True]


def test_a_gap_cannot_be_hidden_outside_a_claim() -> None:
    """A True that was kept in a variable would let a later theorem look finished."""
    assert messages("done = sorry('never')") == [
        "sorry stands in for a missing step of a proof, so write it inside a theorem or an assert"
    ]
    unfinished = "@theorem\ndef gap():\n    return sorry('never')\n"
    assert messages(unfinished + "done = gap()") == [
        "theorem 'gap' can only be used inside another theorem or an assert"
    ]
    # One made inside another claim, or replaced by a later one of the same name, still counts.
    inside = "@theorem\ndef outer():\n" + "".join(
        f"    {line}\n" for line in unfinished.splitlines()
    )
    assert [gap.why for gap in checked(inside + "    return True").unproved] == ["never"]
    replaced = unfinished + "@theorem\ndef gap():\n    return True\n"
    assert [gap.why for gap in checked(replaced).unproved] == ["never"]


def test_a_gap_in_main_counts_once_it_has_run() -> None:
    result = checked("@main\ndef start():\n    theorem(lambda: sorry('not yet'))")
    assert result.unproved == []
    assert run(result) == []
    assert [gap.why for gap in result.unproved] == ["not yet"]


HELPER = "write it in the body of the theorem or assert itself"


@pytest.mark.parametrize("cached", ["", "@lru_cache\n"])
def test_a_helper_cannot_swallow_a_gap(cached: str) -> None:
    """A cached helper runs once, so only the first claim that used it was marked."""
    helper = f"from functools import lru_cache\n{cached}def helper():\n    return "
    claims = "@theorem\ndef first():\n    return helper()\nassert helper()\n"
    [gap] = messages(helper + "sorry('never')\n" + claims)[:1]
    assert HELPER in gap
    unfinished = "@theorem\ndef gap():\n    return sorry('never')\n"
    [used] = messages(unfinished + helper + "gap()\n" + claims)[:1]
    assert used == (
        "theorem 'gap' is a step of the claim that calls it, so "
        "write it in the body of the theorem or assert itself, and not in a helper"
    )


PLAIN = "a theorem is a plain function, so take the other decorator away from "


def test_a_claim_that_remembers_its_answer_is_refused() -> None:
    """Its gap was marked once, and every other claim that called it looked finished."""
    lemma = "from functools import lru_cache\n@lru_cache\ndef lemma():\n    return sorry('never')\n"
    claim = "@theorem\ndef it():\n    return lemma()\n"
    problems = messages(lemma + "theorem(lemma)\n" + claim)
    assert problems[0] == PLAIN + "'lemma'"
    assert PLAIN + "'lemma'" in messages(lemma.replace("@lru", "@theorem\n@lru"))[0]


def test_a_claim_that_remembers_its_answer_cannot_be_used_elsewhere(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "e.totum.py").write_text(
        "from functools import lru_cache\n" + HEADER + "@lru_cache\ndef lemma():\n"
        "    return sorry('never')\ntheorem(lemma)\n"
    )
    user = tmp_path / "user.totum.py"
    user.write_text(HEADER + "e = use('e')\n@theorem\ndef it():\n    return e.lemma()\n")
    assert main(["--no-sorry", str(user)]) == 1
    assert PLAIN in capsys.readouterr().err


def test_a_claim_with_some_of_its_inputs_filled_in_is_refused() -> None:
    with pytest.raises(ChemError, match="a theorem is a plain function"):
        theorem(partial(bool, 1))


def test_a_cached_gap_in_another_program_is_refused(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "d.totum.py").write_text(
        "from functools import lru_cache\n" + HEADER + "@lru_cache\ndef helper():\n"
        "    return sorry('never')\n"
    )
    user = tmp_path / "user.totum.py"
    user.write_text(HEADER + "d = use('d')\n@theorem\ndef it():\n    return d.helper()\n")
    assert main(["--no-sorry", str(user)]) == 1
    assert HELPER in capsys.readouterr().err


@pytest.mark.parametrize(
    "step",
    [
        "all(sorry('x') for _ in range(2))",
        "[sorry('x') for _ in range(2)][0]",
        "(lambda: sorry('x'))()",
        "all(map(sorry, ['x']))",
        "gap() and all(gap() for _ in range(2))",
    ],
)
def test_the_body_of_a_claim_is_all_that_is_written_inside_it(step: str) -> None:
    unfinished = "@theorem\ndef gap():\n    return sorry('x')\n"
    result = checked(unfinished + f"@theorem\ndef it():\n    return {step}\nassert {step}\n")
    assert all(evidence.sorry for evidence in result.evidence)


def test_a_claim_made_inside_another_passes_its_gaps_on() -> None:
    result = checked(
        """
        @theorem
        def outer():
            theorem(lambda: sorry("inside"))
            return 1 == 1
        """
    )
    [outer] = result.theorems
    assert [gap.why for gap in outer.evidence.sorry] == ["inside"]


def test_a_program_used_inside_a_claim_keeps_its_gaps_to_itself(plan: Path) -> None:
    """Only its first use runs it, so what a claim rests on cannot come from that."""
    body = "@theorem\ndef {}():\n    return use('plan').one_is_one()\n"
    result = check(HEADER + body.format("a") + body.format("b"), str(plan.parent / "u.totum.py"))
    assert result.problems == []
    assert [theorem.evidence.sorry for theorem in result.theorems] == [[], []]


def test_a_program_with_a_gap_is_not_started_when_gaps_are_refused(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    path = tmp_path / "start.totum.py"
    path.write_text(HEADER + PLAN + "\n@main\ndef start():\n    print('started')\n")
    assert main(["--no-sorry", str(path)]) == 1
    assert capsys.readouterr().out == ""
    path.write_text(HEADER + "@main\ndef start():\n    theorem(lambda: sorry('late'))\n")
    assert main(["--no-sorry", str(path)]) == 1
    assert "still to show: late" in capsys.readouterr().err


@pytest.mark.parametrize("cached", ["", "@lru_cache\n"])
def test_a_law_has_no_gaps(cached: str) -> None:
    law = f"from functools import lru_cache\n@law\n{cached}def holds():\n    'It holds.'\n"
    problems = messages(law + "    return sorry('never')\nassert holds()\n")
    assert HELPER in problems[0]


def test_the_raw_side_of_a_reduction_has_no_gaps() -> None:
    body = """
        def raw(x):
            "Let it run."
            return x if sorry("the simulation") else x

        @reduction(of=raw, tried=[1], within=exact("0.1"))
        def same(x):
            "It is itself."
            return x
        """
    assert HELPER in messages(body)[0]


@pytest.mark.parametrize("why", ["", "  ", None, 3])
def test_a_gap_says_what_is_missing(why: object) -> None:
    with pytest.raises(ChemError, match="say what is still to be shown"):
        theorem(lambda: sorry(why))  # type: ignore[arg-type]


def test_a_gap_without_words_says_what_to_write() -> None:
    with pytest.raises(ChemError, match="say what is still to be shown"):
        theorem(lambda: sorry())


def test_a_question_cannot_judge_with_a_gap() -> None:
    [message] = messages(
        """
        @question(holds=["n >= 1"], fails=["n < 1"])
        def counts():
            "Which numbers are there?"
            return {"one": {"n": 1 if sorry("count them") else 2}}
        """
    )
    assert message == (
        "question 'counts' judges the guesses of a search, so nothing in it can be left to prove: "
        "count them"
    )


@pytest.fixture
def plan(tmp_path: Path) -> Path:
    path = tmp_path / "plan.totum.py"
    path.write_text(HEADER + PLAN)
    return path


def test_the_command_does_not_call_it_ok(plan: Path, capsys: pytest.CaptureFixture[str]) -> None:
    assert main([str(plan)]) == 0
    assert capsys.readouterr().out == f"{plan}: not finished (4 theorems; resting 3 on sorry)\n"


def test_the_command_lists_what_is_left_and_what_waits_for_it(
    plan: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.chdir(plan.parent)
    assert main(["--sorries", plan.name]) == 0
    assert capsys.readouterr().out.splitlines()[1:] == [
        f"  {plan.name}:7: theorem 'every_escape_is_found'",
        "    to show: the digits kept have to grow with the steps",
        "    waiting for it: theorem 'every_fate_is_found'",
        f"  {plan.name}:12: theorem 'staying_together_can_be_proved'",
        "    to show: only known for two equal masses",
        "    waiting for it: theorem 'every_fate_is_found'",
    ]


def test_the_command_can_refuse_what_is_not_finished(
    plan: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main(["--no-sorry", str(plan)]) == 1
    shown = capsys.readouterr()
    assert shown.out == ""
    assert shown.err.splitlines() == [
        f"{plan}:7: error: theorem 'every_escape_is_found' is not finished, still to show: "
        "the digits kept have to grow with the steps",
        f"{plan}:12: error: theorem 'staying_together_can_be_proved' is not finished, "
        "still to show: only known for two equal masses",
    ]


def test_a_gap_in_another_program_is_found_where_it_is_relied_on(
    plan: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    user = plan.parent / "user.totum.py"
    user.write_text(
        HEADER + 'plan = use("plan")\n\n\n@theorem\ndef it_follows():\n'
        "    return plan.staying_together_can_be_proved()\n"
    )
    assert main([str(user)]) == 1
    assert capsys.readouterr().err == (
        f"{user}:1: error: this program checks no claim; add a checked instance, a lemma, "
        "or an assertion\n"
    )
    assert main(["--sorries", str(user)]) == 0
    assert capsys.readouterr().out == (
        f"{user}: not finished (1 theorems; resting 1 on sorry)\n"
        f"  {plan}:12: theorem 'staying_together_can_be_proved'\n"
        "    to show: only known for two equal masses\n"
        "    waiting for it: theorem 'it_follows'\n"
    )
    assert main(["--no-sorry", str(user)]) == 1
    # Using a program, without relying on what is open in it, leaves nothing open here.
    user.write_text(HEADER + 'plan = use("plan")\nassert plan.one_is_one()\n')
    assert main(["--no-sorry", str(user)]) == 0
