"""A question about numbers, answered on either side, in the same words (ADR 118).

`whether(claim, yes=True)` shows the claim, and `whether(claim, no=[(x, 1)])` gives a point at
which it fails. The words of the question are the same either way, and the same as those of the
question stated and open; the side is the last line. The second checker matches the side, which
its own rule checked, with the question, and forms the other side of the claim itself.
"""

import copy
import json
import re
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book

HEAD = """
x, y = unknown("x"), unknown("y")
k, m = unknown("k", above=0), unknown("m", above=0)
"""

CUBICS = """
@theorem
def stays():
    with given(x >= 1):
        return whether(x**3 - 3 * x + 3 >= 0, yes=True, using=[x - 1])

@theorem
def dips():
    with given(x >= 1):
        return whether(x**3 - 3 * x + 1 >= 0, no=[(x, 1)])
"""

OPEN = """
@theorem
def dips_open():
    with stated("nobody knows yet"):
        with given(x >= 1):
            return whether(x**3 - 3 * x + 1 >= 0)

@theorem
def stays_open():
    with stated("nobody knows yet"):
        with given(x >= 1):
            return whether(x**3 - 3 * x + 3 >= 0)
"""


def result_of(program: str) -> Any:
    return check("from totum import *\n" + dedent(HEAD) + dedent(program), "whether.totum.py")


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = result_of(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def said(data: dict[str, Any]) -> dict[str, list[str]]:
    """What the second checker prints for each theorem, open or not, which shows one statement."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    found = {name: lines for name, [lines] in checked.theorems}
    found.update({name: lines for name, [lines], _ in checked.resting})
    return found


def why(data: dict[str, Any]) -> str:
    """Why the second checker refuses a file, without the name of the theorem in front."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    found = problems[0]
    for name in [one["name"] for one in data["theorems"]]:
        found = found.removeprefix(f"{name}: ")
    return found


def number(data: dict[str, Any], theorem: str) -> int:
    """The number of the statement that a theorem shows."""
    [entry] = [one for one in data["theorems"] if one["name"] == theorem]
    found: int = entry["shows"][-1]
    return found


def question(data: dict[str, Any], theorem: str) -> dict[str, Any]:
    found: dict[str, Any] = data["statements"][number(data, theorem)]
    assert found["rule"] == "whether"
    return found


# --- The words: the same whichever side, and the same as the question that is open. ---


def test_a_question_prints_the_same_words_open_and_answered_on_either_side() -> None:
    lines = said(written(CUBICS + OPEN))
    assert lines["dips"] == [
        "given: x - 1 >= 0",
        "the question, whether in every case: -3 * x + x**3 + 1 >= 0",
        "answer: no, as it fails at the point x = 1, which meets all that is given",
    ]
    assert lines["stays"] == [
        "given: x - 1 >= 0",
        "the question, whether in every case: -3 * x + x**3 + 3 >= 0",
        "answer: yes, in every case",
    ]
    assert lines["dips"][:-1] == lines["dips_open"]
    assert lines["stays"][:-1] == lines["stays_open"]


def test_a_question_with_bounds_prints_them_on_either_side() -> None:
    lines = said(
        written("""
        @theorem
        def never_below_zero():
            return whether(k * x**2 + m * y**2 >= 0, yes=True)

        @theorem
        def not_always_above_zero():
            return whether(k * x**2 + m * y**2 > 0, no=[(x, 0), (y, 0), (k, 1), (m, 1)])
        """)
    )
    assert lines["never_below_zero"] == [
        "given: k > 0 and m > 0",
        "the question, whether in every case: x**2 * k + y**2 * m >= 0",
        "answer: yes, in every case",
    ]
    assert lines["not_always_above_zero"] == [
        "given: k > 0 and m > 0",
        "the question, whether in every case: x**2 * k + y**2 * m > 0",
        "answer: no, as it fails at the point x = 0, y = 0, k = 1, m = 1, which meets all that is "
        "given",
    ]


def test_a_question_with_one_over_a_number_prints_as_the_one_that_is_open() -> None:
    lines = said(
        written("""
        @theorem
        def a_number_and_one_over_it():
            with given(x > 0):
                return whether(x + 1 / x >= 2, yes=True, using=[x - 1])

        @theorem
        def a_number_and_one_over_it_open():
            with stated("asked"):
                with given(x > 0):
                    return whether(x + 1 / x >= 2)
        """)
    )
    assert lines["a_number_and_one_over_it"][:-1] == lines["a_number_and_one_over_it_open"]
    assert lines["a_number_and_one_over_it"][-1] == "answer: yes, in every case"


def test_the_answer_is_in_the_evidence() -> None:
    result = result_of(CUBICS)
    assert result.ok, result.problems
    evidence = {one.name: str(one.evidence) for one in result.theorems}
    assert "answer: no, '1 - 3 x + x^3 >= 0' fails at x = 1" in evidence["dips"]
    assert "answer: yes, '3 - 3 x + x^3 >= 0' holds in every case" in evidence["stays"]


def test_an_open_question_needs_no_example_and_rests_on_what_is_open() -> None:
    checked = certificates.check(written(OPEN))
    assert not checked.problems
    assert not checked.theorems
    assert [(name, why) for name, _, [(_, why, _)] in checked.resting] == [
        ("dips_open", "nobody knows yet"),
        ("stays_open", "nobody knows yet"),
    ]


# --- What the prover refuses. ---


ONE_SIDE = (
    "answer the question on one side: `yes=True` shows the claim, and `no=[(x, 1)]` gives a point"
    " at which it fails"
)
POLYNOMIAL = (
    "the side no is one exact point, so the claim and what is given are polynomials in plain or"
    " whole unknowns, without roots, logs, or one over a formula"
)
ONE_TEXT = (
    "a question speaks of a root of a box or of an unknown named pi, which print as a free unknown"
    " or the angle do"
)
BOUND_BELOW = (
    "a question speaks of an unknown with a bound below or a range, which its words cannot say yet:"
    " give it a bound above, or say the bound with `given`"
)


@pytest.mark.parametrize(
    ("body", "message"),
    [
        ("whether(x > 0)", ONE_SIDE),
        ("whether(x**2 >= 0, yes=True, no=True)", ONE_SIDE),
        (
            "whether(x**2 >= 0, no=False)",
            "`no` takes an exact point, as in no=[(x, 1)], or True to search for one",
        ),
        ("whether(x**2 >= 0, yes=1)", "`yes` takes True, to show the claim"),
        ("whether(True)", "whether takes a comparison of unknowns, such as x > 0, not True"),
        (
            "whether(x > 0, no=[(x, 0)], using=[x])",
            "a point shows the side no by itself; leave out `using`",
        ),
        (
            "whether(x > 0, no=[(x, 1)])",
            "the witness does not meet every given and the required comparison",
        ),
        ("whether(x**2 + 1 > 0, no=True)", "no exact witness was found for '- 1 - x^2 >= 0'"),
        (
            "whether(x**3 > 0, yes=True)",
            "'x^3 > 0' does not hold in every case: it fails for x = -1000",
        ),
        (
            "whether(x - x - 1 >= 0, no=True)",
            "a question speaks of unknowns, and '- 1 >= 0' is about none",
        ),
        ("whether(1 / k > 1, no=True)", POLYNOMIAL),
        ("whether(sqrt(k) - 1 > 0, no=True)", POLYNOMIAL),
        (
            "whether(partial(partial(x**2 * y, x), y) == 2 * x, yes=True)",
            "a question is about numbers: it takes no field and no partial derivative, so far",
        ),
    ],
)
def test_the_prover_refuses_a_question_that_is_not_answered_on_one_side(
    body: str, message: str
) -> None:
    result = result_of(f"@theorem\ndef it():\n    return {body}\n")
    assert not result.ok
    assert result.problems[0].message == message


def test_a_question_that_is_stated_takes_no_side() -> None:
    result = result_of("""
        @theorem
        def it():
            with stated("asked"):
                return whether(x > 0, yes=True)
        """)
    assert result.problems[0].message == (
        "a question that is stated is not answered yet: leave out `yes`, `no` and `using`"
    )


def test_a_question_about_an_unknown_with_a_bound_below_is_refused() -> None:
    result = result_of("""
        b = unknown("b", below=5)

        @theorem
        def it():
            return whether(5 - b > 0, yes=True)
        """)
    assert result.problems[0].message == BOUND_BELOW


# --- What the second checker refuses, in a file that was changed after it was written. ---


def test_the_proof_of_a_claim_under_the_other_side_is_refused() -> None:
    data = written(CUBICS)
    stays = question(data, "stays")
    stays["answer"]["side"] = "no"
    assert why(data) == "a side no is an exact point"
    data = written(CUBICS)
    dips = question(data, "dips")
    dips["answer"]["side"] = "yes"
    assert why(data) == "a side yes is a claim about every number"


def test_the_proof_of_another_question_is_refused() -> None:
    data = written(CUBICS)
    dips = question(data, "dips")
    dips["answer"] = copy.deepcopy(question(data, "stays")["answer"])
    assert why(data) == "a side yes shows another claim"
    data = written(OPEN + CUBICS)
    # A question is not a side, even one that is open.
    question(data, "dips")["answer"]["statement"] = number(data, "dips_open")
    assert why(data) == "a side no is an exact point"


def sides(claim: str) -> dict[str, Any]:
    """The cubics, and a point under the same given at which `claim` holds, for a side no."""
    return written(
        f"""
@theorem
def a_point():
    with given(x >= 1):
        return there_is({claim})
"""
        + CUBICS
    )


@pytest.mark.parametrize(
    ("claim", "theorem"),
    [
        # The claim itself, which holds at x = 2: the point does not make it fail.
        ("x**3 - 3 * x + 3 >= 0", "stays"),
        # Not the other side of `c >= 0`: both hold where c is 0.
        ("-(x**3 - 3 * x + 1) >= 0", "dips"),
        # Not the other side of `c >= 0` either: it says more than that c fails.
        ("-(x**3 - 3 * x + 1) - 1 >= 0", "dips"),
    ],
)
def test_a_side_no_that_is_not_the_other_side_of_the_claim_is_refused(
    claim: str, theorem: str
) -> None:
    data = sides(claim)
    assert said(data)  # The point is right: what is wrong is only its claim.
    one = question(data, theorem)
    one["answer"] = {"side": "no", "statement": number(data, "a_point")}
    assert why(data) == "a side no makes another claim fail"


def test_a_side_that_is_given_something_else_is_refused() -> None:
    data = written(
        """
@theorem
def further_out():
    with given(x >= 2):
        return show(x**3 - 3 * x + 3 >= 0, using=[x - 1])
"""
        + CUBICS
    )
    question(data, "stays")["answer"]["statement"] = number(data, "further_out")
    assert why(data) == "the side is given something else than the question"


def test_a_side_about_other_numbers_is_refused() -> None:
    data = written("""
        @theorem
        def square_of_y():
            return show(y**2 >= 0)

        @theorem
        def square_of_x():
            return whether(x**2 >= 0, yes=True)
        """)
    question(data, "square_of_x")["answer"]["statement"] = number(data, "square_of_y")
    assert why(data) == "the side speaks of other numbers than the question"


@pytest.mark.parametrize("step", [0, 1])
def test_a_side_that_is_the_question_or_after_it_is_refused(step: int) -> None:
    data = written(CUBICS)
    stays = question(data, "stays")
    stays["answer"]["statement"] = number(data, "stays") + step
    assert why(data) == "an answer names an earlier statement"


def test_a_side_yes_that_takes_a_bound_the_question_does_not_say_is_refused() -> None:
    data = written(CUBICS)
    side = data["statements"][question(data, "stays")["answer"]["statement"]]
    side["atoms"].append({"name": "c", "above": "0"})
    for proof in side["proofs"]:
        proof.insert(len(proof) - 1, ["above", len(side["atoms"]) - 1])
    assert why(data) == "a side yes takes a bound that the question does not say"


def test_a_forged_point_is_refused_by_the_rule_of_the_side() -> None:
    data = written(CUBICS)
    side = data["statements"][question(data, "dips")["answer"]["statement"]]
    side["witness"] = [[0, "2"]]
    # The side is a step that no theorem names: its own rule refuses it, and so the question.
    assert why(data) == "a step: the witness does not meet the claim"


def test_a_question_is_not_a_fact_that_a_proof_may_use() -> None:
    data = written(CUBICS)
    dips = number(data, "dips")
    data["statements"].append(
        {
            "rule": "numbers",
            "atoms": [{"name": "x"}],
            "given": [[">=", [["-1", []], ["1", [[0, 1]]]]]],
            "always": copy.deepcopy(data["statements"][dips]["always"]),
            "construction": copy.deepcopy(data["statements"][dips]["construction"]),
            "witness": [[0, "1"]],
            "proofs": [
                [
                    ["given", ">=", [["-1", []], ["1", [[0, 1]]]], False],
                    ["use", dips, 0, [[["1", [[0, 1]]]]], [0], []],
                ]
            ],
        }
    )
    shows = [len(data["statements"]) - 1]
    data["theorems"].append({"name": "the_cubic_never_dips", "file": "", "shows": shows})
    assert why(data) == (
        "only a claim about every number or a checked row or start can be used at one moment"
    )


def test_a_refutation_of_a_stated_theorem_can_answer_no() -> None:
    data = written(
        """
@theorem(example=[x == 2])
def conjecture():
    with stated("the cubic never dips"):
        with given(x >= 1):
            return show(x**3 - 3 * x + 1 >= 0)

@theorem
def refuted():
    return refutes(conjecture, witness=[(x, 1)])
"""
        + CUBICS
    )
    question(data, "dips")["answer"]["statement"] = number(data, "refuted")
    lines = said(data)["dips"]
    assert lines[-1] == "answer: no, as it fails at the point x = 1, which meets all that is given"
    # A refutation of another claim answers nothing here.
    question(data, "stays")["answer"] = {"side": "no", "statement": number(data, "refuted")}
    assert why(data) == "a side no makes another claim fail"


def test_a_side_that_is_open_leaves_the_question_resting_on_it() -> None:
    data = written(
        """
@theorem(example=[x == 2])
def hoped():
    with stated("the cubic stays up"):
        with given(x >= 1):
            return show(x**3 - 3 * x + 3 >= 0)
"""
        + CUBICS
    )
    question(data, "stays")["answer"]["statement"] = number(data, "hoped")
    checked = certificates.check(data)
    assert not checked.problems
    [(_, lines, [(stating, _, _)])] = [one for one in checked.resting if one[0] == "stays"]
    assert lines[0][-1] == "answer: yes, in every case"
    assert stating == "hoped"


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (lambda q: q["answer"].update(side="maybe"), "an answer is yes or no"),
        (lambda q: q["answer"].update(why="trust me"), "an answer has a field that is not read"),
        (lambda q: q.update(answer=[0]), "an answer is written as its fields"),
        (lambda q: q.pop("answer"), "a question that is not open has an answer"),
        (lambda q: q.update(proofs=[]), "a statement has a field that its rule does not read"),
        (
            lambda q: q.update(rates=[[0, [["1", []]]]]),
            "a question is about numbers, so far, and not about a motion",
        ),
        (lambda q: q["always"].append(q["always"][0]), "a question asks about one claim"),
    ],
)
def test_the_second_checker_refuses_a_question_that_is_not_well_formed(
    change: Any, message: str
) -> None:
    data = written(CUBICS)
    change(question(data, "stays"))
    assert why(data) == message


def test_the_second_checker_refuses_a_question_about_a_bound_below() -> None:
    data = written(CUBICS)
    stays = question(data, "stays")
    stays["atoms"][0]["below"] = "100"
    assert why(data) == BOUND_BELOW
    data = written(CUBICS)
    question(data, "stays")["atoms"][0]["between"] = ["0", "100"]
    assert why(data) == BOUND_BELOW


def test_a_question_about_a_whole_number_says_that_it_is_whole() -> None:
    lines = said(
        written("""
        n = unknown("n", whole=True)

        @theorem
        def squares_outgrow_their_root():
            with given(n >= 1):
                return whether(n * n >= n + 1, no=True)
        """)
    )
    assert lines["squares_outgrow_their_root"] == [
        "n is a whole number",
        "given: n - 1 >= 0",
        "the question, whether in every case: -n + n**2 - 1 >= 0",
        "answer: no, as it fails at the point n = 1, which meets all that is given",
    ]


def test_an_example_checks_a_question_answered_yes() -> None:
    result = result_of("""
        @theorem(example=[x == 2])
        def stays():
            with given(x >= 1):
                return whether(x**3 - 3 * x + 3 >= 0, yes=True, using=[x - 1])
        """)
    assert result.ok, result.problems


def test_the_program_on_the_page_of_claims_prints_what_the_page_says() -> None:
    page = (Path(__file__).parents[1] / "docs/specs/language/claims.md").read_text(encoding="utf-8")
    section = page.split("## Questions\n", 1)[1]
    [source] = re.findall(r"^```python totum\n(.*?)^```", section, re.M | re.S)
    result = check(source, "claims.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    lines = said(json.loads(json.dumps(book.data())))["the_cubic_dips_below_zero"]
    printed = "\n".join(["the_cubic_dips_below_zero", *(f"  {line}" for line in lines)])
    assert f"```text\n{printed}\n```" in section


def test_a_question_about_a_field_is_refused_before_it_is_written() -> None:
    result = result_of("""
        F = field("F", "1", of=[x], order=2)

        @theorem
        def it():
            with stated("asked"):
                return whether(F(x) ** 2 >= 0)
        """)
    assert result.problems[0].message == (
        "a question is about numbers: it takes no field and no partial derivative, so far"
    )


def test_a_question_is_not_a_fact_that_show_may_use() -> None:
    result = result_of(
        CUBICS
        + """
@theorem
def it():
    with given(x >= 1):
        return show(x**3 - 3 * x + 4 >= 0, using=[stays])
"""
    )
    assert result.problems[0].message == (
        "theorem 'stays' asks a question, which is not a fact to build on; use the theorem that"
        " shows its side"
    )


def test_the_second_checker_refuses_a_question_about_no_unknown() -> None:
    data = written(CUBICS)
    stays = question(data, "stays")
    stays["always"] = [[">=", [["1", []]]]]
    stays["construction"] = [one for one in stays["construction"] if one[0] != "always"]
    stays["construction"].append(["always", 0, [["number", "1"]]])
    assert why(data) == "a question speaks of unknowns"


# --- One text is one question: no atom of a question prints as another one does. ---


@pytest.mark.parametrize(
    "program",
    [
        'p = unknown("pi")\n@theorem\ndef it():\n    return whether(p * x**2 >= 0, no=True)\n',
        "[r] = root_in([x**3 - 2], [x], [(1, 2)]).coordinates\n"
        "@theorem\ndef it():\n    return whether(r > 1, yes=True)\n",
        'p = unknown("pi")\n@theorem\ndef it():\n    with stated("asked"):\n'
        "        return whether(p * x**2 >= 0)\n",
    ],
)
def test_the_prover_refuses_a_question_about_a_name_that_prints_as_another(program: str) -> None:
    result = result_of(program)
    assert result.problems[0].message == (
        ONE_TEXT + ": name the unknown otherwise, or say the root with `given`"
    )


def test_a_question_about_the_angle_pi_is_taken() -> None:
    lines = said(written("@theorem\ndef it():\n    return whether(pi * x**2 >= 0, yes=True)\n"))
    assert lines["it"] == [
        "the question, whether in every case: x**2 * pi >= 0",
        "answer: yes, in every case",
    ]


def test_the_second_checker_refuses_a_question_about_an_unknown_named_pi() -> None:
    data = written(CUBICS)
    for statement in data["statements"]:
        statement["atoms"][0]["name"] = "pi"
    assert why(data) == ONE_TEXT


def test_the_second_checker_refuses_a_question_about_a_root_of_a_box() -> None:
    data = written("""
        [r] = root_in([x**3 - 2], [x], [(1, 2)]).coordinates

        @theorem
        def above_one():
            return show(r > 1)
        """)
    side = data["statements"][number(data, "above_one")]
    asked = {key: copy.deepcopy(side[key]) for key in side if key != "proofs"}
    asked["rule"] = "whether"
    asked["answer"] = {"side": "yes", "statement": number(data, "above_one")}
    data["statements"].append(asked)
    data["theorems"].append({"name": "q", "file": "", "shows": [len(data["statements"]) - 1]})
    assert any("box_root" in atom for atom in asked["atoms"])
    assert why(data) == ONE_TEXT


def test_a_name_with_a_space_is_in_brackets_in_the_answer() -> None:
    lines = said(
        written("""
        far = unknown("how far")

        @theorem
        def it():
            return whether(far**2 > 0, no=[(far, 0)])
        """)
    )
    assert lines["it"][-1] == "answer: no, as it fails at the point (how far) = 0"


def test_a_side_that_was_refused_is_named_so() -> None:
    data = written(CUBICS)
    side = data["statements"][question(data, "dips")["answer"]["statement"]]
    side["witness"] = [[0, "2"]]
    assert "dips: the side of the question was refused" in certificates.check(data).problems


# --- `joined` builds on no question, and on no point. ---


@pytest.mark.parametrize(
    ("first", "message"),
    [
        (
            "with given(x >= 1):\n        return whether(x**3 - 3 * x + 1 >= 0, no=[(x, 1)])",
            "asks a question, which is not a fact to build on; use the theorem that shows its side",
        ),
        (
            "with given(x >= 1):\n        return there_is(-(x**3 - 3 * x + 1) > 0)",
            "shows a claim at one point, which is not a fact about every case",
        ),
        (
            "with given(x >= 1):\n        return there_is(-(x**3 - 3 * x + 1) + y > 0,"
            " witness=[(y, x**3)])",
            "shows that there are numbers for a claim, which is not a fact about every case",
        ),
    ],
)
def test_joined_takes_no_question_and_no_point_as_a_fact(first: str, message: str) -> None:
    result = result_of(f"""
t = unknown("t")

@theorem
def first():
    {first}

@theorem
def false_claim():
    with given(x >= 1):
        return joined([first], [(t, exact(1))], always=[-(x**3 - 3 * x + 1) > 0])
""")
    assert not result.ok
    assert result.problems[0].message == f"theorem 'first' does not fit here: it {message}"


def test_joined_takes_no_refutation_as_a_fact() -> None:
    result = result_of("""
t = unknown("t")

@theorem(example=[x == 2])
def conjecture():
    with stated("the cubic never dips"):
        with given(x >= 1):
            return show(x**3 - 3 * x + 1 >= 0)

@theorem
def refuted():
    return refutes(conjecture, witness=[(x, 1)])

@theorem
def false_claim():
    with given(x >= 1):
        return joined([refuted], [(t, exact(1))], always=[x**3 - 3 * x + 1 >= 0])
""")
    assert not result.ok
    assert result.problems[0].message == (
        "theorem 'refuted' does not fit here: it shows that a claim fails at one point, which is"
        " not a fact about every case"
    )


ROOT = """
u, r, t = unknown("u"), unknown("r"), unknown("t")

@theorem
def first():
    return root_between(u**3 + u - 2, by=u, start=0, end=2, rising_by=1, at=r)
"""


@pytest.mark.parametrize(
    "second",
    [
        "joined([first], [(t, exact(1))], once=[r**3 + r - 2 == 0], start=[t == 0])",
        "joined([first], [(t, exact(1))], always=[r**3 + r - 2 == 0])",
        "show(r**3 + r - 2 == 0, rates=[(t, exact(1))], using=[first], start=[t == 0])",
    ],
)
def test_joined_builds_only_on_what_the_second_checker_takes_as_a_link(second: str) -> None:
    """A root that a theorem shows is there is no fact about every r: `joined` refuses it."""
    result = result_of(ROOT + f"\n@theorem\ndef false_claim():\n    return {second}\n")
    assert not result.ok
    assert result.problems[0].message == (
        "theorem 'first' does not fit here: it shows a statement of the rule 'root', which is not"
        " a fact about every motion or every case; `joined` builds on claims about numbers and on"
        " `lasts`, `happens`, `hits`, `settles`, `settles_at`, `joined`, `reaches`, `eventually`,"
        " `encloses`, `comes_back`, `tells`"
    )


# --- With the features of the integration branch -------------------------------------------------


def _refused_by_the_prover(program: str) -> str:
    result = check("from totum import *\n" + dedent(program), "questions.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def test_joined_keeps_the_words_of_goes_and_same_for_all_with_its_list_of_links() -> None:
    """The list of what `joined` builds on is asked after the rules that say why they are not on
    it, so their own words are kept."""
    goes = """
x, w, a, R = unknown("x"), unknown("w"), unknown("a"), unknown("R")
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])


@theorem
def it_stays_behind():
    with given(w <= 0):
        return lasts(slide, always=[], never_falls=[x <= R])


@theorem
def when_it_stays():
    with given(w <= 0):
        return goes(slide, [x == a], [stays], by=answers(stays, [it_stays_behind], some=[(R, a)]))


@theorem
def joined_on_it():
    with given(w <= 0):
        return joined([when_it_stays], slide, start=[x == a], always=[x <= a])
"""
    assert _refused_by_the_prover(goes) == (
        "theorem 'when_it_stays' does not fit here: theorem 'when_it_stays' says how each motion "
        "goes for the rest of its life, and only another `goes` builds on that, with `either` or "
        "`either_fixed`"
    )
    same = """
x, k, C = unknown("x"), unknown("k"), unknown("C")


@theorem
def it_shrinks():
    with given(k > 0):
        return lasts([(x, -k * x)], always=[], never_falls=[1 - x**2 >= 0])


@theorem
def one_bound():
    with given(k > 0):
        return same_for_all(
            [(C, k + 1)],
            of=[k],
            show=lambda: joined(
                [it_shrinks], [(x, -k * x)], start=[x == 0], always=[C - x**2 > 0]
            ),
        )


@theorem
def joined_on_it():
    with given(k > 0):
        return joined([one_bound], [(x, -k * x)], start=[x == 0], always=[2 - x**2 > 0])
"""
    assert _refused_by_the_prover(same) == (
        "theorem 'one_bound' says that there are numbers the same for all of what it shows, and "
        "`joined` cannot build on that yet: there, a number would stand for any formula"
    )


def test_numbers_the_same_for_all_are_not_said_of_a_question() -> None:
    """A question prints the same words whichever side is shown, and a number would be chosen
    for one side: that is not argued for."""
    program = """
x, C = unknown("x"), unknown("C")


@theorem
def asked():
    with given(x >= 1):
        return same_for_all(
            [(C, 1)],
            of=[],
            show=lambda: whether(x**3 - 3 * x + C * 3 >= 0, yes=True, using=[x - 1]),
        )
"""
    assert _refused_by_the_prover(program) == (
        "numbers the same for all are said of what `show`, `lasts`, `happens`, `hits`, "
        "`eventually`, `settles`, `joined`, `tells`, or `goes` says, so far, and not of 'whether'"
    )


def test_a_question_takes_no_field() -> None:
    program = """
x, y = unknown("x"), unknown("y")
F = field("F", "1", of=[y], order=1)


@theorem
def asked():
    return whether(F(x)**2 >= 0, yes=True)
"""
    assert _refused_by_the_prover(program) == (
        "a question is about numbers: it takes no field and no partial derivative, so far"
    )


@pytest.mark.parametrize(
    ("given", "message"),
    [
        ('"0"', "a witness takes pairs of an unknown and a term, as in [(y, x + 1)]"),
        ("0", "`witness` takes a list of pairs, and not 0"),
    ],
)
def test_a_point_that_is_no_list_of_pairs_is_refused_and_not_searched_for(
    given: str, message: str
) -> None:
    """A side no takes a point, or True to search for one: anything else is refused, and not
    read as a search."""
    program = f"""
x = unknown("x")

@theorem
def q():
    with given(x >= 0):
        return whether(x - 1 >= 0, no={given})
"""
    result = check("from totum import *\n" + dedent(program), "q.totum.py")
    assert result.problems, "it was accepted"
    assert result.problems[0].message == message
