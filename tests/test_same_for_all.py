"""Numbers that are the same for all of a statement: `same_for_all`, and what the checker asks.

Each number has a formula, made of the unknowns of its list alone. The formulas are in the file of
proofs and not in the words, so two proofs with two formulas print one text, and so does a goal
that is stated before it is shown. No statement builds on one. Each way in which a review of the
design made it say something false (B1 to B5, M1 to M8 of ADR 110) is refused here, by the prover,
and by the second checker in a file that was changed by hand.
"""

import copy
import json
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates.core import FORMAT
from totum.checking.checker import check
from totum.prover.witness.book import Book

DOCS = Path(__file__).parent.parent / "docs"


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "numbers.totum.py")
    assert result.ok, result.problems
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
    result = check("from totum import *\n" + dedent(program), "numbers.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def numbers_of(data: dict[str, Any], name: str) -> dict[str, Any]:
    """The statement of numbers the same for all that a theorem shows."""
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    statement: dict[str, Any] = data["statements"][number]
    assert statement["rule"] == "same_for_all"
    return statement


def atom(statement: dict[str, Any], name: str) -> int:
    """The number of an unknown in the atoms of a statement."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


def alone(number: int) -> list[Any]:
    """An atom as a polynomial in a file."""
    return [["1", [[number, 1]]]]


SPRING = """
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
k = unknown("k", above=0)
C = unknown("C")
spring = [(x, v), (v, -k * x)]


@theorem
def it_keeps_its_energy():
    return lasts(spring, always=[], never_falls=[k * x0**2 + v0**2 - k * x**2 - v**2 >= 0])


@theorem
def one_bound_for_every_start():
    return same_for_all(
        [(C, {formula})],
        of=[k],
        show=lambda: joined(
            [it_keeps_its_energy], spring, start=[x == x0, v == v0],
            always=[C * (x0**2 + v0**2) - x**2 >= 0],
        ),
    )
"""
SPRING_SAYS = [
    "k never changes",
    "given: k > 0",
    "there is a number C, made of k alone, with which all that follows is so",
    "x changes at the rate v",
    "v changes at the rate -x * k",
    "x0, v0 never change",
    "at first: x - x0 == 0 and v - v0 == 0",
    "so, from then on: -x**2 + x0**2 * C + v0**2 * C >= 0",
]


@pytest.fixture(scope="module")
def spring() -> dict[str, Any]:
    """The proofs that one bound holds for every start of a spring, with C = 1 + 1/k."""
    return written(SPRING.replace("{formula}", "1 + 1 / k"))


def test_one_bound_holds_for_every_start_of_a_spring(spring: dict[str, Any]) -> None:
    assert said(spring)["one_bound_for_every_start"] == SPRING_SAYS


def test_two_proofs_with_two_formulas_print_one_text(spring: dict[str, Any]) -> None:
    other = written(SPRING.replace("{formula}", "2 + 1 / k"))
    one = numbers_of(spring, "one_bound_for_every_start")
    two = numbers_of(other, "one_bound_for_every_start")
    assert one["choice"] != two["choice"]
    assert said(other) == said(spring)


def test_the_formula_is_in_the_file_and_the_witness_gives_the_number_no_value(
    spring: dict[str, Any],
) -> None:
    statement = numbers_of(spring, "one_bound_for_every_start")
    C, k = atom(statement, "C"), atom(statement, "k")
    assert statement["chosen"] == [[C, [k]]]
    [[formula, place]] = statement["choice"]
    kind, given = statement["inner"]["given"][place]
    assert kind == "=="
    assert any(n == C for monomial in given for n, _ in monomial[1])
    assert all(number != C for number, _ in statement["inner"]["witness"])
    assert not any(n == C for monomial in formula for n, _ in monomial[1])


EPS = """
x, y, x0, y0 = unknown("x"), unknown("y"), unknown("x0"), unknown("y0")
eps, delta = unknown("eps", above=0), unknown("delta", above=0)
two = [(x, -x), (y, -y)]


@theorem
def they_do_not_drift_apart():
    return lasts(two, always=[], never_falls=[(x0 - y0) ** 2 - (x - y) ** 2 >= 0])


@theorem
def close_starts_stay_close():
    with given((x0 - y0) ** 2 < delta**2):
        return same_for_all(
            [(delta, eps)],
            of=[eps],
            show=lambda: joined(
                [they_do_not_drift_apart], two, start=[x == x0, y == y0],
                always=[(x - y) ** 2 < eps**2],
            ),
        )
"""


@pytest.fixture(scope="module")
def eps() -> dict[str, Any]:
    """For every eps there is delta, made of eps alone, for two copies of a motion that shrinks."""
    return written(EPS)


def test_close_starts_stay_close_for_every_eps(eps: dict[str, Any]) -> None:
    """A bound of what a list holds is given, and one of a number is claimed and shown."""
    assert said(eps)["close_starts_stay_close"] == [
        "eps never changes",
        "given: eps > 0",
        "there is a number delta, made of eps alone, with which delta > 0, and all that follows "
        "is so",
        "x changes at the rate -x",
        "y changes at the rate -y",
        "x0, y0 never change",
        "given: 2 * x0 * y0 - x0**2 - y0**2 + delta**2 > 0",
        "at first: x - x0 == 0 and y - y0 == 0",
        "so, from then on: 2 * x * y - x**2 - y**2 + eps**2 > 0",
    ]


SADDLE = """
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
delta = unknown("delta", above=0)
saddle = [(x, v), (v, x)]


@theorem
def it_leaves_along_the_line():
    return lasts(
        saddle, always=[x + v > 0, x - v > 0], never_falls=[x + v - 3 * delta / 4 >= 0]
    )


@theorem
def it_gets_past_one():
    return happens(
        x > 1, saddle, counts_down=2 - x - v, by=3 * delta / 4,
        throughout=[x - v > 0, x + v - 3 * delta / 4 >= 0],
    )


@theorem
def a_start_near_the_rest_leaves():
    with given(x0**2 + v0**2 <= delta**2):
        return same_for_all(
            [(x0, delta / 2), (v0, delta / 4)],
            of=[delta],
            show=lambda: joined(
                [it_leaves_along_the_line, it_gets_past_one], saddle,
                start=[x == x0, v == v0], once=[x > 1],
            ),
        )
"""


def test_a_start_that_exists_near_an_unstable_rest_leaves_it() -> None:
    """For every delta there is a start within delta of the rest point whose motion gets away."""
    assert said(written(SADDLE))["a_start_near_the_rest_leaves"] == [
        "delta never changes",
        "given: delta > 0",
        "there are numbers x0, v0, made of delta alone, with which -x0**2 - v0**2 + delta**2 >= 0, "
        "and all that follows is so",
        "x changes at the rate v",
        "v changes at the rate x",
        "at first: x - x0 == 0 and v - v0 == 0",
        "so, at the start or later, unless the motion ends first: x - 1 > 0",
    ]


NUMBERS = """
x, y = unknown("x"), unknown("y")
k = unknown("k", above=0)
C = unknown("C", above=0)
B = unknown("B", above=1)
"""


def test_a_number_of_an_empty_list_is_the_same_for_all_of_it() -> None:
    data = written(
        NUMBERS
        + """
@theorem
def one_number_for_every_x():
    return same_for_all([(B, 2)], of=[], show=lambda: show(B * x**2 + 1 > x**2))
"""
    )
    assert said(data)["one_number_for_every_x"] == [
        "there is a number B, the same for all of this, with which B - 1 > 0, and all that follows "
        "is so",
        "so: -x**2 + x**2 * B + 1 > 0",
    ]


def test_each_number_may_have_a_list_of_its_own() -> None:
    data = written("""
        eps, T, eta = unknown("eps", above=0), unknown("T", above=0), unknown("eta", above=0)
        delta, zeta = unknown("delta"), unknown("zeta")


        @theorem
        def each_of_its_own():
            return same_for_all(
                [(delta, eps * T), (zeta, eps + eta)],
                of=[(delta, [eps, T]), (zeta, [eps, eta])],
                show=lambda: show(delta + zeta > 0),
            )
        """)
    assert said(data)["each_of_its_own"] == [
        "given: eps > 0 and T > 0 and eta > 0",
        "there are numbers delta, made of eps, T alone, and zeta, made of eps, eta alone, with "
        "which all that follows is so",
        "so: delta + zeta > 0",
    ]


TELLS = """
x, w, a, B = unknown("x"), unknown("w"), unknown("a"), unknown("B")
slide = [(x, w)]
passes = ending("it gets past the mark", says(once=[x > B]))


@theorem
def it_gets_past():
    with given(w > 0):
        return happens(x > B, slide, counts_down=B - x, by=w)


@theorem
def a_mark_for_every_start():
    with given(w > 0):
        return same_for_all(
            [(B, a + 1)],
            of=[a],
            show=lambda: tells(slide, [x == a], [passes], answers(passes, [it_gets_past])),
        )
"""


@pytest.fixture(scope="module")
def tells() -> dict[str, Any]:
    """A method that tells of each start that it gets past a mark, made of the start alone."""
    return written(TELLS)


def test_a_method_reads_a_number_that_is_a_fraction(tells: dict[str, Any]) -> None:
    assert said(tells)["a_mark_for_every_start"] == [
        "a is an exact number, a fraction such as 3/7, and never changes",
        "there is a number B, made of a alone, with which all that follows is so",
        "x changes at the rate w",
        "w is an exact number, a fraction such as 3/7, and never changes",
        "given: w > 0",
        "at first: x - a == 0",
        "there is one method of exact steps, the same for every such start, that always stops and "
        "gives one of these answers, which is then true of each motion from that start",
        "the answer 'it gets past the mark' says that all of this is so",
        "at the start or later, unless the motion ends first: x - B > 0",
    ]


PIECES = (
    NUMBERS
    + """
@theorem(example=[k == 1, C == 1])
def stated_piece():
    with stated("there is such a C for every k"):
        return same_for_all([C], of=[k], show=lambda: show(C * k - 1 >= 0))


@theorem
def shown_piece():
    return same_for_all([(C, 1 / k)], of=[k], show=lambda: show(C * k - 1 >= 0))
"""
)


@pytest.fixture(scope="module")
def pieces() -> dict[str, Any]:
    """The same claim, stated and shown."""
    return written(PIECES)


def test_a_stated_goal_prints_the_text_of_its_proof(pieces: dict[str, Any]) -> None:
    words = said(pieces)
    assert (
        words["stated_piece"]
        == words["shown_piece"]
        == [
            "given: k > 0",
            "there is a number C, made of k alone, with which C > 0, and all that follows is so",
            "so: k * C - 1 >= 0",
        ]
    )
    checked = certificates.check(pieces)
    assert [name for name, _, _ in checked.resting] == ["stated_piece"]
    stated = numbers_of(pieces, "stated_piece")
    assert "choice" not in stated and stated["inner"]["open"]


def test_the_program_on_the_page_of_claims_prints_what_the_page_shows() -> None:
    page = (DOCS / "specs/language/claims.md").read_text(encoding="utf-8")
    section = page.split("## Numbers the same for all")[1].split("\n## ")[0]
    program = section.split("```python totum\n")[1].split("```")[0]
    shown = section.split("```text\n")[1].split("```")[0]
    result = check(program, "spring.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    [*_, (_, [lines])] = certificates.check(book.data()).theorems
    assert "\n".join(lines) + "\n" == shown


# --- B1. No statement builds on numbers the same for all, shown or stated. ---


@pytest.mark.parametrize("piece", ["shown_piece", "stated_piece"])
@pytest.mark.parametrize(
    ("word", "uses"),
    [
        ("using", "show(y**2 >= 0, using=[{piece}])"),
        ("using", "show(y**2 >= 0, using=[{piece}.where([(C, 0)])])"),
        ("joined", "joined([{piece}], [(x, 1)], always=[x > 0])"),
        ("refutes", "refutes({piece}, witness=[(k, 1), (C, 0)])"),
        ("handed_over", "handed_over({piece}, {piece})"),
        ("comes_back", "comes_back({piece}, [(x, 1)], clock=x)"),
        (
            "goes_by",
            'tells([(x, 1)], [x == y], [ending("it moves", says(always=[x >= y]))], '
            "goes_by({piece}))",
        ),
    ],
)
def test_no_word_builds_on_numbers_the_same_for_all(piece: str, word: str, uses: str) -> None:
    """Read as the statement inside, C := 0 would give -1 >= 0 from `C k - 1 >= 0`."""
    program = PIECES + f"\n\n@theorem\ndef user():\n    return {uses.format(piece=piece)}\n"
    assert refused(program) == (
        f"theorem '{piece}' says that there are numbers the same for all of what it shows, and "
        f"`{word}` cannot build on that yet: there, a number would stand for any formula"
    )


def test_no_law_builds_on_numbers_the_same_for_all() -> None:
    program = (
        PIECES
        + """

def positive(y):
    "It is above zero."
    return y > 0


@law(when=positive, over=(y,), from_=[shown_piece])
def not_below_zero(y):
    "It is not below zero."
    return y >= 0
"""
    )
    assert "`law` cannot build on that yet" in refused(program)


def _with_one_more(data: dict[str, Any], statement: dict[str, Any]) -> dict[str, Any]:
    """The file with one more statement, shown by one more theorem."""
    changed = copy.deepcopy(data)
    changed["statements"].append(statement)
    changed["theorems"].append(
        {"name": "user", "file": "", "shows": [len(changed["statements"]) - 1]}
    )
    return changed


@pytest.mark.parametrize("piece", ["shown_piece", "stated_piece"])
def test_the_checker_uses_no_number_the_same_for_all_in_a_proof(
    pieces: dict[str, Any], piece: str
) -> None:
    """The break of the review: the piece used with C := 0 gives -1 >= 0."""
    [number] = next(one["shows"] for one in pieces["theorems"] if one["name"] == piece)
    statement = pieces["statements"][number]
    into: list[Any] = [None] * len(statement["atoms"])
    into[atom(statement, "k")] = alone(0)
    into[atom(statement, "C")] = []
    use = {
        "rule": "numbers",
        "atoms": [{"name": "k", "above": "0"}],
        "given": [],
        "always": [[">=", [["-1", []]]]],
        "construction": [["always", 0, [["number", "-1"]]]],
        "proofs": [[["use", number, 0, into, [], [[0, 0]]]]],
    }
    assert why(_with_one_more(pieces, use)) == (
        "user: only a claim about every number or a checked row or start can be used at one moment"
    )


def test_the_checker_joins_no_motion_to_numbers_the_same_for_all(spring: dict[str, Any]) -> None:
    data = written(
        SPRING.replace("{formula}", "1 + 1 / k")
        + """

@theorem
def it_stays_near():
    with given(k > 0):
        return joined(
            [it_keeps_its_energy], spring, start=[x == x0, v == v0],
            always=[k * x0**2 + v0**2 - k * x**2 - v**2 >= 0],
        )
"""
    )
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == "it_stays_near")
    numbers = next(
        one["shows"][0] for one in data["theorems"] if one["name"] == "one_bound_for_every_start"
    )
    data["statements"][number]["links"][0]["statement"] = numbers
    assert why(data) == "it_stays_near: it is not about a motion"


def test_the_checker_lets_no_method_go_by_numbers_the_same_for_all() -> None:
    data = written(
        TELLS
        + """
past = ending("it gets past the mark", says(once=[x > B]))


@theorem
def it_tells():
    with given(w > 0):
        return tells(slide, [x == a], [past], answers(past, [it_gets_past]))


@theorem
def it_goes_by():
    with given(w > 0):
        return tells(slide, [x == a], [past], goes_by(it_tells))
"""
    )
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == "it_goes_by")
    numbers = next(
        one["shows"][0] for one in data["theorems"] if one["name"] == "a_mark_for_every_start"
    )
    data["statements"][number]["method"]["tree"]["statement"] = numbers
    assert why(data) == "it_goes_by: only a method can go on for another"


def test_the_checker_refutes_no_numbers_the_same_for_all(pieces: dict[str, Any]) -> None:
    data = written(
        PIECES
        + """
@theorem(example=[y == 2])
def y_is_above_one():
    with stated("y is above one"):
        return show(y > 1)


@theorem
def it_is_not():
    return refutes(y_is_above_one, witness=[(y, 0)])
"""
    )
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == "it_is_not")
    numbers = next(one["shows"][0] for one in data["theorems"] if one["name"] == "stated_piece")
    data["statements"][number]["of"] = numbers
    assert why(data) == "it_is_not: a refutation names a different statement"


# --- B2. In `tells` a number is a fraction, as the words of a method say. ---


def test_a_method_reads_no_number_with_a_root_in_its_formula(tells: dict[str, Any]) -> None:
    """With B = sqrt(a), "B^2 - a >= 0 and a - B^2 >= 0" would be printed of fractions B, a."""
    data = copy.deepcopy(tells)
    statement = numbers_of(data, "a_mark_for_every_start")
    statement["atoms"].append({"root": alone(atom(statement, "a"))})
    statement["choice"][0][0] = alone(len(statement["atoms"]) - 1)
    assert why(data) == (
        "a_mark_for_every_start: in `tells` a number is made of sums, products, and divisions of "
        "its list alone, so that it is a fraction wherever they are"
    )


@pytest.mark.parametrize("formula", ["sqrt(a)", "exp(a)", "log(a)"])
def test_a_formula_is_made_of_sums_products_and_divisions_so_far(formula: str) -> None:
    program = TELLS.replace("[(B, a + 1)]", f"[(B, {formula})]").replace(
        "with given(w > 0):\n        return same", "with given(w > 0, a > 0):\n        return same"
    )
    assert refused(program) == (
        f"B is made of sums, products, and divisions of its list, so far, and '{formula}' has "
        f"{formula} in it"
    )


# --- B3. What is claimed of the numbers is said after what it rests on. ---

CLAIMED = (
    NUMBERS
    + """
@theorem
def a_claim_of_C():
    with given(C * k >= 1):
        return same_for_all([(C, 1 / k)], of=[k], show=lambda: show(C * k + 1 > 1))
"""
)


@pytest.fixture(scope="module")
def claimed() -> dict[str, Any]:
    """C k - 1 >= 0 is claimed with C = 1/k, which is false at k = 0, where k > 0 fails."""
    return written(CLAIMED)


def test_what_is_claimed_is_said_after_what_is_given_of_the_list(claimed: dict[str, Any]) -> None:
    assert said(claimed)["a_claim_of_C"] == [
        "given: k > 0",
        "there is a number C, made of k alone, with which C > 0 and k * C - 1 >= 0, and all that "
        "follows is so",
        "so: k * C > 0",
    ]


def test_what_is_claimed_rests_only_on_what_is_given_of_the_list(claimed: dict[str, Any]) -> None:
    """Neither the claim itself nor the bound of the number is taken for true in its proof."""
    data = copy.deepcopy(claimed)
    statement = numbers_of(data, "a_claim_of_C")
    statement["claimed"][0] = [["above", atom(statement, "C")]]
    assert why(data) == (
        "a_claim_of_C: a proof about the numbers uses a bound of what is not in their lists"
    )
    data = copy.deepcopy(claimed)
    statement = numbers_of(data, "a_claim_of_C")
    inner = statement["inner"]
    [index] = [n for n, (_, of) in enumerate(inner["given"]) if n != statement["choice"][0][1]]
    statement["claimed"][-1].append(["given", *inner["given"][index], True])
    assert why(data) == "a_claim_of_C: a proof assumes what it may not"


def test_a_claim_of_the_numbers_has_to_hold_with_their_formulas() -> None:
    program = NUMBERS + (
        "\n@theorem\ndef it():\n    with given(C > 2):\n        return same_for_all("
        "[(C, 1 / k)], of=[k], show=lambda: show(C * k - 1 >= 0))\n"
    )
    assert refused(program).startswith(
        "cannot show '(1 - 2 k) / (k) > 0' here, and it is claimed of the numbers, from what is "
        "given of k alone"
    )


def test_a_claim_of_the_numbers_has_each_as_a_plain_factor() -> None:
    program = NUMBERS + (
        "\n@theorem\ndef it():\n    with given(1 / C > 0):\n        return same_for_all("
        "[(C, 1 / k)], of=[k], show=lambda: show(C * k - 1 >= 0))\n"
    )
    assert refused(program) == (
        "'(1) / (C) > 0' is claimed of the numbers, and one of them is inside a root, a division, "
        "or another formula there, so far: write each as a plain factor"
    )


# --- B4. A formula is made of its list alone, all the way down. ---


def test_a_formula_has_no_field_value_in_it() -> None:
    program = (
        NUMBERS
        + 'z = unknown("z")\nF = field("F", "1", of=[z], order=1)\n'
        + "\n@theorem\ndef it():\n    return same_for_all("
        "[(B, F(z))], of=[z], show=lambda: show(B + z**2 > z**2))\n"
    )
    assert refused(program) == (
        "B is made of sums, products, and divisions of its list, so far, and 'F(z)' has F(z) in it"
    )


def test_the_checker_takes_no_formula_with_an_atom_of_another_kind(
    spring: dict[str, Any],
) -> None:
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    statement["atoms"].append({"exp": alone(atom(statement, "k"))})
    statement["choice"][0][0] = alone(len(statement["atoms"]) - 1)
    assert why(data) == (
        "one_bound_for_every_start: a number is made of sums, products, and divisions of its list "
        "alone, so far: not of a root, pi, e to a power, a log, a wave, a field, a floor, a least, "
        "or an integral"
    )
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    statement["choice"][0][0] = alone(atom(statement, "x0"))
    assert why(data) == (
        "one_bound_for_every_start: a formula of a number is made of what is not in its list"
    )


def test_a_formula_is_made_of_its_list_alone() -> None:
    program = NUMBERS + (
        "\n@theorem\ndef it():\n    return same_for_all("
        "[(C, 1 / k + y)], of=[k], show=lambda: show(C * k >= 0))\n"
    )
    assert refused(program) == (
        "'(1 + y k) / (k)', the formula of C, is made of y, which is not in its list"
    )


def test_a_formula_has_a_value_where_what_is_given_of_its_list_holds() -> None:
    """`1/m` has one where `m > y > 0`, but nothing of m alone says so."""
    program = (
        NUMBERS
        + 'm, D = unknown("m"), unknown("D")\n'
        + "\n@theorem\ndef it():\n    with given(m - y > 0, y > 0):\n        return same_for_all("
        "[(D, 1 / m)], of=[m], show=lambda: show(D * m - 1 >= 0))\n"
    )
    assert refused(program) == (
        "'(1) / (m)', the formula of D, may have no value where what is given of its list alone "
        "holds; give what rules that out in a `with given(...):` block around it"
    )


# --- B5. A number, and what a list holds, is one number for all of the statement. ---


def test_a_list_holds_no_number() -> None:
    program = NUMBERS + (
        'D = unknown("D")\n\n@theorem\ndef it():\n    return same_for_all([(C, 1), (D, 1)], '
        "of=[(C, [D]), (D, [C])], show=lambda: show(C * D > 0))\n"
    )
    assert refused(program) == (
        "a list holds D, which is a number here, so far: list what it is made of instead"
    )


def test_the_checker_takes_no_lists_that_hold_each_other() -> None:
    data = written("""
        eps, T, eta = unknown("eps", above=0), unknown("T", above=0), unknown("eta", above=0)
        delta, zeta = unknown("delta"), unknown("zeta")


        @theorem
        def each_of_its_own():
            return same_for_all(
                [(delta, eps * T), (zeta, eps + eta)],
                of=[(delta, [eps, T]), (zeta, [eps, eta])],
                show=lambda: show(delta + zeta > 0),
            )
        """)
    statement = numbers_of(data, "each_of_its_own")
    [[delta, _], [zeta, _]] = statement["chosen"]
    statement["chosen"] = [[delta, [zeta]], [zeta, [delta]]]
    assert why(data) == (
        "each_of_its_own: a list holds a number, so far: list what that number is made of instead"
    )


def test_a_number_does_not_move() -> None:
    program = NUMBERS + (
        "\n@theorem\ndef it():\n    return same_for_all([(x, 1)], of=[], show=lambda: "
        "lasts([(x, 1)], always=[], never_falls=[x - 1 >= 0]))\n"
    )
    assert refused(program) == (
        "x moves, or is where something settles, in what `show` says, so it is not one number of "
        "`same_for_all`, nor what one is made of"
    )


def test_the_checker_takes_no_number_that_settles_or_moves(spring: dict[str, Any]) -> None:
    """A limit has one value in each motion, and not one for all of them."""
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    statement["inner"]["limits"] = [[atom(statement, "C"), alone(atom(statement, "x"))]]
    assert why(data) == (
        "one_bound_for_every_start: a number, or what it is made of, is where something settles"
    )
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    statement["chosen"][0][1].append(atom(statement, "x"))
    assert why(data) == (
        "one_bound_for_every_start: a number, and what it is made of, never change in the motion"
    )


# --- M1, M2. What is taken for true of a motion, and names a number, names what moves. ---


def test_what_is_taken_for_true_at_every_moment_names_what_moves() -> None:
    """With C = 0, `C k - 1 > 0` at every moment would make the statement say nothing."""
    program = SPRING.replace("{formula}", "1 + 1 / k").replace(
        "start=[x == x0, v == v0],", "start=[x == x0, v == v0], throughout=[C * k - 1 > 0],"
    )
    assert refused(program) == (
        "'- 1 + k C > 0' is taken for true at every moment, at first, or at an event, and names a "
        "number and nothing that moves: say it in a `given` around `same_for_all`, where it is "
        "claimed and shown"
    )


def test_the_checker_takes_for_true_no_claim_of_the_numbers_alone(spring: dict[str, Any]) -> None:
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    C, k = atom(statement, "C"), atom(statement, "k")
    claim = [["1", [[k, 1], [C, 1]]], ["-1", []]]
    statement["inner"]["throughout"] = [[">", claim]]
    statement["inner"]["construction"].append(["throughout", 0, [["normalized", claim]]])
    assert why(data) == (
        "one_bound_for_every_start: what is taken for true at every moment, at first, or at an "
        "event names a number and nothing that moves: say it in `given`, where it is claimed and "
        "shown"
    )


# --- M5. The given of a number is its formula, in whatever form it is written. ---


def test_the_given_of_a_number_is_its_formula(spring: dict[str, Any]) -> None:
    statement = numbers_of(spring, "one_bound_for_every_start")
    [[formula, place]] = statement["choice"]
    C = atom(statement, "C")
    # It is written as one fraction, and not as C less the formula, and it is taken all the same.
    assert statement["inner"]["given"][place][1] != [
        ["1", [[C, 1]]],
        *([str(-int(number)), terms] for number, terms in formula),
    ]
    data = copy.deepcopy(spring)
    numbers_of(data, "one_bound_for_every_start")["choice"][0][0] = [["2", []]]
    assert why(data) == "one_bound_for_every_start: a given is not the formula of its number"
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    k = atom(statement, "k")
    times_k = [["1", [[k, 1], [C, 1]]], ["-1", [[k, 1]]], ["-1", []]]
    statement["inner"]["given"][place] = ["==", times_k]
    statement["inner"]["construction"][0] = ["given", place, [["normalized", times_k]]]
    assert why(data) == "one_bound_for_every_start: a given is not the formula of its number"


def test_the_witness_gives_no_number_a_value(spring: dict[str, Any]) -> None:
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    statement["inner"]["witness"].append([atom(statement, "C"), "2"])
    assert why(data) == (
        "one_bound_for_every_start: the witness gives a number a value, which is worked out from "
        "its formula there"
    )
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    statement["inner"]["witness"] = [[atom(statement, "k"), "0"]]
    assert why(data) == (
        "one_bound_for_every_start: a formula of a number has no value at the witness"
    )


# --- M7. The bound of a number is claimed and shown, from what is given of the lists. ---


def test_the_bound_of_a_number_is_shown_and_not_taken(eps: dict[str, Any]) -> None:
    data = copy.deepcopy(eps)
    numbers_of(data, "close_starts_stay_close")["claimed"] = []
    assert why(data) == "close_starts_stay_close: each claim about the numbers needs a proof"
    data = copy.deepcopy(eps)
    statement = numbers_of(data, "close_starts_stay_close")
    statement["claimed"] = [[["above", atom(statement, "delta")]]]
    assert why(data) == (
        "close_starts_stay_close: a proof about the numbers uses a bound of what is not in their "
        "lists"
    )


def test_each_formula_needs_a_proof_that_it_has_a_value(spring: dict[str, Any]) -> None:
    data = copy.deepcopy(spring)
    numbers_of(data, "one_bound_for_every_start")["defined"] = []
    assert why(data) == (
        "one_bound_for_every_start: each formula of a number needs a proof that it has a value"
    )
    data = copy.deepcopy(spring)
    numbers_of(data, "one_bound_for_every_start")["defined"] = [[]]
    assert why(data) == "one_bound_for_every_start: a formula of a number may have no value"


# --- M9 of the design: choices are not made by the formulas. ---


def test_a_choice_made_while_the_formulas_are_given_is_asked_again() -> None:
    program = NUMBERS + (
        'D = unknown("D")\n\n@theorem\ndef it():\n    return same_for_all([(D, 1 + k)], of=[k], '
        "show=lambda: show(sqrt(1 / D**2) * D - 1 >= 0))\n"
    )
    assert refused(program) == (
        "the root of '(1) / (D)^2' on line 11 of numbers.totum.py was written as it is where "
        "'D > 0'. That may rest on the formula of a number, which is given only while `show` "
        "runs, and what is said of the numbers leaves the formulas out. Choose by what is given "
        "around `same_for_all`, or write a formula with no choice in it"
    )


# --- What `show` may say, and how the numbers are written. ---


@pytest.mark.parametrize(
    ("says", "message"),
    [
        (
            "show(C * k - 1 >= 0) and show(C > 0)",
            "the function in `show` says one claim, with one word that proves, and it said 2. A "
            "comparison that it asks, as in `if` or `max`, says one too: ask it around "
            "`same_for_all`",
        ),
        (
            "there_is(C * k > 0)",
            "numbers the same for all are said of what `show`, `lasts`, `happens`, `hits`, "
            "`eventually`, `settles`, `joined`, `tells`, or `goes` says, so far, and not of "
            "'there_is'",
        ),
        ("1", "the function in `show` gives what the word in it gives, True, not 1"),
        ("show(k > 0)", "what `show` says never names C, beside its formula"),
        (
            "same_for_all([(B, 2)], of=[], show=lambda: show(B * C > 0))",
            "numbers the same for all are not said inside what others are said of",
        ),
    ],
)
def test_show_says_one_claim_of_the_numbers(says: str, message: str) -> None:
    program = NUMBERS + (
        f"\n@theorem\ndef it():\n    return same_for_all([(C, 1 / k)], of=[k], "
        f"show=lambda: {says})\n"
    )
    assert refused(program) == message


JUMP = """
x, v, C = unknown("x"), unknown("v"), unknown("C")


@theorem
def it_jumps_to_the_number():
    return same_for_all(
        [(C, 1)],
        of=[],
        show=lambda: lasts([(x, 0), (v, 0)], [], never_falls=[x >= 0], events=[event([(v, C)])]),
    )
"""


def test_what_an_event_makes_of_an_unknown_names_the_number() -> None:
    """The words of an event say what it makes of each unknown, "v becomes C", and nothing else
    names C. The prover reads each step as the second checker does, which refuses C once the step
    names it no more."""
    data = written(JUMP)
    assert said(data)["it_jumps_to_the_number"][3] == "at each event: v becomes C"
    numbers_of(data, "it_jumps_to_the_number")["inner"]["events"][0]["steps"][0][1] = [["1", []]]
    assert why(data) == "it_jumps_to_the_number: a number that the statement never names"


def test_cases_are_taken_around_same_for_all_and_not_inside() -> None:
    program = NUMBERS + (
        "\n@theorem\ndef it():\n    def says():\n        if y > 0:\n            return "
        "show(C * k - 1 >= 0)\n        return show(C * k - 1 >= 0)\n\n    return "
        "same_for_all([(C, 1 / k)], of=[k], show=says)\n"
    )
    assert "Cases can be taken only in the theorem or assert itself" in refused(program)


@pytest.mark.parametrize(
    ("numbers", "stated", "message"),
    [
        (
            "[C]",
            False,
            "`numbers` takes pairs of a number and its formula, as in [(C, 1 + 1 / k)], not C; "
            "the numbers alone are for `stated`",
        ),
        (
            "[(C, 1 / k)]",
            True,
            "inside `stated`, `numbers` takes the numbers alone, as in [C], not (C, (1) / (k))",
        ),
    ],
)
def test_a_formula_is_given_when_it_is_shown_and_not_when_it_is_stated(
    numbers: str, stated: bool, message: str
) -> None:
    says = f"same_for_all({numbers}, of=[k], show=lambda: show(C * k - 1 >= 0))"
    body = f'with stated("a C"):\n        return {says}' if stated else f"return {says}"
    program = NUMBERS + f"\n@theorem(example=[k == 1, C == 1])\ndef it():\n    {body}\n"
    assert refused(program) == message


def test_only_a_claim_about_numbers_or_a_method_is_stated_inside() -> None:
    program = NUMBERS + (
        '\n@theorem(example=[k == 1, C == 1])\ndef it():\n    with stated("a C"):\n        return '
        "same_for_all([C], of=[k], show=lambda: lasts([(x, C)], always=[], never_falls=[x >= 0]))\n"
    )
    assert refused(program) == (
        "only `show`, `tells`, `goes`, and `whether`, and `same_for_all` around `show`, `tells`, "
        "or `goes`, can be stated without a proof, so far; state what this needs with one of them"
    )


# --- What the second checker asks of the statement itself. ---


def test_numbers_the_same_for_all_say_only_what_the_statement_inside_says(
    spring: dict[str, Any],
) -> None:
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    statement["always"] = [[">", alone(atom(statement, "k"))]]
    assert why(data) == (
        "one_bound_for_every_start: numbers the same for all say nothing but what the statement "
        "inside says"
    )


def test_the_statement_inside_is_open_only_if_the_one_around_it_is(
    spring: dict[str, Any], pieces: dict[str, Any]
) -> None:
    data = copy.deepcopy(spring)
    statement = numbers_of(data, "one_bound_for_every_start")
    for field in ("choice", "defined", "claimed"):
        del statement[field]
    statement["open"] = "there is such a C"
    assert why(data) == (
        "one_bound_for_every_start: the statement inside is open if the one around it is, and "
        "only then"
    )
    data = copy.deepcopy(pieces)
    inner = numbers_of(data, "shown_piece")["inner"]
    inner["rule"] = "partials"
    assert why(data) == (
        "shown_piece: numbers the same for all are not said of what the rule 'partials' shows"
    )


# --- The given of a number says its formula, and nothing more. ---


def _forged_given(listed: bool) -> dict[str, Any]:
    """`(C - 1) k / k == 0` vanishes against `C - 1`, but holds only where k is not 0. A proof that
    takes it whole takes k != 0 for true, and shows `C k^2 > 0`, which is false at k = 0."""
    k, C, inverse = 0, 1, 2
    given = [["1", [[k, 1], [C, 1], [inverse, 1]]], ["-1", [[k, 1], [inverse, 1]]]]
    goal = [["1", [[k, 2], [C, 1]]]]
    steps = [
        ["given", "==", given, True],
        ["sum", ">", [["1", []]], [["1", [], []]]],
        ["nonzero", alone(k), alone(inverse), 1],
        ["square", 2],
        ["sum", ">", goal, [["1", [3], []], ["1", [0], [alone(k)]]]],
    ]
    inner = {
        "rule": "numbers",
        "proofs": [steps],
        "given": [["==", given]],
        "always": [[">", goal]],
        "construction": [
            ["given", 0, [["normalized", given]]],
            ["always", 0, [["normalized", goal]]],
        ],
        "witness": [[k, "1"]],
    }
    statement = {
        "rule": "same_for_all",
        "atoms": [{"name": "k"}, {"name": "C"}, {"inverse": alone(k)}],
        "inner": inner,
        "chosen": [[C, [k] if listed else []]],
        "choice": [[[["1", []]], 0]],
        "defined": [[]],
        "claimed": [],
        "construction": [],
    }
    return {
        "format": FORMAT,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }


@pytest.mark.parametrize("listed", [True, False])
def test_the_given_of_a_number_says_nothing_more_than_its_formula(listed: bool) -> None:
    assert why(_forged_given(listed)) == "it: a formula of a number may have no value"


def test_the_given_of_a_number_has_no_root_of_its_own() -> None:
    """`C - 1 + r^2 - k == 0` with r = sqrt(k) says C == 1 only where k >= 0. A proof that takes it
    whole gets k >= 0 from r, and shows `k C^2 + k >= 0`, which is false at k = -1."""
    k, C, root = 0, 1, 3
    data = _forged_given(listed=True)
    statement = data["statements"][0]
    statement["atoms"].append({"root": alone(k)})
    given = [["1", [[C, 1]]], ["-1", []], ["1", [[root, 2]]], ["-1", [[k, 1]]]]
    goal = [["1", [[k, 1], [C, 2]]], ["1", [[k, 1]]]]
    inner = statement["inner"]
    inner["given"], inner["always"] = [["==", given]], [[">=", goal]]
    inner["construction"] = [
        ["given", 0, [["normalized", given]]],
        ["always", 0, [["normalized", goal]]],
    ]
    inner["proofs"] = [
        [
            ["given", "==", given, True],
            ["sum", ">=", alone(k), [["1", [], [alone(root)]]]],
            ["sum", ">=", goal, [["1", [1], [alone(C)]], ["1", [1], []]]],
        ]
    ]
    assert why(data) == "it: a formula of a number may have no value"


@pytest.mark.parametrize("formula", ["1 / (1 + k)", "1 / k + 1 / (1 + k)", "1 / (1 / k + 1)"])
def test_a_formula_may_divide_by_a_sum(formula: str) -> None:
    """The search for a case once put these in with arithmetic that searched for cases again."""
    data = written(
        NUMBERS + f"\n@theorem\ndef it():\n    return same_for_all([(C, {formula})], of=[k], "
        "show=lambda: show(C * k + 1 > 1))\n"
    )
    assert said(data)["it"] == [
        "given: k > 0",
        "there is a number C, made of k alone, with which C > 0, and all that follows is so",
        "so: k * C > 0",
    ]


# --- Each refusal of the second checker, in a file changed by hand. ---


def _set(*path: Any, to: Any) -> Any:
    """Set one field of the statement of numbers, found by a path of keys."""

    def change(statement: dict[str, Any]) -> None:
        target = statement
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = to(statement) if callable(to) else to

    return change


def _add_atom(atom: dict[str, Any]) -> Any:
    def change(statement: dict[str, Any]) -> None:
        statement["atoms"].append(atom)

    return change


def _integral_over_k(statement: dict[str, Any]) -> None:
    k = atom(statement, "k")
    one = [["1", []]]
    statement["atoms"].append(
        {
            "integral": {
                "of": one,
                "by": k,
                "antiderivative": alone(k),
                "rates": [[k, one]],
                "at_from": [[k, []]],
                "at_to": [[k, one]],
            }
        }
    )


def _says_no_number(statement: dict[str, Any]) -> None:
    k = alone(atom(statement, "k"))
    statement["inner"]["always"] = [[">", k]]
    statement["inner"]["construction"][-1] = ["always", 0, [["normalized", k]]]


def _claims_one_over_C(statement: dict[str, Any]) -> None:
    statement["atoms"].append({"inverse": alone(atom(statement, "C"))})
    inner, over = statement["inner"], alone(len(statement["atoms"]) - 1)
    [place] = [n for n in range(len(inner["given"])) if n != statement["choice"][0][1]]
    inner["given"][place] = [">", over]
    inner["construction"] = [
        one if one[:2] != ["given", place] else ["given", place, [["normalized", over]]]
        for one in inner["construction"]
    ]


def _says_nothing(statement: dict[str, Any]) -> None:
    inner = statement["inner"]
    inner["always"], inner["proofs"] = [], []
    inner["construction"] = [one for one in inner["construction"] if one[0] != "always"]


@pytest.mark.parametrize(
    ("fixture", "change", "message"),
    [
        ("pieces", _integral_over_k, "a number, or what it is made of, runs inside an integral"),
        ("pieces", _says_no_number, "a number that the statement never names"),
        (
            "claimed",
            _claims_one_over_C,
            "what is claimed of the numbers has one inside a root, a division, or another atom, "
            "so far: write each as a plain factor",
        ),
        (
            "spring",
            _set("inner", "witness", to=[]),
            "the witness gives no value to what a number is made of",
        ),
        ("spring", _set("choice", to=[]), "each number needs one formula"),
        (
            "spring",
            _set("choice", 0, to=lambda s: s["choice"][0][:1]),
            "a formula of a number names the given that says it",
        ),
        (
            "spring",
            _set("choice", 0, 1, to=5),
            "a formula of a number names no given of its own",
        ),
        ("claimed", _says_nothing, "it says nothing"),
        (
            "spring",
            _set("inner", to=5),
            "numbers the same for all are said of one statement, in `inner`",
        ),
        (
            "spring",
            _set("inner", "atoms", to=[]),
            "the statement inside has the atoms of the one around it",
        ),
        ("spring", _set("chosen", to=[]), "numbers the same for all name at least one"),
        (
            "spring",
            _set("chosen", 0, to=lambda s: s["chosen"][0][:1]),
            "a number is named with the list of what it is made of",
        ),
        (
            "spring",
            _set("chosen", 0, 0, to=lambda s: len(s["atoms"]) - 1),
            "a number is a plain unknown, and each that it is made of is a plain unknown or a "
            "whole number",
        ),
        (
            "spring",
            _set("chosen", to=lambda s: s["chosen"] * 2),
            "a number is named twice",
        ),
        (
            "spring",
            _set("chosen", 0, 1, to=lambda s: s["chosen"][0][1] * 2),
            "a list names an unknown twice",
        ),
    ],
)
def test_the_checker_refuses_each_way_to_break_the_rule(
    fixture: str, change: Any, message: str, request: pytest.FixtureRequest
) -> None:
    data = copy.deepcopy(request.getfixturevalue(fixture))
    [statement] = [one for one in data["statements"] if one["rule"] == "same_for_all"][-1:]
    [name] = [
        one["name"]
        for one in data["theorems"]
        if data["statements"].index(statement) in one["shows"]
    ]
    change(statement)
    assert why(data) == f"{name}: {message}"


def test_two_numbers_do_not_share_one_given() -> None:
    data = written("""
        eps, T, eta = unknown("eps", above=0), unknown("T", above=0), unknown("eta", above=0)
        delta, zeta = unknown("delta"), unknown("zeta")


        @theorem
        def each_of_its_own():
            return same_for_all(
                [(delta, eps * T), (zeta, eps + eta)],
                of=[(delta, [eps, T]), (zeta, [eps, eta])],
                show=lambda: show(delta + zeta > 0),
            )
        """)
    statement = numbers_of(data, "each_of_its_own")
    statement["choice"][1][1] = statement["choice"][0][1]
    assert why(data) == "each_of_its_own: a formula of a number names no given of its own"


def test_the_checker_takes_no_number_on_an_axis_of_a_field() -> None:
    data = written("""
        z, B = unknown("z"), unknown("B")
        F = field("F", "1", of=[z], order=1)


        @theorem
        def it():
            with given(F(z) > 0):
                return same_for_all([(B, 2)], of=[], show=lambda: show(B * F(z) > F(z)))
        """)
    statement = numbers_of(data, "it")
    statement["chosen"][0][1] = [atom(statement, "z")]
    assert why(data) == "it: a number, or what it is made of, is an axis of a field"


# --- The first moment of something (ADR 109), with numbers the same for all ----------------------

NEVER_COMES = """
x, c = unknown("x"), unknown("c")


@theorem
def it_gets_to_five():
    return same_for_all(
        [(c, -1)],
        of=[],
        show=lambda: joined([], [(x, 1)], once=[x == 5, c <= 0], start=[x == -1], first=c >= 0),
    )
"""


def test_a_first_moment_of_a_number_alone_is_refused_by_the_prover() -> None:
    """With c = -1 hidden, the moment never comes, and the words read as if x got to 5."""
    assert refused(NEVER_COMES) == (
        "'c >= 0' says which moment is the first, and names a number and nothing that moves, so "
        "the moment may never come: say it in a `given` around `same_for_all`, where it is claimed "
        "and shown"
    )


def test_a_first_moment_of_a_number_alone_is_refused_by_the_checker(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The file that the prover wrote before it asked this, which the checker took."""
    from totum.language import theorems

    monkeypatch.setattr(theorems, "_ask_said", lambda *_: None)
    data = written(NEVER_COMES)
    monkeypatch.undo()
    assert why(data) == (
        "it_gets_to_five: the first moment of something that names a number and nothing that "
        "moves may never come: say it in `given`, where it is claimed and shown"
    )


def test_a_first_moment_of_what_moves_is_said_with_a_number() -> None:
    program = NEVER_COMES.replace("first=c >= 0", "first=x - 5 >= 0")
    assert said(written(program))["it_gets_to_five"] == [
        "there is a number c, the same for all of this, with which all that follows is so",
        "x changes at the rate 1",
        "at first: x + 1 == 0",
        "so, if at some moment, at the start or later, x - 5 >= 0, then at the first such moment: "
        "x - 5 == 0 and -c >= 0",
    ]


def test_a_number_that_only_the_first_moment_names_is_named() -> None:
    """The prover counts what the words of `first` name, as the second checker does (`_said`)."""
    program = """
x, c = unknown("x"), unknown("c")


@theorem
def it_meets():
    return same_for_all(
        [(c, 5)],
        of=[],
        show=lambda: joined([], [(x, 1)], once=[x == 5], start=[x == -1], first=x - c >= 0),
    )
"""
    assert said(written(program))["it_meets"] == [
        "there is a number c, the same for all of this, with which all that follows is so",
        "x changes at the rate 1",
        "at first: x + 1 == 0",
        "so, if at some moment, at the start or later, x - c >= 0, then at the first such moment: "
        "x - 5 == 0",
    ]


# --- Around how a motion goes (`goes`, ADR 111) ------------------------------------------------

ONE_MARK = """
x, w, a, C, R = unknown("x"), unknown("w"), unknown("a"), unknown("C"), unknown("R")
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= C]))


@theorem
def it_stays_behind():
    with given(w <= 0):
        return lasts(slide, always=[], never_falls=[x <= R])


@theorem
def one_mark():
    with given(w <= 0):
        return same_for_all(
            [(C, a + 1)],
            of=[a],
            show=lambda: goes(
                slide, [x == a], [stays], by=answers(stays, [it_stays_behind.where([(R, C)])])
            ),
        )
"""

ONE_MARK_WORDS = [
    "a never changes",
    "there is a number C, made of a alone, with which all that follows is so",
    "x changes at the rate w",
    "w never changes",
    "given: -w >= 0",
    "at first: x - a == 0",
    "for each motion from such a start, it goes one of these ways, which is then true of it:",
    "the way 'it stays behind a mark' says that all of this is so",
    "from the start on: -x + C >= 0",
]


def test_numbers_the_same_for_all_of_how_a_motion_goes() -> None:
    """One mark C, made of the start a alone, that each motion from a stays behind."""
    assert said(written(ONE_MARK))["one_mark"] == ONE_MARK_WORDS


def test_a_goal_of_how_a_motion_goes_is_stated_with_a_number() -> None:
    program = """
x, w, a, C = unknown("x"), unknown("w"), unknown("a"), unknown("C")
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= C]))


@theorem
def one_mark():
    with given(w <= 0):
        with stated("a mark for each start"):
            return same_for_all([C], of=[a], show=lambda: goes(slide, [x == a], [stays]))
"""
    assert said(written(program))["one_mark"] == ONE_MARK_WORDS
    exact = program.replace("[stays])", "[stays], exact=True)")
    assert said(written(exact))["one_mark"][:4] == [
        "a is an exact number, a fraction such as 3/7, and never changes",
        "there is a number C, made of a alone, with which all that follows is so",
        "x changes at the rate w",
        "w is an exact number, a fraction such as 3/7, and never changes",
    ]


ASSUMED_NUMBER = """
x, w, a, C = unknown("x"), unknown("w"), unknown("a"), unknown("C")
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= C + 1]))


@theorem
def one_mark():
    with stated("a mark"):
        return same_for_all(
            [C],
            of=[a],
            show=lambda: goes(slide, [x == a], [stays], assuming=[says(always=[C <= 0])]),
        )
"""


def test_an_assumption_of_how_a_motion_goes_names_what_moves(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """`always C <= 0` with a hidden C = 1 would leave no motion to speak of."""
    assert refused(ASSUMED_NUMBER) == (
        "'- C >= 0' is taken for true at every moment, at first, or at an event, and names a "
        "number and nothing that moves: say it in a `given` around `same_for_all`, where it is "
        "claimed and shown"
    )
    from totum.language import theorems

    monkeypatch.setattr(theorems, "_ask_said", lambda *_: None)
    data = written(ASSUMED_NUMBER)
    monkeypatch.undo()
    assert why(data) == (
        "one_mark: what is taken for true at every moment, at first, or at an event names a "
        "number and nothing that moves: say it in `given`, where it is claimed and shown"
    )


def test_a_formula_of_how_a_motion_goes_is_its_given() -> None:
    data = written(ONE_MARK)
    statement = numbers_of(data, "one_mark")
    # C is a + 2 in the file, and its given still says a + 1.
    statement["choice"][0][0] = [["1", [[atom(statement, "a"), 1]]], ["2", []]]
    assert why(data) == "one_mark: a given is not the formula of its number"


def test_a_number_of_how_a_motion_goes_never_changes() -> None:
    data = written(ONE_MARK)
    inner = numbers_of(data, "one_mark")["inner"]
    inner["fixed"] = [one for one in inner["fixed"] if one != atom(inner_of(data), "C")]
    # The formula of C, which is given, is then about what is not fixed.
    assert why(data) == "one_mark: what is given is not about the fixed numbers alone"


def inner_of(data: dict[str, Any]) -> dict[str, Any]:
    """The statement around, whose atoms the statement inside has."""
    return numbers_of(data, "one_mark")


# --- Whole numbers in the lists (ADR 108) --------------------------------------------------------

WHOLE_LIST = """
x, a, C = unknown("x"), unknown("a", above=0), unknown("C")
n = unknown("n", whole=True)


@theorem
def decays():
    with given(n > 0):
        return lasts([(x, -n * a * x)], always=[], never_falls=[a**2 - x**2 >= 0])


@theorem
def one_bound_for_each_mode():
    with given(n > 0):
        return same_for_all(
            [(C, n * a**2 + 1)],
            of=[n, a],
            show=lambda: joined(
                [decays], [(x, -n * a * x)], start=[x == 0], always=[C - x**2 > 0]
            ),
        )
"""


def test_a_list_holds_a_whole_number() -> None:
    """C is made of the whole n and of a. The whole number is fixed in the motion, as each is, and
    the words say that n is whole before they say what C is made of."""
    assert said(written(WHOLE_LIST))["one_bound_for_each_mode"] == [
        "n is a whole number",
        "a, n never change",
        "given: n > 0 and a > 0",
        "there is a number C, made of a, n alone, with which all that follows is so",
        "x changes at the rate -x * a * n",
        "at first: x == 0",
        "so, from then on: -x**2 + C > 0",
    ]


def test_a_whole_number_of_a_formula_is_in_its_list() -> None:
    assert refused(WHOLE_LIST.replace("of=[n, a]", "of=[a]")) == (
        "'1 + a^2 n', the formula of C, is made of n, which is not in its list"
    )
    data = written(WHOLE_LIST)
    statement = numbers_of(data, "one_bound_for_each_mode")
    n = next(i for i, one in enumerate(statement["atoms"]) if one.get("whole") == "n")
    statement["chosen"][0][1].remove(n)
    assert why(data) == (
        "one_bound_for_each_mode: a formula of a number is made of what is not in its list"
    )


def test_a_whole_number_of_a_list_is_whole_at_the_witness() -> None:
    data = written(WHOLE_LIST)
    inner = numbers_of(data, "one_bound_for_each_mode")["inner"]
    statement = numbers_of(data, "one_bound_for_each_mode")
    n = next(i for i, one in enumerate(statement["atoms"]) if one.get("whole") == "n")
    inner["witness"] = [
        [atom_, "3/2" if atom_ == n else value] for atom_, value in inner["witness"]
    ]
    assert "the witness must give a whole number" in why(data)


def test_a_number_is_no_whole_number() -> None:
    program = """
n, C = unknown("n", whole=True), unknown("C")


@theorem
def it():
    with given(C > 0):
        return same_for_all([(n, 1)], of=[], show=lambda: show(n * C > 0))
"""
    assert refused(program) == "n is not a plain unknown, so it is not a number here"
