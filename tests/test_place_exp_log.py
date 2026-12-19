"""e to a power and a log, put in for another formula, in the second checker.

`Placed` puts formulas in for the atoms of another statement. For e to a power and for a log it
asks that the entry is exactly one atom of the same kind here, whose power, or whose formula, is
what the other statement's is, with the formulas put in. Anything else is refused.

Most valid files are written by the prover from the programs `E_RISES`, `LOG_RISES` and `WHERE`,
and most forged ones are such a file with one entry changed. Not so for the files written by hand:
`NESTED_FIRST` and `nested`, `under_one_over`, the angle test, and the files of `repeats` and of an
event at the end. Each of those is a whole file, written to be one thing or the other.
"""

import json
from copy import deepcopy
from textwrap import dedent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.checker import check
from totum.witness import Book

HEAD = """
from totum import *
x, y, z, p = unknown("x"), unknown("y"), unknown("z"), unknown("p")
"""

E_RISES = """
@theorem
def e_rises():
    return lasts([(x, 1)], always=[], never_falls=[exp(x) >= 1])

@theorem
def whole():
    return joined([e_rises.where([(x, y + z)])], [(y, -1), (z, 2)],
                  always=[exp(y + z) >= 1], start=[exp(y + z) >= 1])
"""
"""x climbs at the rate 1, and so e^x stays at 1 or above. Here x is y + z, and y + z climbs at
-1 + 2 = 1, so e^(y + z) is e^x with another power."""

LOG_RISES = """
@theorem
def log_rises():
    with given(p > 0):
        return lasts([(p, 1)], always=[], never_falls=[log(p) >= 0], throughout=[p > 0])

@theorem
def whole():
    with given(y + z > 0):
        return joined([log_rises.where([(p, y + z)])], [(y, -1), (z, 2)],
                      always=[log(y + z) >= 0], start=[log(y + z) >= 0], throughout=[y + z > 0])
"""

WHERE = """
@theorem
def e_is_above_its_tangent():
    return show(exp(x) >= 1 + x)

@theorem
def and_so_it_is_here():
    return show(exp(y + z) >= 1 + y + z, using=[e_is_above_its_tangent.where([(x, y + z)])])

@theorem
def a_log_is_below_its_tangent():
    with given(p > 0):
        return show(log(p) <= p - 1)

@theorem
def and_so_it_is_here_too():
    with given(y > 0):
        return show(log(y + 1) <= y, using=[a_log_is_below_its_tangent.where([(p, y + 1)])])
"""


def written(body: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check(dedent(HEAD) + dedent(body), "place_exp_log.totum.py")
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        assert book.add(one)
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def accepted(data: dict[str, Any]) -> certificates.Checked:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return checked


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    assert len(problems) == 1
    return problems[0]


def poly(*terms: tuple[str, list[list[int]]]) -> list[Any]:
    return [[number, powers] for number, powers in terms]


def at(n: int, power: int = 1) -> list[list[int]]:
    return [[n, power]]


def joined(data: dict[str, Any]) -> dict[str, Any]:
    """The last statement, which is the theorem `whole` and puts the first in for its atoms."""
    statement: dict[str, Any] = data["statements"][-1]
    assert statement["rule"] == "joined"
    return statement


def the_atom(statement: dict[str, Any], kind: str) -> int:
    [number] = [n for n, atom in enumerate(statement["atoms"]) if kind in atom]
    return number


def put_in(
    data: dict[str, Any], entry: Any, kind: str, *, atoms: Any = (), fits: Any = ()
) -> dict[str, Any]:
    """The file with another entry for the atom of this kind, and the atoms and steps it needs."""
    forged: dict[str, Any] = deepcopy(data)
    statement = joined(forged)
    where = the_atom(data["statements"][0], kind)
    link = statement["links"][0]
    statement["atoms"] += list(atoms)
    link["fits"] += list(fits)
    link["into"][where] = entry
    return forged


# --- What is accepted. ---


def test_accepts_e_to_a_power_put_in_for_e_to_another_power() -> None:
    data = written(E_RISES)
    [there, here] = data["statements"]
    # e^x there, and e^(y + z) here: the entry has another power than the atom it stands for.
    assert there["atoms"][1] == {"exp": poly(("1", at(0)))}
    assert here["atoms"][2] == {"exp": poly(("1", at(0)), ("1", at(1)))}
    assert here["links"][0]["into"] == [poly(("1", at(0)), ("1", at(1))), poly(("1", at(2)))]
    checked = accepted(data)
    assert [name for name, _ in checked.theorems] == ["e_rises", "whole"]


def test_accepts_a_log_put_in_for_the_log_of_another_formula() -> None:
    data = written(LOG_RISES)
    [there, here] = data["statements"]
    assert there["atoms"][1] == {"log": poly(("1", at(0)))}
    assert here["atoms"][2] == {"log": poly(("1", at(0)), ("1", at(1)))}
    assert here["links"][0]["into"][1] == poly(("1", at(2)))
    accepted(data)


def test_accepts_a_theorem_about_numbers_with_e_and_a_log_for_other_formulas() -> None:
    """`where` writes `use` steps, which put `y + z` for `x` and e^(y + z) for e^x."""
    data = written(WHERE)
    uses = [
        step
        for statement in data["statements"]
        for proof in statement["proofs"]
        for step in proof
        if step[0] == "use"
    ]
    assert len(uses) == 2
    accepted(data)


def test_accepts_e_to_a_power_that_is_put_in_for_itself() -> None:
    """A theorem that is used as it is, with no names changed, was refused for its e as well."""
    data = written("""
        @theorem
        def e_rises():
            return lasts([(x, 1)], always=[], never_falls=[exp(x) >= 1])

        @theorem
        def whole():
            return joined([e_rises], [(x, 1)], always=[exp(x) >= 1], start=[exp(x) >= 1])
        """)
    assert joined(data)["links"][0]["into"] == [poly(("1", at(0))), poly(("1", at(1)))]
    accepted(data)


NESTED_FIRST = {
    "rule": "numbers",
    "atoms": [{"name": "x"}, {"exp": poly(("1", at(0)))}, {"log": poly(("1", at(1)))}],
    "given": [],
    "always": [["==", poly(("1", at(2)), ("-1", at(0)))]],
    "proofs": [[["exp", 1], ["exists", 2, 0], ["log_exp", 2, 1]]],
}
"""The log of e to x is x, with a log of an atom that is e to a power."""

TWO_UNKNOWNS = [{"name": "u"}, {"name": "v"}]
UNDER = {"exp": poly(("1", at(0)), ("1", at(1)))}
"""e to u + v, which is atom 2 of the files below."""


def nested(entries: list[Any], atoms: list[Any], steps: list[Any]) -> dict[str, Any]:
    """The statement above used for u + v, with these entries, these atoms, and these steps."""
    second = {
        "rule": "numbers",
        "atoms": [*TWO_UNKNOWNS, *atoms],
        "given": [],
        "always": [["==", poly(("1", at(3)), ("-1", at(0)), ("-1", at(1)))]],
        "proofs": [[*steps, ["use", 0, 0, entries, [], []]]],
    }
    theorem = {"name": "it", "file": "", "shows": [1]}
    return add_normalized_construction(
        {"format": 2, "theorems": [theorem], "statements": [NESTED_FIRST, second]}
    )


NESTED_ENTRIES = [poly(("1", at(0)), ("1", at(1))), poly(("1", at(2))), poly(("1", at(3)))]
NESTED_ATOMS = [UNDER, {"log": poly(("1", at(2)))}]
NESTED_STEPS: list[Any] = [["exp", 2], ["exists", 3, 0]]


def test_accepts_a_log_of_e_to_a_power_for_a_log_of_e_to_a_power() -> None:
    """Nested: the log there is of the e there, so the log here has to be of the e put for it."""
    accepted(nested(NESTED_ENTRIES, NESTED_ATOMS, NESTED_STEPS))


def test_refuses_a_log_of_another_e_when_the_e_inside_it_is_put_for() -> None:
    """The log of e^u is u, and not u + v. Its entry has to be the log of the e put for e^x."""
    atoms = [UNDER, {"exp": poly(("1", at(0)))}, {"log": poly(("1", at(3)))}]
    steps: list[Any] = [["exp", 2], ["exp", 3], ["exists", 4, 1]]
    entries = [*NESTED_ENTRIES[:2], poly(("1", at(4)))]
    data = nested(entries, atoms, steps)
    assert why(data) == "it: it is another log"


def under_one_over(second_atoms: list[Any], entry: int, steps: list[Any]) -> dict[str, Any]:
    """One over e^x there is used for one over what is at `entry` here, with e^(u + v) for e^x."""
    first = {
        "rule": "numbers",
        "atoms": [{"name": "x"}, {"exp": poly(("1", at(0)))}, {"inverse": poly(("1", at(1)))}],
        "given": [],
        "always": [["!=", poly(("1", at(2)))]],
        "proofs": [[["exp", 1], ["exists", 2, 0]]],
    }
    entries = [poly(("1", at(0)), ("1", at(1))), poly(("1", at(2))), poly(("1", at(entry)))]
    second = {
        "rule": "numbers",
        "atoms": [*TWO_UNKNOWNS, UNDER, *second_atoms],
        "given": [],
        "always": [["!=", poly(("1", at(entry)))]],
        "proofs": [[["exp", 2], *steps, ["use", 0, 0, entries, [], []]]],
    }
    theorem = {"name": "it", "file": "", "shows": [1]}
    return add_normalized_construction(
        {"format": 2, "theorems": [theorem], "statements": [first, second]}
    )


def test_accepts_e_to_a_power_under_one_over_something() -> None:
    """The atom `1 / e^x` has e^x in it, so its entry is one over what e^x is put for."""
    accepted(under_one_over([{"inverse": poly(("1", at(2)))}], 3, [["exists", 3, 0]]))


def test_refuses_one_over_another_e_when_e_to_a_power_under_it_is_put_for() -> None:
    """One over e^u is not one over e^(u + v), which is what e^x is put for."""
    atoms = [{"exp": poly(("1", at(0)))}, {"inverse": poly(("1", at(3)))}]
    data = under_one_over(atoms, 4, [["exp", 3], ["exists", 4, 1]])
    assert why(data) == "it: it is one over something else"


# --- What is refused: e to another power. ---


def forged_power(data: dict[str, Any]) -> dict[str, Any]:
    """The entry for e^x is e^y, an atom of the right kind that has a value here."""
    atoms = [{"exp": poly(("1", at(0)))}]
    return put_in(data, poly(("1", at(3))), "exp", atoms=atoms, fits=[["exp", 3]])


def test_refuses_e_to_another_power_put_in_for_e_to_a_power() -> None:
    forged = forged_power(written(E_RISES))
    assert why(forged) == "whole: it is e to another power"


def test_refuses_a_log_of_another_formula_put_in_for_a_log() -> None:
    """log(2 y + 2 z) has a value here, as 2 y + 2 z is twice what is above zero."""
    data = written(LOG_RISES)
    atoms = [{"log": poly(("2", at(0)), ("2", at(1)))}]
    steps: list[Any] = [["sum", ">", poly(("2", at(0)), ("2", at(1))), [["2", [0], []]]]]
    steps.append(["exists", 3, len(joined(data)["links"][0]["fits"])])
    forged = put_in(data, poly(("1", at(3))), "log", atoms=atoms, fits=steps)
    assert why(forged) == "whole: it is another log"


def test_refuses_e_to_a_power_of_a_power_that_is_not_the_one_put_in() -> None:
    """e^(y + z) is not e^(2 y + 2 z): the power of the entry has to be the one put in, as it is."""
    data = written(E_RISES)
    atoms = [{"exp": poly(("2", at(0)), ("2", at(1)))}]
    forged = put_in(data, poly(("1", at(3))), "exp", atoms=atoms, fits=[["exp", 3]])
    assert why(forged) == "whole: it is e to another power"


# --- What is refused: something else than e to a power, or a log. ---

ALONE = "e to a power may stand only for e to a power, by itself"
LOG_ALONE = "a log may stand only for a log, by itself"
E = poly(("1", at(2)))
"""e^(y + z), the right entry in the file of E_RISES."""

OF_E = {"log": poly(("1", at(2)))}, {"root": poly(("1", at(2)))}, {"inverse": poly(("1", at(2)))}


@pytest.mark.parametrize(
    "entry",
    [
        pytest.param(poly(("1", at(0))), id="a plain unknown"),
        pytest.param(poly(("1", [])), id="the number one"),
        pytest.param([], id="zero"),
        pytest.param(poly(("2", at(2))), id="twice e to the power"),
        pytest.param(poly(("1", at(2, 2))), id="its square"),
        pytest.param(poly(("1", at(2)), ("1", [])), id="e to the power plus one"),
        pytest.param(poly(("1", at(2)), ("1", at(0))), id="e to the power plus an unknown"),
        pytest.param(poly(("-1", at(2))), id="minus e to the power"),
    ],
)
def test_refuses_a_formula_that_is_not_e_to_a_power_by_itself(entry: Any) -> None:
    assert why(put_in(written(E_RISES), entry, "exp")) == f"whole: {ALONE}"


@pytest.mark.parametrize("which", [0, 1, 2])
def test_refuses_an_atom_of_another_kind_for_e_to_a_power(which: int) -> None:
    """The log, the root, and one over e^(y + z) have a value here, and are not e to a power."""
    data = written(E_RISES)
    forged = put_in(data, poly(("1", at(3))), "exp", atoms=[OF_E[which]], fits=[["exists", 3, 0]])
    assert why(forged) == f"whole: {ALONE}"


def test_refuses_nothing_in_for_e_to_a_power_that_is_needed() -> None:
    assert (
        why(put_in(written(E_RISES), None, "exp"))
        == "whole: nothing is said of an atom that is needed"
    )


@pytest.mark.parametrize(
    "entry",
    [
        pytest.param(poly(("1", at(0))), id="a plain unknown"),
        pytest.param(poly(("1", [])), id="the number one"),
        pytest.param(poly(("2", at(2))), id="twice a log"),
        pytest.param(poly(("1", at(2, 2))), id="its square"),
        pytest.param(poly(("1", at(2)), ("1", [])), id="a log plus one"),
    ],
)
def test_refuses_a_formula_that_is_not_a_log_by_itself(entry: Any) -> None:
    assert why(put_in(written(LOG_RISES), entry, "log")) == f"whole: {LOG_ALONE}"


@pytest.mark.parametrize(
    "entry",
    [
        pytest.param(poly(("-1", at(2))), id="minus a log"),
        pytest.param([], id="zero"),
    ],
)
def test_refuses_minus_a_log_and_zero_for_a_log(entry: Any) -> None:
    assert why(put_in(written(LOG_RISES), entry, "log")) == f"whole: {LOG_ALONE}"


@pytest.mark.parametrize(
    "atom",
    [{"root": poly(("1", at(0)), ("1", at(1)))}, {"inverse": poly(("1", at(0)), ("1", at(1)))}],
)
def test_refuses_a_root_and_one_over_something_for_a_log(atom: Any) -> None:
    """The root and one over y + z have a value here, as fact 0 is that y + z is above zero."""
    forged = put_in(
        written(LOG_RISES), poly(("1", at(3))), "log", atoms=[atom], fits=[["exists", 3, 0]]
    )
    assert why(forged) == f"whole: {LOG_ALONE}"


def test_refuses_the_right_log_that_is_not_shown_to_have_a_value_here() -> None:
    """The entry is log(y + z), the right log, but no step shows that y + z is above zero.

    Then y = -1, z = 0 is a state that the file speaks of, and there log(-1) is no number, so
    "log(y + z) >= 0 for ever" says nothing true about it. The prover wrote `exists` for this
    log, and the file has it cut out. Reading the entry as a bare formula would let it pass.
    """
    forged = deepcopy(written(LOG_RISES))
    joined(forged)["links"][0]["fits"] = []
    assert why(forged) == "whole: it uses what may have no value"


def test_refuses_e_to_a_power_for_a_log_and_a_log_for_e_to_a_power() -> None:
    """Each has a value here and is an atom by itself, and is the other kind."""
    data = written(LOG_RISES)
    steps = [["exp", 3]]
    forged = put_in(data, poly(("1", at(3))), "log", atoms=[UNDER_YZ], fits=steps)
    assert why(forged) == f"whole: {LOG_ALONE}"
    data = written(E_RISES)
    forged = put_in(data, poly(("1", at(3))), "exp", atoms=[{"log": E}], fits=[["exists", 3, 0]])
    assert why(forged) == f"whole: {ALONE}"


UNDER_YZ = {"exp": poly(("1", at(0)), ("1", at(1)))}


# --- A false claim that such a forgery would give. ---


def test_refuses_a_file_that_says_e_to_a_power_of_y_stays_up_while_y_falls() -> None:
    """e^x stays at 1 or above while x climbs at the rate 1, and that is true.

    Here x is y + z, which climbs at -1 + 2 = 1, but y falls at the rate 1. In the file below, the
    atom that stands for e^x is e^y and no longer e^(y + z), so the file says that e^y stays at
    1 or above, from the start where y is 0, and so e^y is 1. That is false: at the moment 1, y
    is -1, and e^(-1) is below 1. It is, as e^1 >= 1 + 1 = 2, and e^(-1) * e^1 = 1, so
    e^(-1) <= 1/2. Everything else in the file is as the prover wrote it, so its rates and its
    steps are the same, and the checker would have accepted the claim, if the entry for e^x were
    let through as e^y. It is not: e^y is not e to the power of what is put for x, which is
    y + z.
    """
    data = written(E_RISES)
    statement = joined(data)
    # In the file, the e of the joined statement is the one that all its claims are about.
    statement["atoms"][the_atom(statement, "exp")] = {"exp": poly(("1", at(0)))}
    assert statement["always"] == [[">=", poly(("-1", []), ("1", at(2)))]]
    assert why(data) == "whole: it is e to another power"


# --- What stays refused. ---


def test_refuses_an_angle_of_a_wave_that_is_made_of_e_to_a_power_put_for_another() -> None:
    """sin(e^x) stays as it is, so x in it may be put for only by x itself, and not by u.

    The e is not the only reason, and no file can make it the only one: the angle check holds each
    atom in the angle, also the x inside the e, and the e has to be e to what x is put for. So once
    x stays x, the e is e^x already. This shows that the refusal is for the renamed unknown, that
    the e gets there (the rule accepts e^u for e^x first), and that with the same name it passes.
    """
    first = {
        "rule": "numbers",
        "atoms": [{"name": "x"}, {"exp": poly(("1", at(0)))}, {"sin": poly(("1", at(1)))}],
        "given": [],
        "always": [[">", poly(("1", at(1)))]],
        "proofs": [[["exp", 1]]],
    }
    second: dict[str, Any] = {
        "rule": "numbers",
        "atoms": [{"name": "u"}, {"exp": poly(("1", at(0)))}],
        "given": [],
        "always": [[">", poly(("1", at(1)))]],
        "proofs": [
            [["exp", 1], ["use", 0, 0, [poly(("1", at(0))), poly(("1", at(1))), None], [], []]]
        ],
    }
    theorem = {"name": "it", "file": "", "shows": [1]}
    data = {"format": 2, "theorems": [theorem], "statements": [first, second]}
    add_normalized_construction(data)
    assert why(data) == "it: an angle of a wave may stand only for itself"
    # With the name of the unknown that it has there, the angle is the same one, and it passes.
    second["atoms"][0] = {"name": "x"}
    accepted(data)


def test_the_prover_refuses_a_log_that_is_not_shown_above_zero_where_it_is_put_in() -> None:
    """The log of 1 + y has no value where y may be below -1, so `where` cannot make it."""
    result = check(
        dedent(HEAD)
        + dedent("""
            @theorem
            def a_log_is_below_its_tangent():
                with given(p > 0):
                    return show(log(p) <= p - 1)

            @theorem
            def not_here():
                return show(log(y + 1) <= y, using=[a_log_is_below_its_tangent.where([(p, y + 1)])])
            """),
        "place_exp_log.totum.py",
    )
    assert not result.ok
    assert "cannot take log of 1 + y: it is not shown to be above zero" in str(result.problems[0])


# --- Files by hand for `repeats` and an event, with a false end claim. ---

X0 = poly(("1", at(0)))
E_X = poly(("1", at(1)))
THREE_MINUS_E = poly(("3", []), ("-1", at(1)))
EXP_ZERO: dict[str, Any] = {"exp": []}


def by_hand(rule: str, **parts: Any) -> dict[str, Any]:
    theorem = {"name": "it", "file": "", "shows": [0]}
    return add_normalized_construction(
        {"format": 2, "theorems": [theorem], "statements": [{"rule": rule, **parts}]}
    )


def stays_below_three(step_entry: Any) -> dict[str, Any]:
    """x starts at 0 and grows by 1 a step, and e^x <= 3 is kept: false.

    The start is true, e^0 = 1. The first step still holds, as e^1 is below 3. It fails at the
    second, as e^2 >= 1 + 2 + 2^2 / 2 = 5 is above 3. In this file the start is proved properly,
    with e^0 for e^x, and the step has the right numbers, x + 1 for x. Only the entry for e^x is
    forged: it is e^x itself, so the step keeps what it was given, 3 - e^x >= 0, which is not
    what e^(x + 1) has.
    """
    atoms = [{"name": "x"}, {"exp": X0}, EXP_ZERO]
    start = {
        "into": [[], poly(("1", at(2))), None],
        "steps": [
            ["exp", 2],
            ["exp_zero", 2],
            [
                "sum",
                ">=",
                poly(("3", []), ("-1", at(2))),
                [["-1", [1], []], ["2", [], [poly(("1", []))]]],
            ],
        ],
    }
    step = {
        "into": [poly(("1", at(0)), ("1", [])), step_entry, None],
        "steps": [["exp", 1], ["given", ">=", THREE_MINUS_E, False]],
    }
    return by_hand(
        "repeats",
        atoms=atoms,
        always=[[">=", THREE_MINUS_E]],
        first=[[0, []]],
        after=[[0, poly(("1", at(0)), ("1", []))]],
        new=[],
        proofs=[start, step],
    )


def test_refuses_a_step_that_keeps_e_to_the_power_while_the_power_grows() -> None:
    """The step has the right numbers and the entry is of the right kind: only the rule refuses."""
    data = stays_below_three(E_X)
    assert why(data) == "it: it is e to another power"


def jumps_above_three(entry: Any) -> dict[str, Any]:
    """x does not move, and jumps by 5 at an event. e^x <= 3 is true at the start, e^0 = 1.

    After the jump, e^5 >= 1 + 5 = 6 is above 3. The jump is x + 5 for x, as the event says, and
    only the entry for e^x is forged: e^x itself, so the claim is kept as it was given.
    """
    jump = poly(("1", at(0)), ("5", []))
    atoms = [{"name": "x"}, {"exp": X0}]
    steps = [["exp", 1], ["given", ">=", THREE_MINUS_E, False]]
    # An event is checked only where the state before it can exist: x = 0 has e^x = 1 <= 3.
    event = {
        "steps": [[0, jump]],
        "when": [],
        "witness": [[0, "0"]],
        "proofs": [{"into": [jump, entry], "steps": steps}],
    }
    return by_hand(
        "lasts",
        atoms=atoms,
        rates=[[0, []]],
        start=[[">=", THREE_MINUS_E]],
        always=[[">=", THREE_MINUS_E]],
        proofs=[[["exp", 1], ["sum", ">=", [], []]]],
        events=[event],
    )


def test_refuses_an_event_that_keeps_e_to_the_power_while_the_power_jumps() -> None:
    assert why(jumps_above_three(E_X)) == "it: it is e to another power"
