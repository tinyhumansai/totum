"""Motions that define numbers, with rates that divide: how they are built, and what is checked."""

import json
import shutil
from collections.abc import Callable
from pathlib import Path
from textwrap import dedent
from time import process_time
from typing import Any

import pytest
from conftest import add_normalized_construction
from test_bounded_work import checked_alone

from totum import certificates
from totum.certificates.stretches import _NO_VALUE as NO_VALUE
from totum.certificates.work import _TOO_MUCH
from totum.checking.checker import Result, check
from totum.prover.witness import definitions
from totum.prover.witness.book import Book
from totum.prover.witness.table import _Table
from totum.prover.witness.writer import _Writer

Data = Any


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "divides.totum.py")


def said(program: str) -> list[str]:
    """What is wrong with a program, without the lines."""
    return [one.message for one in ran(program).problems]


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def problems(data: Data) -> list[str]:
    return certificates.check(add_normalized_construction(data)).problems


def statement(data: Data, rule: str) -> Data:
    """The first statement by a rule."""
    return next(one for one in data["statements"] if one["rule"] == rule)


NO_DERIVATIVE = (
    "the rates, or the formula at which it ends, may have no derivative where the motion goes: "
    "what that needs is not in the rates of the motion itself"
)
WRITE_IT_IN = (
    "; write it into the motion's rates, as (1 + x**2) / sqrt(1 + x**2) for sqrt(1 + x**2)"
)
NOT_ABOUT_IT = "`where` holds claims about the unknowns and arguments of the motion alone"
PLAIN_NAME = "a motion that defines numbers has a plain name of letters, digits and _"
NO_BOUND = (
    "an unknown or an argument of a motion that defines numbers has no bound: say it in what is "
    "given"
)


# --- What `follow` takes, and refuses in the second checker's words. ---


def defined(rate: str, until: str = "x - 9", where: str = "", name: str = "m") -> str:
    """A motion x' = rate from k, which ends when `until` is not below 0, and a claim that names
    one of its numbers, so that the definition is written in the file."""
    return f"""
        x, s, k, a, y = (unknown(n) for n in ("x", "s", "k", "a", "y"))
        m = follow("{name}", lambda: [(x, {rate}), (s, 1)], of=[k], start=[(x, k), (s, 0)],
                   clock=s, until=lambda: {until} >= 0, where=[{where}])
        """


REFUSED = [
    ("sqrt(1 + x**2)", "x - 9", "", True),
    ("abs(x)", "x - 9", "", True),
    ("abs(x)", "x - 9", "x > 0", True),
    ("sqrt(x)", "x - 9", "x > 0", True),
    ("exp(sqrt(x))", "x - 9", "x > 0", True),
    ("atan(x)", "x - 9", "", False),
    ("log(1 + x**2)", "x - 9", "", False),
    ("sin(1 / x)", "x - 9", "x > 0", False),
    ("sin(1 / x) + 1 / x", "x - 9", "x > 0", False),
    ("x / sqrt(x) + atan(x)", "x - 9", "x > 0", False),
    ("x", "sqrt(1 + x**2) - 2", "", False),
    ("x", "atan(x) - 1", "", False),
    ("x", "1 / x - 2", "x > 0", False),
]
"""Rates that both refuse, and whether the prover says to write one over a root into them: only
where a root in the rates lacks one over it there. `abs(x)` is the root of x^2, and x**2 / abs(x),
under `where=[x != 0]`, is taken."""


@pytest.mark.parametrize(("rate", "until", "where", "hinted"), REFUSED)
def test_a_rate_that_may_have_no_derivative_is_refused_by_both_in_the_same_words(
    rate: str, until: str, where: str, hinted: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    program = dedent(defined(rate, until, where))
    [problem] = said(program)
    assert problem == NO_DERIVATIVE + (WRITE_IT_IN if hinted else "")
    # The file that the prover would have written, checked by the second checker alone.
    monkeypatch.setattr(definitions, "_ask_definition", lambda made: None)
    assert refused_definition(program) == NO_DERIVATIVE


def refused_definition(program: str) -> str:
    """What the second checker says of the one definition of a program that ends with it, in a
    file that has a number of it."""
    names: dict[str, Any] = {}
    exec("from totum import *\n" + program, names)
    made = names["m"]
    x, arguments = names["x"], names.get("at") or [names["a"]]
    table = _Table()
    number = table.formula(made.end(x)(*arguments))
    claim = ["==", [[str(n), [list(pair) for pair in m]] for m, n in number.items()]]
    data = {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": [0]}],
        "statements": [
            {
                "rule": "numbers",
                "proofs": [[["given", *claim, True]]],
                "given": [],
                "always": [claim],
                "start": [],
                "throughout": [],
                "goal": [],
                "witness": [],
                "atoms": table.data(),
                "follows": table.follows(),
            }
        ],
    }
    [problem] = problems(data)
    return problem.removeprefix("t: ")


@pytest.mark.parametrize(
    ("rate", "where", "printed"),
    [
        ("1 / x", "x > 0", "(1) / (x)"),
        ("1 / x", "x != 0", "(x) / (x)^2"),
        ("exp(1 / x)", "x > 0", "exp(1/(x))"),
        ("(1 + x**2) / sqrt(1 + x**2)", "", "(1 + x^2) / (sqrt(1 + x^2))"),
        ("max(x, -x)", "x > 0", "x"),
    ],
)
def test_a_rate_that_divides_is_taken_where_it_has_a_value(
    rate: str, where: str, printed: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Under a `where` that is wrong, `max(x, -x)` is x: the rate is what is written then."""
    program = dedent(defined(rate, where=where))
    assert said(program) == []
    names: dict[str, Any] = {}
    exec("from totum import *\n" + program, names)
    assert str(names["m"].rises()) == f"{printed} > 0"
    # The definition is not what is wrong with a file that takes a claim with its number for true.
    assert refused_definition(program) != NO_DERIVATIVE


KEPLER = """
names = ("x", "y", "u", "w", "J", "s", "x1", "y1", "u1", "w1", "K")
x, y, u, w, J, s, x1, y1, u1, w1, K = (unknown(n) for n in names)
at = [unknown(f"a{n}") for n in range(5)]


def rates():
    r = sqrt(x**2 + y**2)
    return [(x, u), (y, w), (u, -x / r**3), (w, -y / r**3), (J, K / r), (s, 1)]


m = follow(
    "kepler",
    rates,
    of=[x1, y1, u1, w1, K],
    start=[(x, x1), (y, y1), (u, u1), (w, w1), (J, 0), (s, 0)],
    clock=s,
    at_time=lambda: 2 * pi_angle * sqrt(1 / (2 / sqrt(x1**2 + y1**2) - u1**2 - w1**2)) ** 3,
    where=[
        x**2 + y**2 > 0,
        x1**2 + y1**2 > 0,
        2 - sqrt(x1**2 + y1**2) * (u1**2 + w1**2) > 0,
    ],
)
"""
"""One period about a centre that pulls as 1 / r^2, with K / r added up along it."""


def test_the_motion_of_a_planet_for_one_period_is_a_definition() -> None:
    """Both take the definition. The file is refused for what it says of one of its numbers."""
    assert said(KEPLER) == []
    assert refused_definition(KEPLER) == refused_definition(dedent(defined("1 / x", where="x > 0")))


WAVES = """
x, s, k, a = (unknown(n) for n in ("x", "s", "k", "a"))


def rates():
    c = x
    for _ in range(16):
        c = sin(c) + cos(c)
    return [(x, c), (s, 1)]


m = follow("m", rates, of=[k], start=[(x, k), (s, 0)], clock=s, until=x - 9 >= 0)
"""
"""x' = c, with c the sum of both waves of the one before, 16 times from x."""


def test_a_definition_whose_check_runs_out_of_work_is_refused_by_both_in_the_same_words(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The change of each part has twice the terms of the one before: the rule for a definition
    spends 26 million units on it. `follow` asks it under the budget of the definition's bytes
    alone, 19.6 million, and a file that names one of its numbers allows 23 million."""
    assert said(WAVES) == [_TOO_MUCH]
    monkeypatch.setattr(definitions, "_ask_definition", lambda made: None)
    assert refused_definition(WAVES) == _TOO_MUCH


@pytest.mark.parametrize("name", ["pi", "sin", "sqrt", "floor", "1x", "f.g", "_a", "x y"])
def test_a_motion_may_not_have_the_name_of_a_function(
    name: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Nor a name that is not a letter and then letters, digits and _."""
    program = dedent(defined("1", name=name))
    assert said(program) == [PLAIN_NAME]
    monkeypatch.setattr(definitions, "_ask_definition", lambda made: None)
    assert refused_definition(program) == PLAIN_NAME


@pytest.mark.parametrize(
    "bounded",
    [
        'k = unknown("k", above=0)',
        'k = unknown("k", between=(0, 1))',
        'x = unknown("x", below=9)',
        's = unknown("s", above=0)',
    ],
)
def test_an_unknown_of_a_motion_with_a_bound_is_refused_by_both_in_the_same_words(
    bounded: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    head, rest = dedent(defined("1")).split("\n", 2)[1:]
    program = f"{head}\n{bounded}\n{rest}"
    assert said(program) == [NO_BOUND]
    monkeypatch.setattr(definitions, "_ask_definition", lambda made: None)
    assert refused_definition(program) == NO_BOUND


@pytest.mark.parametrize("where", ["x > 0, y > 0", "x"])
def test_where_speaks_of_the_motion_alone(where: str) -> None:
    [problem] = said(defined("1 / x", where=where))
    assert NOT_ABOUT_IT in problem


def test_nothing_that_where_says_is_given_after() -> None:
    program = defined("1 / x", where="x > 0, k > 0")
    after = """
        @theorem
        def it():
            return show(k > 0)
        """
    [problem] = said(dedent(program) + dedent(after))
    assert "does not hold in every case" in problem


def test_a_motion_that_ends_at_a_time_has_no_crossing_to_show() -> None:
    program = """
        x, s, k = unknown("x"), unknown("s"), unknown("k")
        m = follow("m", [(x, 1), (s, 1)], of=[k], start=[(x, k), (s, 0)], clock=s, at_time=k)
        m.rises()
        """
    [problem] = said(program)
    assert "a clock always rises" in problem


# --- Numbers of such a motion. ---

RISE = """
x, dx, s, x1, a = (unknown(n) for n in ("x", "dx", "s", "x1", "a"))
rise = follow("rise", lambda: [(x, 1 / x), (s, 1)], of=[x1], start=[(x, x1), (s, 0)],
              clock=s, until=x - 2 * x1 >= 0, along=[(x1, [(x, dx)])], where=[x > 0])
kept = [x - x1 >= 0, x**2 - 2 * s - x1**2 >= 0, x1**2 + 2 * s - x**2 >= 0]

@theorem
def it_grows():
    with given(x1 > 0):
        return lasts(rise.motion, always=[x > 0], never_falls=kept)

@theorem
def at_the_top():
    with given(x1 > 0):
        return joined([it_grows], rise.motion, start=rise.starts(), first=x - 2 * x1 >= 0,
                      once=[x > 0, rise.rises(), x - 2 * x1 == 0, 2 * s - 3 * x1**2 == 0])

@theorem
def it_gets_there():
    with given(x1 > 0):
        return lasts_for(3 * x1**2 / 2, rise.motion, clock=s, box=[(x, x1, 1 + 4 * x1**2)],
                         always=[x > 0], never_falls=kept, at_end=[x - 2 * x1 >= 0])

@theorem
def it_moves_with_the_start():
    with given(x1 > 0):
        return lasts(rise.moving, always=[x > 0], never_falls=[x * dx - x1 >= 0, x1 - x * dx >= 0])

@theorem
def at_the_top_with_the_start():
    with given(x1 > 0):
        return joined([it_moves_with_the_start], rise.moving, start=rise.starts(tangents=True),
                      first=x - 2 * x1 >= 0, once=[x > 0, dx - x1 * rise.rises().of == 0])

there = ends(rise, at=[a], first=at_the_top, goes=it_gets_there)
along = at_end(rise, at=[a], first=at_the_top_with_the_start)

@theorem
def half():
    with given(a > 0):
        return show(2 * rise.end(dx)(a) - 1 == 0, using=[there, along])

@theorem
def the_time_grows():
    with given(a > 0):
        return show(rise.end(s, by=x1)(a) - 3 * a == 0, 
                    using=[there, along, 2 * rise.end(dx)(a) - 1 == 0])
"""
"""x' = 1 / x from x1, until x is 2 x1, with its derivative in x1: x^2 - 2 s keeps its value."""


TURN = """
x, v, th, s, x1, v1, p, w = (unknown(n) for n in ("x", "v", "th", "s", "x1", "v1", "p", "w"))
angle = follow("angle", lambda: [(x, v), (v, -x), (th, -1 - x**2 / (x**2 + v**2)), (s, 1)],
    of=[x1, v1], start=[(x, x1), (v, v1), (th, 0), (s, 0)], clock=s, until=-th - 2 * pi_angle >= 0,
    where=[x**2 + v**2 > 0])
size, first = x**2 + v**2, x1**2 + v1**2
kept = [size - first >= 0, first - size >= 0, -th - s >= 0, th + 2 * s >= 0]

@theorem
def it_keeps_its_size():
    with given(first > 0):
        return lasts(angle.motion, always=[], never_falls=kept, using=[size > 0])

@theorem
def after_a_turn():
    with given(first > 0):
        return joined([it_keeps_its_size], angle.motion, start=angle.starts(),
                      first=-th - 2 * pi_angle >= 0,
                      once=[size > 0, angle.rises(), 2 * pi_angle - s >= 0])

@theorem
def it_turns_in_time():
    with given(first > 0):
        return lasts_for(7, angle.motion, clock=s,
            box=[(x, -1 - first, 1 + first), (v, -1 - first, 1 + first), (th, -14, 0)],
            always=[], never_falls=kept, using=[size > 0], at_end=[-th - 2 * pi_angle >= 0])

@theorem
def one_turn_takes_at_most_two_pi():
    with given(p**2 + w**2 > 0):
        return show(2 * pi_angle - angle.end(s)(p, w) >= 0,
            using=[ends(angle, at=[p, w], first=after_a_turn, goes=it_turns_in_time)])
"""
"""An angle that turns at the rate -1 - x^2 / (x^2 + v^2) about a centre, for one turn of 2 pi. The
box holds the centre, and what lasts keeps the state away from it."""


@pytest.mark.parametrize("program", [RISE, TURN], ids=["rise", "turn"])
def test_a_number_of_a_motion_whose_rates_divide_is_shown_and_checked(program: str) -> None:
    assert certificates.check(written(program)).problems == []


LEANS = (
    "the rates of the motion, or what is said of its end, divide by rise.x(a) as what is above "
    "zero, and what is so at the end does not show that without leaning on it: say it in `once` "
    "of what is cited"
)


def test_a_divisor_whose_sign_is_shown_only_by_leaning_on_it_is_refused() -> None:
    """`rise` is built where x > 0, and what `ends` cites says of x only that 1 / x > 0, which
    says that x > 0 only where 1 / x has a value already."""
    [problem, *_] = said(
        RISE.replace("once=[x > 0, rise.rises(), x - 2 * x1 == 0, ", "once=[rise.rises(), ")
    )
    assert problem == LEANS


def test_a_fact_that_divides_does_not_show_the_sign_of_its_own_divisor() -> None:
    """`(x - x1) / x >= 0` says that x is at least x1 only if x is above zero already."""
    begins = "def at_the_top():\n"
    part = "    with given(x1 > 0, x > 0):\n        part = (x - x1) / x >= 0\n"
    program = RISE.replace(begins, begins + part)
    program = program.replace(
        "once=[x > 0, rise.rises(), x - 2 * x1 == 0, ", "once=[part, rise.rises(), "
    )
    assert "once=[part" in program
    [problem, *_] = said(program)
    assert problem == LEANS


FLAT = """
x, s, x1, b = (unknown(n) for n in ("x", "s", "x1", "b"))
m = follow("m", lambda: [(x, 1), (s, 1)], of=[x1], start=[(x, x1), (s, 0)], clock=s,
           until=x - x1 - 1 >= 0)

@theorem
def kept():
    with given(x1 > 0):
        return lasts(m.motion, always=[], never_falls=[x - x1 - s >= 0, s + x1 - x >= 0])


@theorem
def top():
    with given(x1 > 0, x > 0):
        more = {more}
    with given(x1 > 0):
        return joined([kept], m.motion, start=m.starts(), first=x - x1 - 1 >= 0,
                      once=[m.rises(), x > 0, x - x1 - 1 == 0, 1 - s == 0, more])


@theorem
def gets():
    with given(x1 > 0):
        return lasts_for(1, m.motion, clock=s, box=[(x, x1, x1 + 2)], always=[],
                         never_falls=[x - x1 >= 0, x - x1 - s >= 0, s + x1 - x >= 0],
                         at_end=[x - x1 - 1 >= 0])


@theorem
def the_time():
    with given(b > 0):
        return show(1 - m.end(s)({at}) == 0,
                    using=[ends(m, at=[{at}], first=top, goes=gets)])
"""
"""x' = 1 for a time of 1, with one more claim of its end."""


@pytest.mark.parametrize("at", ["1 / b", "b + 1 / b", "1 / sqrt(b)"])
@pytest.mark.parametrize(
    "more",
    ["1 / (x + x1) > 0", "x / x1 > 0", "sqrt(x * x1) > 0", "log(1 + x / x1) > 0", "exp(1 / x) > 0"],
)
def test_a_claim_that_divides_is_put_in_at_an_argument_that_divides(more: str, at: str) -> None:
    """At x1 = 1 / b the prover writes one over x + x1 as b over b x + 1, and the second checker as
    one over x + 1 / b: what is written has the atoms of both."""
    assert problems(written(FLAT.format(more=more, at=at))) == []


def by_way_of(part: str, at: str) -> str:
    """The same time, shown from `(1 - s) * part == 0` alone."""
    program = FLAT.format(more=f"[(1 - s) * {part} == 0, {part} > 0]", at=at)
    return program.replace("1 - s == 0, more]", "*more]").replace("m.rises(), ", "")


@pytest.mark.parametrize("at", ["1 / b", "b / (1 + b)", "1 / sqrt(b)"])
@pytest.mark.parametrize("part", ["1 / (x + x1)", "x / x1", "1 / (x + 1 / x1)"])
def test_a_fact_that_divides_is_used_at_an_argument_that_divides(part: str, at: str) -> None:
    assert problems(written(by_way_of(part, at))) == []


ANOTHER_WAY = "in another way at these arguments"


@pytest.mark.parametrize("part", ["sqrt(x + x1)", "1 / sqrt(x + x1)"])
def test_a_fact_that_the_second_checker_writes_in_another_way_is_not_used(part: str) -> None:
    """The root of x + 1 / b is not the atom that the root of b^2 x + b is, and no rule says that
    one is the other over b. The way round it is to put the argument in after the claim is shown."""
    [problem] = said(by_way_of(part, "1 / b"))
    assert ANOTHER_WAY in problem
    assert "theorem.where(" in problem
    after = """

        @theorem
        def later():
            with given(b > 0):
                return show(1 - m.end(s)(1 / b) == 0, using=[the_time.where([(b, 1 / b)])])
        """
    assert problems(written(by_way_of(part, "b") + dedent(after))) == []


@pytest.mark.parametrize(
    ("part", "at"),
    [("(2 + cos(x / x1))", "1 / b"), ("exp(x / x1)", "a / b"), ("log(1 + 1 / (x + x1))", "1 / b")],
)
def test_a_wave_a_power_and_a_log_are_not_used_in_another_way(part: str, at: str) -> None:
    names = 'a = unknown("a")\n'
    assert problems(written(names + by_way_of(part, "b"))) == []
    [problem] = said(names + by_way_of(part, at).replace("given(b > 0)", "given(b > 0, a > 0)"))
    assert ANOTHER_WAY in problem


DECAY = """
names = ("x", "J", "s", "x1", "b", "dx", "dJ")
x, J, s, x1, b, dx, dJ = (unknown(n) for n in names)
m = follow("m", lambda: [(x, 1), (J, exp(-x / x1)), (s, 1)], of=[x1],
           start=[(x, x1), (J, 0), (s, 0)], clock=s, until=x - x1 - 1 >= 0,
           where=[x > 0, x1 > 0], along=[(x1, [(x, dx), (J, dJ)])])
kept = [x - x1 - s >= 0, s + x1 - x >= 0]

@theorem
def it_goes_on():
    with given(x1 > 0):
        return lasts(m.motion, always=[x > 0], never_falls=[*kept, x - x1 >= 0])

@theorem
def the_end():
    with given(x1 > 0):
        return joined([it_goes_on], m.motion, start=m.starts(), first=x - x1 - 1 >= 0,
                      once=[x > 0, x - x1 - 1 == 0, m.rises()])

@theorem
def it_gets_there():
    with given(x1 > 0):
        return lasts_for(1, m.motion, clock=s, box=[(x, x1, x1 + 3), (J, 0, 1)], always=[x > 0],
                         never_falls=[*kept, x - x1 >= 0, J >= 0, s - J >= 0],
                         at_end=[x - x1 - 1 >= 0])

@theorem
def it_moves():
    with given(x1 > 0):
        return lasts(m.moving, always=[x > 0], never_falls=[dx - 1 >= 0, 1 - dx >= 0, *kept])

@theorem
def the_end_moves():
    with given(x1 > 0):
        return joined([it_moves], m.moving, start=m.starts(tangents=True),
                      first=x - x1 - 1 >= 0, once=[dx == 1])

@theorem
def it():
    with given(b > 0):
        at = {at}
        moment, total = m.end(s, by=x1)(at), m.end(J, by=x1)(at)
        return show(total - m.end(dJ)(at) == 0,
                    using=[ends(m, at=[at], first=the_end, goes=it_gets_there),
                           at_end(m, at=[at], first=the_end_moves), moment == 0])
"""
"""J adds up exp(-x / x1) for a time of 1. The derivative of its end holds that rate at the end."""


def test_a_derivative_whose_rate_is_written_in_another_way_is_not_used() -> None:
    assert problems(written(DECAY.format(at="b"))) == []
    [problem] = said(DECAY.format(at="1 / b"))
    assert ANOTHER_WAY in problem


@pytest.mark.parametrize("at", ["2 * b", "3 * b"])
@pytest.mark.parametrize("wave", ["2 + cos({})", "2 + sin({})", "2 + cos(2 * {})"])
def test_a_wave_is_used_at_a_multiple_of_an_unknown(wave: str, at: str) -> None:
    """The second checker makes cos(2 b) of cos(b) and sin(b): both are in the file."""
    there, here = wave.format("x1"), wave.format(f"({at})")
    program = FLAT.format(more="x > 0", at=at)
    given = program.replace("with given(x1 > 0):", f"with given(x1 > 0, {there} > 0):")
    given = given.replace("with given(b > 0):", f"with given(b > 0, {here} > 0):")
    assert given.count("given(x1 > 0, 2") == 3
    assert problems(written(given)) == []


def test_a_wave_in_what_is_so_at_the_end_is_used_at_twice_an_unknown() -> None:
    assert problems(written(by_way_of("(2 + cos(x1))", "2 * b"))) == []


def test_what_ends_rests_on_does_not_lean_on_what_ends_says() -> None:
    """That a + b is not zero follows from what is given, and also from the fact x1 > 0 at the
    argument 1 / (a + b). The step that gives that fact cannot be written from it."""
    program = FLAT.format(more="x1 > 0", at="1 / (a + b)").replace(
        "given(b > 0)", "given(b > 0, a > 0)"
    )
    program = program.replace("more]", "more, 1 / x1 > 0]").replace("once=[", "once=[x - x1 > 0, ")
    assert problems(written('a = unknown("a")\n' + program)) == []


def test_the_proof_kept_for_a_sign_is_asked_for_only_where_none_is_found(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """So a proof that was written without it is written as it was."""

    def never(*_: object) -> None:
        raise AssertionError

    monkeypatch.setattr(_Writer, "sign_at_the_end", never)
    assert problems(written(FLAT.format(more="1 / (3 + 3 * x**2) > 0", at="b"))) == []


def test_a_number_and_its_derivative_are_shown_at_an_argument_that_divides() -> None:
    program = RISE.replace("given(a > 0)", "given(b > 0)").replace("(a)", "(1 / b)")
    program = program.replace("at=[a]", "at=[1 / b]").replace("- 3 * a", "- 3 / b")
    for step in ("there", "along"):  # Each divides by b, so it is made where b is above zero.
        program = program.replace(f"{step} = ", f"{step} = lambda: ").replace(
            f"{step},", f"{step}(),"
        )
        program = program.replace(f"{step}]", f"{step}()]")
    assert problems(written('b = unknown("b")\n' + program)) == []


STILL = """
x, v, z, c, dx, dv, dz = (unknown(n) for n in ("x", "v", "z", "c", "dx", "dv", "dz"))
x1, t2, p, t = (unknown(n) for n in ("x1", "t2", "p", "t"))
m = follow("m", lambda: [(x, (v - 1) * log(v)), (v, 0), (z, (v - 1) / v), (c, 1)],
           of=[x1, t2], start=[(x, x1), (v, 1), (z, 0), (c, 0)], clock=c, at_time=t2,
           where=[v > 0], along=[(x1, [(x, dx), (v, dv), (z, dz)])])
kept = [v - 1 >= 0, 1 - v >= 0, x - x1 >= 0, x1 - x >= 0, z >= 0, -z >= 0]

@theorem
def it_stays():
    return lasts(m.motion, always=[v > 0], never_falls=kept)

@theorem
def at_the_time():
    with given(t2 > 0):
        return joined([it_stays], m.motion, start=m.starts(), first=c - t2 >= 0,
                      once=[c - t2 == 0])

@theorem
def it_gets_there():
    with given(t2 > 0):
        return lasts_for(t2, m.motion, clock=c,
                         box=[(x, x1 - 1, x1 + 1), (v, exact("1/2"), 2), (z, -1, 1)],
                         always=[v > 0], never_falls=kept, at_end=[c - t2 >= 0])

@theorem
def it():
    with given(t > 0):
        return show(m.end(x, by=x1)(p, t) - m.end(dx)(p, t) == 0,
                    using=[ends(m, at=[p, t], first=at_the_time, goes=it_gets_there),
                           m.end(c, by=x1)(p, t) == 0])
"""
"""x' = (v - 1) log(v) for the time t2, with v at 1 all along. z carries 1 / v, which the
derivative of the log needs. Nothing that is so at the end says that v is above zero there."""


def test_a_log_that_has_a_value_only_by_a_derivative_is_written() -> None:
    """The fact of the derivative of x in x1 has log(v) at the end, times that of the moment.
    The second checker gives each atom of that fact a value, as for `ends` and `at_end`, and so
    does the writer: only that gives the log one."""
    assert problems(written(STILL)) == []


def test_a_long_search_is_not_made_for_a_sign_that_was_given() -> None:
    """The root of x^2 + x1 is above zero whatever is so at the end, so no fact of it is tried.
    With them the search for it took 40 seconds."""
    program = FLAT.format(more="1 / sqrt(x**2 + x1) > 0", at="exp(b) / 2")
    program = program.replace("m.rises(), ", "").replace("1 - s == 0, ", "")
    program = program.replace("lasts_for(1,", "lasts_for(2,").replace("x1 + 2)", "x1 + 3)")
    program = program.replace("show(1 - m.end(s)(exp(b) / 2) == 0", "show(m.end(s)(exp(b) / 2) > 0")
    before = process_time()
    assert problems(written(program)) == []
    assert process_time() - before < 10


def test_what_a_cited_theorem_is_given_is_shown_at_the_arguments_where_it_divides() -> None:
    """Only what was so at the end is put in with nothing asked. What `goes` is given is not."""
    given = RISE.replace(
        "def it_gets_there():\n    with given(x1 > 0):",
        "def it_gets_there():\n    with given(x1 > 0), given(1 / x1 <= 5):",
    )
    assert given != RISE
    assert any("what `goes` cites was given it" in one for one in said(given)), said(given)
    assert said(given.replace("with given(a > 0)", "with given(a > 1)")) == []


def test_a_crossing_that_is_not_said_is_refused() -> None:
    [problem, *_] = said(RISE.replace("rise.rises(), ", ""))
    assert "the first moment has to be a crossing" in problem


# --- A `lasts_for` whose box holds a place where a rate has no value. ---


@pytest.fixture(scope="module")
def turned() -> str:
    return json.dumps(written(TURN))


def changed(turned: str, change: Callable[[Data], None]) -> list[str]:
    data = json.loads(turned)
    change(statement(data, "lasts_for"))
    return problems(data)


def test_smooth_takes_a_polynomial_that_lasts_and_not_another(turned: str) -> None:
    """The floor `x^2 + v^2 - x1^2 - v1^2 >= 0` is taken, and not as `>`, nor what does not last."""

    def also(kind: str, of: Data) -> Callable[[Data], None]:
        return lambda told: told["smooth"].append(["given", kind, of, False])

    floor = statement(json.loads(turned), "lasts_for")["start"][1][1]
    assert changed(turned, also(">=", floor)) == []
    for kind, of in ((">", floor), ("==", floor), (">=", [["1", [[0, 1]]]])):
        [problem, *_] = changed(turned, also(kind, of))
        assert problem.endswith("a proof assumes what it may not")


def test_smooth_without_a_proof_says_where_the_rate_may_have_no_value(turned: str) -> None:
    def empty(told: Data) -> None:
        told["smooth"] = []

    assert any(one.endswith(NO_VALUE) for one in changed(turned, empty))


APART = """
x, v, s = unknown("x"), unknown("v"), unknown("s")


@theorem
def it():
    with given(x >= 0, v >= 0, v <= 1):
        rates = [(x, 1 / (4 + x - v)), (v, 0), (s, 1)]
        return lasts_for(exact("1/2"), rates, clock=s, box=[(x, 0, 2), (v, 0, 2)],
                         always=[2 + x - v > 0], using=[4 + x - v > 0], at_end=[x >= 0],
                         never_falls=[x >= 0, v >= 0, 1 - v >= 0, 1 + s - x >= 0])
"""
"""A rate that has a value in all of the box, and claims that last which would show it as well."""


def test_smooth_rests_on_what_lasts_only_where_the_box_is_not_enough(turned: str) -> None:
    """So a proof that the box gives is written as it was before what lasts could be used."""
    for data, used in ((written(APART), False), (json.loads(turned), True)):
        told = statement(data, "lasts_for")
        faces = [[["1", [[x, 1]]]] for x, *_ in told["box"]]
        lasting = [of for _, of in told["start"][1:] if of not in faces]
        taken = [step[2] for step in told["smooth"] if step[0] == "given"]
        assert any(of in lasting for of in taken) is used


HALF = """
x, s = unknown("x"), unknown("s")


@theorem
def it():
    with given(x > 0):
        rates = [(x, -1 / (2 * x)), (s, 1)]
        return lasts_for({time}, rates, clock=s, box=[(x, 0, 1)], always=[x > 0],
                         never_falls=[{floor}], using=[x != 0], at_end=[x >= 0])
"""
"""x' = -1 / (2 x): from x = 1, x^2 = 1 - s, and the motion ends at s = 1."""


def test_a_motion_that_ends_before_the_time_does_not_last_for_it() -> None:
    """It is shown to last for half of the time that it has. The same proofs do not show that it
    lasts for all of it, or for longer."""
    kept = "x**2 + s - 1 >= 0, 1 - s - x**2 >= 0, 1 - x >= 0"
    data = written(HALF.format(time="exact('1/2')", floor=kept))
    assert problems(data) == []
    for time in ("1", "2"):
        longer = json.loads(json.dumps(data))
        statement(longer, "lasts_for")["until"] = [[time, []]]
        assert problems(longer) != []


def smooth_from(step: Data) -> list[str]:
    """What the second checker says of a true `lasts_for`, if `smooth` rests on one claim."""
    kept = "x**2 + s - 1 >= 0, 1 / x - 1 >= 0, 1 - x >= 0"
    data = written(HALF.format(time="exact('1/2')", floor=kept))
    told = statement(data, "lasts_for")
    one = next(n for n, atom in enumerate(told["atoms"]) if "inverse" in atom)
    told["smooth"] = step(told, one)
    return problems(data)


def test_smooth_does_not_take_that_x_is_above_zero_though_it_lasts() -> None:
    """The set where x > 0 is not closed: the motion ends at its edge."""

    def strict(told: Data, one: int) -> Data:
        x = [["1", [[0, 1]]]]
        assert [">", x] in told["start"]
        above = ["sum", ">", x, [["1", [0], []]]]
        return [["given", ">", x, False], above, ["nonzero", x, [["1", []]], 1], ["exists", one, 2]]

    [problem] = smooth_from(strict)
    assert problem.endswith("a proof assumes what it may not")


def test_smooth_does_not_take_a_claim_that_divides_though_it_lasts() -> None:
    """Where 1 / x is at least 1 is not closed either, and that would say that 1 / x has a value."""

    def divides(told: Data, one: int) -> Data:
        [of] = [of for _, of in told["start"] if any([one, 1] in m for _, m in of)]
        return [["given", ">=", of, True]]

    [problem] = smooth_from(divides)
    assert problem.endswith("a proof assumes what it may not")


def test_a_strict_claim_that_lasts_is_read_as_not_below_zero() -> None:
    """`x > 0` lasts up to the end of the motion at x = 0, so it does not keep x from 0."""
    [problem] = said(HALF.format(time=2, floor="1 - x >= 0"))
    assert NO_VALUE in problem


def test_a_claim_that_divides_is_not_taken_for_the_closed_set() -> None:
    """`1 / x - 1 >= 0` holds for 0 < x <= 1, which is not closed, and would give 1 / x a value."""
    [problem] = said(HALF.format(time=2, floor="1 / x - 1 >= 0"))
    assert NO_VALUE in problem


# --- Hostile files, each checked by the checker's folder alone, in a process of its own. ---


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


def chained(depth: int) -> Data:
    """A file whose one definition has the rate c for x, where c is one over 1 plus the one before
    and its square, `depth` times, from x. Its claim is of x' = 1 / x, whose rate this replaced."""
    atoms: list[Data] = [{"name": n} for n in ("a", "x", "s", "x1")]
    atoms += [{"inverse": [["1", [[1, 1]]]]}]
    atoms += [{"follow": [0, n, [[["1", [[0, 1]]]]], None]} for n in (0, 1)]
    before = 1
    for _ in range(depth):
        atoms.append({"inverse": [["1", []], ["1", [[before, 1]]], ["1", [[before, 2]]]]})
        before = len(atoms) - 1
    given = [["-1", []], ["1", [[0, 1]]]]
    claim = [["-1", [[0, 2]]], ["1", [[5, 2]]], ["-2", [[6, 1]]]]
    definition = {
        "name": "rise",
        "unknowns": [1, 2],
        "of": [3],
        "rates": [[["1", [[before, 1]]]], [["1", []]]],
        "start": [[["1", [[3, 1]]]], []],
        "clock": 2,
        "until": [["1", [[2, 1]]], ["-1", [[3, 1]]]],
        "timed": True,
    }
    one = {
        "rule": "numbers",
        "proofs": [[]],
        "given": [[">=", given]],
        "always": [["==", claim]],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [[0, "10"]],
        "atoms": atoms,
        "follows": [definition],
    }
    data = {"format": 2, "theorems": [{"name": "t", "file": "", "shows": [0]}], "statements": [one]}
    return add_normalized_construction(data)


@pytest.mark.parametrize("depth", [16, 17])
def test_a_definition_whose_rate_is_a_long_chain_is_refused_within_its_allowance(
    alone: Path, depth: int
) -> None:
    """Files of 1,615 and 1,668 bytes: the change of each part of the chain has twice the terms of
    the one before, so the rule for a definition works out a change of about 2^16 or 2^17 terms.
    It is refused once it spends 5,000,000 units and 10,000 for each byte (ADR 129). Measured alone:
    1.0 and 1.2 s, 286 and 371 MB, the same as before rates could divide (ADR 134)."""
    problems, _, _ = checked_alone(alone, chained(depth), seconds=6, megabytes=500)
    assert problems == [f"t: {_TOO_MUCH}"]


def test_a_smooth_proof_that_takes_what_lasts_again_and_again_costs_what_its_size_allows(
    alone: Path,
) -> None:
    """A `lasts_for` with 23 claims of what lasts that are polynomials, whose `smooth` takes each
    of them 2,500 times: 57,511 steps in 2.8 MB. Each claim taken is looked for among the 28 that
    it may take, and each comparison is charged (ADR 129), so the work is in proportion to the
    bytes. Measured alone: 0.75 s and 114 MB. Before rates could divide, the same file was refused
    at the same place in 0.5 s, as `smooth` could take none of them (ADR 134)."""
    floors = ", ".join(f"{2 + n} - x >= 0" for n in range(20))
    kept = f"x**2 + s - 1 >= 0, 1 - s - x**2 >= 0, 1 - x >= 0, {floors}"
    data = written(HALF.format(time="exact('1/2')", floor=kept))
    told = statement(data, "lasts_for")
    lasting = [of for kind, of in told["start"][1:] if kind == ">="]
    assert len(lasting) == 23
    told["smooth"] += [["given", ">=", of, False] for of in lasting] * 2500
    assert checked_alone(alone, data, seconds=5, megabytes=200) == ([], 1, 0)
