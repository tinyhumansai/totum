"""Following all motions that start in a box, and the rule that checks it."""

import copy
import gzip
import json
import random
from dataclasses import replace
from fractions import Fraction
from itertools import product
from textwrap import dedent
from types import SimpleNamespace
from typing import Any

import pytest

from totum import (
    ChemError,
    arrival,
    certificates,
    exact,
    sqrt,
    unknown,
)
from totum.certificates import Tube
from totum.checker import Result, check
from totum.gaps import write_with_gaps
from totum.orbits import _FINE, _directions, _Guess, _Motion, _turn
from totum.prover import Claim, _now
from totum.witness import Book

x, v, t, x0 = (unknown(name) for name in ("x", "v", "t", "x0"))
SPRING = [(x, v), (v, -x)]
PI = Fraction("3.14159265358979323846264338327950288419716939937510")
COS_OF_1 = Fraction("0.54030230586813971740093660744297660373231042061792")
HEAD = """
from totum import *
x, v, t, x0 = (unknown(name) for name in ("x", "v", "t", "x0"))
y, u = unknown("y"), unknown("u")
SPRING = [(x, v), (v, -x)]
"""


def ran(claim: str, known: str = "", more: str = "") -> Result:
    inside = f"with given({known}):\n        return {claim}" if known else f"return {claim}"
    program = dedent(HEAD) + dedent(more) + f"\n@theorem\ndef it():\n    {inside}\n"
    return check(program, "orbit.totum.py")


def problem(claim: str, known: str = "") -> str:
    [found] = ran(claim, known).problems
    return found.message


def written(result: Result) -> dict[str, Any]:
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    return data


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def between(claims: list[Claim]) -> tuple[Fraction, Fraction]:
    """The numbers in the two claims that `arrival` gives for one unknown."""
    low, high = (claim.of.top.get((), Fraction(0)) for claim in claims)
    return -low, high


# --- What is shown is so. ---


@pytest.mark.parametrize("rate", ["exp(x)", "log(2 + x)", "1 / (2 + x)"])
def test_reaches_follows_elementary_rates_from_a_box(rate: str) -> None:
    result = ran(
        f'reaches([(x, {rate})], [x >= 0, x <= exact("0.01")], '
        'goal=x > exact("0.02"), within=exact("0.1"), digits=6)',
        "2 + x > 0",
    )
    assert not certificates.check(written(result)).problems


@pytest.mark.parametrize("rate", ["exp(x)", "log(2 + x)"])
def test_replay_rejects_an_understated_elementary_tube_width(rate: str) -> None:
    data = written(
        ran(
            f'reaches([(x, {rate})], [x >= 0, x <= exact("0.01")], '
            'goal=x > exact("0.02"), within=exact("0.1"), digits=6)',
            "2 + x > 0",
        )
    )
    [motion] = data["statements"]
    kind = "exp" if rate.startswith("exp") else "log"
    atom = next(n for n, spec in enumerate(motion["atoms"]) if kind in spec)
    motion["steps"][0]["tubes"][atom][1] = 0
    assert "a tube misses what it is for" in why(data)


@pytest.mark.parametrize("rate", ["-exp(x / x - 1)", "log(x / x) - 1", "0 * (1 / (1 / x)) - 1"])
def test_reaches_keeps_a_reciprocal_domain_after_simplification(rate: str) -> None:
    claim = f"reaches([(x, {rate})], [x == 1], goal=x == {{goal}}, within=2, digits=4)"
    assert ran(claim.format(goal="1 / 2"), "x > 0").ok
    assert "lost track" in problem(claim.format(goal=-1), "x > 0")


def test_finds_when_a_spring_is_back_at_its_middle() -> None:
    found = arrival([*SPRING, (t, 1)], [x == 1, v == 0, t == 0], x == 0, within=2, of=[t, v])
    low, high = between(found[:2])
    assert low < PI / 2 < high
    assert high - low < Fraction(1, 10**15)
    low, high = between(found[2:])
    assert low <= -1 <= high


def test_follows_an_orbit_to_its_far_end() -> None:
    """From x = 1 with speed w, an orbit gets to x = -w^2 / (2 - w^2), by its energy and spin."""
    y, u, w = unknown("y"), unknown("u"), unknown("w")
    _now.given.append(x**2 + y**2 > 0)
    try:
        r = sqrt(x**2 + y**2)
        rates = [(x, u), (y, w), (u, -x / r**3), (w, -y / r**3)]
        start = [x == 1, y == 0, u == 0, w == exact("1.1")]
        found = arrival(rates, start, y == 0, within=6, of=[x, w])
        wide = [*start[:3], w >= exact("1.1"), w <= exact("1.11")]
        all_of_them = arrival(rates, wide, y == 0, within=6, of=[x, u], bends=4)
    finally:
        _now.given.clear()
    low, high = between(found[:2])
    assert low < -Fraction(121, 79) < high
    assert high - low < Fraction(1, 10**10)
    low, high = between(found[2:])
    assert low < -Fraction(79, 110) < high
    # Each start has an end of its own, and little more than those is in the bounds.
    low, high = between(all_of_them[:2])
    ends = [-(w**2) / (2 - w**2) for w in (Fraction("1.11"), Fraction("1.1"))]
    assert ends[0] - Fraction(1, 100) < low < ends[0] < ends[1] < high < ends[1] + Fraction(1, 100)
    low, high = between(all_of_them[2:])
    assert low < 0 < high
    assert high - low < Fraction(1, 100)


def test_a_goal_can_be_about_where_the_motion_began() -> None:
    """A spring is linear, so the place is x0 times the cosine, 0.28366..., for every x0."""
    result = ran(
        "reaches([*SPRING, (t, 1)], start=[x == x0, v == 0, t == 0], within=6, "
        'goal=[t == 5, x > exact("0.28366") * x0, x < exact("0.28367") * x0])',
        "x0 >= 1, x0 <= 2",
    )
    assert result.ok, result.problems
    [theorem] = result.theorems
    assert "taken as fixed, having no rate: x0" in theorem.evidence.assumed
    [(_, [lines])] = certificates.check(written(result)).theorems
    assert "x0 never changes" in lines
    assert lines[-1].startswith("so, at the start or later: ")


def test_a_not_equal_claim_outside_the_box_does_not_reject_it() -> None:
    """`x != 20` only rules out 20, so a box from 0 to 10 still has a start, such as 5."""
    result = ran(
        "reaches(SPRING, start=[x >= 0, x <= 10, x != 20, v == 0], goal=[x <= 10], within=2)"
    )
    assert result.ok, result.problems


def test_a_not_equal_claim_at_the_middle_of_the_box_moves_the_start() -> None:
    """With `x != 3` not counted as a bound, the middle of [2, 4] is 3 and is ruled out.

    A start is then taken from another point of the box, such as 2.5.
    """
    result = ran(
        "reaches(SPRING, start=[x >= 2, x <= 4, x != 3, v == 0], "
        'goal=[x == 0, v < -exact("0.99")], within=2)'
    )
    assert result.ok, result.problems


def test_a_name_with_a_number_does_not_collide_with_one_given_later() -> None:
    """The unknowns are named x, x and x #2, and the proof must not give two of them one name."""
    result = ran(
        "reaches([(x, v), (v, -x), (y, w), (w, -y)], "
        "start=[x == 1, v == 0, y == 1, w == 0], "
        'goal=[x == 0, v < -exact("0.99")], within=2)',
        more='y, w = unknown("x"), unknown("x #2")',
    )
    assert not certificates.check(written(result)).problems


def test_units_are_kept() -> None:
    result = ran(
        'reaches([(h, w), (w, -g)], start=[h == quantity("20 m"), w == 0 * w], '
        'goal=[h == 0 * h, w < quantity("-19.7 m/s")], within=quantity("3 s"))',
        more="""
        h, w = unknown("h", "m"), unknown("w", "m/s")
        g = quantity("9.8 m s^-2")
        """,
    )
    assert result.ok, result.problems


JOINED = """
RATES = [*SPRING, (t, 1)]

@theorem
def gets_there():
    start = [x >= 1, x <= 2, v == 0, t == 0]
    return reaches(RATES, start=start, goal=[t == 1, x > exact("0.5")], within=2)

@theorem
def it_stays_outside_the_circle():
    return lasts(RATES, always=[], never_falls=[x**2 + v**2 >= 1])

@theorem
def so_it_does():
    return joined(
        [it_stays_outside_the_circle, gets_there], RATES, start=[x == FROM, v == 0, t == 0],
        always=[x**2 + v**2 >= 1], once=[x > exact("0.5")],
    )
"""


def test_others_can_build_on_it() -> None:
    result = check(dedent(HEAD) + JOINED.replace("FROM", "1"), "joined.totum.py")
    report = certificates.check(written(result))
    assert not report.problems
    # The joined theorem itself is checked, and its goal is reached, not only the two it joins.
    [(_, [lines])] = [one for one in report.theorems if one[0] == "so_it_does"]
    assert "so, at the start or later: t - 1 == 0 and x - 1/2 > 0" in lines
    assert "so, from that moment on: x**2 + v**2 - 1 >= 0" in lines


def test_it_is_only_of_use_for_what_starts_in_its_box() -> None:
    result = check(dedent(HEAD) + JOINED.replace("FROM", "3"), "joined.totum.py")
    [found] = result.problems
    assert "'gets_there' does not fit here: cannot show '2 - x >= 0'" in found.message


# --- What is not so is refused. ---


@pytest.mark.parametrize(
    ("claim", "message"),
    [
        ("reaches(SPRING, [x == 1, v == 0], x > 2, within=3)", "the goal was not met"),
        ("reaches(SPRING, [x == 1, v == 0], [x == 0, v > 0], within=3)", "the rest was not shown"),
        ("reaches(SPRING, [x == 1, v == 0], x == 2, within=3)", "did not surely come true"),
        # x = 1 / (1 - t) has no value from t = 1 on.
        ("reaches([(x, x**2), (t, 1)], [x == 1, t == 0], t == 2, within=3)", "lost track"),
        # x may stay at 0 for ever, or leave at any time.
        ("reaches([(x, sqrt(x**2))], [x == 0], x > 1, within=3)", "may have no value at the start"),
        ("reaches(SPRING, [x == 1], x < 0, within=3)", "which numbers v starts"),
        ("reaches(SPRING, [x == 1, x == 2, v == 0], x < 0, within=3)", "no state was found"),
        ("reaches(SPRING, [x == 1, v == 0], [x == 0, v == -1], within=3)", "only one claim"),
        ("reaches(SPRING, [x == 1, v == 0], x != 1, within=3)", "a goal takes claims with"),
        ("reaches(SPRING, [x == 1, v == 0], [], within=3)", "say what is reached"),
        ("reaches([], [x == 1], x < 0, within=3)", "nothing moves"),
        ("reaches(SPRING, [x == 1, v == 0], x < 0, within=-1)", "an exact time above zero"),
        ('reaches(SPRING, [x == 1, v == 0], x < 0, within=quantity("1 s"))', "another unit"),
        ("reaches(SPRING, [x == 1, v == 0], x < 0, within=2, digits=0)", "`digits` is"),
        ("reaches(SPRING, [x == 1, v == 0], x < 0, within=2, bends=0)", "`bends` is"),
        ("reaches(SPRING, [x == 1, v == 0], x < 0, within=2, steps=0)", "`steps` is"),
        ("reaches(SPRING, [x == 1, v == 0], x < 0, within=2, steps=100001)", "from 1 to 100000"),
        ("arrival(SPRING, [x == 1, v == 0], x < 0, within=2, steps='many')", "`steps` is"),
        ("arrival(SPRING, [x == 1, v == 0], x < 0, within=2, of=['x'])", "`of` takes formulas"),
    ],
)
def test_says_what_is_wrong(claim: str, message: str) -> None:
    assert message in problem(claim)


def test_streams_motion_steps_and_still_refuses_a_forgery(tmp_path: Any) -> None:
    data = written(ran("reaches([(t, 1)], start=[t == 0], goal=t == 1, within=2)"))
    path = tmp_path / "motion.json"
    path.write_text(json.dumps(data), encoding="utf-8")

    assert certificates.check_file(path) == certificates.check(data)
    compressed = tmp_path / "motion.json.gz"
    compressed.write_bytes(gzip.compress(path.read_bytes()))
    assert certificates.check_file(compressed) == certificates.check(data)

    data["statements"][0]["steps"][0]["time"] = "0"
    path.write_text(json.dumps(data), encoding="utf-8")
    assert certificates.check_file(path).problems

    data = written(ran("reaches([(t, 1)], start=[t == 0], goal=t == 1, within=2)"))
    data["unread"] = True
    path.write_text(json.dumps(data), encoding="utf-8")
    assert "field that is not read" in certificates.check_file(path).problems[0]

    source = json.dumps(data).replace('"format": 1', '"format": 1, "format": 1', 1)
    path.write_text(source, encoding="utf-8")
    assert "key repeated" in certificates.check_file(path).problems[0]


def test_says_that_it_went_past_the_moment_that_was_asked_for() -> None:
    claim = "reaches([(x, x**2), (t, 1)], [x == 1, t == 0], [2 * t == 1, x > 3], within=3)"
    assert "The equality came true before" in problem(claim)


def test_says_when_a_tube_is_too_wide_to_show_the_moment() -> None:
    """With too few digits the tube holds 0 from some time on. It only said to raise `within`."""
    claim = "reaches([(x, x)], [x == 1], x == 10**8, within=30, digits={})"
    found = problem(claim.format(1))
    assert "may have come true after 18.023 of the time in `rates`" in found
    assert "ask for more digits, begin in a smaller box, or raise `within`" in found
    assert ran(claim.format(3)).ok


def test_says_so_when_a_box_is_too_wide_for_all_to_pass_in_one_step() -> None:
    """At speeds from 1 to 3, the first is at 10 after 3.3 units of time, and the last after 10."""
    found = problem("reaches([(x, u)], [x == 0], x == 10, within=20)", "u >= 1, u <= 3")
    assert "may have come true after 2.812 of the time in `rates`" in found
    assert ran("reaches([(x, u)], [x == 0], x == 10, within=20)", "u >= 1, u <= exact('1.1')").ok


def test_what_begins_at_the_goal_and_never_comes_back_is_not_said_to_be_near_it() -> None:
    assert "did not surely come true within the time" in problem(
        "reaches(SPRING, [x == 1, v == 0], v == 0, within=3)"
    )


def test_does_not_follow_through_a_collision() -> None:
    """Something let go falls onto a sun in the time 1.11, and has no place after that."""
    claim = "reaches([(x, v), (v, -1 / x**2), (t, 1)], [x == 1, v == 0, t == 0], t == 2, within=3)"
    said = problem(claim, "x > 0")
    assert "lost track of the motions after 1.1" in said
    assert "the steps had to be more than 65536 times shorter" in said
    assert "such as a collision" in said


# --- Two that pass close by. ---

PAIR = """
x1, y1, x2, y2, a1, b1, a2, b2 = (unknown(n) for n in "x1 y1 x2 y2 a1 b1 a2 b2".split())
near = sqrt((x1 - x2) ** 2 + (y1 - y2) ** 2)

def pair(at, side):
    \"\"\"Two bodies of mass 1, let go 1 apart, one with a small speed to the side.\"\"\"
    pull, push = (x2 - x1) / near**3, (y2 - y1) / near**3
    places = [(x1, a1), (y1, b1), (x2, a2), (y2, b2)]
    start = [x1 == at, y1 == at, x2 == at + 1, y2 == at, a1 == 0, b1 == 0, a2 == 0, b2 == side]
    return [*places, (a1, pull), (b1, push), (a2, -pull), (b2, -push), (t, 1)], [*start, t == 0]
"""


@pytest.mark.parametrize(
    ("at", "side", "soon", "late"),
    [(10, "0.2", "1.594", "1.595"), (1000, "0.2", "1.594", "1.595"), (10, "0.1", "1.576", "1.577")],
)
def test_follows_two_bodies_through_a_close_pass(at: int, side: str, soon: str, late: str) -> None:
    """They pass 0.0101 apart, or 0.0025, at places of 10 or 1000, and are then back.

    By Kepler, which nothing here uses, they go round an ellipse half as long as a = 2 / (4 - s^2)
    in the time 2 pi sqrt(a^3 / 2), which is 1.59466 for s = 0.2 and 1.57671 for s = 0.1.
    """
    result = ran(
        f"reaches(*pair({at}, exact('{side}')), [y1 == y2, x2 - x1 > exact('0.9999'), "
        f"t > exact('{soon}'), t < exact('{late}')], within=2, bends=1)",
        "(x1 - x2) ** 2 + (y1 - y2) ** 2 > 0",
        PAIR,
    )
    assert result.ok, result.problems


@pytest.fixture(scope="module")
def passed() -> dict[str, Any]:
    """Two bodies for a short while, with the gaps between them in the certificate."""
    result = ran(
        "reaches(*pair(10, 1), [t == exact('0.1')], within=1, bends=1)",
        "(x1 - x2) ** 2 + (y1 - y2) ** 2 > 0",
        PAIR,
    )
    data = written(result)
    assert len(data["statements"][0]["gaps"]["each"]) == 4  # Two of places, and two of speeds.
    assert not certificates.check(data).problems
    return data


def test_the_checker_puts_each_gap_back(passed: dict[str, Any]) -> None:
    """A gap is a guess of the search, so each formula with one has to be the one it stands for."""

    def changed(act: Any) -> str:
        data = copy.deepcopy(passed)
        act(data["statements"][0]["gaps"], data["statements"][0]["atoms"])
        return why(data)

    wrong = "a gap does not stand for what it is"
    root = next(n for n, a in enumerate(passed["statements"][0]["atoms"]) if "root" in a)
    moved = next(n for n, a in enumerate(passed["statements"][0]["gaps"]["rates"]) if len(a) == 1)
    for at in range(4):
        assert wrong in changed(lambda g, _, at=at: g["each"][at][0].__setitem__(0, "2"))
    assert wrong in changed(lambda g, _: g["each"][0].append(["1", []]))
    assert wrong in changed(lambda g, _: g["rates"][moved][0].__setitem__(0, "3"))
    assert wrong in changed(lambda g, _: g["of"][root].pop())
    assert wrong in changed(lambda g, _: g["rates"].__setitem__(moved, []))
    assert "each atom needs a formula" in changed(lambda g, _: g["of"].pop())
    assert "before it is defined" in changed(lambda g, _: g["each"].pop())
    assert "a gap is of unknowns only" in changed(
        lambda g, _: g["each"].append([["1", [[root, 1]]]])
    )


def test_a_gap_may_not_be_used_before_its_unknowns_are_known() -> None:
    """A root over a gap waits for both unknowns of it, and not only for those in its formula."""
    close = certificates._Gaps([{((0, 1),): Fraction(1), ((1, 1),): Fraction(-1)}], [], [{}] * 2)
    close = replace(close, of=[{}, {}, {((3, 2),): Fraction(1), ((0, 1),): Fraction(1)}])
    assert close.made_of(2) == {0, 1}


def test_finds_gaps_where_they_make_a_formula_shorter() -> None:
    def term(number: int, *atoms: int) -> dict[Any, Fraction]:
        return {tuple((a, atoms.count(a)) for a in sorted(set(atoms))): Fraction(number)}

    # With atoms 0 and 1 as x and y, 2 and 3 as their speeds, and 4 as one over a root.
    square = term(1, 0, 0) | term(-2, 0, 1) | term(1, 1, 1)
    both = term(1, 0, 2) | term(-1, 0, 3) | term(-1, 1, 2) | term(1, 1, 3)
    pull = term(1, 0, 4, 4, 4) | term(-1, 1, 4, 4, 4)
    to_a_sun = term(1, 0, 0) | term(-6, 0) | term(9)
    plain = term(1, 0, 0) | term(1, 1, 1)
    gaps, made = write_with_gaps(5, range(4), [square, both, pull, to_a_sun, plain])
    assert [len(one) for one in made] == [1, 1, 1, 1, 2]
    assert made[4] == plain
    back = {5 + n: gap for n, gap in enumerate(gaps)}
    for one, was in zip(made, [square, both, pull, to_a_sun, plain], strict=True):
        assert certificates._put_atoms(one, back, keep=True) == was


def test_gaps_never_change_a_formula() -> None:
    chance = random.Random(5)
    for _ in range(300):
        formulas = []
        for _ in range(3):
            one: dict[Any, Fraction] = {}
            for _ in range(chance.randint(0, 7)):
                atoms = chance.sample(range(5), chance.randint(0, 3))
                monomial = tuple((atom, chance.randint(1, 3)) for atom in sorted(atoms))
                one[monomial] = Fraction(chance.choice([-3, -2, -1, 1, 2, 5]), chance.randint(1, 3))
            formulas.append(one)
        gaps, made = write_with_gaps(5, range(4), formulas)
        back = {5 + n: gap for n, gap in enumerate(gaps)}
        assert [certificates._put_atoms(one, back, keep=True) for one in made] == formulas
        assert all(len(new) <= len(old) for new, old in zip(made, formulas, strict=True))


def test_the_box_of_the_errors_is_no_wider_than_it_has_to_be() -> None:
    """Near a close pass, most errors point nearly one way, and one that does not is short.

    The second longest is nearly along the first, so little of it is left. The third would reach a
    thousand times as far along that little, and the box would be that much too wide.
    """
    columns = [[10**9, 0, 0], [9 * 10**8, 1000, 0], [0, 10**6, 10**6]]
    along = _directions([[n * _FINE for n in column] for column in columns], 3)
    reach = [
        sum(abs(sum(q * n for q, n in zip(row, column, strict=True))) for column in columns)
        for row in along
    ]
    assert all(
        far < most * _FINE for far, most in zip(reach, (2 * 10**9, 2 * 10**6, 10**3), strict=True)
    )
    for n, row in enumerate(along):
        for other in along[:n]:
            assert abs(sum(a * b for a, b in zip(row, other, strict=True))) < _FINE * 2**10


# --- For how long. ---

STIFF = "[(x, v), (v, -2 * x**3), (t, 1)], [x == 1, v == 0, t == 0]"
DECAY = "[(x, -x), (t, 1)], [x == 1, t == 0]"


def test_follows_for_more_than_two_thousand_steps() -> None:
    """It once stopped after 2000 steps, whatever the motion, and said that it had lost track."""
    result = ran(f"reaches({DECAY}, [t == 1500, x < exact('0.01')], within=1501, digits=1)")
    data = written(result)
    assert len(data["statements"][0]["steps"]) > 2000
    assert not certificates.check(data).problems


def test_says_that_it_ran_out_of_steps_and_how_many_it_needs() -> None:
    found = problem(f"reaches({STIFF}, t == 20, within=21, steps=50)")
    assert found.startswith("ran out of steps after 8.") and "lost track" not in found
    assert "50 steps were taken" in found
    assert "all of `within` takes about 130 steps: ask for more with `steps=130`" in found
    assert ran(f"reaches({STIFF}, t == 20, within=21, steps=130)").ok


def test_a_step_that_meets_the_goal_is_not_one_too_many() -> None:
    claim = "reaches(SPRING, [x == 1, v == 0], x < 0, within=2, steps={})"
    steps = len(written(ran(claim.format(10000)))["statements"][0]["steps"])
    assert ran(claim.format(steps)).ok
    assert "ran out of steps" in problem(claim.format(steps - 1))


def test_more_steps_than_can_be_asked_for_says_to_look_for_a_shorter_time() -> None:
    found = problem(f"reaches({STIFF}, t == 20, within=10**6, steps=50)")
    assert "steps, which is more than the 100000 that `steps` can be: lower `within`" in found


def test_says_what_was_missed_when_it_runs_out_of_steps() -> None:
    claim = f"reaches({STIFF}, [t == 2, x > 5], within=21, steps=50)"
    assert "The equality came true before" in problem(claim)


def test_arrival_takes_steps_too() -> None:
    with pytest.raises(ChemError, match="ran out of steps"):
        arrival([*SPRING, (t, 1)], [x == 1, v == 0, t == 0], t == 20, within=21, steps=5)


def test_a_long_time_to_look_does_not_make_the_first_steps_too_short() -> None:
    """A step had to be longer than `within` / 65536, so a goal close by was lost at once."""
    for within in (2, 10**6):
        found = arrival([*SPRING, (t, 1)], [x == 1, v == 0, t == 0], t == 1, within=within, of=[x])
        low, high = between(found)
        assert low < COS_OF_1 < high
        assert high - low < Fraction(1, 10**12)


def test_a_last_step_that_ends_with_the_time_is_not_a_lost_motion(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The time may end just after a step. What is left is short, but not as before a collision."""
    monkeypatch.setattr("totum.orbits._short", lambda _: Fraction(1, 8))  # Each step tries that.
    within = 1 + Fraction(1, 10**9)
    with pytest.raises(ChemError, match="did not surely come true within the time"):
        arrival(SPRING, [x == 1, v == 0], x == 5, within=within)


def test_steps_that_get_shorter_without_an_end_are_still_lost() -> None:
    """x = 1 / (1 - t) has no value from t = 1 on, however long one looks."""
    claim = "reaches([(x, x**2), (t, 1)], [x == 1, t == 0], t == 2, within={}, steps=100000)"
    for within in ("3", "10**6"):
        assert "lost track of the motions after 1 of the time" in problem(claim.format(within))


# --- What is rounded when the box of the errors is turned. ---


def test_errors_do_not_grow_with_the_number_of_steps() -> None:
    """The box of the errors was made a thousandth wider at each step, whatever the motion did."""

    def known(until: int) -> Fraction:
        clock = arrival([(x, -x), (t, 1)], [x == 1, t == 0], t > until, within=until + 1, of=[t])
        low, high = between(clock)
        return high - low

    after_few, after_many = known(250), known(3000)  # About 350 steps, and about 4150.
    assert after_many < Fraction(1, 10**15)
    assert after_many <= 2 * after_few


def test_a_clock_is_still_known_after_thousands_of_steps() -> None:
    """After 5500 steps its tube was wider than a step, so no step could show when it was time."""
    result = ran(f"reaches({DECAY}, t == 5000, within=5001, digits=1)")
    data = written(result)
    assert len(data["statements"][0]["steps"]) > 6000
    assert not certificates.check(data).problems


def test_a_spring_is_known_better_after_many_turns() -> None:
    found = arrival([*SPRING, (t, 1)], [x == 1, v == 0, t == 0], t == 1500, within=1501, of=[x])
    low, high = between(found)
    assert high - low < Fraction(3, 10**7)  # It was 0.0000009, and is 0.0000002.


@pytest.mark.parametrize("start", ["1", "-1"])
def test_an_error_too_wide_for_the_box_is_kept_outside_it(start: str) -> None:
    """From 10**32 on, the error is more than the whole numbers of the box can say, with 12 digits.

    They were 0 then, while the error stayed in the box as well, so the tube held it twice.
    """
    sign = "<" if start == "-1" else ">"
    data = written(ran(f"reaches([(x, x)], [x == {start}], x {sign} {start} * 10**37, within=200)"))
    assert not certificates.check(data).problems


def test_the_checker_accepts_how_any_tubes_are_turned() -> None:
    """Gaps and scales of any size, also gaps too wide for the box: the widths are wide enough."""
    chance = random.Random(7)

    def some(bits: int) -> int:
        return chance.getrandbits(chance.randint(0, bits)) * chance.choice([-1, 1])

    for _ in range(2000):
        size, many, bits = chance.randint(1, 4), chance.randint(0, 2), chance.choice([29, 73, 121])
        rates = dict.fromkeys(range(size), x)
        motion = _Motion(rates, [], [], Fraction(1), 12, 3, 100)
        guess = _Guess(
            motion,
            [("unknown", {})] * size,
            [],
            [],
            [],
            [],
            many,
            bits,
            moving=frozenset(rates),
        )
        places = [
            tuple(int(n == at) for n in range(1 + many + size)) for at in range(1 + many + size)
        ]
        old = [
            Tube(
                {guess.nothing: some(bits + 10)} | {p: some(2 * bits + 4) for p in places[1:]},
                abs(some(2 * bits + 4)),
                guess.one,
            )
            for _ in range(size)
        ]
        turned = _turn(guess, old, [max(1, abs(some(bits + 20))) for _ in range(size)])
        assert turned is not None
        new, back, _ = turned
        statement: Any = SimpleNamespace(
            rates=rates, atoms=[SimpleNamespace(kind="unknown")] * size
        )
        close = certificates._Gaps([], [], [{}] * size)
        certificates._turned(statement, old, new, back, close, guess.most)  # Or it raises.


def test_says_when_an_error_left_the_box_and_what_keeps_it_in() -> None:
    claim = "reaches([(x, x)], [x == 1], x > 10**38, within=200{})"
    found = problem(claim.format(""))
    assert "From 73.904 on, an error was too wide for the box of the errors" in found
    assert found.endswith(
        "More digits keep it in for longer, and so does a start in a smaller box."
    )
    assert ran(claim.format(", digits=14")).ok


def test_a_tube_that_is_lost_at_once_is_only_said_to_be_lost() -> None:
    """Its errors pass every size on the way, also the one that the box of the errors can hold."""
    found = problem("reaches([(x, u * x)], [x == 1], x == 10, within=20)", "u >= 1, u <= 3")
    assert found.startswith("lost track of the motions after 10.324")
    assert found.endswith("keep the tube narrow, but do not help at a collision.")


def test_what_is_beside_an_error_too_wide_for_the_box_keeps_its_box() -> None:
    """A spring turns, so its errors need the box, also when another number has left it."""
    rates = "[(x, x), (y, u), (u, -y)], [x == 1, y == 1, u == 0]"
    data = written(ran(f"reaches({rates}, [x > 10**39, y < 2, y > -2], within=200)"))
    assert not certificates.check(data).problems
    turns = [step["turned"] for step in data["statements"][0]["steps"] if "turned" in step]
    left = [back for back in turns if not all(map(any, zip(*back, strict=True)))]
    assert left and all(any(map(any, back)) for back in left)


def test_an_unknown_that_is_only_in_the_rates_needs_numbers_too() -> None:
    claim = "reaches([(x, u)], [x == 0], x > 1, within=3)"
    assert "which numbers u starts" in problem(claim)
    assert ran(claim, "u >= 1, u <= 2").ok


def test_what_it_shows_is_not_an_assumption_of_others() -> None:
    with pytest.raises(ChemError, match="inside a theorem"):
        from totum import reaches

        reaches(SPRING, [x == 1, v == 0], x < 0, within=2)


# --- The checker. ---


def test_a_product_of_tubes_holds_each_product() -> None:
    chance, one = random.Random(1), 1000
    places = [Fraction(n, 3) for n in range(-3, 4)]

    def some() -> Tube:
        every = product(range(3), range(3), range(2))
        terms: dict[tuple[int, ...], int] = {(0, 0, 0): 5}
        terms |= {p: chance.randint(-2000, 2000) for p in every if chance.random() < 0.4}
        return Tube(terms, chance.randint(0, 50), one)

    def at(tube: Tube, where: tuple[Fraction, ...]) -> Fraction:
        total = Fraction(0)
        for powers, number in tube.terms.items():
            for base, power in zip(where, powers, strict=True):
                number = number * base**power  # type: ignore[assignment]
            total += number
        return total

    for _ in range(40):
        a, b = some(), some()
        whole, time = a.times(b, (2, 2, 1)), Tube({(0, 0, 0): 500, (0, 1, 0): 300}, 20, one)
        moved = a.when(time, (2, 2, 1))
        for s, e in product(places, places):
            for moment in (Fraction(0), Fraction(1, 2), Fraction(1)):
                where = (moment, s, e)
                for one_side, other in product((-1, 1), repeat=2):
                    exactly = (at(a, where) + one_side * a.off) * (at(b, where) + other * b.off)
                    assert abs(exactly / one - at(whole, where)) <= whole.off
                assert whole.least() <= at(whole, where) - whole.off
            for more in (-20, 0, 20):
                then = (at(time, (Fraction(0), s, e)) + more) / one
                for side in (-1, 1):
                    exactly = at(a, (then, s, e)) + side * a.off
                    assert abs(exactly - at(moved, (Fraction(0), s, e))) <= moved.off


@pytest.fixture(scope="module")
def followed() -> dict[str, Any]:
    """A nonlinear motion that starts in a box, in several steps, up to an equality."""
    result = ran(
        "reaches([(x, v), (v, -x - x**3), (t, 1)], [x >= 1, x <= exact('1.01'), v == 0, t == 0], "
        "[x == 0, v < -1], within=3)"
    )
    data = written(result)
    assert len(data["statements"][0]["steps"]) > 3
    assert not certificates.check(data).problems
    return data


def test_each_part_of_the_steps_is_needed(followed: dict[str, Any]) -> None:
    def changed(act: Any) -> str:
        data = copy.deepcopy(followed)
        act(data["statements"][0])
        return why(data)

    last = len(followed["statements"][0]["steps"]) - 1
    assert "begin where one ended" in changed(lambda s: s["steps"][2].pop("turned"))
    assert "an error is more than 1" in changed(lambda s: s["steps"].pop(1))
    assert "there are no steps" in changed(lambda s: s["steps"].clear())
    assert "needs a time" in changed(lambda s: s.pop("when"))
    assert "may not be crossed" in changed(lambda s: s["steps"].pop(last))
    assert "may leave its tube" in changed(lambda s: s["steps"][1].update(grow=[1] * 3))
    assert "a step takes no time" in changed(lambda s: s["steps"][1].update(time="0"))
    assert "may leave its tube" in changed(lambda s: s["steps"][1].update(time="1/100"))
    assert "it needs a goal" in changed(lambda s: s.update(goal=[]))
    assert "it needs a goal" in changed(lambda s: s.update(throughout=[[">", [["1", [[0, 1]]]]]]))
    assert "not fixed" in changed(lambda s: s["rates"].pop())
    assert "not given" in changed(lambda s: s.update(bits=-1))
    assert "not given" in changed(lambda s: s.update(bits=70.5))

    def another_start(s: Any) -> None:
        s["start"][1][1][0][0] = "1.02"  # x <= 1.01 becomes x <= 1.02, in some order of terms.
        s["start"][1] = [">=", [["1.02", []], ["-1", [[0, 1]]]]]

    assert "does not hold all of the start" in changed(another_start)


def test_numbers_that_are_changed_at_random_are_refused(followed: dict[str, Any]) -> None:
    """Each tube is as narrow as it can be told, so a change of a thousandth is always too much."""
    chance = random.Random(2)
    for _ in range(40):
        data = copy.deepcopy(followed)
        step = chance.choice(data["statements"][0]["steps"])
        terms, _ = step["tubes"][chance.randrange(2)]
        large = [term for term in terms if abs(term[1]) > 2**60]
        term = chance.choice(large)
        term[1] += term[1] // 1000
        assert why(data)


def test_what_a_root_is_of_may_not_get_to_zero() -> None:
    """With x' = 2 sqrt(x), the root r seems to have the rate 1. But x may stay at 0 instead."""
    x_squared = {"root": [["1", [[0, 1]]]]}
    statement: dict[str, Any] = {
        "rule": "reaches",
        "atoms": [{"name": "x"}, x_squared],
        "rates": [[0, [["2", [[1, 1]]]]]],
        "fixed": [],
        "start": [["==", [["1", [[0, 1]]]]]],
        "goal": [[">", [["1", [[0, 1]]]]]],
        "many": 0,
        "most": [2, 1, 0],
        "bits": 20,
        "steps": [
            {"time": "1", "grow": [9, 9], "tubes": [[[[[2], 2**20]], 0], [[[[1], 2**20]], 0]]}
        ],
    }
    theorems = [{"name": "it", "file": "", "shows": [0]}]
    data = {"format": 1, "theorems": theorems, "statements": [statement]}
    assert "needs one over that root" in why(data)
    statement["atoms"].append({"inverse": [["1", [[1, 1]]]]})
    statement["steps"][0]["tubes"].append([[[[0], 2**20]], 0])
    statement["steps"][0]["grow"].append(9)
    assert "a root may be of a number below zero" in why(data)
