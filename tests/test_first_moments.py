"""The first moment of something, among moments one after another (ADR 130): that it comes, what
is so up to it, what its formula may name, that a number which only a moment names is spoken of,
and the lists of theorems of a part with one moment.

Each example is proved, and checked again by the second checker, with the words that it prints.
Each break that the design lists is a refusal here, by the prover and by the second checker, which
is given a file that was written and then changed. The programs and helpers of the chains are
those of `test_moments_one_after_another.py`.
"""

import copy
from fractions import Fraction
from typing import Any

import pytest
from test_defined_numbers_in_claims import PUT_IN
from test_moments_one_after_another import (
    CLOCK,
    FLOOR,
    WARM,
    Data,
    atom,
    forged,
    markers,
    number_of,
    poly,
    problem,
    ran,
    said,
    written,
)

from totum import certificates
from totum.certificates.statements import Moment, Statement

# The examples are proved once, in one process, for all the tests that change them.
pytestmark = pytest.mark.xdist_group("moments_one_after_another")


# A ball thrown up from h > 0: it gets to the top, and then it lands, and each moment comes. A hit
# that waits for each shows that it comes: the top, and a speed past that of the landing.
TOP = """
y, v = unknown("y"), unknown("v")
u, h, s = unknown("u", above=0), unknown("h", above=0), unknown("s", above=0)
falls = [(y, v), (v, -1)]


@theorem
def it_keeps_its_energy():
    return lasts(
        falls,
        always=[],
        never_falls=[u**2 + 2 * h - v**2 - 2 * y >= 0, v**2 + 2 * y - u**2 - 2 * h >= 0],
    )


@theorem
def it_gets_to_the_top():
    return hits(-v, falls, rising_by=1)


@theorem
def it_gets_below_the_floor():
    return hits(-v - s - 1, falls, rising_by=1)


@theorem
def it_falls_on():
    return lasts(falls, always=[], never_falls=[-v - s >= 0])


@theorem
def it_lands():
    with given(s**2 == u**2 + 2 * h):
        return joined(
            [[it_keeps_its_energy], [], [it_falls_on]],
            falls,
            once=[v == 0],
            start=[y == h, v == u],
            first=-v >= 0,
            comes=it_gets_to_the_top,
            then=[
                moment(
                    once=[v + s == 0], first=-y >= 0, after=True, comes=it_gets_below_the_floor
                )
            ],
            always=[v + s <= 0],
            example=[y == 4, v == 1, u == 1, h == 4, s == 3],
        )
"""


@pytest.fixture(scope="module")
def top() -> Data:
    return written(TOP)


# --- That a moment comes. ---


def comes_links(statement: Data) -> list[Data]:
    """The links marked `comes`, in order."""
    return [one for one in statement["links"] if one.get("comes") is True]


def test_a_ball_thrown_up_gets_to_the_top_and_lands(top: Data) -> None:
    """Each moment comes, unless the motion ends first: a hit that waits shows it."""
    assert said(top)["it_lands"][-3:] == [
        "so, the first moment, at the start or later, at which -v >= 0 comes, unless the motion "
        "ends first, and at it: v == 0",
        "then, the first moment after that one at which -y >= 0 comes, unless the motion ends "
        "first, and at it: v + s == 0",
        "so, from that moment on: -v - s >= 0",
    ]
    [*_, landing] = ran(TOP).theorems
    assert landing.evidence.assumed[-2:] == [
        "the motion goes on until: '- v >= 0'",
        "the motion goes on until: '- y >= 0'",
    ]


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ("comes=True,", _COMES := "in `joined`, `comes` takes the theorem that waits for a moment"),
        ("comes=3,", "`comes` takes a theorem by name, without calling it, and not 3"),
        ("comes=it_gets_to_the_top, after=False,", ""),
    ],
)
def test_the_prover_asks_what_shows_that_a_moment_comes(change: str, message: str) -> None:
    program = TOP.replace("comes=it_gets_to_the_top,", change)
    if not message:
        assert ran(program).ok
    else:
        assert problem(program).startswith(message)


def test_the_prover_asks_for_a_theorem_that_waits_for_a_moment_that_comes() -> None:
    """In `joined`, the theorem that `comes` names is the one that shows it: it has to wait, and no
    other theorem of its stretch may."""
    program = TOP.replace("comes=it_gets_below_the_floor", "comes=it_keeps_its_energy")
    assert problem(program).endswith(
        "theorem 'it_keeps_its_energy' does not wait: the link that shows that the moment comes "
        "waits for a later moment"
    )
    other = "waits for a later moment, and with `first` none may but the one that shows that the "
    for theorems in ("[[it_keeps_its_energy, it_gets_below_the_floor]", "[[it_gets_to_the_top]"):
        program = TOP.replace("[[it_keeps_its_energy]", theorems)
        assert f"{other}moment comes" in problem(program)
    program = TOP.replace("[[it_keeps_its_energy]", "[[it_keeps_its_energy, it_gets_to_the_top]")
    program = program.replace("comes=it_gets_to_the_top,", "comes=it_keeps_its_energy,")
    assert problem(program).endswith(
        "theorem 'it_gets_to_the_top' waits for a later moment, and with `first` none may but the "
        "one that shows that the moment comes"
    )


@pytest.mark.parametrize(
    ("part", "message"),
    [
        ("first=-v >= 0, comes=it_gets_to_the_top", "in `says`, `comes` is True or False"),
        ("first=-v >= 0, comes=1", "in `says`, `comes` is True or False, and not 1"),
        ("first=-v == 0, comes=True", "the first moment at which '- v == 0' that comes"),
        ("comes=True", "`comes` is for the first moment of something"),
    ],
)
def test_the_prover_asks_what_a_part_that_comes_is(part: str, message: str) -> None:
    assert problem(TOP + f"\nsays(once=[v == 0], {part})\n").startswith(message)


WAY = (
    TOP
    + """
lands = ending(
    "it lands",
    says(
        once=[v == 0],
        first=-v >= 0,
        comes=True,
        then=[moment(once=[v + s == 0], first=-y >= 0, after=True, comes=True)],
    ),
)


@theorem
def it_goes_and_lands():
    with given(s**2 == u**2 + 2 * h):
        return goes(
            falls,
            [y == h, v == u],
            [lands],
            by=answers(
                lands,
                [[it_keeps_its_energy, it_gets_to_the_top], [it_gets_below_the_floor], []],
            ),
            example=[y == 4, v == 1, u == 1, h == 4, s == 3],
        )
"""
)


def test_a_way_comes_by_the_theorem_of_its_stretch_that_waits() -> None:
    program = WAY
    assert said(written(program))["it_goes_and_lands"][-3:] == [
        "the way 'it lands' says that all of this is so",
        "the first moment, at the start or later, at which -v >= 0 comes, unless the motion ends "
        "first, and at it: v == 0",
        "then, the first moment after that one at which -y >= 0 comes, unless the motion ends "
        "first, and at it: v + s == 0",
    ]


def test_a_way_that_comes_needs_a_theorem_of_its_stretch_that_waits() -> None:
    program = WAY.replace("[[it_keeps_its_energy, it_gets_to_the_top]", "[[it_keeps_its_energy]")
    assert problem(program).endswith(
        "moment 1 comes, so one theorem of its stretch waits for a moment at which '- v >= 0' is so"
    )


def test_the_second_checker_asks_what_shows_that_a_moment_comes(top: Data) -> None:
    def twice(one: Data, _: Data) -> None:
        first = one["links"].index(comes_links(one)[0])
        one["links"].insert(first, copy.deepcopy(one["links"][first]))

    def where_it_does_not(one: Data, _: Data) -> None:
        del one["moments"][0]["comes"]

    def that_does_not_wait(one: Data, _: Data) -> None:
        one["links"][0]["comes"] = True

    def also_held(one: Data, _: Data) -> None:
        comes_links(one)[0]["first"] = True

    def false(one: Data, _: Data) -> None:
        comes_links(one)[0]["comes"] = False

    def none(one: Data, _: Data) -> None:
        del comes_links(one)[0]["comes"]

    for change, message in [
        (twice, "one link shows that the moment comes"),
        (
            where_it_does_not,
            "a link shows that a moment comes only in the stretch of a moment that comes",
        ),
        (that_does_not_wait, "the link that shows that the moment comes waits for a later moment"),
        (
            also_held,
            "the link that shows that the moment comes waits for it, and holds up to nothing",
        ),
        (false, "a field of a link is there only when it is so"),
        (none, "with `first`, no link waits: the moment is the first one"),
    ]:
        assert forged(top, "it_lands", change) == f"it_lands: {message}"


def test_the_second_checker_uses_the_goal_of_the_link_that_comes_for_that_alone(
    top: Data,
) -> None:
    """The second hit's goal is -v - s - 1 == 0, at a moment later than the landing, where
    v + s == 0. It may be taken by the proof that the landing comes, and by nothing else: not at
    the landing, not by the start of a link that begins there, not by `always`."""
    statement = top["statements"][number_of(top, "it_lands")]
    v, s = atom(statement, "v"), atom(statement, "s")
    came = ["given", "==", poly(("-1", [[v, 1]]), ("-1", [[s, 1]]), ("-1", [])), False]

    def at_the_moment(one: Data, _: Data) -> None:
        markers(one)[1]["goal"][0].append(came)

    def in_a_later_start(one: Data, _: Data) -> None:
        last = max(n for n, link in enumerate(one["links"]) if "moment" in link)
        one["links"][last + 1]["begins"].append(came)

    def in_always(one: Data, _: Data) -> None:
        one["proofs"][0].append(came)

    for change in (at_the_moment, in_a_later_start, in_always):
        assert forged(top, "it_lands", change) == "it_lands: a proof assumes what it may not"


def test_the_second_checker_asks_that_a_moment_after_another_comes_after_it(top: Data) -> None:
    """With `after`, a proof of -y >= 0 alone at the moment waited for would let it be the moment
    before; and the formula has to leave zero first, from what was known then."""

    def weaker(one: Data, _: Data) -> None:
        proof = markers(one)[1]["comes"]
        proof[-1][1] = ">="

    def no_leaves(one: Data, _: Data) -> None:
        del markers(one)[1]["leaves"]

    def three(one: Data, _: Data) -> None:
        markers(one)[1]["leaves"] *= 3

    def from_the_stretch(one: Data, _: Data) -> None:
        y = atom(one, "y")
        markers(one)[1]["leaves"][0].append(["given", ">=", poly(("1", [[y, 1]])), False])

    for change, message in [
        (weaker, "a proof shows something else"),
        (no_leaves, "a first moment shows that it is one"),
        (three, "a first moment after another that comes leaves the formula below zero first"),
        (from_the_stretch, "a proof assumes what it may not"),
    ]:
        assert forged(top, "it_lands", change) == f"it_lands: {message}"


def test_the_second_checker_asks_what_a_moment_that_comes_is(top: Data) -> None:
    def equal(one: Data, _: Data) -> None:
        one["moments"][0]["first"][0] = "=="

    def false(one: Data, _: Data) -> None:
        one["moments"][0]["comes"] = False

    def alone(one: Data, _: Data) -> None:
        del one["moments"][0]["first"]

    for change, message in [
        (
            equal,
            "the first moment after another, or one that comes, is of a claim with >=: from above "
            "zero, one with == may first come from either side",
        ),
        (false, "a field of a moment is there only when it is so"),
        (alone, "`comes` is for the first moment of something"),
    ]:
        assert forged(top, "it_lands", change) == f"it_lands: {message}"


# --- What is so up to a first moment. ---

UP = TOP.replace("once=[v == 0],\n", "once=[v == 0],\n            up_to=[v >= 0],\n").replace(
    "once=[v + s == 0], first=-y >= 0,", "once=[v + s == 0], up_to=[y >= 0], first=-y >= 0,"
)


@pytest.fixture(scope="module")
def up() -> Data:
    return written(UP)


def test_what_is_so_up_to_each_moment_that_comes(up: Data) -> None:
    assert said(up)["it_lands"][-3:-1] == [
        "so, the first moment, at the start or later, at which -v >= 0 comes, unless the motion "
        "ends first; at every moment from the start up to it: v >= 0, and at it: v == 0",
        "then, the first moment after that one at which -y >= 0 comes, unless the motion ends "
        "first; at every moment from that one up to it: y >= 0, and at it: v + s == 0",
    ]


@pytest.mark.parametrize(
    ("program", "line"),
    [
        (
            FLOOR.replace("once=[v + u == 0],", "once=[v + u == 0], up_to=[y >= 0],"),
            "so, if there is a first moment after the start at which -y >= 0, then at every "
            "moment from the start up to it: y >= 0, and at it: v + u == 0",
        ),
        (
            FLOOR.replace("once=[v + u == 0],", "up_to=[y >= 0],"),
            "so, if there is a first moment after the start at which -y >= 0, then at every "
            "moment from the start up to it: y >= 0",
        ),
        (
            WARM.replace("[[], [it_stays_warm]]", "[]").replace(
                "always=[4 * x - 1 > 0],", "up_to=[1 - 2 * x >= 0],"
            ),
            "so, if at some moment, at the start or later, 2 * x - 1 >= 0, then at every moment "
            "from the start up to the first such moment: -2 * x + 1 >= 0, and at it: "
            "2 * x - 1 == 0",
        ),
    ],
)
def test_what_is_so_up_to_a_moment_that_may_not_come(program: str, line: str) -> None:
    [*_, last] = said(written(program)).values()
    assert last[-1] == line


def test_the_prover_asks_what_is_so_up_to_a_moment() -> None:
    program = FLOOR.replace("first=-y >= 0,\n        after=True,", "up_to=[y >= 0],")
    assert problem(program) == "`up_to` is for the first moment of something: say `first` too"
    assert problem('x = unknown("x")\nmoment(up_to=[x >= 0])') == (
        "`up_to` is for the first moment of something: say `first` too"
    )


def test_the_second_checker_asks_what_is_so_up_to_a_moment(up: Data) -> None:
    """y >= 0 up to the landing. It is not shown from -y == 0, which is so at the landing alone,
    nor from what is so at the top alone, as the stretch begins there."""

    def empty(one: Data, _: Data) -> None:
        one["moments"][1]["up_to"] = []

    def alone(one: Data, _: Data) -> None:
        del one["moments"][1]["first"], one["moments"][1]["after"], one["moments"][1]["comes"]

    def from_the_moment(one: Data, _: Data) -> None:
        y = atom(one, "y")
        markers(one)[1]["up_to"][0].append(["given", "==", poly(("-1", [[y, 1]])), True])

    def from_the_top(one: Data, _: Data) -> None:
        v = atom(one, "v")
        markers(one)[1]["up_to"][0].append(["given", "==", poly(("1", [[v, 1]])), False])

    def missing(one: Data, _: Data) -> None:
        del markers(one)[1]["up_to"]

    for change, message in [
        (empty, "a field of a moment is there only when it is so"),
        (alone, "`up_to` is for the first moment of something"),
        (from_the_moment, "a proof assumes what it may not"),
        (from_the_top, "a proof assumes what it may not"),
        (missing, "a first moment shows that it is one"),
    ]:
        assert forged(up, "it_lands", change) == f"it_lands: {message}"


# --- What the formula of a first moment may name. ---

CHOSEN = """
x, c = unknown("x"), unknown("c")
meets = ending("it meets", says(once=[x - 5 == 0, c <= 0], first=x + c >= 0, after=True))


@theorem
def never():
    with stated("todo"):
        return same_for_all([c], of=[], show=lambda: goes([(x, 1)], [x == -1], [meets]))
"""


def test_a_first_moment_after_another_names_what_moves_under_numbers_the_same_for_all() -> None:
    """With only a number that is chosen, the moment is at the start or never, as the choice
    says: the goal would say nothing."""
    assert problem(CHOSEN.replace("first=x + c >= 0", "first=c >= 0")) == (
        "'c >= 0' says which moment is the first, and names a number and nothing that moves, so "
        "the moment may never come: say it in a `given` around `same_for_all`, where it is claimed "
        "and shown"
    )

    def only_the_number(one: Data, _: Data) -> None:
        [way] = one["inner"]["ways"]
        level = way["says"][0]["moments"][0]["first"]
        level[1] = [term for term in level[1] if term[1] != [[atom(one, "x"), 1]]]

    assert forged(written(CHOSEN), "never", only_the_number) == (
        "never: the first moment of something that names a number and nothing that moves may "
        "never come: say it in `given`, where it is claimed and shown"
    )


def _chain(atoms: list[certificates.Atom], level: Any, goal: Any) -> Statement:
    """A joined whose two moments are each the first after the one before at which `level >= 0`,
    with `goal == 0` at each. x is atom 0, and moves at the rate 1."""
    moments = [Moment([("==", goal)], (">=", level), True) for _ in range(2)]
    one: certificates.Polynomial = {(): Fraction(1)}
    return Statement("joined", atoms, [], [], [], [], [], {0: one}, set(), moments=moments)


def test_the_formula_of_a_first_moment_names_no_number_that_a_motion_defines() -> None:
    """Such a number is taken in what is so at a moment, as any claim may hold one (ADR 126), and
    not in the formula that says which moment it is."""
    from totum.certificates.atoms import Follow
    from totum.certificates.follows import _ask_where_they_are

    x, top = {((0, 1),): Fraction(1)}, {((1, 1),): Fraction(1)}
    atoms = [
        certificates.Atom("unknown", "x"),
        certificates.Atom("follow", "top.y", follow=Follow(0, 0)),
    ]
    with pytest.raises(certificates.Refused, match="a number that a motion defines is not in"):
        _ask_where_they_are(_chain(atoms, {**x, **top}, x))
    _ask_where_they_are(_chain(atoms, x, {**x, **top}))


def test_the_formula_of_a_first_moment_has_no_whole_number_that_moves_nor_a_field() -> None:
    from totum.certificates.atoms import Jet
    from totum.certificates.endings import _ask_its_moments
    from totum.certificates.statement_reader import _ask_wholes_fixed

    x: certificates.Polynomial = {((0, 1),): Fraction(1)}
    it: certificates.Polynomial = {((1, 1),): Fraction(1)}
    whole = _chain(
        [certificates.Atom("unknown", "x"), certificates.Atom("whole", "n")], {**x, **it}, x
    )
    with pytest.raises(certificates.Refused, match="a whole number of a motion is fixed"):
        _ask_wholes_fixed(whole)
    jet = Jet(((0, (0,)),), (0,), 0, (), (0,))
    field = certificates.Atom("jet", "F", members=(x,), jet=jet)
    chain = _chain([certificates.Atom("unknown", "x"), field], {**x, **it}, x)
    with pytest.raises(certificates.Refused, match="a field is not in the formula of the first"):
        _ask_its_moments(chain, chain.moments, [], set())


# --- More files changed by hand. ---

# An enclosure from the start shows that the first moment comes; a hit, the second.
ENCLOSED = """
x, t = unknown("x"), unknown("t")
rates = [(x, 1), (t, 1)]


@theorem
def it_is_enclosed():
    return encloses(rates, start=[x == 1, t == 0], time=1, goal=[2 * x - 3 > 0], always=[x < 3])


@theorem
def they_keep_apart():
    return lasts(rates, always=[], never_falls=[x - t - 1 >= 0, t + 1 - x >= 0])


@theorem
def it_rings():
    return hits(t - 3, rates, rising_by=1)


@theorem
def it_gets_past_four():
    return joined(
        [[they_keep_apart], [], []],
        rates,
        once=[2 * x - 3 == 0],
        start=[x == 1, t == 0],
        first=2 * x - 3 >= 0,
        comes=it_is_enclosed,
        then=[moment(once=[x - 4 == 0], first=x - 4 >= 0, comes=it_rings)],
    )
"""

# The first moment after the start at which x reaches a whole number n.
WHOLE = """
x = unknown("x")
n = unknown("n", whole=True)


@theorem
def it_gets_to_a_whole_number():
    square = [x**2 >= 0]
    return joined(
        [], [(x, 1)], once=square, start=[x == 0], first=x - n >= 0, after=True, up_to=square
    )
"""

# A ball in a field of potential V: the first moment at which V is as high as its energy.
FIELD = """
x, v, E = unknown("x"), unknown("v"), unknown("E")
q = unknown("q")
V = field("V", "1", of=[q], order=2)
FALL = [(x, v), (v, -partial(V(x), x))]


@theorem
def energy():
    return lasts(FALL, [], never_falls=[E - v**2 / 2 - V(x) >= 0])


@theorem
def it_meets_its_energy():
    return joined(
        [energy],
        FALL,
        once=[V(x) - E == 0],
        up_to=[E - V(x) >= 0],
        start=[E - v**2 / 2 - V(x) >= 0],
        first=V(x) - E >= 0,
    )
"""

# A ball with air goes up, from p0 at w0 > 0: at its top it is below the top with no air.
DEFINED = PUT_IN.replace(
    "            always=[top.end(y)(p0, w0) - p >= 0],",
    "            once=[top.end(y)(p0, w0) - p >= 0],\n"
    "            first=-w >= 0,\n"
    "            after=True,",
)


def test_an_enclosure_shows_only_that_a_first_moment_from_the_start_comes() -> None:
    """An enclosure is of the motion from its exact start: a marker counts as a link that waits,
    so one in a later stretch is refused, also as the link that shows that its moment comes."""
    data = written(ENCLOSED)
    assert said(data)["it_gets_past_four"][-2:] == [
        "so, the first moment, at the start or later, at which 2 * x - 3 >= 0 comes, unless the "
        "motion ends first, and at it: 2 * x - 3 == 0",
        "then, the first moment, at that one or later, at which x - 4 >= 0 comes, unless the "
        "motion ends first, and at it: x - 4 == 0",
    ]

    def later(one: Data, _: Data) -> None:
        enclosure, ring = comes_links(one)
        del ring["comes"]
        one["links"].insert(one["links"].index(ring), copy.deepcopy(enclosure))

    assert forged(data, "it_gets_past_four", later) == (
        "it_gets_past_four: an enclosure has to start at the exact start of the joined motion"
    )


def test_the_second_checker_takes_nothing_at_a_later_moment_from_the_one_before(top: Data) -> None:
    """At the top v == 0; at the landing it is not. A claim at the landing may not take it."""

    def from_the_top(one: Data, _: Data) -> None:
        v = atom(one, "v")
        markers(one)[1]["goal"][0].append(["given", "==", poly(("1", [[v, 1]])), False])

    assert forged(top, "it_lands", from_the_top) == "it_lands: a proof assumes what it may not"


def test_the_second_checker_reads_what_the_formula_of_a_first_moment_may_name() -> None:
    """Through files: a number that a motion defines, a whole number that is not fixed, and, with
    `after`, a field, each in the formula of a first moment."""

    def defined(one: Data, _: Data) -> None:
        top = next(n for n, atom in enumerate(one["atoms"]) if "follow" in atom)
        level = one["moments"][0]["first"][1]
        one["moments"][0]["first"][1] = [[c, sorted([*m, [top, 1]])] for c, m in level]

    def moving(one: Data, _: Data) -> None:
        [n] = [k for k, atom in enumerate(one["atoms"]) if atom.get("whole") == "n"]
        one["fixed"].remove(n)

    def after(one: Data, _: Data) -> None:
        one["moments"][0]["after"] = True

    for program, name, change, message in [
        (
            DEFINED,
            "it_stays_below_the_top_from_its_start",
            defined,
            "a number that a motion defines is not in this part of what the rule joined says, so "
            "far",
        ),
        (
            WHOLE,
            "it_gets_to_a_whole_number",
            moving,
            "a whole number of a motion is fixed: it never changes",
        ),
        (
            FIELD,
            "it_meets_its_energy",
            after,
            "a field is not in the formula of the first moment after another, as in the level of "
            "an event: its change would need its own argument that it has no jump",
        ),
    ]:
        assert forged(written(program), name, change) == f"{name}: {message}"


# --- What a number that only a moment names is. ---


def resting(program: str) -> list[str]:
    """What the second checker prints for the one statement of a program, which is stated."""
    checked = certificates.check(written(program))
    assert not checked.problems, checked.problems
    [(_, [lines], _)] = checked.resting
    return lines


# A motion that passes marks. N is named only by a moment: the formula of a first moment, what is
# so up to one, or a deadline. The words print it, so the ending speaks of N, as the prover
# counts it (`Says.claims`) and as the second checker reads it.
MARK = """
x, t, N = unknown("x"), unknown("t"), unknown("N")
mark = ending("it passes the mark", {part})


@theorem
def it_passes_the_mark():
    with stated("x moves on"):
        return goes([(x, 1), (t, 1)], [x == -1, t == 0], [mark])
"""

_PASSES = "if at some moment, at the start or later, x - N >= 0, then at the first such moment"
_AFTER = "if there is a first moment after the start at which x - N >= 0, then at it"


@pytest.mark.parametrize(
    ("part", "lines"),
    [
        (
            "says(once=[x >= 0], first=x - N >= 0, for_each=[N])",
            [f"for each number N, {_PASSES}: x >= 0"],
        ),
        (
            "says(once=[x >= 0], first=x - N >= 0, after=True, for_each=[N])",
            [f"for each number N, {_AFTER}: x >= 0"],
        ),
        (
            "says(once=[x == 0], first=x >= 0, then=[moment(once=[x >= 0], first=x - N >= 0)], "
            "for_each=[N])",
            [
                "for each number N, if at some moment, at the start or later, x >= 0, then at the "
                "first such moment: x == 0",
                "then, for that N, if at some moment, at that one or later, x - N >= 0, then at "
                "the first such moment: x >= 0",
            ],
        ),
        ("says(once=[x >= 0], first=x - N >= 0), some=[N]", [f"{_PASSES}: x >= 0"]),
        ("says(once=[x >= 0], first=x - N >= 0, after=True), some=[N]", [f"{_AFTER}: x >= 0"]),
    ],
)
def test_a_number_of_an_ending_that_only_a_first_moment_names_is_spoken_of(
    part: str, lines: list[str]
) -> None:
    """Before, the prover took such a number in `for_each` and the second checker refused it,
    and both refused it in `some`."""
    assert resting(MARK.format(part=part))[-len(lines) :] == lines


@pytest.mark.parametrize(
    ("part", "lines"),
    [
        (
            "says(first=x >= 0, up_to=[x <= N]), some=[N]",
            [
                "if at some moment, at the start or later, x >= 0, then at every moment from the "
                "start up to the first such moment: -x + N >= 0"
            ],
        ),
        (
            "says(once=[x >= 0], by=(t, N)), some=[N]",
            [
                "if the motion is still going on at the moment t is N, then at a moment, at the "
                "start or later: x >= 0 and -t + N >= 0"
            ],
        ),
        (
            "says(once=[x == 0], first=x >= 0, then=[moment(first=x - 1 >= 0, up_to=[x <= N])]), "
            "some=[N]",
            [
                "if at some moment, at the start or later, x >= 0, then at the first such moment: "
                "x == 0",
                "then, if at some moment, at that one or later, x - 1 >= 0, then at every moment "
                "from that one up to the first such moment: -x + N >= 0",
            ],
        ),
    ],
)
def test_a_number_of_an_ending_that_only_what_is_so_up_to_a_moment_or_its_deadline_names(
    part: str, lines: list[str]
) -> None:
    """Before, the prover refused each, as nothing said was about N: it read the goals of the
    moments alone, and `once` without the claim of its deadline. The second checker took them."""
    assert resting(MARK.format(part=part))[-len(lines) :] == lines


def test_a_number_the_same_for_all_named_only_by_a_first_moment_still_may_never_come() -> None:
    """The formula of a first moment speaks of c, and with nothing that moves the moment is at
    the start or never, as the choice says: the prover and the second checker refuse it so."""
    only = CHOSEN.replace("once=[x - 5 == 0, c <= 0]", "once=[x - 5 == 0]")
    assert ran(only).ok
    assert problem(only.replace("first=x + c >= 0", "first=c >= 0")) == (
        "'c >= 0' says which moment is the first, and names a number and nothing that moves, so "
        "the moment may never come: say it in a `given` around `same_for_all`, where it is claimed "
        "and shown"
    )

    def only_the_number(one: Data, _: Data) -> None:
        [way] = one["inner"]["ways"]
        level = way["says"][0]["moments"][0]["first"]
        level[1] = [term for term in level[1] if term[1] != [[atom(one, "x"), 1]]]

    assert forged(written(only), "never", only_the_number) == (
        "never: the first moment of something that names a number and nothing that moves may "
        "never come: say it in `given`, where it is claimed and shown"
    )


# The moment at which x is 0 comes at t == 2, which is C. C is named by that moment alone.
LATER = CLOCK.replace(
    'x, t = unknown("x"), unknown("t")', 'x, t, C = unknown("x"), unknown("t"), unknown("C")'
).replace(
    """    return joined(
        [[they_keep_apart, it_rings], [], [it_is_late]],
        rates,
        once=[t - 1 == 0],
        start=[x == -2, t == 0],
        then=[moment(once=[x == 0, t - 2 == 0], first=x >= 0)],
        always=[t - 2 >= 0],
    )""",
    """    return same_for_all(
        [(C, 2)],
        of=[],
        show=lambda: joined(
            [[they_keep_apart, it_rings], [], [it_is_late]],
            rates,
            once=[t - 1 == 0],
            start=[x == -2, t == 0],
            then=[moment(once=[x == 0, t - C == 0], first=x >= 0)],
            always=[t - 2 >= 0],
        ),
    )""",
)

# Once warm, x is below one half up to that moment, which C says. C is named up to it alone.
BELOW = """
x, x0, C = unknown("x"), unknown("x0"), unknown("C")


@theorem
def it_is_below_a_half_until_it_is_warm():
    with given(1 - 2 * x0 > 0):
        return same_for_all(
            [(C, 1)],
            of=[],
            show=lambda: joined(
                [],
                [(x, 1 - x)],
                once=[2 * x - 1 == 0],
                start=[x == x0],
                first=2 * x - 1 >= 0,
                up_to=[C - 2 * x >= 0],
            ),
        )
"""


def test_a_number_the_same_for_all_that_only_a_moment_of_a_joined_names_is_named() -> None:
    """Moments one after another of the joined itself, and not of an ending, say C. Before, the
    prover did not read them, and refused each as never naming C; the second checker took them."""
    assert LATER != CLOCK
    assert said(written(LATER))["it_rings_then_comes_to_zero"][-2] == (
        "then, if at some moment, at that one or later, x >= 0, then at the first such moment: "
        "x == 0 and t - C == 0"
    )
    assert said(written(BELOW))["it_is_below_a_half_until_it_is_warm"][-1] == (
        "so, if at some moment, at the start or later, 2 * x - 1 >= 0, then at every moment from "
        "the start up to the first such moment: -2 * x + C >= 0, and at it: 2 * x - 1 == 0"
    )


def test_a_first_moment_of_a_joined_that_names_only_a_chosen_number_may_never_come() -> None:
    """The prover reads the moments of the joined itself, so this is the refusal of the first
    moment, as the second checker's, and not that nothing names C."""
    never = BELOW.replace("once=[2 * x - 1 == 0]", "once=[C - 1 >= 0]")
    never = never.replace("first=2 * x - 1 >= 0", "first=C - 1 >= 0")
    assert problem(never.replace("up_to=[C - 2 * x >= 0]", "up_to=[1 - C >= 0]")) == (
        "'- 1 + C >= 0' says which moment is the first, and names a number and nothing that "
        "moves, so the moment may never come: say it in a `given` around `same_for_all`, where it "
        "is claimed and shown"
    )

    def only_the_number(one: Data, _: Data) -> None:
        one["inner"]["moments"][0]["first"][1] = poly(("1", [[atom(one, "C"), 1]]), ("-1", []))

    assert forged(written(BELOW), "it_is_below_a_half_until_it_is_warm", only_the_number) == (
        "it_is_below_a_half_until_it_is_warm: the first moment of something that names a number "
        "and nothing that moves may never come: say it in `given`, where it is claimed and shown"
    )


# A field U that only a moment of a way names: the formula of its first moment, or what is so at
# a later moment.
FIELD_IN_A_MOMENT = """
x, q, k = unknown("x"), unknown("q"), unknown("k")
U = field("U", "1", of=[q], order=2)
there = ending("it gets there", {part})


@theorem
def it_gets_there():
    with given(k > 0), stated("x moves on"):
        return same_for_all([U], of=[k], show=lambda: goes([(x, 1)], [x == 0], [there]))
"""


@pytest.mark.parametrize(
    ("part", "line"),
    [
        (
            "says(once=[x - 1 == 0], first=x - U(x) >= 0)",
            "if at some moment, at the start or later, x - U(x) >= 0, then at the first such "
            "moment: x - 1 == 0",
        ),
        (
            "says(once=[x - 1 == 0], first=x - 1 >= 0, then=[moment(once=[U(x) >= 0], "
            "first=x - 2 >= 0)])",
            "then, if at some moment, at that one or later, x - 2 >= 0, then at the first such "
            "moment: U(x) >= 0",
        ),
    ],
)
def test_a_field_the_same_for_all_that_only_a_moment_names_is_named(part: str, line: str) -> None:
    """Before, the prover read only `once`, `always`, `so` and `when` of a part for a field, and
    refused each as never naming U; the second checker took them."""
    assert resting(FIELD_IN_A_MOMENT.format(part=part))[-1] == line


# --- The theorems of a part with one moment. ---

# Once warm, it stays warm, as a way of `goes`: its one part has one first moment, and `always`
# from that moment on needs the theorem that keeps it warm, which begins there.
WARMS = (
    WARM
    + """

warm = ending(
    "it gets warm and stays warm",
    says(once=[2 * x - 1 == 0], first=2 * x - 1 >= 0, always=[4 * x - 1 > 0]),
)


@theorem
def it_warms():
    with given(1 - 2 * x0 > 0):
        return goes(warms, [x == x0], [warm], by=answers(warm, [[], [it_stays_warm]]))
"""
)

# A ball thrown up from the floor, as a way: its one theorem holds up to the landing.
LANDS = (
    FLOOR
    + """

lands = ending("it lands", says(once=[v + u == 0], first=-y >= 0, after=True))


@theorem
def it_goes_up_and_lands():
    return goes(falls, [y == 0, v == u], [lands], by=answers(lands, BECAUSE))
"""
)


def test_a_part_with_one_moment_takes_a_list_of_theorems_for_each_stretch() -> None:
    """As `joined` takes them: one list up to the moment, and one from it on. With all of them
    before it, the theorem that keeps it warm would begin at the start, where it is not warm."""
    assert said(written(WARMS))["it_warms"][-2:] == [
        "if at some moment, at the start or later, 2 * x - 1 >= 0, then at the first such moment: "
        "2 * x - 1 == 0",
        "from that moment on: 4 * x - 1 > 0",
    ]
    flat = problem(WARMS.replace("[[], [it_stays_warm]]", "[it_stays_warm]"))
    assert "theorem 'it_stays_warm' does not fit here: cannot show '- 1 + 2 x >= 0'" in flat


@pytest.mark.parametrize(
    "because",
    ["[it_keeps_its_energy]", "[[it_keeps_its_energy]]", "[[it_keeps_its_energy], []]"],
)
def test_a_part_with_one_moment_takes_its_theorems_in_one_list_too(because: str) -> None:
    """All before the moment, in one list, or in one list for the one part, as before."""
    assert said(written(LANDS.replace("BECAUSE", because)))["it_goes_up_and_lands"][-1] == (
        "if there is a first moment after the start at which -y >= 0, then at it: v + u == 0"
    )
