"""Claims about every case: what is proved, and above all what has to be refused."""

import itertools
import re
from collections.abc import Iterator
from fractions import Fraction
from importlib import import_module
from textwrap import dedent, indent
from threading import Thread
from typing import Any

import pytest

import totum
from totum import (
    ChemError,
    H,
    angle,
    change,
    exact,
    given,
    happens,
    integer,
    integral,
    lasts,
    molecule,
    motion,
    pi_angle,
    prover,
    quantity,
    reaction,
    repeats,
    settles,
    show,
    sin,
    sqrt,
    unknown,
    use,
)
from totum.checker import check
from totum.evidence import gather
from totum.polynomials import Polynomial
from totum.prover import Claim, _adds_up, _Fact, nothing_given


@pytest.fixture(autouse=True)
def _inside_a_claim(request: pytest.FixtureRequest) -> Iterator[None]:
    """`given` and `lasts` are refused outside a claim, so each test is the body of one."""
    with gather("a test", request.function.__code__), nothing_given():
        yield


@pytest.mark.parametrize(
    ("module", "names"),
    [
        (
            "prover_motions",
            (
                "Motion",
                "change",
                "eventually",
                "gronwall",
                "happens",
                "hits",
                "lasts",
                "lift_angle",
                "motion",
                "no_closed_orbit",
                "returns",
                "settles",
                "settles_at",
            ),
        ),
        (
            "prover_integrals",
            ("abs_wave_integral", "by_parts", "integral", "integral_substitution"),
        ),
        ("prover_events", ("event",)),
        ("prover_finite_sets", ("greatest", "least")),
    ],
)
def test_claim_rules_live_in_their_modules_and_keep_their_exports(
    module: str, names: tuple[str, ...]
) -> None:
    for name in names:
        public = getattr(totum, name)
        assert public is getattr(prover, name)
        assert public.__module__ == f"totum.{module}"
        assert public is getattr(import_module(public.__module__), name)


def test_a_claim_covers_every_mass() -> None:
    m, n = unknown("m", "kg", above=0), unknown("n", "kg", above=0)
    assert (m + n) / 2 >= sqrt(m * n)
    assert 1 / m + 1 / n >= 4 / (m + n)
    assert m * n / (m + n) < m


def test_an_unknown_between_two_numbers_is_given_both_bounds() -> None:
    x = unknown("x", between=(1, 3))
    assert x >= 1
    assert x <= 3
    result = check(
        "from totum import *\n"
        "@theorem\n"
        "def in_range():\n"
        "    x = unknown('x', between=(1, 3))\n"
        "    return x >= 1 and x <= 3\n"
    )
    assert result.problems == []


def test_an_empty_range_is_refused() -> None:
    with pytest.raises(ChemError, match=r"range.*empty"):
        unknown("x", above=3, below=3)


def test_unknown_upper_bound_is_strict() -> None:
    x = unknown("x", below=3)
    assert x < 3
    result = check(
        "from totum import *\n"
        "@theorem\n"
        "def below_bound():\n"
        "    x = unknown('x', below=3)\n"
        "    return x < 3\n"
    )
    assert result.problems == []


def test_unknown_can_be_declared_whole() -> None:
    result = check(
        "from totum import *\n"
        "@theorem\n"
        "def whole_numbers():\n"
        "    k = unknown('k', whole=True)\n"
        "    return k**2 >= 0\n"
    )
    assert result.problems == []


def test_settles_accepts_a_motion_from_a_law() -> None:
    amount = unknown("amount", "mol/L", above=0)
    total = unknown("total", "mol/L", above=0)
    constant = unknown("constant", "s^-1", above=0)
    model = motion([(amount, constant * (total - amount))])
    assert model.states == (amount,)
    assert settles(
        amount,
        model,
        at=unknown("last", "mol/L"),
        within=unknown("margin", "mol/L", above=0),
        never_above=total,
        throughout=[amount <= total],
        example=[
            amount == quantity("0.5 mol/L"),
            total == quantity("1 mol/L"),
            constant == quantity("1 s^-1"),
        ],
    )

    kinetics = use("kinetics")
    hydrogen, atom = molecule(H * 2), molecule(H)
    reactant = unknown("reactant", "mol/L", above=0)
    product = unknown("product", "mol/L", above=0)
    rate_constant = unknown("rate constant", "s^-1", above=0)
    from_mass_action = kinetics.mass_action_motion(
        reaction(hydrogen >> 2 * atom),
        {hydrogen: reactant, atom: product},
        rate_constant,
        quantity("0 L/mol/s"),
    )
    assert settles(
        reactant,
        from_mass_action,
        at=unknown("mass action limit", "mol/L"),
        within=unknown("mass action margin", "mol/L", above=0),
        never_below=0,
        throughout=[reactant >= 0],
        example=[
            reactant == quantity("1 mol/L"),
            product == quantity("0.1 mol/L"),
            rate_constant == quantity("1 s^-1"),
        ],
    )


def test_composed_motions_sum_shared_rates_and_keep_other_states() -> None:
    amount = unknown("amount", "mol/L", above=0)
    total = unknown("total", "mol/L", above=0)
    forward = unknown("forward", "s^-1", above=0)
    reverse = unknown("reverse", "s^-1", above=0)
    other = unknown("other", "mol/L", above=0)

    source = motion([(amount, forward * total)])
    sink = motion([(amount, -(forward + reverse) * amount)])
    another_state = motion([(other, -reverse * other)])
    combined = source + sink + another_state

    assert combined.states == (amount, other)
    assert combined.equilibrium(amount) == forward * total / (forward + reverse)


def test_an_equilibrium_is_derived_not_declared() -> None:
    amount = unknown("amount", "mol/L", above=0)
    total = unknown("total", "mol/L", above=0)
    forward = unknown("forward", "s^-1", above=0)
    reverse = unknown("reverse", "s^-1", above=0)
    model = motion([(amount, forward * (total - amount) - reverse * amount)])

    assert model.equilibrium(amount) == forward * total / (forward + reverse)


def test_a_coupled_affine_equilibrium_solves_and_checks_every_rate() -> None:
    x, y = unknown("x"), unknown("y")
    model = motion([(x, 1 - 2 * x + y), (y, x - 2 * y)])

    assert model.equilibrium(x) == exact("2/3")
    assert model.equilibrium(y) == exact("1/3")


def test_a_proven_parameter_range_can_make_the_coupled_matrix_nonsingular() -> None:
    x, y = unknown("x"), unknown("y")
    rate = unknown("rate", above=0)
    model = motion([(x, 1 - rate * x + y), (y, rate * x - 2 * y)])

    assert model.equilibrium(x) == 2 / rate
    assert model.equilibrium(y) == 1


def test_a_coupled_equilibrium_refuses_a_matrix_that_may_be_singular() -> None:
    x, y, rate = unknown("x"), unknown("y"), unknown("rate")
    model = motion([(x, rate * x + 1), (y, -y)])

    with pytest.raises(ChemError, match="rate matrix may be singular"):
        model.equilibrium(x)


def test_a_coupled_equilibrium_refuses_nonlinear_rates() -> None:
    x, y = unknown("x"), unknown("y")
    model = motion([(x, 1 - x * y), (y, x - 2 * y)])

    with pytest.raises(ChemError, match="nonlinear rate"):
        model.equilibrium(x)


def test_a_coupled_equilibrium_refuses_more_states_than_the_determinant_limit() -> None:
    states = [unknown(f"x{index}") for index in range(7)]
    model = motion([(state, 1 - state) for state in states])

    with pytest.raises(ChemError, match="more than 6 states"):
        model.equilibrium(states[0])


def test_motion_equilibrium_refuses_a_nonlinear_rate() -> None:
    amount = unknown("amount")
    model = motion([(amount, 1 - amount**2)])

    with pytest.raises(ChemError, match="nonlinear rate"):
        model.equilibrium(amount)


def test_evidence_only_lists_unknowns_referenced_by_the_theorem() -> None:
    result = check(
        "from totum import *\n"
        "x = unknown('x')\n"
        "@theorem\n"
        "def x_is_positive():\n"
        "    with given(x > 1):\n"
        "        return show(x**2 > x)\n"
    )

    assert result.problems == []
    assert [(one.name, one.role) for one in result.theorems[0].evidence.unknowns] == [
        ("x", "parameter")
    ]


def test_roots_and_sizes_are_never_below_zero() -> None:
    x = unknown("x")
    assert abs(x) >= x
    assert sqrt(x**2) ** 2 == x**2


def test_what_is_given_counts_inside_its_block() -> None:
    x, y = unknown("x"), unknown("y")
    with given(x > y, y > 0):
        assert 1 / y > 1 / x
        assert x**3 > y**3
    with pytest.raises(ChemError, match="it fails for"):
        bool(x > y)


def test_what_is_given_shows_itself_however_long_it_is() -> None:
    """A claim of many terms is shown by what is given, as it is: no search for more is needed."""
    k, a, b, c = unknown("k"), unknown("a"), unknown("b"), unknown("c")
    m = k**2 + c**2 - a**2 - b**2
    q = m**2 - 4 * k**2 * c**2 - 4 * a**2 * b**2
    p = 64 * k**2 * a**2 * b**2 * c**2
    with given(q**2 < p):
        assert show(q**2 < p)
        assert show(2 * q**2 < 2 * p)
        assert show(q**2 <= p)


def test_squares_can_be_named_to_help() -> None:
    x, y = unknown("x"), unknown("y")
    assert show(x**2 + x * y + y**2 >= 0, using=[2 * x + y, y])


@pytest.mark.parametrize(
    ("claim", "case"),
    [
        (lambda x, _: x**2 > 0, "x = 0"),
        (lambda x, _: sqrt(x**2) == x, "x = -1000"),
        (lambda _, p: p > 1, "p = "),
    ],
)
def test_a_claim_that_fails_somewhere_names_a_case(claim, case: str) -> None:  # type: ignore[no-untyped-def]
    with pytest.raises(ChemError, match=f"it fails for {case}"):
        bool(claim(unknown("x"), unknown("p", above=0)))


def test_a_claim_that_fails_everywhere_is_false() -> None:
    assert not unknown("x") ** 2 < 0


def test_nothing_is_divided_by_what_could_be_zero() -> None:
    x = unknown("x")
    with pytest.raises(ChemError, match="division by x, which could be zero"):
        _ = 1 / x
    with given(x != 0):
        assert show(1 / x**2 > 0)


@pytest.mark.parametrize("make", [lambda x: 1 / x, sqrt])
def test_a_formula_does_not_outlive_what_it_needs(make) -> None:  # type: ignore[no-untyped-def]
    """1 / x made where x > 0 was given would otherwise be above zero for every x."""
    x = unknown("x")
    with given(x > 0):
        made = make(x)
    with pytest.raises(ChemError, match="ask for the proof inside the block"):
        bool(made >= 0)


def test_what_can_never_be_true_is_not_given() -> None:
    x = unknown("x")
    with pytest.raises(ChemError, match="no case was found"), given(x > 1, x < 0):
        pass
    with given(x > 41, x < 42, example=[x == Fraction(83, 2)]):
        assert show(x > 40)
    with pytest.raises(ChemError, match="no case was found"), given(x > 41, example=[x == 3]):
        pass


def test_units_are_kept_apart() -> None:
    with pytest.raises(ChemError, match="cannot add"):
        _ = unknown("x", "m") + unknown("t", "s")


def test_inexact_numbers_are_refused() -> None:
    with pytest.raises(ChemError, match="is not exact"):
        _ = unknown("x") * sqrt(quantity("2"))


def test_a_proof_is_added_up_again_by_code_that_did_not_find_it() -> None:
    unknown("x")  # The number 0 in the polynomials below has to be the name of something.
    x: Polynomial = {((0, 1),): Fraction(1)}
    fact, other = _Fact(x, True), _Fact(x, True)
    assert _adds_up(x, True, [(Fraction(1), (fact,), ())], [fact])
    assert not _adds_up(x, True, [(Fraction(2), (fact,), ())], [fact])
    assert not _adds_up(x, True, [(Fraction(1), (other,), ())], [fact])
    assert not _adds_up(x, True, [(Fraction(1), (_Fact(x, False),), ())], [fact])
    below: Polynomial = {((0, 1),): Fraction(-1)}
    assert not _adds_up(below, False, [(Fraction(-1), (fact,), ())], [fact])


def test_a_theorem_can_return_a_claim() -> None:
    program = dedent(
        """
        from totum import *
        x = unknown("x")
        assert x ** 2 >= 0

        @theorem
        def holds():
            return x ** 2 + 1 > 0

        @theorem
        def fails():
            return x > 0
        """
    )
    result = check(program, "x.totum.py")
    assert [theorem.name for theorem in result.theorems] == ["holds"]
    assert "does not hold in every case" in result.problems[0].message


# --- Motion. ---


def test_energy_lasts_for_any_three_bodies_under_the_gravity_of_the_library() -> None:
    raw = use("interacting_bodies")
    strength = unknown("G", "m^3 kg^-1 s^-2", above=0)
    pull = raw.gravity(strength)
    bodies = [
        raw.body(
            unknown(f"m{i}", "kg", above=0),
            [unknown(f"{way}{i}", "m") for way in "xyz"],
            [unknown(f"{way}{i}'", "m/s") for way in "xyz"],
        )
        for i in range(3)
    ]
    pairs = [(bodies[i], bodies[j]) for i in range(3) for j in range(i + 1, 3)]

    def apart(a: Any, b: Any) -> Any:
        return sqrt(sum((p - q) ** 2 for p, q in zip(a.place, b.place, strict=True)))

    with given(*(apart(a, b) > 0 for a, b in pairs)):
        rates = []
        for one in bodies:
            pulls = [pull(one, other) for other in bodies if other is not one]
            for way in range(3):
                rates.append((one.place[way], one.velocity[way]))
                rates.append((one.velocity[way], sum(p[way] for p in pulls) / one.mass))
        stored = sum(strength * a.mass * b.mass / apart(a, b) for a, b in pairs)
        motion = raw.energy_of_motion(bodies)
        assert show(change(motion - stored, rates) == 0)
        with pytest.raises(ChemError):
            show(change(motion + stored, rates) == 0)


def test_faster_than_escape_speed_never_comes_back() -> None:
    pull, far, speed = unknown("GM", "m^3 s^-2", above=0), unknown("R", "m"), unknown("v", "m/s")
    first, kept = unknown("R0", "m", above=0), unknown("w", "m/s", above=0)
    most = unknown("c", "m^2 s^-2")
    with given(most > kept**2, far > 0):
        fall = [(far, speed), (speed, -pull / far**2)]
        grows = far >= first
        assert lasts(
            fall,
            always=[speed > kept, far > first / 2],
            never_falls=[grows, speed**2 - 2 * pull / far >= most],
        )
        with pytest.raises(ChemError, match="cannot show"):
            lasts(fall, always=[speed > 0, far > first / 2], never_falls=[grows])


@pytest.mark.parametrize("rate", [-1, lambda x: -x - 1])
def test_what_may_stop_being_true_is_not_said_to_last(rate) -> None:  # type: ignore[no-untyped-def]
    """Both reach zero in a finite time. x' = x and x' = -x never do: `test_staying_positive.py`."""
    x = unknown("x")
    with pytest.raises(ChemError, match="cannot show"):
        lasts([(x, rate(x) if callable(rate) else rate)], always=[x > 0])


def test_what_is_true_at_the_start_is_not_used_later() -> None:
    x = unknown("x")
    with given(x > 1), pytest.raises(ChemError, match="its change is - 1"):
        lasts([(x, -1)], always=[x > 0], never_falls=[x >= 1])


def test_a_claim_is_not_a_number() -> None:
    assert isinstance(unknown("x") > 0, Claim)
    with pytest.raises(ChemError, match="given takes comparisons"), given(3):
        pass


def test_what_nature_makes_true_at_every_moment_can_be_used() -> None:
    """A body in a thin gas slows down, but by no more than its speed over a fixed time."""
    speed, slowing = unknown("v", "m/s"), unknown("a", "m/s^2")
    least, time = unknown("w", "m/s", above=0), unknown("T", "s", above=0)
    place, start = unknown("x", "m"), unknown("x0", "m")
    left = speed + place / time  # It slows by v / T at most, and gains v of way in that time.
    motion = [(place, speed), (speed, slowing)]
    assert lasts(
        motion,
        always=[speed + (place - start) / time > least / 2],
        never_falls=[left >= least + start / time],
        throughout=[slowing >= -speed / time],
    )
    with pytest.raises(ChemError, match="does not fall"):
        lasts(
            motion,
            always=[speed + (place - start) / time > least / 2],
            never_falls=[left >= least + start / time],
            throughout=[slowing >= -2 * speed / time, speed > 0],
        )


def test_assumptions_that_cannot_all_be_true_are_refused() -> None:
    x = unknown("x")
    with pytest.raises(ChemError, match="no state was found"):
        lasts([(x, -1)], always=[x > 0], throughout=[x < 0])


def test_a_formula_from_another_block_cannot_be_given() -> None:
    """-1 / x > 0 would be read as -1 > 0, from which anything follows."""
    x = unknown("x")
    with given(x > 0):
        below = -1 / x
    with pytest.raises(ChemError, match="cannot be given"), given(below > 0):
        pass


# --- Ways to a false proof that a review found. ---


def test_a_bound_at_the_start_is_not_one_for_what_moves() -> None:
    """x falls by 1 each second, so it does not stay above zero. `above` once said that it does."""
    x, y = unknown("x", above=0), unknown("y", above=0)
    with pytest.raises(ChemError, match="cannot show"):
        lasts([(x, -1)], always=[x > 0])
    with pytest.raises(ChemError, match="cannot show"):
        lasts([(x, -1), (y, -1)], always=[y > 0], never_falls=[y - x >= 0])


def test_a_root_of_what_moves_does_not_bring_its_bound_back() -> None:
    x = unknown("x", above=0)
    for made in (sqrt(x), 1 / x, sqrt(x) ** 2 + 1 / x, abs(x)):
        with pytest.raises(ChemError):
            lasts([(x, -1)], always=[x > 0], using=[made > 0, made >= 0])
    with pytest.raises(ChemError):
        lasts([(x, -1)], always=[x > 0], never_falls=[sqrt(x) >= 0])


def test_the_bound_of_what_stays_the_same_still_counts() -> None:
    x, rate = unknown("x"), unknown("p", above=0)
    assert lasts([(x, rate)], always=[x > 0], never_falls=[x >= rate])


def test_a_bound_that_nature_keeps_can_be_given_at_every_moment() -> None:
    x = unknown("x", above=0)
    assert lasts([(x, unknown("x'"))], always=[x + 1 > 0], throughout=[x > 0])


def test_an_unknown_is_neither_true_nor_false() -> None:
    """Python takes any object for true, so a theorem could return `bool(x)`."""
    x = unknown("x")
    for value in (x, x - x):
        with pytest.raises(ChemError, match="compare it, as in x != 0"):
            bool(value)


def test_two_claims_are_not_compared() -> None:
    """Python would compare which objects they are, so that two claims always differed."""
    x = unknown("x")
    with pytest.raises(ChemError, match="ask for each claim by itself"):
        _ = (x > 0) != (x < 0)
    with pytest.raises(ChemError, match="ask for each claim by itself"):
        _ = (x > 0) == (x > 0)


def test_nothing_is_given_in_a_generator() -> None:
    """It can stop inside of the block, and what is given would then hold for everyone else."""
    x = unknown("x")

    def stops() -> Iterator[int]:
        with given(x > 0):
            yield 1

    with pytest.raises(ChemError, match="cannot be used in a generator"):
        next(stops())
    with pytest.raises(ChemError, match="does not hold in every case"):
        bool(x > 0)


def test_blocks_close_in_the_order_they_opened() -> None:
    x = unknown("x")
    one, two = given(x > 0), given(x > 1)
    one.__enter__()
    two.__enter__()
    with pytest.raises(ChemError, match="opened last has to close first"):
        one.__exit__(None, None, None)
    with pytest.raises(ChemError, match="does not hold in every case"):
        bool(x > 0)


@pytest.mark.parametrize("claim", ["@theorem\ndef it():\n    return bool({})\n", "assert {}\n"])
def test_a_claim_starts_and_ends_with_nothing_given(claim: str) -> None:
    start = "from totum import *\nx = unknown('x')\n"
    [open_before] = check(
        start
        + "import totum.prover\ntotum.prover._now.given.append(x > 0)\n"
        + claim.format("x > 0")
    ).problems
    assert "starts with nothing given" in open_before.message
    left = claim.format("given(x > 0).__enter__() is None and x > 0")
    [open_after] = check(start + left).problems
    assert "left a `with given(...):` block open" in open_after.message
    assert check(start + "assert x**2 >= 0\n").problems == []


def test_what_is_given_stays_in_its_thread() -> None:
    x = unknown("x")
    found: list[object] = []

    def ask() -> None:
        try:
            found.append(bool(x > 0))
        except ChemError:
            found.append("refused")

    with given(x > 0):
        other = Thread(target=ask)
        other.start()
        other.join()
    assert found == ["refused"]


def test_the_evidence_names_what_is_assumed() -> None:
    result = check(
        "from totum import *\nx, p = unknown('x'), unknown('p', above=0)\nv = unknown('v')\n"
        "@theorem\ndef it():\n    with given(p > 1):\n"
        "        return lasts([(x, v)], always=[x > 0], never_falls=[x >= p], throughout=[v > 0])\n"
        "@theorem\ndef uses_it():\n    return it()\n"
        "assert p > 0\n"
    )
    assert result.problems == []
    it, uses_it = (str(theorem.evidence) for theorem in result.theorems)
    for text in (it, uses_it):
        assert "assumptions" in text
        assert "given: '- 1 + p > 0'" in text
        assert "at every moment: 'v > 0'" in text
        assert "at the start: 'x > 0'" in text
        assert "at the start: 'x - p >= 0'" in text
    assert "nothing but its own numbers" in str(result.assertions[0])


def test_a_fraction_cannot_be_what_always_holds() -> None:
    """1 / x > 0 says that x is not zero, also at the one moment when x has just reached it."""
    x = unknown("x")
    with given(x > 0), pytest.raises(ChemError, match="come to divide by zero"):
        lasts([(x, -1)], always=[x > 0, 1 / x > 0])


def test_a_helper_cannot_hide_what_is_assumed() -> None:
    start = "from totum import *\nfrom functools import lru_cache\nx = unknown('x')\n"
    helper = "@lru_cache\ndef helper():\n    with given(x > 1):\n        return show(x > 0)\n"
    [problem] = check(start + helper + "@theorem\ndef it():\n    return helper()\n").problems
    assert "and not in a helper" in problem.message
    [problem] = check(start + "with given(x > 1):\n    kept = show(x > 0)\nassert kept\n").problems[
        :1
    ]
    assert "inside a theorem or an assert" in problem.message


def test_another_program_does_not_see_what_is_given() -> None:
    x = unknown("x")
    with given(x > 0):
        assert check("from totum import *\nassert unknown('y')**2 >= 0\n").problems == []
        assert show(x > 0)


def test_a_root_that_moves_has_no_sign_by_its_bound() -> None:
    """Formulas that were made while x was above zero, and used while it falls through zero."""
    x, y = unknown("x", above=0), unknown("y")
    for made in (1 / x, sqrt(1 / x**2), sqrt(x)):
        with pytest.raises(
            ChemError, match=r"has a value at every moment|Do not let what moves choose a formula"
        ):
            lasts([(x, -1)], always=[made + 1 > 0])
        with pytest.raises(ChemError, match=r"cannot show|Do not let what moves choose a formula"):
            lasts(
                [(x, -1), (y, -1)], always=[y + 1 > 0], never_falls=[y - x >= 0], using=[made > 0]
            )


def test_a_root_written_by_its_bound_is_a_choice_that_the_motion_asks_again() -> None:
    """The root of 1/x^2 is written as 1/x because x is above zero, and x falls through zero."""
    x, y = unknown("x", above=0), unknown("y")
    made = sqrt(1 / x**2)
    chosen = re.escape("the root of '(1) / (x)^2'") + ".* was written as it is where 'x > 0'"
    with pytest.raises(ChemError, match=chosen + ".*which `lasts` moves"):
        lasts([(x, -1)], always=[made + 1 > 0])
    with pytest.raises(ChemError, match=chosen):
        lasts([(x, -1), (y, -1)], always=[y + 1 > 0], never_falls=[y - x >= 0], using=[made > 0])


def test_a_theorem_inside_a_block_says_what_is_wrong() -> None:
    source = (
        "from totum import *\nx = unknown('x')\n@theorem\ndef outer():\n    with given(x > 0):\n"
        "        @theorem\n        def inner():\n            return x > 0\n        return inner()\n"
    )
    [problem] = check(source).problems
    assert "starts with nothing given" in problem.message


# --- Any number of steps. ---


def test_a_sum_of_any_length_is_at_most_the_sum_of_its_sizes() -> None:
    """Each step adds c t, with t from 0 to 1, to the sum, and at least |c| to the bound."""
    total, bound = unknown("sum"), unknown("bound")
    c, size, t = unknown("c"), unknown("size"), unknown("t")
    small = [c <= size, -c <= size, t >= 0, t <= 1]
    assert repeats(
        [(total, total + c * t), (bound, bound + size)],
        start=[(total, 0), (bound, 0)],
        keeps=[total <= bound, -total <= bound],
        new=[c, size, t],
        each=small,
    )
    with pytest.raises(ChemError, match="is not kept by every step"):
        repeats(
            [(total, total + c * t), (bound, bound + size)],
            start=[(total, 0), (bound, 0)],
            keeps=[total <= bound, -total <= bound],
            new=[c, size, t],
            each=small[:-1],
        )


def test_cauchy_holds_for_any_number_of_directions() -> None:
    dot, one, two = unknown("xy"), unknown("xx"), unknown("yy")
    x, y = unknown("x"), unknown("y")
    assert repeats(
        [(dot, dot + x * y), (one, one + x**2), (two, two + y**2)],
        start=[(dot, 0), (one, 0), (two, 0)],
        keeps=[one >= 0, two >= 0, dot**2 <= one * two],
        new=[x, y],
        using=[2 * dot * x * y <= one * y**2 + two * x**2],
        example=[dot == 1, one == 2, two == 2, x == 1, y == 1],
    )


def test_a_formula_for_a_sum_is_shown_with_its_number_of_terms() -> None:
    """1 + 2 + ... + n = n (n + 1) / 2."""
    n, total = unknown("n"), unknown("total")
    steps = [(n, n + 1), (total, total + n + 1)]
    start = [(n, 0), (total, 0)]
    assert repeats(steps, start, keeps=[total == n * (n + 1) / 2])
    with pytest.raises(ChemError, match="is not so at the start"):
        repeats(steps, start, keeps=[total == n * (n + 1) / 2 + 1])
    with pytest.raises(ChemError, match="is not kept by every step"):
        repeats(steps, start, keeps=[total == n * n])


def test_steps_happen_at_once_and_go_through_roots_and_fractions() -> None:
    x, y = unknown("x", "m"), unknown("y", "m")
    one = quantity("1 m")
    # Each takes the place of the other. One after the other, both would end up the same.
    assert repeats([(x, y), (y, x)], [(x, one), (y, 2 * one)], keeps=[x + y == 3 * one])
    with given(x > 0):
        kept = [x > 0, sqrt(x / one) >= 1, one / x <= 1]
    assert repeats([(x, x + one)], [(x, one)], keeps=[kept[0], x >= one, *kept[1:]])


def test_a_bound_on_what_steps_change_is_not_used() -> None:
    x = unknown("x", above=0)
    with pytest.raises(ChemError, match="is not kept by every step"):
        repeats([(x, x - 1)], [(x, 5)], keeps=[x > 0])
    with given(x >= 3), pytest.raises(ChemError, match="is not kept by every step"):
        repeats([(x, x - 1)], [(x, 5)], keeps=[x > 0])


def test_what_is_given_of_a_new_number_is_not_used_for_the_later_ones() -> None:
    x, c = unknown("x"), unknown("c")
    with given(c >= 0):
        with pytest.raises(ChemError, match="is not kept by every step"):
            repeats([(x, x + c)], [(x, 0)], keeps=[x >= 0], new=[c])
        assert repeats([(x, x + c)], [(x, 0)], keeps=[x >= 0])  # The same c at each step.


def test_a_new_number_cannot_be_in_what_outlives_its_step() -> None:
    x, c = unknown("x"), unknown("c")
    for start, keeps in (([(x, c)], [x >= 0]), ([(x, 0)], [x >= c])):
        with pytest.raises(ChemError, match="is another number at each step"):
            repeats([(x, x + c)], start, keeps=keeps, new=[c], each=[c >= 0])


def test_steps_that_cannot_happen_are_refused() -> None:
    x, c = unknown("x"), unknown("c")
    with pytest.raises(ChemError, match="no step was found"):
        repeats([(x, x + c)], [(x, 0)], keeps=[x >= 0], new=[c], each=[c > 0, c < 0])


INVARIANTS = """
from totum import *
top, r = unknown("top", "m", above=0), unknown("r")
h, way, c = unknown("h", "m"), unknown("way", "m"), unknown("c", "m")
bounce = [(h, r * h), (way, way + 2 * h)]
dropped = [(h, r * top), (way, top)]

@theorem
def floor():
    with given(r >= 0, r < 1):
        return repeats(bounce, start=dropped, keeps=[h >= 0])

@theorem
def budget():
    with given(r >= 0, r < 1):
        return repeats(bounce, start=dropped, keeps=[(1 - r) * way + 2 * h == top * (1 + r)])

@theorem
def shrinks():
    with given(r >= 0):
        return repeats([(h, r * h)], [(h, top)], keeps=[h >= 0])
"""


def invariant_problems(body: str) -> list[str]:
    """What is wrong with a theorem `it`, written after the two invariants of a bouncing ball."""
    result = check(dedent(INVARIANTS) + "\n@theorem\ndef it():\n" + indent(dedent(body), "    "))
    return [problem.message for problem in result.problems]


def test_an_invariant_rests_on_earlier_ones_over_the_same_steps() -> None:
    """The way never goes past the sum, as it is the sum less what is left, and that is not < 0."""
    claim = "keeps=[(1 - r) * way <= top * (1 + r)]"
    assert (
        invariant_problems(f"""
        with given(r >= 0, r < 1):
            return repeats(bounce, start=dropped, {claim}, using=[floor, budget])
        """)
        == []
    )
    [alone] = invariant_problems(f"""
        with given(r >= 0, r < 1):
            return repeats(bounce, start=dropped, {claim})
        """)
    assert "is not kept by every step: it fails after" in alone


def test_a_step_that_does_not_keep_the_invariant_is_refused() -> None:
    """A rise that can fall below the floor at a step, as h - top can, is refused with a case."""
    x = unknown("x", "m")
    one = quantity("1 m")
    with (
        given(x >= 0),
        pytest.raises(ChemError, match=r"'x >= 0' is not kept by every step: it fails after x = "),
    ):
        repeats([(x, x - one)], [(x, 2 * one)], keeps=[x >= 0])


@pytest.mark.parametrize(
    ("body", "message"),
    [
        (
            "return repeats([(h, h / 2), (way, way + 2 * h)], dropped, keeps=[h >= 0], "
            "using=[floor])",
            "theorem 'floor' does not fit these steps: h does not start or change here as it does",
        ),
        (
            "return repeats([(h, r * h)], [(h, r * top)], keeps=[h >= 0], using=[floor])",
            "theorem 'floor' does not fit these steps: way changes there, and not here",
        ),
        (
            "return repeats([(h, r * h)], [(h, top)], keeps=[h >= 0], new=[r], each=[r >= 0], "
            "using=[shrinks])",
            "theorem 'shrinks' does not fit these steps: r is fixed there, and changes here",
        ),
        (
            "return repeats(bounce, dropped, keeps=[h >= 0], using=[floor.where([(r, r / 2)])])",
            "holds after any number of steps, so use it as it is, without `where`",
        ),
        (
            "return repeats(bounce, dropped, keeps=[h >= 0], using=[floor])",
            "cannot show 'r >= 0' here, and the induction that is used needs it; it fails for",
        ),
        (
            "with given(top > 0):\n    return show(h >= 0, using=[floor])",
            "theorem 'floor' does not fit here: cannot show 'r >= 0' here, and it was given",
        ),
    ],
)
def test_an_earlier_invariant_has_to_fit(body: str, message: str) -> None:
    [problem] = invariant_problems(body)
    assert message in problem


def test_an_invariant_gives_a_number_claim_only_at_the_first_step() -> None:
    """`show` takes what `repeats` keeps with the starting formulas put in, and not for any h.

    The invariant says h >= 0 after any number of steps, where h starts at r * top. So r * top >= 0
    follows from it, and h >= 0 for an h that nothing ties to the steps does not.
    """
    given = "with given(top > 0, r >= 0, r < 1):\n    "
    assert invariant_problems(given + "return show(r * top >= 0, using=[floor])") == []
    [problem] = invariant_problems(given + "return show(h >= 0, using=[floor])")
    assert "'h >= 0' does not hold in every case: it fails for h = -1000" in problem


def test_an_earlier_invariant_has_to_be_plain() -> None:
    program = """
        @theorem
        def rooted():
            with given(r >= 0, r < 1):
                return repeats(bounce, dropped, keeps=[h >= 0, sqrt(top**2 + h**2) >= h])

        @theorem
        def it():
            with given(r >= 0, r < 1):
                return repeats(bounce, dropped, keeps=[h >= 0], using=[rooted])
    """
    result = check(dedent(INVARIANTS) + dedent(program))
    [problem] = [problem.message for problem in result.problems]
    assert "has a root or divides by an unknown, which is not yet allowed" in problem


def test_what_an_earlier_invariant_takes_at_each_step_is_shown_here() -> None:
    """Its `each` is shown from what is known before the step: c >= 0, from c >= h and h >= 0."""
    program = """
        @theorem
        def climbs():
            return repeats([(way, way + c)], [(way, 0)], keeps=[way >= 0], new=[c], each=[c >= 0])

        @theorem
        def careful():
            return repeats(
                [(way, way + c), (h, h)], [(way, 0), (h, 0)], keeps=[h >= 0, 2 * way >= 0],
                new=[c], each=[c >= h], using=[climbs],
            )

        @theorem
        def careless():
            return repeats(
                [(way, way + c), (h, h)], [(way, 0), (h, 0)], keeps=[h >= 0, 2 * way >= 0],
                new=[c], using=[climbs],
            )
    """
    result = check(dedent(INVARIANTS) + dedent(program))
    [problem] = [problem.message for problem in result.problems]
    assert "cannot show 'c >= 0' here, and the induction that is used needs it" in problem
    assert "careful" not in problem


def test_steps_that_are_not_complete_are_refused() -> None:
    x, y, far = unknown("x"), unknown("y"), unknown("far", "m")
    cases: tuple[Any, ...] = (
        ([(x, x + 1)], [], [x >= 0], "where x starts"),
        ([(x, x + 1)], [(x, 0), (y, 0)], [x >= 0], "y has a start and no step"),
        ([(x, x + 1)], [(x, 0)], [], "say what each step keeps"),
        ([(x, far)], [(x, 0)], [x >= 0], "unit"),
        ([(x, x), (x, x + 1)], [(x, 0)], [x >= 0], "x has two steps"),
        ([(x**2, x)], [(x, 0)], [x >= 0], "only a single unknown"),
        ([(x, x + 1), (y, y)], [(x, y), (y, 0)], [x >= 0], "that changes with the steps"),
    )
    for steps, start, keeps, message in cases:
        with pytest.raises(ChemError, match=message):
            repeats(steps, start, keeps=keeps)
    with pytest.raises(ChemError, match="x changes in steps, so it cannot be new"):
        repeats([(x, x + 1)], [(x, 0)], keeps=[x >= 0], new=[x])


def test_nothing_stays_given_after_steps() -> None:
    x = unknown("x")
    assert repeats([(x, x + 1)], [(x, 0)], keeps=[x >= 0])
    with pytest.raises(ChemError, match="does not hold in every case"):
        bool(x >= 0)


def test_the_evidence_names_what_each_step_is_assumed_to_do() -> None:
    result = check(
        "from totum import *\nx, c, d = unknown('x'), unknown('c'), unknown('d', above=0)\n"
        "@theorem\ndef it():\n"
        "    steps = [(x, x + c + d)]\n"
        "    return repeats(steps, [(x, 0)], keeps=[x >= 0], new=[c, d], each=[c >= 0])\n"
    )
    assert result.problems == []
    text = str(result.theorems[0].evidence)
    assert "at every step: 'c >= 0'" in text
    assert "at every step: 'd > 0'" in text


def test_what_is_kept_has_a_value_after_each_step() -> None:
    x = unknown("x")
    with given(x > 0):
        kept = 1 / x > 0
    with pytest.raises(ChemError, match="by zero"):
        repeats([(x, x - 1)], [(x, 1)], keeps=[kept])
    with pytest.raises(ChemError, match="by zero"):
        repeats([(x, x + 1)], [(x, 0)], keeps=[kept])


# --- Ways to a false proof that a second review found. ---


@pytest.mark.parametrize(
    "spoil",
    [
        lambda x, y: abs(sqrt(x)),
        lambda x, y: sqrt(sqrt(x) ** 2),
        lambda x, y: sqrt(1 / sqrt(x) ** 2),
        lambda x, y: sqrt(sqrt(x) ** 2 * y**2),
        lambda x, y: sqrt(abs(sqrt(x)) ** 2),
        lambda x, y: sqrt(sqrt(x) * sqrt(x)),
        lambda x, y: sqrt(sqrt(x) ** 2 + sqrt(y) ** 2),
        lambda x, y: sqrt(1 / (sqrt(x) ** 2 + 1)),
        lambda x, y: sqrt(y**2 / x),
    ],
)
def test_a_root_of_a_root_does_not_make_it_a_root_of_anything(spoil: Any) -> None:
    """|sqrt(x)| is the root of x again. It was once taken to exist for every x, as y^2 >= 0 is."""
    x, y = unknown("x"), unknown("y")
    with given(x > 0, y > 0):
        root = sqrt(x)
        spoil(x, y)
    with pytest.raises(ChemError, match="cannot help"):
        show(x >= -5000, using=[root])
    with pytest.raises(ChemError, match="could be below"):
        show(root >= 0)


def test_a_root_over_a_root_is_not_sure_either() -> None:
    x, y = unknown("x"), unknown("y")
    with given(x > 0):
        root, larger = sqrt(x), sqrt(sqrt(x) ** 2 + y**2)
    for made in (root, larger):
        with pytest.raises(ChemError, match="could be below"):
            show(made >= 0)
    with pytest.raises(ChemError, match="cannot help"):
        show(x + y**2 >= -5, using=[larger])


def test_a_length_still_exists_in_every_case() -> None:
    x, y = unknown("x"), unknown("y")
    assert sqrt(x**2 + y**2) >= 0
    assert sqrt(sqrt(x**2 + y**2) ** 2 + 1) >= 1
    assert abs(abs(x)) >= x


@pytest.mark.parametrize(
    "spoil",
    [
        lambda y: sqrt(abs(2 / y)),
        lambda y: sqrt(y**2 * abs(2 / y)),
        lambda y: sqrt(abs(2 / y**3)),
        lambda y: sqrt(1 / abs(1 / (2 * y))),
    ],
)
def test_a_size_that_was_divided_by_does_not_make_a_root_sure(spoil: Any) -> None:
    """|2 / y| is written as 2 / y, and is that only where y > 0."""
    y = unknown("y")
    with given(y > 0):
        spoil(y)
        root = sqrt(2 * y)
    with pytest.raises(ChemError, match="could be below"):
        show(root >= 0)
    with pytest.raises(ChemError, match="cannot help"):
        show(y >= 0, using=[root])


@pytest.mark.parametrize(
    "spoil",
    [
        lambda root: sqrt(1 - 0 / root),
        lambda root: sqrt(1 / sqrt(1 / root**4)),
        lambda root: sqrt(2 + sqrt(1 / root**4)),
    ],
)
def test_a_root_that_was_divided_by_is_not_sure_either(spoil: Any) -> None:
    """Nothing is left on top that shows the root, but the formula still has no value without it."""
    x = unknown("x")
    with given(x > 0):
        root = sqrt(x)
        with given(root > 0):
            spoil(root)
    with pytest.raises(ChemError, match="could be below"):
        show(root >= 0)
    with pytest.raises(ChemError, match="cannot help"):
        show(x >= -5000, using=[root])


def test_a_sure_root_has_a_value_whatever_the_unknown_is() -> None:
    """The rule itself, for each pair of these, put together in three ways where y is above 0."""
    y, sure = unknown("y"), 0
    number = len(prover._names) - 1
    with given(y > 0):
        parts: list[Any] = [
            y**2,
            abs(y),
            abs(2 / y),
            1 / abs(y),
            sqrt(y) ** 2,
            1 / sqrt(y),
            1 + sqrt(2 * y) ** 2,
            1 - 0 / sqrt(y),
            sqrt(1 / sqrt(y) ** 4),
        ]
        for a, b in itertools.product(parts, parts):
            for made in (a * b, a + b, a / b):
                sqrt(made)
    for name in prover._names[number + 1 :]:
        if name.square is not None and name.sure:
            sure += 1
            for at in ("-50", "-2", "-1", "-1/9", "0", "1/9", "1", "50"):
                assert _value(name.square, {number: exact(at)}) >= 0, f"{name.text} at {at}"
    assert sure > 5


def _value(polynomial: Any, at: dict[int, Any]) -> Any:
    """A polynomial worked out, with the root of each name that is one.

    Roots carry a bound on their error, so a comparison that rounding could decide is refused.
    """
    total = exact("0")
    for monomial, number in polynomial.items():
        part = exact(str(number))
        for name, power in monomial:
            square = prover._names[name].square
            part *= (at[name] if square is None else sqrt(_value(square, at))) ** power
        total += part
    return total


def test_what_was_built_before_does_not_change_an_answer() -> None:
    """The root of x + w is one shared number, however it came about."""
    x, w = unknown("x"), unknown("w", above=1)

    def ask() -> bool:
        with given(x > 0):
            root = sqrt(x + w)
        try:
            return show(root >= 0)
        except ChemError:
            return False

    assert not ask()
    with given(x > 0):
        sqrt(sqrt(x) ** 2 + sqrt(w) ** 2)
    assert not ask()


def test_claims_can_come_one_at_a_time() -> None:
    """Looking at them once used them up, so that nothing was left to show."""
    x, rate = unknown("x"), unknown("p", above=0)
    with pytest.raises(ChemError, match="cannot show"):
        one_at_a_time: Any = (x > k for k in [0])
        lasts([(x, -rate)], always=one_at_a_time)
    one_at_a_time = (x >= k for k in [0])
    with pytest.raises(ChemError, match="does not fall"):
        lasts([(x, -rate)], always=[rate > 0], never_falls=one_at_a_time)
    with given(*(x > k for k in [1])):
        assert show(x > 0)


def test_a_motion_with_nothing_to_show_is_refused() -> None:
    x = unknown("x")
    with pytest.raises(ChemError, match="say what lasts"):
        lasts([(x, 1)], always=[])


def test_a_step_that_may_have_no_value_is_refused() -> None:
    """From x = 3 the fourth step would divide by zero, so there is no number of steps past it."""
    x, y = unknown("x", above=0), unknown("y")
    with pytest.raises(ChemError, match="y may have no value after a step"):
        repeats([(x, x - 1), (y, 1 / x)], [(x, 3), (y, 0)], keeps=[x <= 3])
    with pytest.raises(ChemError, match="y may have no value after a step"):
        repeats([(x, x - 1), (y, sqrt(x))], [(x, 3), (y, 0)], keeps=[x <= 3])
    assert repeats([(x, x + 1), (y, 1 / x)], [(x, 3), (y, 0)], keeps=[x >= 3, y <= 1])


def test_what_is_so_at_each_step_can_come_one_at_a_time() -> None:
    x, part = unknown("x"), unknown("part")
    one_at_a_time: Any = (part >= k for k in [0])
    assert repeats([(x, x + part)], [(x, 0)], keeps=[x >= 0], new=[part], each=one_at_a_time)


def test_a_step_does_not_make_a_root_sure() -> None:
    """Putting sqrt(x) in for y makes a root of sqrt(x)^2. That says nothing about other x."""
    x, y = unknown("x", above=0), unknown("y")
    assert repeats([(y, sqrt(x))], [(y, 0)], keeps=[abs(y) >= 0])
    assert repeats([(y, 2 / x)], [(y, 0)], keeps=[sqrt(abs(y)) >= 0])
    for root in (sqrt(x), sqrt(2 * x)):
        with pytest.raises(ChemError):
            lasts([(x, -1)], always=[root + 1 > 0])
    with pytest.raises(ChemError):
        repeats([(x, x - 1)], [(x, 0)], keeps=[x >= -5000], using=[sqrt(x)])


@pytest.mark.parametrize("start", [lambda a: 1 / a, lambda a: sqrt(a)])
def test_a_start_that_may_have_no_value_is_refused(start: Any) -> None:
    """It had one where it was written down. No claim in `keeps` has to mention it."""
    a, y, z = unknown("a"), unknown("y"), unknown("z")
    with given(a > 0):
        first = start(a)
        assert repeats([(z, z + y**2), (y, y)], [(z, 0), (y, first)], keeps=[z >= 0])
    with pytest.raises(ChemError, match="y may have no value at the start"):
        repeats([(z, z + y**2), (y, y)], [(z, 0), (y, first)], keeps=[z >= 0])
    with pytest.raises(ChemError, match="y may have no value at the start"):
        repeats([(y, y)], [(y, first)], keeps=[y - y >= 0])  # There is no y left in this claim.


def test_a_start_made_in_another_theorem_is_looked_at_again() -> None:
    program = dedent(
        """
        from totum import *

        x, y, c = unknown("x"), unknown("y"), unknown("c")
        made = []


        @theorem
        def one():
            with given(c > 0):
                made.append(1 / c)
                return show(1 / c > 0)


        @theorem
        def two():
            return repeats([(x, x + 1), (y, y)], [(x, 0), (y, made[0])], keeps=[x >= 0])
        """
    )
    problems = check(program).problems
    assert any("y may have no value at the start" in problem.message for problem in problems)


def test_putting_formulas_in_does_not_make_a_root_sure() -> None:
    """The root of y goes along unchanged while z is put in. It still has no value for y < 0."""
    y, z = unknown("y"), unknown("z")
    with given(y >= 0):
        root = sqrt(y)
        keeps = [sqrt(z**2 + sqrt(y) ** 2) >= 0]
        assert repeats([(z, z + 1)], start=[(z, 0)], keeps=keeps)
    with pytest.raises(ChemError):
        show(y >= 0, using=[root >= 0, root])


def test_a_zero_with_another_unit_is_not_a_plain_zero() -> None:
    """A 0 without a unit fits any unknown, as the empty sum does. A 0 with a unit has that one."""
    length, time = unknown("l", "m"), unknown("t", "s")
    nothing, zero = quantity("0 s"), quantity("0 m")
    with pytest.raises(ChemError, match="l would change its unit"):
        repeats([(length, nothing)], start=[(length, 0)], keeps=[length >= zero])
    with pytest.raises(ChemError, match="l would change its unit"):
        repeats([(length, length)], start=[(length, nothing)], keeps=[length >= zero])
    with pytest.raises(ChemError, match="another unit of time"):
        change(length, [(time, quantity("1")), (length, quantity("0 kg"))])
    assert repeats([(length, 0)], start=[(length, 0)], keeps=[length >= zero])
    assert repeats([(length, zero)], start=[(length, zero)], keeps=[length >= zero])
    assert show(change(length, [(time, quantity("1")), (length, 0)]) == 0)
    still = [(time, quantity("1")), (length, quantity("0 m/s"))]
    assert show(change(length, still) == quantity("0 m/s"))


def test_what_falls_at_a_fixed_rate_gets_there() -> None:
    place, pace = unknown("x", "m"), unknown("v", "m/s")
    slowest = unknown("w", "m/s", above=0)
    assert happens(
        place <= quantity("0 m"),
        [(place, pace), (pace, unknown("a", "m s^-2"))],
        counts_down=place,
        by=slowest,
        throughout=[pace <= -slowest],
    )


def test_a_gap_that_bends_in_closes_in_two_parts() -> None:
    """First it comes to shrink by at least 1 m/s, and then it closes."""
    gap, pace, bend = unknown("s", "m"), unknown("v", "m/s"), unknown("s''", "m s^-2")
    least, one = unknown("k", "m s^-2", above=0), quantity("1 m/s")
    motion = [(gap, pace), (pace, bend), (bend, unknown("s'''", "m s^-3"))]
    assert happens(
        pace <= -one, motion, counts_down=pace + one, by=least, throughout=[bend <= -least]
    )
    assert happens(
        gap <= quantity("0 m"), motion, counts_down=gap, by=one, throughout=[pace <= -one]
    )


def test_something_that_slows_down_for_ever_need_not_get_there() -> None:
    """x' = -x falls all the time, and never reaches 0. The rate has to be a fixed number."""
    x, rate = unknown("x"), unknown("k", above=0)
    with pytest.raises(ChemError, match="may fall more slowly"):
        happens(x <= 0, [(x, -x)], counts_down=x, by=rate)
    with pytest.raises(ChemError, match="changes with time"):
        happens(x <= 0, [(x, -x)], counts_down=x, by=x)
    assert happens(x <= 1, [(x, -x)], counts_down=x, by=1)


def test_a_count_that_has_no_end_shows_nothing() -> None:
    x, y = unknown("x"), unknown("y")
    with pytest.raises(ChemError, match="may be below zero"):
        happens(y <= 0, [(x, -1), (y, 0)], counts_down=x, by=1)


def test_a_rate_has_to_be_above_zero() -> None:
    x = unknown("x")
    for by in (0, unknown("k")):
        with pytest.raises(ChemError, match="above zero"):
            happens(x <= 0, [(x, 0)], counts_down=x, by=by)


def test_what_is_given_at_the_start_does_not_help_it_happen() -> None:
    """The speed is at least 1 at the start only, and then nobody knows."""
    x, pace = unknown("x"), unknown("v")
    with given(pace <= -1), pytest.raises(ChemError, match="may fall more slowly"):
        happens(x <= 0, [(x, pace), (pace, unknown("a"))], counts_down=x, by=1)
    below = unknown("u", above=0)
    with pytest.raises(ChemError, match="may be below zero"):
        happens(below >= 5, [(below, -1)], counts_down=below, by=1)


def test_a_count_without_a_value_is_refused() -> None:
    """It had one where it was written down, and that may have been true at the start only."""
    x = unknown("x")
    with given(x > 0):
        part = 1 / x
    with pytest.raises(ChemError, match="may have no value"):
        happens(x <= -1, [(x, -1)], counts_down=part, by=1)
    with given(x >= 0):
        root = sqrt(x)
    with pytest.raises(ChemError, match="may have no value"):
        happens(x <= -1, [(x, -1)], counts_down=root, by=1)


def test_what_is_assumed_until_it_happens_is_listed_and_has_to_be_possible() -> None:
    program = dedent(
        """
        from totum import *
        x, v = unknown("x"), unknown("v")


        @theorem
        def it_gets_there():
            return happens(x <= 0, [(x, v)], counts_down=x, by=1, throughout=[v <= -1])
        """
    )
    result = check(program)
    assert result.problems == []
    [evidence] = result.evidence
    assert evidence.assumed == ["at every moment until then: '- 1 - v >= 0'"]
    x, v = unknown("x"), unknown("v")
    with pytest.raises(ChemError, match="no state was found"):
        happens(x <= 0, [(x, v)], counts_down=x, by=1, throughout=[v <= -1, v >= 1])


def test_units_of_a_count_and_its_rate_have_to_fit() -> None:
    x = unknown("x", "m")
    with pytest.raises(ChemError, match="`by` has the wrong unit"):
        happens(x <= quantity("0 m"), [(x, quantity("-1 m/s"))], counts_down=x, by=quantity("1 m"))


def test_a_goal_is_one_claim() -> None:
    x = unknown("x")
    for goal in (True, [x <= 0], x):
        with pytest.raises(ChemError, match="goal"):
            happens(goal, [(x, -1)], counts_down=x, by=1)


def test_what_is_taken_for_true_is_put_back_after_a_failure() -> None:
    x = unknown("x")
    with pytest.raises(ChemError):
        happens(x <= 0, [(x, 1)], counts_down=x, by=1, throughout=[x >= 3])
    with pytest.raises(ChemError):
        show(x >= 3)


def test_a_strict_goal_is_met_after_the_time_and_not_by_it() -> None:
    """From y = 5 the time is 5, and y is 0 then. So y < 0 comes only after it."""
    y, clock = unknown("y"), unknown("t")
    motion = [(y, -1), (clock, 1)]
    assert happens(y < 0, motion, counts_down=y, by=1)
    assert lasts(motion, always=[], never_falls=[y >= 5 - clock])
    with given(clock <= 5, y >= 5 - clock):
        assert show(y >= 0)


def test_claims_that_are_not_in_a_list_are_refused_with_a_message() -> None:
    x = unknown("x")
    for wrong in (3, x >= 0):
        with pytest.raises(ChemError, match="`throughout` takes a list of claims"):
            happens(x <= 0, [(x, -1)], counts_down=x, by=1, throughout=wrong)  # type: ignore[arg-type]
        with pytest.raises(ChemError, match="`always` takes a list of claims"):
            lasts([(x, 1)], always=wrong)  # type: ignore[arg-type]
        with pytest.raises(ChemError, match="`using` takes a list"):
            show(x**2 >= 0, using=wrong)  # type: ignore[arg-type]
    step: list[object] = [(x, x + 1)]
    for word in ("steps", "start", "keeps", "new", "each"):
        asked: dict[str, object] = {"steps": step, "start": [(x, 0)], "keeps": [x >= 0], word: 3}
        with pytest.raises(ChemError, match=f"`{word}` takes a list"):
            repeats(**asked)  # type: ignore[arg-type]


@pytest.mark.parametrize(
    ("claim", "fixed"),
    [
        # v is only a rate, and only seen at one moment at a time. It may change as it likes.
        ("happens(x <= 0, [(x, v)], counts_down=x, by=1, throughout=[v <= -1])", ""),
        ("lasts([(x, v)], always=[], never_falls=[x >= 0], throughout=[v >= 0])", ""),
        ("happens(x + v <= 0, [(x, -1)], counts_down=x, by=1, throughout=[v <= 0])", ""),
        # It is part of what is followed, or of the rate that has to be fixed.
        ("lasts([(x, v**2)], always=[], never_falls=[x + v >= 0])", "v"),
        ("happens(x <= 0, [(x, v)], counts_down=x, by=-v, throughout=[v < 0])", "v"),
        ("happens(v <= 0, [(x, -1)], counts_down=x + v, by=1, throughout=[x + v >= 0])", "v"),
        ("lasts([(x, 1)], always=[], never_falls=[x + root >= 0])", "area"),
        # It is above a number, or something is given about it, and that is used at every moment.
        ("happens(x <= 0, [(x, v)], counts_down=x, by=low, throughout=[v <= -low])", "low"),
        ("lasts([(x, low)], always=[], never_falls=[x >= 0])", "low"),
    ],
)
def test_the_evidence_names_what_has_to_be_fixed(claim: str, fixed: str) -> None:
    start = dedent(
        """
        from totum import *
        x, v = unknown("x"), unknown("v")
        low, root = unknown("low", above=0), sqrt(unknown("area", above=0))


        @theorem
        def it():
        """
    )
    result = check(f"{start}    return {claim}\n")
    assert result.problems == []
    named = [one for one in result.evidence[0].assumed if "fixed" in one]
    assert named == ([f"taken as fixed, having no rate: {fixed}"] if fixed else [])
    given = check(f"{start}    with given(v <= -1):\n        return {claim}\n")
    if given.problems == [] and re.search(r"\bv\b", claim):
        names = given.evidence[0].assumed[-1].removeprefix("taken as fixed, having no rate: ")
        assert names.split(", ") == sorted({*fixed.split(", "), "v"} - {""})


def test_what_is_known_at_the_start_only_is_refused_once_it_has_a_rate() -> None:
    """With speed = -e^(-t) and gap = 1 + e^(-t), the gap never closes."""
    gap, speed = unknown("gap"), unknown("speed")
    with pytest.raises(ChemError, match="changes with time"):
        happens(
            gap <= 0,
            [(gap, speed), (speed, -speed)],
            counts_down=gap,
            by=-speed,
            throughout=[speed < 0, gap >= 0],
        )


def test_a_helper_can_show_that_something_happens() -> None:
    """The fall is - (v + k)^5, a product of five given things, and the search stops at four."""
    x, pace, least = unknown("x"), unknown("v"), unknown("k", above=0)

    def ask(using: list[object]) -> bool:
        return happens(
            x <= 0,
            [(x, (pace + least) ** 5 - least), (pace, unknown("a"))],
            counts_down=x,
            by=least,
            throughout=[pace <= -least],
            using=using,
        )

    with pytest.raises(ChemError, match="may fall more slowly"):
        ask([])
    assert ask([(pace + least) ** 4 >= 0])


def test_a_state_that_is_hard_to_find_can_be_named_for_what_happens() -> None:
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    nature = [x**2 + y**2 == 25, x * y == 12]
    with pytest.raises(ChemError, match="no state was found"):
        happens(z <= 0, [(z, -1)], counts_down=z, by=1, throughout=nature)
    case = [x == 3, y == 4, z == 1]
    assert happens(z <= 0, [(z, -1)], counts_down=z, by=1, throughout=nature, example=case)


def test_after_something_happens_its_numbers_are_as_before() -> None:
    """What x is `above` is not used while x moves, and is used again after that."""
    x = unknown("x", above=0)
    assert happens(x <= 1, [(x, -1)], counts_down=x - 1, by=1)
    assert show(x > 0)
    with pytest.raises(ChemError):
        happens(x <= 1, [(x, 1)], counts_down=x - 1, by=1)
    assert show(x > 0)


def test_one_claim_can_say_why_another_has_a_value() -> None:
    """1 / x needs x > 0, which is said last, and 1 / (1 / x - 1) needs both of the others."""
    x, y = unknown("x"), unknown("y")
    with given(x > 0):
        part = 1 / x
        with given(part > 1):
            whole = 1 / (part - 1)
    moving = [(y, -1), (x, unknown("x'"))]
    nature = [whole >= 0, part > 1, x > 0]
    assert happens(y <= 0, moving, counts_down=y, by=1, throughout=nature)


def test_a_goal_that_is_always_true_is_not_waited_for() -> None:
    x = unknown("x")
    with pytest.raises(ChemError, match="If the goal is always true, `show` it"):
        happens(x**2 >= 0, [(x, -1)], counts_down=x, by=1)


def test_a_definite_integral_is_the_antiderivative_at_the_ends() -> None:
    """FTC2 for the exhibited F = x^2 / 2, whose rate is x."""
    u = unknown("u")
    area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
    assert show(area == exact("9/2"))


def test_an_integral_changes_with_a_value_at_its_end() -> None:
    """The integral of t by u is t, so it changes with t when the motion makes t move."""
    u, t = unknown("u"), unknown("t")
    area = integral(t * u, [(u, 1)], by=u, start=0, end=1)
    assert show(change(area, [(u, 1), (t, 1)]) == 1)


def test_a_definite_integral_needs_a_parameter_that_changes_at_the_rate_one() -> None:
    u = unknown("u")
    with pytest.raises(ChemError, match="has to change at the rate 1"):
        integral(u**2 / 2, [(u, 2)], by=u, start=0, end=3)
    with pytest.raises(ChemError, match="has to change at the rate 1"):
        integral(u**2 / 2, [], by=u, start=0, end=3)


def test_an_integral_antiderivative_may_not_depend_on_a_changing_name() -> None:
    """st' = u, st(0) = 0, st(3) = 100: refused, because st would move along the integral."""
    u, st = unknown("u"), unknown("st")
    with pytest.raises(ChemError, match="may depend only on"):
        integral(st, [(u, 1), (st, u)], by=u, start=0, end=3)


def test_an_integral_antiderivative_may_depend_on_a_name_fixed_along_it() -> None:
    u, t = unknown("u"), unknown("t")
    area = integral(t * u, [(u, 1)], by=u, start=0, end=1)
    assert show(area == t)


def test_the_ends_of_an_integral_do_not_change() -> None:
    u, st = unknown("u"), unknown("st")
    with pytest.raises(ChemError, match="does not change"):
        integral(u, [(u, 1), (st, 1)], by=u, start=st, end=3)
    with pytest.raises(ChemError, match="does not change"):
        integral(u, [(u, 1), (st, 1)], by=u, start=0, end=st)


def test_an_integral_takes_a_fraction_or_a_root_only_between_ends_that_give_it_a_value() -> None:
    u = unknown("u")
    with given(u > 0):
        assert integral(1 / u, [(u, 1)], by=u, start=1, end=2) == exact("-1/2")
    with given(u >= 0), pytest.raises(ChemError, match="a value at every point between its ends"):
        integral(sqrt(u), [(u, 1)], by=u, start=0, end=1)


def test_an_integral_takes_no_exact_angle_or_whole_number() -> None:
    u = unknown("u")
    with pytest.raises(ChemError, match="polynomial in unknowns"):
        integral(sin(angle("theta")) * u, [(u, 1)], by=u, start=0, end=1)
    for fixed in (pi_angle, integer("k")):
        with pytest.raises(ChemError, match="whole number, or exact angle"):
            integral(fixed * u, [(u, 1)], by=u, start=0, end=1)


def test_an_integral_is_not_over_another_integral() -> None:
    u = unknown("u")
    area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
    with pytest.raises(ChemError, match="over one unknown"):
        integral(area, [(u, 1)], by=area, start=0, end=3)
    with pytest.raises(ChemError, match="rate in an integral"):
        integral(u, [(u, 1), (area, 1)], by=u, start=0, end=3)


def test_an_integral_cannot_be_put_in_for_another_name_yet() -> None:
    u = unknown("u")
    area = integral(u**2 / 2, [(u, 1)], by=u, start=0, end=3)
    (name,) = prover._names_in(area.top)
    with pytest.raises(ChemError, match="cannot be put in"):
        prover._replaced(area, {name.number: unknown("v")})


@pytest.mark.parametrize(
    "name",
    [
        "x\n so: 1 == 2",
        "-1",
        "1 - 2",
        "2 > 3 and 1",
        "0",
        "\N{CYRILLIC SMALL LETTER HA}",
        "x  y",
        " x",
        "x=1",
    ],
)
def test_an_unknown_cannot_be_named_what_could_pass_for_part_of_a_claim(name: str) -> None:
    with pytest.raises(ChemError, match="cannot name an unknown"):
        unknown(name)
    with pytest.raises(ChemError, match="cannot name an unknown"):
        integer(name)


def test_an_unknown_is_still_named_by_words_and_marks() -> None:
    for name in ("x", "G M", "R'", "2^n", "|V|", "far rate"):
        assert str(unknown(name)) == name
