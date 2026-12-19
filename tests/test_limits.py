"""Where something settles: what is shown of a limit, and above all what must not be."""

from collections.abc import Iterator
from textwrap import dedent, indent
from typing import Any

import pytest

from totum import ChemError, certificates, given, joins, settles, sqrt, unknown
from totum.checker import Result, check
from totum.evidence import gather
from totum.prover import Claim, Unknown, nothing_given
from totum.witness import Book

x, v, a = unknown("x", "m"), unknown("v", "m/s"), unknown("a", "m s^-2")
last, margin = unknown("w", "m/s"), unknown("e", "m/s", above=0)
least = unknown("least", "m/s")
MOTION = [(x, v), (v, a)]


@pytest.fixture(autouse=True)
def _inside_a_claim(request: pytest.FixtureRequest) -> Iterator[None]:
    """`settles` is refused outside a claim, so each test is the body of one."""
    with gather("a test", request.function.__code__), nothing_given():
        yield


def test_what_never_rises_and_has_a_floor_settles() -> None:
    assert settles(
        v, MOTION, at=last, within=margin, never_below=0, throughout=[v >= 0 * v, a <= 0 * a]
    )


def test_what_never_falls_and_has_a_ceiling_settles() -> None:
    assert settles(
        v, MOTION, at=last, within=margin, never_above=least, throughout=[v <= least, a >= 0 * a]
    )


def test_a_formula_settles_and_may_have_a_root_or_a_division() -> None:
    p, q = unknown("p", above=0), unknown("q")
    n, e = unknown("n"), unknown("e", above=0)
    with given(q > 0):
        root, over = sqrt(q), 1 / q
    rates = [(q, p)]
    assert settles(over, rates, at=n, within=e, never_below=0, throughout=[q > 0])
    there = unknown("n2")
    assert settles(-root, [(q, -p)], at=there, within=e, never_above=0, throughout=[q > 0])


def test_what_may_rise_is_refused_with_a_case() -> None:
    with pytest.raises(ChemError, match=r"never rises: its change is a; it fails for .*a = "):
        settles(v, MOTION, at=last, within=margin, never_below=0, throughout=[v >= 0 * v])


def test_what_may_fall_is_refused_under_a_ceiling() -> None:
    with pytest.raises(ChemError, match="cannot show that 'v' never falls"):
        settles(v, MOTION, at=last, within=margin, never_above=least, throughout=[v <= least])


def test_what_has_no_floor_is_refused_with_a_case() -> None:
    """With x' = -1, x never rises, and comes near to no number."""
    with pytest.raises(ChemError, match="cannot show that 'v' never passes '0'; it fails for v = "):
        settles(v, MOTION, at=last, within=margin, never_below=0, throughout=[a <= 0 * a])


def test_a_floor_that_sinks_is_no_floor() -> None:
    """x' = -1 stays above y with y' = -2, and has no limit."""
    s, y, n = unknown("s"), unknown("y"), unknown("n")
    e = unknown("e", above=0)
    with pytest.raises(ChemError, match="'y' changes with time, and what it never passes has to"):
        settles(s, [(s, -1), (y, -2)], at=n, within=e, never_below=y, throughout=[s >= y])


def test_one_bound_is_asked_for() -> None:
    both: dict[str, Any] = {"never_below": 0, "never_above": 1}
    for bounds in ({}, both):
        with pytest.raises(ChemError, match="say what it never falls below"):
            settles(v, MOTION, at=last, within=margin, **bounds)


@pytest.mark.parametrize(
    ("at", "within", "message"),
    [
        (unknown("w", "m/s", above=0), margin, "w is above 0 by its own bound, and nothing"),
        (last, unknown("e", "m/s"), "the margin has to be above zero"),
        (last, unknown("e", "m/s", above=-1), "the margin has to be above zero"),
        (last, 1, "`within` takes a single unknown of its own, and not 1"),
        (2 * last, margin, "`at` takes a single unknown of its own, and not 2 w"),
        (margin, margin, "above 0 by its own bound"),
        (v, margin, "two numbers that do not change with time"),
        (least, margin, "'least' has least or e in it"),
    ],
)
def test_the_limit_and_the_margin_are_new_numbers(at: object, within: object, message: str) -> None:
    with pytest.raises(ChemError, match=message):
        settles(
            v, MOTION, at=at, within=within, never_below=least, throughout=[v >= least, a <= 0 * a]
        )


def test_nothing_may_be_assumed_of_the_limit_or_the_margin() -> None:
    """That v is always above `w` would be a floor that only a limit gives."""
    with pytest.raises(ChemError, match=r"has w or e in it\. What settles, its bound"):
        settles(
            v, MOTION, at=last, within=margin, never_below=0, throughout=[v >= last, a <= 0 * a]
        )
    with given(last > 0), pytest.raises(ChemError, match="use this theorem in `joined`"):
        settles(v, MOTION, at=last, within=margin, never_below=0, throughout=[v >= 0, a <= 0])
    with pytest.raises(ChemError, match="has w or e in it"):
        settles(
            v + margin,
            MOTION,
            at=last,
            within=margin,
            never_below=0,
            throughout=[v >= 0, a <= 0],
        )


def test_what_is_given_about_the_start_is_not_used() -> None:
    with given(v >= 0), pytest.raises(ChemError, match="never passes '0'"):
        settles(v, MOTION, at=last, within=margin, never_below=0, throughout=[a <= 0])


def test_a_state_has_to_be_possible() -> None:
    with pytest.raises(ChemError, match="no state was found that meets all claims"):
        settles(v, MOTION, at=last, within=margin, never_below=0, throughout=[v > 0, v < 0])


def test_what_settles_needs_a_value_at_every_moment() -> None:
    q: Unknown = unknown("q")
    with given(q > 0):
        over = 1 / q
    with pytest.raises(ChemError, match="may have no value at some moment"):
        settles(over, [(q, 1)], at=unknown("n"), within=unknown("e", above=0), never_below=0)


# --- Put together with other theorems. ---

HEAD = """
from totum import *
x, v, a = unknown("x"), unknown("v"), unknown("a")
y, u, b = unknown("y"), unknown("u"), unknown("b")
w, z, n = unknown("w"), unknown("z"), unknown("n")
e, far = unknown("e", above=0), unknown("far")
A = [(x, v), (v, a)]
both = [*A, (y, u), (u, b)]

@theorem
def slows():
    return settles(v, A, at=w, within=e, never_below=0, throughout=[v >= 0, a <= 0])

@theorem
def gets_there():
    with given(w > 0):
        return happens(x >= far, A, counts_down=far - x, by=w, throughout=[v >= w])
"""
NEEDS = "throughout=[v >= 0, a <= 0]"


def run(body: str) -> Result:
    return check(dedent(HEAD) + dedent(body), "limits.totum.py")


def join(arguments: str, around: str = "") -> Result:
    call = f"return joined({arguments})"
    inside = f"{around}\n    {call}" if around else call
    return run("\n@theorem\ndef whole():\n" + indent(inside, "    ") + "\n")


def why(result: Result) -> str:
    assert result.problems, "it was accepted"
    return result.problems[0].message


def written(result: Result) -> dict[str, Any]:
    assert result.ok, result.problems
    book = Book()
    book.add(result.theorems[-1])
    data = book.data()
    assert not certificates.check(data).problems
    return data


def test_a_limit_can_be_used_by_the_next_theorem() -> None:
    """If the speed settles above zero, then it gets as far as you like, at that speed."""
    result = join(f"[slows, gets_there], A, once=[x >= far], {NEEDS}", "with given(w > 0):")
    [(_, [lines])] = certificates.check(written(result)).theorems
    assert "w is where v settles" in lines
    assert result.theorems[-1].evidence.assumed == [
        "given: 'w > 0'",
        "at every moment: 'v >= 0'",
        "at every moment: '- a >= 0'",
        "taken as fixed, having no rate: e, far",
        "the motion goes on until: 'x - far >= 0'",
        "'w' is the number at which 'v' settles",
    ]


def test_the_limit_is_not_said_to_be_reached_or_to_be_above_the_floor() -> None:
    """v = 1 / (1 + t) is always above 0, and settles at 0."""
    above = "throughout=[v > 0, a <= 0]"
    assert join(f"[slows], A, always=[v >= w, w >= 0, v < w + e], {above}").ok
    for claim in ("w > 0", "v <= w", "v > w", "w >= e", "w == 0"):
        assert "cannot show" in why(join(f"[slows], A, always=[{claim}], {above}"))


def test_it_comes_near_only_later() -> None:
    assert "it has to be true when that begins" in why(
        run(f"""
            @theorem
            def near():
                return lasts(A, always=[], never_falls=[w + e >= v], throughout=[a <= 0])

            @theorem
            def whole():
                return joined([near, slows], A, always=[w + e >= v], {NEEDS})
            """)
    )


def test_what_was_true_at_the_start_may_be_over_once_it_settles() -> None:
    once = "[slows], A, start=[x == 0], once=[{}], " + NEEDS
    assert join(once.format("v < w + e")).ok
    assert "cannot show" in why(join(once.format("x == 0")))


def test_a_limit_is_not_there_because_something_is_assumed_of_it() -> None:
    """v = -t has no floor. That it stays above `w` cannot be what makes it settle at `w`."""
    floor = """
        @theorem
        def slows_to():
            return settles(v, A, at=w, within=e, never_below=n, throughout=[v >= n, a <= 0])

        @theorem
        def whole():
            return joined([{}], A, always=[{}], throughout=[v >= w, a <= 0])
        """
    assert "cannot show 'v - w >= 0' here" in why(
        run(floor.format("slows_to.where([(n, w)])", "v >= w"))
    )
    assert "cannot show 'v - n >= 0' here" in why(run(floor.format("slows_to", "v >= w")))


def test_what_is_assumed_of_a_limit_counts_once_it_is_there() -> None:
    assert join(f"[slows], A, always=[v > 1], {NEEDS}", "with given(w > 1):").ok


def test_one_name_does_not_stand_for_two_limits() -> None:
    other = "slows.where([(x, y), (v, u), (a, b){}])"
    needs = "throughout=[v >= 0, a <= 0, u >= 0, b <= 0]"
    two = f"[slows, {other.format('')}], both, always=[u >= w], {needs}"
    assert "w already stands for where 'v' settles, so give another name to where 'u'" in why(
        join(two)
    )
    apart = f"[slows, {other.format(', (w, z)')}], both, always=[u >= z, v >= w], {needs}"
    assert len(written(join(apart))["statements"][-1]["limits"]) == 2


def test_one_limit_may_be_used_with_two_margins() -> None:
    again = "slows.where([(e, e / 3)])"
    result = join(f"[slows, {again}], A, always=[v < w + e / 2], {NEEDS}")
    assert len(written(result)["statements"][-1]["limits"]) == 1


def test_only_another_unknown_stands_for_a_limit() -> None:
    put = "[slows.where([(w, {})])], A, always=[v >= 0], " + NEEDS
    message = "w is the number at which something settles, and not any number"
    assert message in why(join(put.format("5")))
    assert message in why(join(put.format("2 * z")))
    assert "e is above 0 by its own bound" in why(join(put.format("e")))
    assert "v stands for where something settles, so it cannot change" in why(join(put.format("v")))
    assert join(put.format("z")).ok


def test_the_rates_are_without_the_limit() -> None:
    """With v' = w - 2 - v, v settles at w - 2 for every `w`, and not at `w`."""
    body = """
        @theorem
        def whole():
            moved = slows.where([(a, w - 2 - v)])
            return joined([moved], [(x, v), (v, w - 2 - v)], always=[v >= w],
                          throughout=[v >= 0, w - 2 - v <= 0])
        """
    assert "w stands for where something settles, so it cannot change, or be in the rates" in why(
        run(body)
    )


def test_what_settles_may_have_an_earlier_limit_in_it_and_no_later_one() -> None:
    body = """
        @theorem
        def slides():
            return settles(x - z * n, [(x, v), (n, 1)], at=far, within=e, never_below=0,
                           throughout=[x - z * n >= 0, v <= z])

        @theorem
        def speeds():
            return settles(-v, A, at=w, within=e, never_below=-1, throughout=[v <= 1, a >= 0])

        @theorem
        def whole():
            return joined([{}], [*A, (n, 1)], always=[x - w * n >= far],
                          throughout=[v <= 1, a >= 0, x - w * n >= 0, v <= w])
        """
    there = "slides.where([(z, w)])"
    assert run(body.format(f"speeds, {there}")).ok
    late = why(run(body.format(f"{there}, speeds")))
    assert "cannot show" in late or "was not shown to be there before" in late


def test_a_joined_theorem_keeps_what_its_limit_stands_for() -> None:
    """Otherwise the second would be about any `w`, such as one that v is not above."""
    body = f"""
        @theorem
        def first():
            return joined([slows], A, always=[v >= w], {NEEDS})

        @theorem
        def whole():
            return joined([first.where([(w, {{}})])], A, always=[v >= 5], {NEEDS})
        """
    assert "and not any number" in why(run(body.format("5")))
    again = run(body.format("z").replace("v >= 5", "v >= z"))
    assert len(written(again)["statements"][-1]["limits"]) == 1
    both = f"""
        @theorem
        def first():
            return joined([slows], A, always=[v >= w], {NEEDS})

        @theorem
        def whole():
            return joined([first, slows], A, always=[v >= w], {NEEDS})
        """
    assert run(both).ok


def test_a_theorem_about_a_limit_is_not_one_about_numbers() -> None:
    assert "is about a motion; give `rates` to `show` or use `joined`" in why(
        run("@theorem\ndef whole():\n    return show(w >= 0, using=[slows])\n")
    )


ALSO = """
@theorem
def speeds_up():
    return settles(v, A, at=w, within=e, never_above=1, throughout=[v <= 1, a >= 0])

@theorem
def other_slows():
    return settles(u, [(u, b)], at=w, within=e, never_below=0, throughout=[u >= 0, b <= 0])
"""


def test_one_claim_does_not_use_one_name_for_two_limits() -> None:
    """Each is so by itself. Together they would say that v and u settle at the same number."""
    message = "'w' is already the number at which 'v' settles here, so give another name"
    for both in (
        "slows() and other_slows()",
        "joined([slows], A, always=[v >= w], throughout=[v >= 0, a <= 0]) and other_slows()",
    ):
        assert message in why(run(ALSO + f"\n@theorem\ndef whole():\n    return {both}\n"))
    inside = """
        @theorem
        def whole():
            return settles(
                v, both, at=w, within=e, never_below=0, throughout=[v >= 0, a <= 0]
            ) and settles(u, both, at=w, within=e, never_below=0, throughout=[u >= 0, b <= 0])
        """
    assert message in why(run(inside))
    assert run(ALSO + "\n@theorem\ndef whole():\n    return slows() and speeds_up()\n").ok


def test_what_is_assumed_of_a_limit_has_to_be_possible() -> None:
    """It settles at 0 or above, so from w < 0 anything would follow."""
    for around, more in (("with given(w < 0):", ""), ("", ", w == 5, v <= 3")):
        result = join(f"[slows], A, always=[v == 7], throughout=[v >= 0, a <= 0{more}]", around)
        assert "no state was found in which what is assumed of w fits what was shown" in why(result)


def test_a_start_says_nothing_of_a_limit() -> None:
    """What settles is near its limit only later, and what was so at the start is then forgotten."""
    result = join(f"[slows], A, always=[v > 0], start=[w > 0], {NEEDS}")
    assert "'w > 0' is about where something settles, so say it in `given`" in why(result)


def test_says_to_put_first_what_shows_that_a_limit_is_there() -> None:
    body = f"""
        @theorem
        def fast():
            with given(w > 2):
                return joined([slows], A, always=[v > 2], {NEEDS})

        @theorem
        def whole():
            with given(w > 2):
                return joined([{{}}], A, always=[v > 2], {NEEDS})
        """
    message = "What is assumed of w counts only after a theorem that shows that there is such a num"
    assert message in why(run(body.format("fast")))
    assert run(body.format("slows, fast")).ok


# --- The second checker. ---


def slows() -> dict[str, Any]:
    result = run("")
    [theorem] = [one for one in result.theorems if one.name == "slows"]
    book = Book()
    book.add(theorem)
    return book.data()


def test_says_what_settles_in_words() -> None:
    [(_, [lines])] = certificates.check(slows()).theorems
    assert lines[-5:] == [
        "w is where v settles",
        "given: e > 0",
        "at every moment: v >= 0 and -a >= 0",
        "so, at the start or later, unless the motion ends first: -v + w + e > 0",
        "so, from that moment on: v - w >= 0 and -v + w + e > 0 and w >= 0",
    ]
    assert lines[2] == "e never changes"


def _number(data: dict[str, Any], name: str) -> int:
    names = [one.get("name") for one in data["statements"][0]["atoms"]]
    return names.index(name)


def bound_the_limit(one: dict[str, Any]) -> None:
    one["atoms"][one["limits"][0][0]]["above"] = "0"


def unbound_the_margin(one: dict[str, Any]) -> None:
    del one["atoms"][one["margin"]]["above"]


def forget_the_limit(one: dict[str, Any]) -> None:
    one["limits"].clear()


def settle_elsewhere(one: dict[str, Any]) -> None:
    one["limits"][0][1][0][0] = "2"


def turn_round(one: dict[str, Any]) -> None:
    one["falls"] = False


def raise_the_floor(one: dict[str, Any]) -> None:
    one["bound"] = [["1", []]]


def be_strict(one: dict[str, Any]) -> None:
    one["always"][-1][0] = ">"


def be_there_at_once(one: dict[str, Any]) -> None:
    one["goal"].clear()


def say_more(one: dict[str, Any]) -> None:
    one["start"].append(one["always"][0])


def forget_a_proof(one: dict[str, Any]) -> None:
    one["proofs"].pop()


def prove_one_twice(one: dict[str, Any]) -> None:
    one["proofs"][1] = one["proofs"][0]


def move_the_limit(one: dict[str, Any]) -> None:
    one["fixed"].remove(one["limits"][0][0])


def move_the_floor(one: dict[str, Any]) -> None:
    one["bound"] = [["1", [[one["rates"][0][0], 1]]]]


def assume_of_the_limit(one: dict[str, Any]) -> None:
    one["throughout"].append([">=", [["1", [[one["limits"][0][0], 1]]]]])


def be_the_margin_itself(one: dict[str, Any]) -> None:
    one["margin"] = one["limits"][0][0]


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (bound_the_limit, "a limit has a bound that was not shown"),
        (unbound_the_margin, "a margin has to be above zero"),
        (be_the_margin_itself, "a margin has to be above zero"),
        (forget_the_limit, "one formula settles at one number"),
        (say_more, "one formula settles at one number"),
        (settle_elsewhere, "it says another thing"),
        (turn_round, "it says another thing"),
        (raise_the_floor, "it says another thing"),
        (be_strict, "it says another thing"),
        (be_there_at_once, "it says something else"),
        (forget_a_proof, "two things have to be shown"),
        (prove_one_twice, "a proof shows something else"),
        (move_the_limit, "a limit is a number that the rates are without"),
        (move_the_floor, "the bound has to be fixed"),
        (assume_of_the_limit, "a limit or a margin is not any number there"),
    ],
)
def test_refuses_a_limit_that_was_not_shown(change: Any, message: str) -> None:
    data = slows()
    assert not certificates.check(data).problems
    change(data["statements"][0])
    problems = certificates.check(data).problems
    assert problems
    assert message in problems[0]


def joined_with_a_limit() -> dict[str, Any]:
    return written(join(f"[slows], A, always=[v > 1], {NEEDS}", "with given(w > 1):"))


def test_refuses_a_join_that_forgets_what_its_limit_stands_for() -> None:
    data = joined_with_a_limit()
    del data["statements"][-1]["limits"]
    assert "a limit is not any number" in certificates.check(data).problems[0]


def test_refuses_a_join_whose_limit_is_of_something_else() -> None:
    data = joined_with_a_limit()
    data["statements"][-1]["limits"][0][1][0][0] = "2"
    assert "a limit is where something else settles" in certificates.check(data).problems[0]


def test_refuses_a_limit_that_no_theorem_shows() -> None:
    data = joined_with_a_limit()
    one = data["statements"][-1]
    for word in ("links", "goal", "given", "witness"):
        one[word].clear()
    one["always"], one["proofs"] = [[">=", []]], [[["sum", ">=", [], []]]]
    assert "nothing shows that there is such a limit" in certificates.check(data).problems[0]


def test_catches_a_limit_that_rests_on_what_is_assumed_of_it(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The prover is made to use v >= w before it is shown that there is a `w`, as for v = -t."""

    def all_of_it(told: joins._Told, moment: bool) -> list[Claim]:
        return [*told.ever, *(told.now if moment else [])]

    monkeypatch.setattr(joins._Told, "known", all_of_it)
    result = run("""
        @theorem
        def slows_to():
            return settles(v, A, at=w, within=e, never_below=n, throughout=[v >= n, a <= 0])

        @theorem
        def whole():
            there = slows_to.where([(n, w)])
            return joined([there], A, always=[v >= w], throughout=[v >= w, a <= 0])
        """)
    assert result.ok, result.problems
    book = Book()
    book.add(result.theorems[-1])
    assert "a proof assumes what it may not" in certificates.check(book.data()).problems[0]


def test_only_what_settles_or_is_joined_has_limits() -> None:
    data = slows()
    data["statements"][0]["rule"] = "lasts"
    assert "field that its rule does not read" in certificates.check(data).problems[0]
    for field in ("margin", "bound", "falls"):
        del data["statements"][0][field]
    assert "nothing settles by this rule" in certificates.check(data).problems[0]
