"""The tide of a far body on a close pair: what its laws refuse, and that they take unknowns."""

from fractions import Fraction

import pytest

from totum import ChemError, agrees, exact, quantity, show, sqrt, unknown, use
from totum.checking.checker import check


def test_an_order_that_is_not_a_whole_number_from_zero_up_is_refused() -> None:
    tides = use("far_body_tides")
    for order in (-1, Fraction(3, 2), 2.0):
        with pytest.raises(ChemError, match="the order of a term is a whole number from 0 up"):
            tides.multipole_weights(order)
    with pytest.raises(ChemError, match="True"):
        tides.multipole_weights(True)


def test_the_masses_have_no_term_of_order_zero() -> None:
    """c_0 would be 1 / nu: the monopole is the pair's whole mass, not a term of the tide."""
    tides = use("far_body_tides")
    with pytest.raises(ChemError, match="the order of a term is a whole number from 1 up, not 0"):
        tides.pair_strength(0, exact("1/2"))


def test_a_share_outside_zero_and_one_is_refused_in_words() -> None:
    tides = use("far_body_tides")
    for share in (exact(0), exact(1), exact("3/2")):
        with pytest.raises(ChemError, match="the share of the first member's mass is between 0"):
            tides.tide(share, exact(1), exact(1), exact(1))
    with pytest.raises(ChemError, match="True"):
        tides.tide_slope_pair(True, exact(1), exact(1))


def test_the_quadrupole_is_three_halves_along_squared_less_half_the_square() -> None:
    """For unknowns the term is a formula, the one that a claim is built from."""
    tides = use("far_body_tides")
    along, inner, outer = unknown("X"), unknown("Q"), unknown("T")
    assert show(tides.multipole(2, along, inner, outer) == (3 * along**2 - inner * outer) / 2)
    assert tides.multipole(0, along, inner, outer) == 1


def test_a_reduction_off_its_range_says_how_far_it_is_off() -> None:
    """Twice as far as the pair is wide is refused, and a light first member is then off by more."""
    tides = use("far_body_tides")
    case = (exact("1/10"), exact(1), exact(1), exact(2))
    assert not tides.potential_to_fourth_order.applies(*case)
    with pytest.raises(ChemError, match="reduction 'potential_to_fourth_order' does not cover"):
        tides.potential_to_fourth_order(*case)
    assert tides.potential_to_fourth_order.gap(*case) > exact("1/2000")


def test_the_averaged_quadrupole_refuses_what_no_closed_orbit_has() -> None:
    secular = use("three_body_secular")
    with pytest.raises(ChemError, match="reduction 'averaged_energy' does not cover this case"):
        secular.averaged_energy(exact(1), exact(0), exact(0))
    assert secular.quadrupole_shape(0, 1, 0) == -2
    for wrong, words in (
        ((2, 0, 0), "e\\^2 is from 0 below 1, not 2"),
        ((exact("1/2"), exact("3/4"), 0), "j\\^2 is from 0 to 1/2"),
        ((exact("1/2"), 0, exact("3/4")), "e_N\\^2 is from 0 to 1/2"),
    ):
        with pytest.raises(ChemError, match=words):
            secular.quadrupole_shape(*wrong)
    with pytest.raises(ChemError, match="eta = sqrt"):
        secular.spin_slope(-1, 1, 0)
    with pytest.raises(ChemError, match="eta = sqrt"):
        secular.quadrupole_shape_in_elements(0, 0, 0)
    with pytest.raises(ChemError, match="sin omega is from -1 to 1"):
        secular.turn_slope(exact("1/2"), 0, 2, 0)
    for motion in (secular.fixed_far_body_motion, secular.orbiting_far_body_motion):
        with pytest.raises(ChemError, match="the pace of an averaged motion is above zero"):
            motion(exact("1/2"), 0, 0, 1, -1)


def test_the_tide_refuses_distances_that_are_not_above_zero() -> None:
    """A distance of zero is refused in words, not by a division by zero."""
    tides = use("far_body_tides")
    with pytest.raises(ChemError, match="the distance is above zero, not 0"):
        tides.tide_term(2, exact("1/2"), exact(0), exact(1), exact(0))
    with pytest.raises(ChemError, match="the part of q along N is at most"):
        tides.tide_term(2, exact("1/2"), exact(2), exact(1), exact(5))
    with pytest.raises(ChemError, match="the inverse second is above zero, not -1"):
        tides.tide(exact("1/2"), exact(1), exact(-1), exact(1))


def test_the_energy_of_a_pair_is_minus_the_strength_times_the_masses_over_the_distance() -> None:
    mechanics, bodies = use("mechanics"), use("interacting_bodies")
    assert mechanics.pair_energy(exact(2), exact(3), exact(5), exact("1/10")) == -3
    assert mechanics.motion_energy(exact(2), [exact(3), exact(4)]) == 25
    with pytest.raises(ChemError, match="the mass of a body is not below zero, not -3"):
        mechanics.pair_energy(exact(2), exact(-3), exact(5), exact("1/10"))
    with pytest.raises(ChemError, match="the mass of a body is not below zero, not -1"):
        mechanics.motion_energy(exact(-1), [exact(1)])
    with pytest.raises(ChemError, match="the inverse distance of a pair is above zero, not 0"):
        mechanics.pair_energy(exact(2), exact(3), exact(5), exact(0))
    pair = [
        bodies.body(exact(1), [exact(0), exact(0)], [exact(0), exact(0)]),
        bodies.body(exact(2), [exact(3), exact(4)], [exact(0), exact(0)]),
    ]
    assert bodies.energy_of_gravity(pair, exact(1)) == exact("-2/5")
    assert bodies.energy_of_motion(pair) == 0


SLOPES = """
tides = use("far_body_tides")
alpha = unknown("alpha", above=0)
q, y, d = ([unknown(f"{name}{i}") for i in "123"] for name in "qYd")


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


@theorem
def the_slopes_are_the_tides_own():
    first = [y[i] + (1 - alpha) * q[i] for i in range(3)]
    second = [y[i] - alpha * q[i] for i in range(3)]
    with given(1 - alpha > 0, dot(first, first) > 0, dot(second, second) > 0, dot(y, y) > 0):
        lengths = [sqrt(dot(r, r)) for r in (first, second, y)]
        whole = tides.tide(alpha, *(1 / length for length in lengths))
        pulls = [dot(d, r) / length**3 for r, length in zip((first, second, y), lengths)]
        moved = change(whole, list(zip(y, d)))
        stretched = change(whole, list(zip(q, d)))
        return show(moved == tides.tide_slope_far(alpha, *SLOPE_FAR)) and show(
            stretched == tides.tide_slope_pair(alpha, *SLOPE_PAIR)
        )
"""


@pytest.mark.library_program("motion/far_body_tides")
def test_the_two_slopes_are_the_tides_own_derivatives_for_every_place() -> None:
    """The tide is written with the roots of its three squared distances, and `change` takes its
    derivative along d in Y and along d in q: each is the slope that the program gives. The program
    shows it on the line through the pair; here it is shown in three directions, which would add
    seconds to every check that uses the program. With the two pulls of the pair swapped, the claim
    is refused."""
    right = SLOPES.replace("SLOPE_FAR", "pulls").replace("SLOPE_PAIR", "pulls[:2]")
    assert check(right, "slopes.totum.py").ok
    wrong = SLOPES.replace("SLOPE_FAR", "pulls").replace("SLOPE_PAIR", "pulls[1::-1]")
    result = check(wrong, "slopes.totum.py")
    assert not result.ok
    assert "does not hold in every case" in result.problems[0].message


def test_a_group_with_a_massless_body_has_the_energy_it_had_before() -> None:
    """body() takes a mass of zero, and so do the energies: a massless body has neither.

    The energy of motion of the group is the sum of m v^2 / 2 over every body and every component,
    as interacting_bodies added it up before the energies moved to mechanics."""
    bodies = use("interacting_bodies")
    group = [
        bodies.body(exact(0), [exact(0), exact(0)], [exact(5), exact(-2)]),
        bodies.body(exact(2), [exact(3), exact(4)], [exact(1), exact(3)]),
        bodies.body(exact(3), [exact(6), exact(8)], [exact(0), exact(-1)]),
    ]
    before = sum(one.mass * v**2 / 2 for one in group for v in one.velocity)
    assert bodies.energy_of_motion(group) == before == exact("23/2")
    assert bodies.energy_of_gravity(group, exact(1)) == exact("-6/5")


CIRCLE = """
tides = use("far_body_tides")
x, y, z, v = unknown("x"), unknown("y"), unknown("z"), angle("v")


@theorem
def a_far_body_on_a_circle_pulls_minus_half_as_one_held_still():
    square = x**2 + y**2 + z**2
    term = tides.multipole(2, x * cos(v) + y * sin(v), square, 1)
    half_turns = v / 2 + sin(v) * cos(v) / 2
    antiderivative = 3 * (x**2 * half_turns + x * y * sin(v) ** 2) / 2
    antiderivative = antiderivative + 3 * y**2 * (v - half_turns) / 2 - square * v / 2
    turn = whole_turn(1)
    whole = integral(antiderivative, [(v, 1)], by=v, start=0, end=turn)
    return show(change(antiderivative, [(v, 1)]) == term) and show(
        whole == MEAN * turn * tides.multipole(2, z, square, 1)
    )
"""


@pytest.mark.library_program("astronomy/three_body_secular")
def test_the_mean_of_the_quadrupole_over_a_circle_is_minus_half_of_it_about_the_axis() -> None:
    """For every separation (x, y, z), the quadrupole term of far_body_tides towards a far body at
    (cos v, sin v, 0) is the rate of the exhibited antiderivative, and its integral over a
    whole turn is -1/2 of the turn times the term about the axis. That is why a far body on a
    circle of radius a3 gives +G m3 a^2 Phi / (8 a3^3), where one held still along the axis
    gives -G m3 a^2 Phi / (4 a3^3). It is shown here and not in three_body_secular, where it
    would add a fifth of a second to every check that uses the program. With +1/2 in place of
    -1/2 it is refused."""
    assert check(CIRCLE.replace("MEAN", "-1 / 2"), "circle.totum.py").ok
    wrong = check(CIRCLE.replace("MEAN", "1 / 2"), "circle.totum.py")
    assert not wrong.ok
    assert "does not hold in every case" in wrong.problems[0].message


def test_a_rounded_number_at_the_edge_of_a_range_is_taken_and_one_surely_outside_is_refused() -> (
    None
):
    """A root that the library makes carries bounds; at the edge of a range they straddle it, and
    the number is then taken, as a number is refused only when all of its bounds are outside."""
    tides, secular = use("far_body_tides"), use("three_body_secular")
    half = exact("1/2")
    # q along the line to the far body: the part along N is all of |q| = sqrt(2)
    assert agrees(tides.tide_term(2, half, sqrt(2), exact(2), exact(8)), exact("1/1024"))
    with pytest.raises(ChemError, match="the part of q along N is at most"):
        tides.tide_term(2, half, sqrt(3), exact(2), exact(8))
    reduction = tides.potential_to_fourth_order
    assert reduction.applies(half, sqrt(2), exact(2), exact(8))
    assert reduction.applies(half, sqrt(2), exact(2), 4 * sqrt(2))
    assert not reduction.applies(half, sqrt(2), exact(2), exact(5))
    # h^2 equal to eta^2 = 1 - k^2 - l^2 near a round orbit: tilted all the way
    assert secular.quadrupole_shape_near_round(half, half, half) == exact("-7/2")
    across, along = secular.round_slopes(half, half, half)
    assert across == along == exact("-27/2")
    with pytest.raises(ChemError, match="h\\^2 is from 0 to 1/2, not 3/4"):
        secular.quadrupole_shape_near_round(half, half, exact("3/4"))
    # a tilt cosine of 1, as a product of two roots
    assert secular.averaged_energy.applies(half, sqrt(half) * sqrt(exact(2)), exact(0))


def test_the_shape_refuses_squares_that_no_orbit_has_together() -> None:
    """With j^2 = (1 - e^2) cos^2 i and e_N^2 = e^2 sin^2 i sin^2 omega, an orbit has
    (1 - e^2) e_N^2 <= e^2 (1 - e^2 - j^2): each square may be in its own range and the three
    still not be an orbit's."""
    secular = use("three_body_secular")
    half = exact("1/2")
    assert secular.quadrupole_shape(half, half, 0) == exact("-7/2")
    with pytest.raises(ChemError, match="no orbit has e\\^2 = 1/2, j\\^2 = 1/2 and e_N\\^2 = 1/2"):
        secular.quadrupole_shape(half, half, half)


def test_a_pace_may_carry_a_unit_and_the_rates_keep_it() -> None:
    secular = use("three_body_secular")
    rates = secular.fixed_far_body_motion(exact("1/2"), 0, 0, 1, quantity("1 s^-1"))
    assert rates[1][1] == quantity("-6 s^-1")
    near = secular.fixed_far_body_motion_near_round(exact(0), exact(0), 0, quantity("2 s^-1"))
    assert near[0][1] == quantity("0 s^-1")
    with pytest.raises(ChemError, match="the pace of an averaged motion is above zero"):
        secular.orbiting_far_body_motion(exact("1/2"), 0, 0, 1, quantity("-1 s^-1"))


def test_a_lone_body_of_negative_mass_is_refused_even_with_no_pair_to_weigh() -> None:
    bodies = use("interacting_bodies")
    lone = [bodies.body(exact(-1), [exact(0)], [exact(0)])]
    with pytest.raises(ChemError, match="the mass of a body is not below zero, not -1"):
        bodies.energy_of_gravity(lone, exact(1))


def test_a_sine_and_a_cosine_that_no_angle_has_are_refused_together() -> None:
    """Each may be from -1 to 1 and the two still be no angle's: sin^2 + cos^2 must be 1. A pair
    whose rounding straddles 1, as the sine and cosine of a turn of pi / 4 do, is taken."""
    secular = use("three_body_secular")
    half = exact("1/2")
    assert secular.fixed_far_body_motion(half, 0, 0, 1, 1)[1][1] == -6
    for law in (secular.fixed_far_body_motion, secular.orbiting_far_body_motion):
        with pytest.raises(ChemError, match="no angle has sin omega = 0 and cos omega = 0"):
            law(half, 0, 0, 0, 1)
    with pytest.raises(ChemError, match="no angle has sin omega = 3/5 and cos omega = 3/5"):
        secular.turn_slope(half, 0, exact("3/5"), exact("3/5"))
    root = sqrt(half)
    assert agrees(secular.turn_slope(half, 0, root, root), exact("45/4"))
    assert secular.turn_slope(half, 0, exact("3/5"), exact("-4/5")) == exact("-54/5")
