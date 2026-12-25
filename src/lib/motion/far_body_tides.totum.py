"""The tide of a far body on a close pair: Newton's potential, term by term.

Two bodies of masses m1 and m2 make a close pair, and a third of mass m3 is far from both, as the
Sun is from the Earth and the Moon, or a far star from a close binary. The positions are written in
Jacobi's vectors: q = x2 - x1 runs across the pair, and Y = x3 - c runs from the pair's centre of
mass c to the far body. With the share alpha = m1 / (m1 + m2) and beta = 1 - alpha, the far body
is at Y + beta q from the first member and at Y - alpha q from the second, and Newton's potential
energy of the far body with the pair is -G m3 (m1 + m2) times
alpha / |Y + beta q| + beta / |Y - alpha q|.

The tide is what is left when the pair's mass is put at its centre: per G m3 (m1 + m2), it is
alpha / |Y + beta q| + beta / |Y - alpha q| - 1 / |Y|. Each inverse distance is a series in
|q| / |Y| whose terms are Legendre's polynomials (Murray and Dermott 1999, section 6.3), so the
tide is the sum over n >= 2 of nu c_n |q|^n P_n(cos theta) / |Y|^(n + 1), with nu = alpha beta,
c_n = alpha^(n - 1) - (alpha - 1)^(n - 1), and theta the angle between q and Y. There is no term
n = 1, because q is measured from the centre of mass. The series converges while the far body is
further from the centre than either member is: max(alpha, beta) |q| < |Y|.

Every formula here is exact, and takes unknowns as well as numbers; numbers outside a formula's
range are refused. None takes a root itself: the exact tide and its slopes take inverse distances
and pulls, which are linear in them, as `the_tide_and_its_slopes_are_linear` shows. The terms are
exact terms of the series; a sum that stops is an approximation, and `potential_to_fourth_order`
holds one against the exact potential where the far body is at least four times as far as the pair
is wide.

What this does not do: it gives the tide at a point. Its mean over the inner orbit, and over the
far body's orbit too, is in `three_body_secular`, with the slow motion it drives. Bounds on the
rest of the series beyond the fourth term are not here.
"""

from fractions import Fraction
from math import factorial

_counting = use("counting")
_constants = use("constants")
_mechanics = use("mechanics")


def _an_order(order, least):
    """Refuse an order that is not a whole number from `least` up."""
    _counting.no_truth_values(order=order)
    if not isinstance(order, int) or order < least:
        raise ChemError(f"the order of a term is a whole number from {least} up, not {order!r}")


def _least(value):
    """The least a number may be: its lower bound if it carries one, or itself."""
    return value.least if hasattr(value, "least") else value


def _most(value):
    """The most a number may be: its upper bound if it carries one, or itself."""
    return value.most if hasattr(value, "most") else value


def _a_share(share):
    """Refuse a share of the pair's mass, given as a number, that is surely not between 0 and 1.

    A rounded number is refused only when all of it is outside, as for every range here.
    """
    _counting.no_truth_values(share=share)
    if not isinstance(share, Unknown) and (_most(share) <= 0 or _least(share) >= 1):
        raise ChemError(f"the share of the first member's mass is between 0 and 1, not {share}")


def _above_zero(**named):
    """Refuse distances or inverse distances, given as numbers, that are surely not above zero."""
    for name, value in named.items():
        if not isinstance(value, Unknown) and not _most(value) > 0:
            raise ChemError(f"the {name.replace('_', ' ')} is above zero, not {value}")


def _no_longer_than(along, inner):
    """Whether a part along N, squared, is not surely more than q . q, for numbers."""
    return _least(along**2) <= _most(inner)


def multipole_weights(order):
    """The weights of the term of order n: |q|^n |Y|^n P_n(cos theta) = sum of w_k X^(n-2k) (Q T)^k.

    Here X = q . Y, Q = q . q and T = Y . Y, and k runs from 0 to n / 2. They are Legendre's
    coefficients, w_k = (-1)^k (2n - 2k)! / (2^n k! (n - k)! (n - 2k)!), so the term is a polynomial
    in the three dot products and needs no root. They are given as pairs (k, w_k), for a caller that
    builds the polynomial in its own arithmetic. Exact, for every order from 0 up.
    """
    _an_order(order, 0)
    return tuple(
        (
            k,
            Fraction(
                (-1) ** k * factorial(2 * order - 2 * k),
                2**order * factorial(k) * factorial(order - k) * factorial(order - 2 * k),
            ),
        )
        for k in range(order // 2 + 1)
    )


def multipole(order, along, inner, outer):
    """|q|^n |Y|^n P_n(cos theta), from along = q . Y, inner = q . q and outer = Y . Y.

    The sum of w_k along^(n - 2k) (inner outer)^k over the weights of `multipole_weights`. With a
    unit vector N for Y, so that outer is 1, it is |q|^n P_n of the angle between q and N. Exact.
    """
    total = 0
    for k, weight in multipole_weights(order):
        part = weight * (inner * outer) ** k if k else weight
        total = total + (part * along ** (order - 2 * k) if order - 2 * k else part)
    return total


def pair_strength(order, share):
    """How the masses weigh the term of order n: c_n = alpha^(n - 1) - (alpha - 1)^(n - 1).

    The term of the tide is nu c_n times |q|^n P_n / |Y|^(n + 1), with nu = alpha (1 - alpha). Each
    member adds its own term, alpha (-beta)^n from the first and beta alpha^n from the second, and
    their sum is nu c_n. So c_1 = 0, c_2 = 1, c_3 = alpha - beta and c_4 = 1 - 3 nu (Harrington
    1968). Exact, for every order from 1 up and every share between 0 and 1.
    """
    _an_order(order, 1)
    _a_share(share)
    return share ** (order - 1) - (share - 1) ** (order - 1) if order > 1 else 0 * share


def tide_term(order, share, along, inner, distance):
    """The term of order n of the tide, per G m3 (m1 + m2): nu c_n |q|^n P_n(cos theta) / R^(n + 1).

    `along` is q . N, for the unit vector N from the pair's centre towards the far body, `inner` is
    q . q, and `distance` is R = |Y|. It is an exact term of the series, which converges while the
    far body is further from the centre than either member is. For order 2 it is the quadrupole,
    nu (3 along^2 - inner) / (2 R^3). A distance that is not above zero, or a part along N longer
    than q, is refused.
    """
    _above_zero(distance=distance)
    numbers = not any(isinstance(x, Unknown) for x in (along, inner))
    if numbers and not _no_longer_than(along, inner):
        raise ChemError(f"the part of q along N is at most |q|, not {along} with q . q = {inner}")
    nu = share * (1 - share)
    return (
        nu
        * pair_strength(order, share)
        * multipole(order, along, inner, 1)
        / distance ** (order + 1)
    )


def tide(share, inverse_first, inverse_second, inverse_centre):
    """The tide of the far body on the pair, per G m3 (m1 + m2), from three inverse distances.

    alpha / |Y + beta q| + beta / |Y - alpha q| - 1 / |Y|: Newton's potential of the far body with
    each member, less that with the pair's mass at its centre. Its potential energy is -G m3
    (m1 + m2) times this. Exact for point masses, slow and in weak gravity. A number given as an
    inverse distance is a real one, and must be above zero. The tide is linear in the three, as
    `the_tide_and_its_slopes_are_linear` shows, so the tide of complex inverse distances is this
    formula taken on their real and imaginary parts, which a claim passes as unknowns.
    """
    _a_share(share)
    _above_zero(
        inverse_first=inverse_first, inverse_second=inverse_second, inverse_centre=inverse_centre
    )
    return share * inverse_first + (1 - share) * inverse_second - inverse_centre


def tide_slope_far(share, first, second, centre):
    """How fast the tide changes as the far body moves along d: -alpha p1 - beta p2 + p0.

    Each p is (d . r) / |r|^3 for its vector r: Y + beta q for `first`, Y - alpha q for `second`,
    and Y for `centre`. It is Newton's inverse-square pull of each member on the far body, along d,
    less that of the pair's mass at its centre, per G m3 (m1 + m2). Exact, and linear in the three.
    """
    _a_share(share)
    return -share * first - (1 - share) * second + centre


def tide_slope_pair(share, first, second):
    """How fast the tide changes as the pair is stretched along a direction d: nu (p2 - p1).

    p1 is (d . r) / |r|^3 for r = Y + beta q, and p2 for r = Y - alpha q, as for `tide_slope_far`.
    A stretch of q moves the first member by -beta d and the second by alpha d, so the two pulls
    enter with nu = alpha beta. Exact, and linear in the two.
    """
    _a_share(share)
    return share * (1 - share) * (second - first)


def _whole_potential(share, along, inner, distance):
    """Find both distances from their squares, and add up Newton's potential of each member."""
    beta = 1 - share
    first = distance**2 + 2 * beta * distance * along + beta**2 * inner
    second = distance**2 - 2 * share * distance * along + share**2 * inner
    return share / sqrt(first) + beta / sqrt(second)


def _far_off(share, along, inner, distance):
    """The share is between 0 and 1, along is no longer than the pair is wide, and the far body is
    at least four times as far from the pair's centre as the pair is wide.
    """
    return (
        _most(share) > 0
        and _least(share) < 1
        and _no_longer_than(along, inner)
        and _most(distance) > 0
        and _least(16 * inner) <= _most(distance**2)
    )


@reduction(
    of=_whole_potential,
    when=_far_off,
    # Two equal members at the edge of the range; the Earth and the Moon (in units of the Moon's
    # distance) seen from the Sun; a pair on the line to the far body; a light first member across
    # it; a heavy one, half way between; and the worst case of a sweep, at the edge.
    tried=[
        (exact("1/2"), exact("1/5"), exact("1/4"), exact(2)),
        (exact("81/82"), exact("1/2"), exact(1), exact(389)),
        (exact("1/3"), exact(1), exact(1), exact(4)),
        (exact("1/10"), exact(0), exact(1), exact(4)),
        (exact("9/10"), exact("-1/2"), exact(1), exact(5)),
        (exact("4/25"), exact(-1), exact(1), exact(4)),
    ],
    within=exact("1/2000"),
)
def potential_to_fourth_order(share, along, inner, distance):
    """The far body's potential on the pair through its fourth term: 1 / R and the terms 2, 3, 4.

    Per G m3 (m1 + m2), with the arguments of `tide_term`. Each term is at most (|q| / R)^n / (4 R),
    as |P_n| <= 1 and |nu c_n| = |alpha (-beta)^n + beta alpha^n| <= alpha beta (alpha^(n - 1) +
    beta^(n - 1)) <= 1/4 for n >= 2. So where R >= 4 |q| the rest after the fourth term is at most
    1 / (3072 R), and the potential is at least 47 / (48 R): the sum is within 1/2000 of the whole.
    A sweep of 80,000 shares and angles at the edge found the worst case at a share of 0.16, with q
    pointing straight away from the far body: off by 8.2e-5. At R = 3 |q| no case of the sweep was
    off by more than 3.8e-4, so the edge at four is where the bound is shown, not where the sum
    fails.
    """
    return 1 / distance + sum(
        tide_term(order, share, along, inner, distance) for order in (2, 3, 4)
    )


@theorem
def the_weights_are_legendres():
    """The weights give Legendre's polynomials: P_n(1) = 1, and P_n(0) as DLMF section 18.6 has it.

    For n up to 8. At cos theta = 1 the term is the sum of its weights, and at cos theta = 0 it is
    the last weight, (-1)^m (2m)! / (2^(2m) m!^2) for n = 2m, and nothing for odd n. P_2, P_3 and
    P_4 are also checked weight by weight against (3x^2 - 1)/2, (5x^3 - 3x)/2 and
    (35x^4 - 30x^2 + 3)/8.
    """
    for n in range(9):
        weights = dict(multipole_weights(n))
        if sum(weights.values()) != 1:
            return False
        middle = (-1) ** (n // 2) * Fraction(factorial(n), 2**n * factorial(n // 2) ** 2)
        if n % 2 == 0 and weights[n // 2] != middle:
            return False
    return (
        dict(multipole_weights(2)) == {0: Fraction(3, 2), 1: Fraction(-1, 2)}
        and dict(multipole_weights(3)) == {0: Fraction(5, 2), 1: Fraction(-3, 2)}
        and dict(multipole_weights(4))
        == {0: Fraction(35, 8), 1: Fraction(-30, 8), 2: Fraction(3, 8)}
    )


_alpha = unknown("alpha", above=0)


@theorem
def the_masses_weigh_the_terms_as_harrington_found():
    """c_2 = 1, c_3 = alpha - beta and c_4 = 1 - 3 nu, for every share (Harrington 1968).

    And the two members' own terms, alpha (-beta)^n and beta alpha^n, add up to nu c_n for every
    order up to 6, so the term of order 1 is zero: the centre of mass does not feel a dipole.
    """
    with given(1 - _alpha > 0):
        beta, nu = 1 - _alpha, _alpha * (1 - _alpha)
        assert show(pair_strength(1, _alpha) == 0)
        for n in range(1, 7):
            assert show(_alpha * (-beta) ** n + beta * _alpha**n == nu * pair_strength(n, _alpha))
        return (
            show(pair_strength(2, _alpha) == 1)
            and show(pair_strength(3, _alpha) == _alpha - beta)
            and show(pair_strength(4, _alpha) == 1 - 3 * nu)
        )


_r, _far = unknown("r", above=0), unknown("R", above=0)


@theorem
def on_the_line_the_rest_is_two_geometric_tails():
    """With the pair along the line to the far body, the tide less its terms 2, 3 and 4 is exact.

    There cos theta = 1 and every P_n is 1, so each inverse distance is a geometric series, and
    what the terms leave out is alpha (-beta r / R)^5 / (R + beta r) + beta (alpha r / R)^5 /
    (R - alpha r), for every share between 0 and 1 and every R > r > 0.
    """
    with given(1 - _alpha > 0, _far - _r > 0):
        beta = 1 - _alpha
        near_first, near_second = _far + beta * _r, _far - _alpha * _r
        whole = tide(_alpha, 1 / near_first, 1 / near_second, 1 / _far)
        terms = sum(tide_term(n, _alpha, _r, _r**2, _far) for n in (2, 3, 4))
        rest = _alpha * (-beta * _r / _far) ** 5 / near_first
        rest = rest + beta * (_alpha * _r / _far) ** 5 / near_second
        return show(whole - terms == rest)


@theorem
def the_slope_on_the_line_is_newtons_pull():
    """Along the line through the pair, G m3 (m1 + m2) times the slope is Newton's pull, less the
    pull of the pair's mass at its centre.

    A pair of 2 kg and 1 kg, 3 m wide, with a body of 1 kg on the line beyond the lighter member:
    8 m from it, 11 m from the heavier one, and so 10 m from the pair's centre of mass, which the
    theorem checks. Along the line each p is 1 / r^2, and the pull on the far body is
    `mechanics.gravity` of each member, towards the pair. The gravitational constant is the
    measured one, so the two agree within its error.
    """
    first, second, far = quantity("2 kg"), quantity("1 kg"), quantity("1 kg")
    share = first / (first + second)
    near_first, near_second, centre = quantity("11 m"), quantity("8 m"), quantity("10 m")
    on_one_line = centre == share * near_first + (1 - share) * near_second
    on_one_line = on_one_line and near_first - near_second == quantity("3 m")
    slope = tide_slope_far(share, 1 / near_first**2, 1 / near_second**2, 1 / centre**2)
    pulled = _mechanics.gravity(far, first + second, centre) - _mechanics.gravity(
        far, first, near_first
    )
    pulled = pulled - _mechanics.gravity(far, second, near_second)
    return on_one_line and agrees(_constants.gravitational * far * (first + second) * slope, pulled)


@theorem
def on_the_line_the_slopes_are_the_tides_own():
    """On the line through the pair, the two slopes are the tide's own derivatives.

    With q along Y, |Y + beta q| = R + beta r and |Y - alpha q| = R - alpha r, and `change` takes
    the tide's derivative in R, which moves the far body along the line, and in r, which stretches
    the pair along it; each p is then 1 / r^2. Shown for every share between 0 and 1 and every
    R > r > 0. A test shows the same off the line, in three directions, which takes seconds.
    """
    with given(1 - _alpha > 0, _far - _r > 0):
        beta = 1 - _alpha
        near_first, near_second = _far + beta * _r, _far - _alpha * _r
        whole = tide(_alpha, 1 / near_first, 1 / near_second, 1 / _far)
        pulls = 1 / near_first**2, 1 / near_second**2, 1 / _far**2
        return show(change(whole, [(_far, 1)]) == tide_slope_far(_alpha, *pulls)) and show(
            change(whole, [(_r, 1)]) == tide_slope_pair(_alpha, pulls[0], pulls[1])
        )


@theorem
def the_tide_and_its_slopes_are_linear():
    """The tide is linear in its three inverse distances, and each slope in its pulls.

    For every number m and every two sets of arguments: the tide of m u1, m u2 and m u0 is m times
    the tide of u1, u2 and u0, and the tide of u1 + v1, u2 + v2 and u0 + v0 is the tide of the u
    plus the tide of the v. The same holds for the pulls of each slope, for every share between 0
    and 1. So a claim may carry a positive factor into them, or take them on the real and the
    imaginary parts of complex arguments.
    """
    m = unknown("m")
    u = [unknown(f"u{i}") for i in "120"]
    v = [unknown(f"v{i}") for i in "120"]
    both = [a + b for a, b in zip(u, v, strict=True)]
    scaled = [m * a for a in u]
    claims = []
    with given(1 - _alpha > 0):
        for law, count in ((tide, 3), (tide_slope_far, 3), (tide_slope_pair, 2)):
            claims.append(law(_alpha, *scaled[:count]) == m * law(_alpha, *u[:count]))
            claims.append(
                law(_alpha, *both[:count]) == law(_alpha, *u[:count]) + law(_alpha, *v[:count])
            )
        return all(show(claim) for claim in claims)


@theorem
def a_pair_too_wide_for_four_terms_is_refused():
    """With the far body only three times as far as the pair is wide, the sum is not taken.

    The bound that holds the sum within 1/2000 of the potential is not shown there, so the
    reduction refuses the case instead of giving a number that was never compared.
    """
    return not potential_to_fourth_order.applies(exact("1/2"), exact(1), exact(1), exact(3))
