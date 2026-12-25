"""Exact interval arithmetic and bounds on `e` and logs, with whole numbers only.

An `Interval` is a pair of fractions. This adds, multiplies, and raises intervals to powers,
brackets `exp` and `log` of a point with series, and takes the derivative of a polynomial.
No float appears. Every bound is outward: what it says holds for every number in the interval.
Each sum, product and power that it makes is asked to have at most `_MOST_BITS` bits in its top
and its bottom (ADR 128); the series of `exp` and `log` round each term to their grid instead.

Each operation is charged to the current budget before it is made (ADR 129): `_TERM` and the words
of one number times those of the other, as `Fraction`'s gcd makes a sum as much work as a product;
a power by the square of the words that it will have, by ADR 98's estimate; and each term of a
series by the numbers of its grid. So a check is bounded in its exact numbers as in its formulas.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from fractions import Fraction
from functools import cache
from math import ceil, floor

from .core import _MOST_POWER, Interval, Json, Polynomial, _ask, _read_number
from .work import (
    _TERM,
    _add_numbers,
    _multiply_numbers,
    _number_work,
    _pass_work,
    _power_bits,
    _spend,
    _TooMuchWork,
    _words,
)

_MOST_BITS = 131_072
"""The most bits in the top or the bottom of a number that exact arithmetic of a check makes and
keeps (ADR 128): an end of an interval, a value at a witness, a whole number of a tube.

Exact bounds grow as they are worked out. At a witness, one over 1 plus a square doubles the digits
of the number before it, and a power p of a part of k bits has at least p (k - 1) + 1 bits (ADR 98).
So the work of a check is bounded by its numbers and not by how long the machine is given. No number
that the proofs of the library and the examples make has more than 3,564 bits in its top or its
bottom, 36 times below this."""


_TOO_MANY_BITS = (
    f"an exact bound would need more than {_MOST_BITS:,} bits; "
    "write smaller numbers, lower powers, or formulas that nest less deep"
)


def _exact(number: Fraction) -> Fraction:
    """The number, if neither its top nor its bottom has more than `_MOST_BITS` bits."""
    if number.numerator.bit_length() > _MOST_BITS or number.denominator.bit_length() > _MOST_BITS:
        raise _TooMuchWork(_TOO_MANY_BITS)
    return number


def _exact_power(number: Fraction, power: int) -> Fraction:
    """A whole power of an exact number, refused before it is made if it would be too large.

    A part of k bits is at least 2^(k - 1), so its power p has at least p (k - 1) + 1 bits, as
    ADR 98 says. A power that this puts over `_MOST_BITS` is refused before it is made, as 3 to the
    power 100,000,000 took over a minute. One that passes is made, and asked again: it may pass the
    cap, but by less than twice.
    """
    times = abs(power)
    work = 2 * _TERM
    for part in (number.numerator, number.denominator):
        if _power_bits(part, times) > _MOST_BITS:
            raise _TooMuchWork(_TOO_MANY_BITS)
        # The top and the bottom are raised apart, each by repeated squaring. The power of a part
        # of k bits has at most p k bits, w words; its squares are of at most w / 2, w / 4, ...
        # words, which cost no more than w^2 / 3 together, and each of its products with the part,
        # one for each bit of p, no more than w times the words of the part.
        words = 1 + times * part.bit_length() // 64
        work += words * words // 3 + words * _words(part) * times.bit_length()
    _spend(work)
    return _exact(number if power == 1 else number**power)


def _interval_sum(a: Interval, b: Interval) -> Interval:
    """The sum of two intervals, end by end. That of two exact points, as at a witness, where each
    is one number twice, is made once."""
    if a[0] is a[1] and b[0] is b[1]:
        _spend(_number_work(a[0], b[0]))
        total = _exact(a[0] + b[0])
        return total, total
    _spend(_number_work(a[0], b[0]) + _number_work(a[1], b[1]))
    return _exact(a[0] + b[0]), _exact(a[1] + b[1])


def _dyadic_interval(low: Fraction, high: Fraction, one: int) -> Interval:
    # A product with the grid and a whole part of it, for each end.
    _spend(2 * (_number_work(low, one) + _number_work(high, one)))
    return Fraction(floor(low * one), one), Fraction(ceil(high * one), one)


def _grid_words(one: int) -> int:
    """The words of a number on the grid of `one` that is below 2: its top and its bottom."""
    return 1 + (2 * one.bit_length() + 1) // 64


def _steps_work(operations: int, one: int) -> int:
    """The work of some operations on two numbers on the grid of `one`, before they are rounded
    to it again, and so of twice its words."""
    words = _grid_words(one)
    return operations * (_TERM + 4 * words * words)


def _exp_point(x: Fraction, one: int) -> Interval:
    """Enclose exp(x) using its positive Taylor series on [0, 1/2], then square."""
    _ask(x <= 1024, "an exponential argument is too large to follow")
    if x <= -one.bit_length():
        # e > 2, so this is smaller than one grid unit.
        return Fraction(0), Fraction(1, one)
    y = abs(x)
    shifts = max(0, y.numerator.bit_length() - y.denominator.bit_length() + 2)
    _spend(_number_work(y, 1 << shifts))
    y /= 1 << shifts
    fine = one << (shifts + 8)
    a, b = _dyadic_interval(y, y, fine)
    low = high = term_low = term_high = Fraction(1)
    n = 0
    # Each term: two products, two quotients, two sums, and the test of the next.
    term = _steps_work(7, fine)
    while term_high > Fraction(1, fine):
        n += 1
        _spend(term)
        term_low, term_high = _dyadic_interval(term_low * a / n, term_high * b / n, fine)
        low, high = low + term_low, high + term_high
    # The next term and the rest sum to at most the last term: b <= 1/2.
    high += term_high
    for _ in range(shifts):
        _spend(_steps_work(2, fine))
        low, high = _dyadic_interval(low * low, high * high, fine)
    if x < 0:
        _spend(_number_work(1, high) + _number_work(1, low))
        low, high = 1 / high, 1 / low
    return _dyadic_interval(low, high, one)


def _log_unit(x: Fraction, one: int) -> Interval:
    """Enclose log(x) for 1 <= x <= 2 by the odd series in (x - 1)/(x + 1)."""
    _spend(3 * _number_work(x, x))
    z = (x - 1) / (x + 1)
    a, b = _dyadic_interval(z, z, one)
    low = high = Fraction(0)
    power_low, power_high = a, b
    n = 1
    # Each term: two quotients, four products, and the test of the next; and its two sums.
    term = _steps_work(7, one)
    while power_high > Fraction(1, one):
        _spend(term)
        low = _add_numbers(low, 2 * power_low / n)
        high = _add_numbers(high, 2 * power_high / n)
        power_low, power_high = _dyadic_interval(power_low * a * a, power_high * b * b, one)
        n += 2
    # b <= 1/2, so 2 times the first omitted power times 4/3 bounds the tail.
    return low, _add_numbers(high, _multiply_numbers(power_high, 3))


def _log_point(x: Fraction, one: int) -> Interval:
    """Enclose log(x) by scaling to [1, 2] and bounding log(2) by the same series."""
    _ask(x > 0, "a log argument may be zero or negative")
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    _spend(_number_work(x, 1 << abs(shift)) + 2 * _number_work(x, 2))
    y = x / (1 << shift) if shift >= 0 else x * (1 << -shift)
    if y < 1:
        shift, y = shift - 1, 2 * y
    fine = one << (abs(shift).bit_length() + 8)
    low, high = _log_unit(y, fine)
    if shift:
        a, b = _scaled(_log_unit(Fraction(2), fine), Fraction(shift))
        _spend(_steps_work(2, fine))
        low, high = low + a, high + b
    return _dyadic_interval(low, high, one)


def _fraction(text: Json, why: str) -> Fraction:
    """An exact number, written as text: a whole number or a fraction of two. Nothing else is read.

    It is read as every number of a file is (`core._read_number`, ADR 127): another form, or a
    fraction over 0, is refused with `why`, and a part of more than 4,300 digits in the reader's own
    words, whatever Python allows. `Fraction(text)` read it before, which failed on `1/00` and took
    as many digits as the interpreter allowed.
    """
    return _read_number(text, why)


def _atan_bounds(n: int, terms: int) -> Interval:
    """Enclose atan(1/n), for a whole n above 1, from this many terms of its series.

    atan(x) is the sum over k of (-1)^k x^(2k + 1) / (2k + 1). For 0 < x < 1 the terms fall strictly
    in size and change sign each time, so what is left after a partial sum has the sign of the first
    term left out, and is strictly smaller. So atan(x) is strictly between the partial sum S and
    S + t, with t the first term left out. Which of the two is the lower end is read from the sign
    of t, so this holds for any number of terms, even or odd.
    """
    *taken, left_out = (
        Fraction((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(terms + 1)
    )
    one = sum(taken, Fraction(0))
    other = one + left_out
    return (one, other) if left_out > 0 else (other, one)


@cache
def _witness_pi() -> Interval:
    """Two fractions with pi strictly between them, less than 2^-114 apart, by Machin's formula.

    pi / 4 = 4 atan(1/5) - atan(1/239). For (5 + i)^4 (239 - i) = 114244 (1 + i), so both sides are
    an angle of 1 + i, and both are between -pi and pi, so they are the same angle. Each arctangent
    is strictly between the two ends of `_atan_bounds`, so pi is strictly above 16 times the lower
    end of the first less 4 times the upper end of the second, and strictly below the other way
    round. Every number is a `Fraction`, so nothing is rounded.

    A proof takes these ends for true (`_pi_bounds`), and so a wrong one would prove anything. The
    tests hold them against digits of pi that no arctangent gave.

    It is the same interval each time, so it is worked out once: it takes about 0.2 ms, which a
    witness with many angles once paid for each pi and each wave about a large angle.
    """
    fifth_low, fifth_high = _atan_bounds(5, 24)
    small_low, small_high = _atan_bounds(239, 24)
    low, high = 16 * fifth_low - 4 * small_high, 16 * fifth_high - 4 * small_low
    _ask(low < high, "the enclosure of pi is empty")
    return low, high


_PI_GRID = 2**128
"""The ends of `_pi_bounds` are whole numbers over this."""


@cache
def _pi_bounds() -> Interval:
    """The two bounds of pi that the step `pi_between` gives: pi is strictly between them.

    They are the ends of `_witness_pi`, each rounded away from pi to a multiple of 2^-128, so that
    their numbers have about 40 digits, and not 167, in all that a proof makes of them. They are
    less than 2^-113 apart.
    """
    low, high = _witness_pi()
    lower = Fraction(floor(low * _PI_GRID), _PI_GRID)
    upper = Fraction(ceil(high * _PI_GRID), _PI_GRID)
    _ask(lower <= low and high <= upper, "a bound of pi is rounded towards it")
    return lower, upper


def _rational_log_bounds(x: Fraction) -> Interval:
    """Enclose the log of a positive rational using log(x) = log(m) + k log(2)."""
    if x == 1:
        return Fraction(0), Fraction(0)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    # The power of 2, the product, the test and the double; and the four ends after.
    _spend(3 * _number_work(x, 1 << abs(k)) + 4 * _number_work(k, 1 << 160))
    reduced = x * Fraction(2) ** -k
    if reduced < 1:
        reduced *= 2
        k -= 1
    low, high = _log_series_bounds(reduced)
    two_low, two_high = _log_series_bounds(Fraction(2))
    return (
        low + k * (two_low if k >= 0 else two_high),
        high + k * (two_high if k >= 0 else two_low),
    )


def _log_series_bounds(argument: Fraction) -> Interval:
    """Enclose log of a rational from 1 to 2, via the series for twice atanh(z)."""
    scale = 2**160
    # The quotient, its square, the two products with the scale and their whole parts, and then
    # 48 terms of three operations each on numbers of 160 bits.
    _spend(8 * _number_work(argument, argument) + 48 * 3 * _number_work(scale, scale))
    z = (argument - 1) / (argument + 1)
    power = int(z * scale)
    square = int(z**2 * scale)
    total = 0
    for n in range(48):
        total += power // (2 * n + 1)
        power = power * square // scale
    # 0 <= z <= 1/3. Each power loses less than 3 units: the previous loss is
    # divided by at least 9, and rounding the square and product costs less than 2.
    # The term division loses less than one more unit. The geometric tail of
    # twice the series is at most 2 * (1/3)^97 / (1 - 1/9) < 2^-151.
    return Fraction(2 * total, scale), Fraction(2 * total + 2 * 48 * 4 + 512, scale)


def _scaled(a: Interval, number: Fraction) -> Interval:
    """An interval times a number. Its two products, and the comparisons, which cost less than
    they do; one product for an exact point, one number twice."""
    if a[0] is a[1]:
        _spend(_number_work(a[0], number))
        one = _exact(a[0] * number)
        return one, one
    _spend(4 * _TERM + 2 * max(_words(a[0]), _words(a[1])) * _words(number))
    one, two = _exact(a[0] * number), _exact(a[1] * number)
    return (min(one, two), max(one, two))


def _times_interval(a: Interval, b: Interval) -> Interval:
    """The product of two intervals: the least and the most of the products of their ends.

    Its work is that of the four products, of the largest ends of each, and `_TERM` for each of
    the six comparisons that find the least and the most: measured, these cost less than the
    products do at every size (ADR 129), so their words are in the products' charge. An exact
    point, as at a witness, is one number twice, and its products are made once: with two points,
    one product and no comparison.
    """
    ours = (a[0],) if a[0] is a[1] else a
    theirs = (b[0],) if b[0] is b[1] else b
    count = len(ours) * len(theirs)
    _spend(_TERM * (3 * count - 2) + count * max(map(_words, ours)) * max(map(_words, theirs)))
    products = [_exact(x * y) for x in ours for y in theirs]
    return (min(products), max(products))


def _power_interval(a: Interval, power: int) -> Interval:
    """All powers that a number in the interval may have, as tight as an interval can be.

    Each end is raised with `_exact_power`, so a power too large to make is refused before it is.
    """
    low = _exact_power(a[0], power)
    # An exact point, as at a witness, one number twice, is raised once.
    high = low if a[0] is a[1] else _exact_power(a[1], power)
    if power % 2 == 0 and a[0] < 0 < a[1]:
        _spend(_number_work(low, high))
        return (Fraction(0), max(low, high))
    if power % 2 == 0 and a[1] <= 0:
        return (high, low)
    return (low, high)


def _interval_of(
    a: Polynomial, box: dict[int, Interval], *, most_power: int | None = _MOST_POWER
) -> Interval:
    """An interval that holds the formula at every point of the box. It may be wider than needed.

    Each power is asked by its size before it is made (`_exact_power`), and each product and sum
    after (`_exact`), also with `most_power` None, as at an exact witness, where a power has no
    cap of its own. The first factor of a term is not multiplied by 1, a term is not scaled by a
    number 1, and the first term is not added to 0: each would make the numbers it was given.
    """
    _spend(_pass_work(a))
    total: Interval | None = None
    for monomial, number in a.items():
        part: Interval | None = None
        for atom, power in monomial:
            _ask(most_power is None or power <= most_power, "a power is too high to be followed")
            raised = _power_interval(box[atom], power)
            part = raised if part is None else _times_interval(part, raised)
        if part is None:
            # A number alone: an exact point.
            alone = _exact(number)
            part = (alone, alone)
        elif number != 1:
            part = _scaled(part, number)
        total = part if total is None else _interval_sum(total, part)
    if total is None:
        zero = Fraction(0)
        return (zero, zero)
    return total


def _derivative(a: Polynomial, atom: int) -> Polynomial:
    """The derivative of a polynomial by one of its atoms: a pass over it, and each number of it
    times its power, added to the number of the term that it makes."""
    _spend(_pass_work(a))
    found: Polynomial = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        power = powers.get(atom, 0)
        if power:
            powers[atom] = power - 1
            rest = tuple(sorted((n, p) for n, p in powers.items() if p))
            found[rest] = _add_numbers(
                found.get(rest, Fraction(0)), _multiply_numbers(number, power)
            )
    return {monomial: number for monomial, number in found.items() if number}
