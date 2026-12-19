"""Roots, exponentials, logarithms, waves, and exact real formulas built from them.

Numeric results carry guaranteed error bounds. Symbolic results use the exact scalar operations
already understood by the prover and the independent certificate checker.

Each function works on whole numbers scaled by a power of two, called ulps below. The
working precision has `_GUARD` bits to spare, and the bounds on lost ulps are generous, so
that they are easy to check by hand:

- Dropping the fraction of a division loses less than 1 ulp, and a term takes two of them.
  Later terms carry that error on, multiplied by at most e^|x| in total. Arguments are
  first reduced to |x| < 4, so each term costs under 2 * e^4 < 128 ulps.
- A series stops once its terms are at most 1 ulp and at least halving, so the terms left
  out add up to about 1 ulp. Because each term of a longer series gains bits faster, one
  needs fewer than 2^12 terms, and loses fewer than the 2^20 ulps that `_LOST` allows.
- At 3000 digits, the most that `digits` gives, the series for the logarithm of 2 takes about 3200
  terms, and those for waves and powers about 1400. An angle needs as many more bits as it has
  itself, so the count stays below 2^12 for angles up to about 10^5000 with 48 digits, and
  10^2500 with 3000. Beyond that this argument says nothing.
"""

from fractions import Fraction
from functools import cache, lru_cache
from math import factorial, isqrt, prod
from typing import TYPE_CHECKING, Any, cast, overload

from totum import balls
from totum.balls import Ball, precision
from totum.errors import ChemError
from totum.units import (
    OwnArithmetic,
    Quantity,
    _from_ball,
    _provenance,
    _shared_ball_affine,
    as_quantity,
)

if TYPE_CHECKING:
    from totum.prover import Unknown

_GUARD = 48
_LOST = 2**20


def _plain(x: object, name: str) -> Quantity:
    """Read an argument that must have no unit."""
    value = as_quantity(x)
    if value is None:
        raise ChemError(f"cannot take {name} of {x!r}: it is not an exact number or quantity")
    if any(value.dimension):
        raise ChemError(f"cannot take {name} of {value}: divide by a unit first")
    return value


def _ratio(x: Quantity) -> tuple[int, int]:
    """The value of `x` as a top and a bottom, which may share factors."""
    if x.ball is None:
        return x.value.numerator, x.value.denominator
    middle, _, exponent = x.ball
    return (middle << exponent, 1) if exponent >= 0 else (middle, 1 << -exponent)


def _spread(x: Quantity, bits: int) -> int:
    """The error of `x` in ulps of 2^-bits, rounded up."""
    if x.ball is None:
        return 0
    _, radius, exponent = x.ball
    return radius << (exponent + bits) if exponent + bits >= 0 else -(-radius >> -exponent - bits)


def _nearest(top: int, bottom: int) -> int:
    """The whole number nearest to `top / bottom`."""
    return (2 * top + bottom) // (2 * bottom)


def _result(value: int, error: int, bits: int, of: Quantity) -> Quantity:
    """`value` ulps of 2^-bits, within `error` ulps, worked out from the quantity `of`."""
    return _provenance(_from_ball(balls.rounded(value, error, -bits), of.dimension, False), of)


def _smallness(top: int, bottom: int) -> int:
    """How many leading zero bits a fraction has, so that small results keep their precision."""
    return max(0, bottom.bit_length() - top.bit_length() + 1)


def _arctan_inverse(n: int, sign: int, bits: int) -> int:
    """The sum of n^-k / k for odd k, with signs alternating if `sign` is -1."""
    power = total = (1 << bits) // n
    k, factor = 1, 1
    while power:
        power //= n * n
        k, factor = k + 2, factor * sign
        total += factor * (power // k)
    return total


def _erf_series(top: int, bottom: int, bits: int) -> tuple[int, int]:
    """The alternating erf numerator series and error in ulps for |top / bottom| <= 1."""
    negative = top < 0
    top = abs(top)
    term = total = (top << bits) // bottom
    square_top, square_bottom = top * top, bottom * bottom
    n, sign, error = 0, -1, 1
    while term:
        next_term = term * square_top * (2 * n + 1) // (square_bottom * (n + 1) * (2 * n + 3))
        if not next_term:
            # The omitted series is alternating and the first omitted term is below two ulps.
            error += 3
            break
        total += sign * next_term
        sign = -sign
        term = next_term
        n += 1
        # The exact term ratio is at most 1/3. Each rounded term therefore inherits less than
        # 3/2 ulps of error from its predecessor, which these two ulps cover.
        error += 2
    return (-total if negative else total), error


@cache
def _pi(bits: int) -> int:
    """Pi in ulps of 2^-bits, within 2 ulps (Machin's formula)."""
    wide = bits + _GUARD
    quarter = 4 * _arctan_inverse(5, -1, wide) - _arctan_inverse(239, -1, wide)
    return 4 * quarter >> _GUARD


def _arctan_series(top: int, bottom: int, bits: int) -> tuple[int, int]:
    """The alternating series and its error in ulps for an argument of magnitude at most 1/2."""
    negative = top < 0
    top = abs(top)
    power = total = (top << bits) // bottom
    square_top, square_bottom = top * top, bottom * bottom
    denominator, sign = 1, -1
    error = 1  # The first power is rounded down by less than one ulp.
    while power:
        power = power * square_top // square_bottom
        denominator += 2
        if not power:
            break
        term = power // denominator
        if not term:
            break
        total += sign * term
        sign = -sign
        # Each new power retains less than 1 + 1/4 + ... = 4/3 ulps of error. Dividing
        # by the odd denominator and rounding loses less than two ulps per term.
        error += 2
    # The first omitted term is below two ulps by the same bound, and bounds the tail.
    return (-total if negative else total), error + 2


def _arctan_positive(top: int, bottom: int, bits: int) -> tuple[int, int]:
    """atan of a nonnegative rational, reduced to the series interval [-1/2, 1/2]."""
    if top > bottom:
        complement, error = _arctan_positive(bottom, top, bits)
        return _pi(bits) // 2 - complement, error + 2
    if 2 * top > bottom:
        # atan(x) = pi/4 + atan((x - 1) / (x + 1)); this quotient is in [-1/3, 0).
        difference, error = _arctan_series(top - bottom, top + bottom, bits)
        return _pi(bits) // 4 + difference, error + 2
    return _arctan_series(top, bottom, bits)


@cache
def _log_2(bits: int) -> int:
    """The natural logarithm of 2 in ulps of 2^-bits, within 2 ulps."""
    return 2 * _arctan_inverse(3, 1, bits + _GUARD) >> _GUARD


def _series(x: int, bits: int) -> tuple[int, int, int]:
    """The cosine, sine, and exponential of `x`, all in ulps of 2^-bits, for |x| < 4.

    They share the terms x^n / n!, and differ only in which they take and with what sign.
    """
    one = 1 << bits
    cosine, sine, exponential = one, 0, one
    term, n = one, 0
    while abs(term) > 1 or n < 8:
        n += 1
        term = (term * x >> bits) // n
        exponential += term
        signed = -term if n % 4 in (2, 3) else term
        if n % 2:
            sine += signed
        else:
            cosine += signed
    return cosine, sine, exponential


@lru_cache(maxsize=1024)
def _wave(top: int, bottom: int, kept: int) -> tuple[int, int, int, int]:
    """The cosine and sine of an exact angle, the error of both, and the bits they all use.

    Programs often want both at one angle, and the series gives both, so they are remembered.
    `kept` is the precision to reach, and a part of what they are remembered by.
    """
    whole = abs(top) // bottom
    bits = kept + _GUARD + whole.bit_length() + _smallness(top, bottom)
    angle = _nearest(top << bits, bottom)
    # Enough bits that subtracting every full turn leaves an angle between -pi and pi.
    turns = _nearest(angle, 2 * _pi(bits))
    angle -= 2 * turns * _pi(bits)
    cosine, sine, _ = _series(angle, bits)
    return cosine, sine, _LOST + 4 * abs(turns), bits


def _sine_or_cosine(x: object, name: str) -> Quantity | Unknown:
    if isinstance(x, OwnArithmetic) and as_quantity(x) is None:
        from totum.prover import wave

        exact = wave(x, name)
        if exact is not None:
            return exact
    angle = _plain(x, name)
    top, bottom = _ratio(angle)
    if not top and angle.ball is None:
        return _provenance(Quantity(Fraction(name == "cos")), angle)
    cosine, sine, lost, bits = _wave(top, bottom, precision())
    # Neither function is ever steeper than 1, so an error in the angle does not grow.
    error = lost + _spread(angle, bits)
    if error >= 1 << bits:
        return _provenance(Quantity(Fraction(0), error=Fraction(1)), angle)
    return _result(cosine if name == "cos" else sine, error, bits, angle)


@lru_cache(maxsize=4096)
def cosine_of_turn(top: int, bottom: int, bits: int) -> int:
    """The cosine of `top / bottom` of a whole turn, in ulps of 2^-bits, within 2 ulps."""
    # Less than half a turn either way, so that the angle is at most pi.
    top = (2 * top + bottom) % (2 * bottom) - bottom
    wide = bits + _GUARD
    # Pi is off by 2 ulps at most, and so is this much of it. Rounding adds another, which is far
    # below what the series may lose. All of that is below one of the larger ulps.
    cosine = _series(_nearest(top * _pi(wide), bottom), wide)[0]
    return (cosine + (1 << (_GUARD - 1))) >> _GUARD


@overload
def cos(x: Unknown) -> Unknown: ...
@overload
def cos(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def cos(x: object) -> Quantity | Unknown: ...
def cos(x: object) -> Quantity | Unknown:
    """The cosine of an angle in radians. For a symbolic angle, it is exact, and an `Unknown`.

    A number gives a `Quantity` with a bound on its error, never a float. An angle with a unit
    raises `ChemError`; divide by the unit first.
    """
    return _sine_or_cosine(x, "cos")


@overload
def sin(x: Unknown) -> Unknown: ...
@overload
def sin(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def sin(x: object) -> Quantity | Unknown: ...
def sin(x: object) -> Quantity | Unknown:
    """The sine of an angle in radians. For a symbolic angle, it is exact, and an `Unknown`.

    A number gives a `Quantity` with a bound on its error, never a float. An angle with a unit
    raises `ChemError`; divide by the unit first.
    """
    return _sine_or_cosine(x, "sin")


@overload
def atan(x: Unknown) -> Unknown: ...
@overload
def atan(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def atan(x: object) -> Quantity | Unknown: ...
def atan(x: object) -> Quantity | Unknown:
    """The arctangent of a dimensionless exact number, with a guaranteed error bound.

    It reduces the rational argument to the alternating series on [-1/2, 1/2] using reciprocal
    and pi/4 identities. An uncertain input adds its full radius, since atan is never steeper
    than 1. For a symbolic argument use the integral of 1/(1+t²) from 0 to x.
    """
    from totum.prover import Unknown, analytic

    if isinstance(x, Unknown):
        return analytic(x, "atan")
    angle = _plain(x, "atan")
    top, bottom = _ratio(angle)
    if not top and angle.ball is None:
        return _provenance(Quantity(Fraction(0)), angle)
    bits = precision() + _GUARD + _smallness(abs(top), bottom)
    value, error = _arctan_positive(abs(top), bottom, bits)
    if top < 0:
        value = -value
    error += _spread(angle, bits)
    return _result(value, error, bits, angle)


def _fresnel_series(
    x: Fraction, target: Fraction, kept: int
) -> tuple[Quantity, Quantity, Fraction]:
    """Integrate the Taylor polynomial of exp(i*pi*t²/2) over [0, x]."""
    square = x * x
    # The absolute sum grows at most like exp(pi*x²/2) < 2**(3*x²).
    with balls.Keeping(kept + 32 + 3 * (-(-square.numerator // square.denominator))):
        bits = precision()
        angle = _result(_pi(bits), 2, bits, Quantity(square / 2)) * (square / 2)
        cosine, sine = Quantity(x), Quantity(Fraction(0))
        real, imag = cosine, sine
        n = 0
        while True:
            ratio = angle * Fraction(2 * n + 1, (n + 1) * (2 * n + 3))
            real, imag = -imag * ratio, real * ratio
            # Taylor's integral remainder on the imaginary axis is bounded by the
            # first omitted absolute term, since every derivative of exp(i*u) has norm 1.
            remainder = max(abs(real).most, abs(imag).most)
            if remainder <= target:
                return cosine, sine, remainder
            cosine, sine = cosine + real, sine + imag
            n += 1


def _fresnel_tail(x: Fraction, target: Fraction) -> tuple[Quantity, Quantity, Fraction]:
    """Subtract the asymptotic tail integral from (1+i)/2."""
    bits = precision() + _GUARD
    circle = _result(_pi(bits), 2, bits, Quantity(Fraction(1)))
    square = x * x
    angle = circle * (square % 4 / 2)  # Reduce the rational turn before rounding pi.
    c, s = cos(angle), sin(angle)
    real, imag = -s / (circle * x), c / (circle * x)
    cosine = sine = Quantity(Fraction(1, 2))
    scale = circle * square
    bound = 1 / (circle * x)
    n = 0
    while True:
        cosine, sine = cosine - real, sine - imag
        # After n+1 integrations by parts the residual is a multiple of
        # integral_x^infinity exp(i*pi*t²/2) t^(-2n-2) dt. Integrating the
        # absolute weight gives exactly the magnitude of the last included term.
        if bound.most <= target or 2 * n + 1 >= scale.least:
            return cosine, sine, bound.most
        ratio = (2 * n + 1) / scale
        real, imag = imag * ratio, -real * ratio
        bound *= ratio
        n += 1


def fresnel(x: object) -> tuple[Quantity, Quantity]:
    """Enclose the integrals of cos(pi*t²/2) and sin(pi*t²/2) from 0 to dimensionless x.

    Use an integrated Taylor series or integration by parts at infinity, with a remainder
    bound in either case. The input's error is added to each radius since both integrands
    have magnitude at most one. Negative inputs use odd symmetry.
    """
    value = _plain(x, "Fresnel integrals")
    centre, kept = abs(value.value), precision()
    # Scale the absolute target near zero so the cubic sine integral retains its digits.
    target = min(Fraction(1), centre) ** 3 / (1 << kept)
    if not centre:
        cosine = sine = Quantity(Fraction(0))
        remainder = Fraction(0)
    elif centre * centre < kept:
        cosine, sine, remainder = _fresnel_series(centre, target, kept)
    else:
        cosine, sine, remainder = _fresnel_tail(centre, target)
    sign = -1 if value.value < 0 else 1
    return (
        _provenance(
            Quantity(sign * cosine.value, error=cosine.error + remainder + value.error), value
        ),
        _provenance(Quantity(sign * sine.value, error=sine.error + remainder + value.error), value),
    )


@overload
def erf(x: Unknown) -> Unknown: ...
@overload
def erf(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def erf(x: object) -> Quantity | Unknown: ...
def erf(x: object) -> Quantity | Unknown:
    """The error function on a dimensionless input interval contained in [-1, 1].

    The power series for `erf(x) * sqrt(pi) / 2` alternates with decreasing terms on this range.
    Its omitted tail is bounded by the first omitted term. The input error is covered using that
    series' derivative `exp(-x**2) <= 1`, then the result is multiplied by the bounded `2/sqrt(pi)`.
    For a symbolic argument integrate exp(-t²) from 0 to x, times 2/sqrt(pi).
    """
    from totum.prover import Unknown, analytic, pi_angle

    if isinstance(x, Unknown):
        return 2 * analytic(x, "erf_integral") / pi_angle.square_root()
    value = _plain(x, "erf")
    if value.least < -1 or value.most > 1:
        raise ChemError("erf is only bounded for inputs from -1 to 1")
    top, bottom = _ratio(value)
    if not top and value.ball is None:
        return _provenance(Quantity(Fraction(0)), value)
    bits = precision() + _GUARD + _smallness(abs(top), bottom)
    middle, error = _erf_series(top, bottom, bits)
    error += _spread(value, bits)
    series = _result(middle, error, bits, value)
    return series * (2 / sqrt(pi))


@overload
def gamma(x: Unknown) -> Unknown: ...
@overload
def gamma(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def gamma(x: object) -> Quantity | Unknown: ...
def gamma(x: object) -> Quantity | Unknown:
    """Gamma on positive symbolic or exact rational inputs.

    For a positive integer n it returns `(n - 1)!` exactly. For `n + 1/2`, n >= 0, it returns
    `(2*n)! / (4**n * n!) * sqrt(pi)`, using the existing bounded square root of pi. An uncertain
    numeric input is refused. For other positive rationals the integral of t**(x - 1) * exp(-t)
    from 0 to infinity is bounded, after reduction by Gamma(x + 1) = x * Gamma(x).
    """
    from totum.prover import Unknown, analytic

    if isinstance(x, Unknown):
        return analytic(x, "gamma")
    argument = _plain(x, "gamma")
    if argument.ball is not None:
        raise ChemError("gamma takes an exact positive number, not an interval")
    value = argument.value
    if value <= 0:
        raise ChemError("gamma takes only positive numbers")
    if value.denominator == 1:
        return _provenance(Quantity(Fraction(factorial(value.numerator - 1))), argument)
    if value.denominator != 2:
        shift = max(0, value.__ceil__() - 2)
        if shift > _LARGEST_POWER:
            raise ChemError("gamma needs too many recurrence steps for this number")
        base = value - shift
        factor = prod((base + step for step in range(shift)), start=Fraction(1))
        return _provenance(_gamma_integral(base) * factor, argument)
    n = value.numerator // 2
    factor = Fraction(factorial(2 * n), 4**n * factorial(n))
    result = sqrt(pi) * factor
    return result * _provenance(Quantity(Fraction(1)), argument)


def _gamma_integral(value: Fraction) -> Quantity:
    """Bound the defining integral for 0 < value <= 2."""
    bits = precision()
    cutoff = bits + bits.bit_length() + 8
    finite = _lower_gamma(value, Fraction(cutoff))
    # Beyond cutoff the integrand is bounded by t * exp(-t), whose integral
    # there is (cutoff+1) * exp(-cutoff).
    return finite + Quantity(Fraction(0), error=(cutoff + 1) * exp(-cutoff).most)


def _lower_gamma(shape: Fraction, end: Fraction) -> Quantity:
    """Integrate the positive series for exp(end - t) term by term."""
    if not end:
        return Quantity(Fraction(0))
    # The integral of each term divided by the preceding integral is
    # end/(shape+n), by integration by parts on t**(shape-1)*(end-t)**n.
    term = total = exp(-end)
    n = 0
    tolerance = Fraction(1, 1 << precision())
    while shape + n < 2 * end or term.most > tolerance * total.least:
        n += 1
        term *= end / (shape + n)
        total += term
    # Every remaining ratio is at most 1/2, so their sum is at most term.most.
    return (total + Quantity(Fraction(0), error=term.most)) * exp(shape * log(end)) / shape


def _gamma_shape(shape: object, minimum: int) -> Quantity:
    """Read an exact, dimensionless shape within the series work limit."""
    argument = _plain(shape, "incomplete gamma")
    if argument.ball is not None or not minimum <= argument.value <= 64 or not argument.value:
        low = "above zero" if minimum == 0 else "at least one"
        raise ChemError(f"the gamma shape must be exact, {low}, and at most 64")
    return argument


def _enclosed(low: Fraction, high: Fraction) -> Quantity:
    """Round a closed rational interval outwards."""
    return Quantity((low + high) / 2, error=(high - low) / 2)


def lower_gamma(shape: object, end: object) -> Quantity:
    """Enclose the integral of t**(shape - 1) * exp(-t) from 0 to end.

    The shape is exact, above zero and at most 64. The dimensionless end may
    be bounded and its lower endpoint must be nonnegative. For far ends,
    monotonicity and the complete gamma enclose the integral past the cutoff.
    """
    argument = _gamma_shape(shape, 0)
    upper = _plain(end, "incomplete gamma")
    if upper.least < 0:
        raise ChemError("the incomplete gamma end must be nonnegative")
    cutoff = Fraction(precision() + 2 * argument.value.__ceil__() + 8)
    low = _lower_gamma(argument.value, min(upper.least, cutoff))
    if upper.ball is None and upper.most <= cutoff:
        return _provenance(low, argument, upper)
    high = _lower_gamma(argument.value, upper.most) if upper.most <= cutoff else gamma(argument)
    return _provenance(_enclosed(max(Fraction(0), low.least), high.most), argument, upper)


@lru_cache(maxsize=128)
def _gamma_median(shape: Fraction, bits: int, /) -> Quantity:
    """Find the median using certified signs of the difference from half the total."""
    from totum.roots import _enclose_increasing_root

    target = gamma(shape) / 2
    # The density is strictly positive for t > 0. The integral runs from zero to
    # Gamma(shape), so it crosses the target once. Its mean is shape, by
    # integration by parts. Markov's bound is strict at 2*shape since there
    # is positive mass below that point, so the crossing lies in this bracket.
    low, high = _enclose_increasing_root(
        lambda end: _lower_gamma(shape, end) - target,
        Fraction(0),
        2 * shape,
        shape / (1 << min(64, bits // 2)),
    )
    return _enclosed(low, high)


def gamma_median(shape: object) -> Quantity:
    """Enclose the unique positive end containing half the complete gamma area.

    The dimensionless shape is exact and lies from 1 to 64. The sign bracket
    has width at most shape / 2**min(64, precision_bits//2), before rounding.
    """
    argument = _gamma_shape(shape, 1)
    return _provenance(_gamma_median(argument.value, precision()), argument)


@overload
def tan(x: Unknown) -> Unknown: ...
@overload
def tan(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def tan(x: object) -> Quantity | Unknown: ...
def tan(x: object) -> Quantity | Unknown:
    """The tangent of an angle, where its cosine is proved nonzero.

    For an exact formula, the existing division rule requires `cos(x) != 0` to be given or shown.
    For a quantity, its cosine interval must exclude zero. No pole is rounded through.
    """
    return sin(x) / cos(x)


@overload
def sinh(x: Unknown) -> Unknown: ...
@overload
def sinh(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def sinh(x: object) -> Quantity | Unknown: ...
def sinh(x: object) -> Quantity | Unknown:
    """The hyperbolic sine, `(exp(x) - exp(-x)) / 2`, for dimensionless x."""
    value = cast(Any, x)
    return (exp(value) - exp(-value)) / 2


@overload
def cosh(x: Unknown) -> Unknown: ...
@overload
def cosh(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def cosh(x: object) -> Quantity | Unknown: ...
def cosh(x: object) -> Quantity | Unknown:
    """The hyperbolic cosine, `(exp(x) + exp(-x)) / 2`, for dimensionless x."""
    value = cast(Any, x)
    return (exp(value) + exp(-value)) / 2


@overload
def tanh(x: Unknown) -> Unknown: ...
@overload
def tanh(x: Quantity | int | Fraction) -> Quantity: ...
@overload
def tanh(x: object) -> Quantity | Unknown: ...
def tanh(x: object) -> Quantity | Unknown:
    """The hyperbolic tangent, `(exp(x) - exp(-x)) / (exp(x) + exp(-x))`.

    The positive denominator follows from the existing exponential facts, so a symbolic x needs no
    added assumption about e or log. The result is dimensionless and avoids doubling the exponent.
    """
    value = cast(Any, x)
    positive, negative = exp(value), exp(-value)
    return (positive - negative) / (positive + negative)


_LARGEST_POWER = 60_000


def _exp(top: int, bottom: int) -> tuple[int, int, int]:
    """e to an exact power and its error, both in ulps of 2^-bits, and those bits."""
    if top < -_LARGEST_POWER * bottom:
        # e^-60000 is below 2^-80000.
        return 0, 1, 80_000
    bits = precision() + _GUARD + 20
    power = _nearest(top << bits, bottom)
    doublings = _nearest(power, _log_2(bits))
    value = _series(power - doublings * _log_2(bits), bits)[2]
    return value, _LOST + 4 * abs(doublings), bits - doublings


def exp(x: object) -> Quantity:
    """The number e raised to the power `x`, as a `Quantity` with a bound on its error.

    `x` must be an exact number or a quantity without a unit, so divide by a unit first;
    otherwise it raises `ChemError`. It also raises it if `x` is above 60000. An unknown gives
    an exact formula instead. `exp(0)` is exactly 1.
    """
    own = x.exponential() if isinstance(x, OwnArithmetic) else None
    if own is not None:
        return own  # type: ignore[return-value]  # It stands in for one everywhere.
    power = _plain(x, "exp")
    top, bottom = _ratio(power)
    if power.most > _LARGEST_POWER:
        raise ChemError(f"exp({power}) is too large to compute")
    if not top and power.ball is None:
        return _provenance(Quantity(Fraction(1)), power)
    value, lost, bits = _exp(top, bottom)
    if power.ball is None:
        return _result(value, lost, bits, power)
    fine = precision() + _GUARD
    spread, small = _spread(power, fine), 1 << (fine - 10)
    if spread <= small:
        # e^(x + d) - e^x = e^x (e^d - 1), and e^d - 1 <= d + d^2 for any d up to 1. Here d is
        # at most 2^-10, so d + d^2 <= d (1 + 2^-10). The last ulp covers rounding down.
        reach = (value + lost) * spread * 1025 >> (fine + 10)
        return _result(value, lost + reach + 1, bits, power)
    # The curve only steepens, so the upper end of the bounds is the furthest away.
    most = power.most
    high, high_lost, high_bits = _exp(most.numerator, most.denominator)
    fine = max(bits, high_bits)
    value, lost = value << (fine - bits), lost << (fine - bits)
    high, high_lost = high << (fine - high_bits), high_lost << (fine - high_bits)
    return _result(value, high - value + high_lost + 2 * lost, fine, power)


def log(x: object) -> Quantity:
    """The natural logarithm of a positive number. `log(x) / log(10)` is base ten.

    It gives a `Quantity` with a bound on its error, and `log(1)` is exactly 0. It raises
    `ChemError` if `x` is zero or negative, or has a unit; divide by the unit first.
    """
    own = x.logarithm() if isinstance(x, OwnArithmetic) else None
    if own is not None:
        return own  # type: ignore[return-value]  # It stands in for one everywhere.
    number = _plain(x, "log")
    top, bottom = _ratio(number)
    if number.least <= 0:
        raise ChemError(f"cannot take log of {number}: it must be above zero")
    if top == bottom and number.ball is None:
        return _provenance(Quantity(Fraction(0)), number)
    bits = precision() + _GUARD + (_smallness(top - bottom, bottom) if top != bottom else 0)
    halvings = top.bit_length() - bottom.bit_length()
    # Now scale the fraction by 2^-halvings, to bring it between 2/3 and 4/3.
    top, bottom = top << max(0, -halvings), bottom << max(0, halvings)
    if 3 * top > 4 * bottom:
        halvings, bottom = halvings + 1, bottom * 2
    elif 3 * top < 2 * bottom:
        halvings, top = halvings - 1, top * 2
    # log(m) = 2 (z + z^3/3 + z^5/5 + ...) where z = (m - 1) / (m + 1), so |z| <= 1/5.
    z = _nearest((top - bottom) << bits, top + bottom)
    square = z * z >> bits
    power, total, k = z, z, 1
    while abs(power) > 1:
        power = power * square >> bits
        k += 2
        total += power // k
    reach = 0
    if number.ball is not None:
        # The curve is steepest at the lower end: -log(1 - r) <= r / (1 - r), where r is the
        # radius over the middle. The last ulp covers rounding down.
        middle, radius, _ = number.ball
        reach = (radius << bits) // (middle - radius) + 1
    return _result(
        2 * total + halvings * _log_2(bits), _LOST + 4 * abs(halvings) + reach, bits, number
    )


def sqrt(x: object) -> Quantity:
    """The square root of a number or quantity, such as `sqrt(quantity("9 m^2"))`.

    The root of a perfect square is exact.
    """
    own = x.square_root() if isinstance(x, OwnArithmetic) else None
    if own is not None:
        return own  # type: ignore[return-value]  # It stands in for one everywhere.
    square = as_quantity(x)
    if square is None:
        raise ChemError(f"cannot take sqrt of {x!r}: it is not an exact number or quantity")
    if any(power % 2 for power in square.dimension):
        raise ChemError(f"cannot take sqrt of {square}: its unit is not the square of a unit")
    if square.least < 0:
        raise ChemError(f"cannot take sqrt of {square}: it could be below zero")
    dimension = tuple(power // 2 for power in square.dimension)
    top, bottom = _ratio(square)
    if square.ball is None:
        exact = Fraction(isqrt(top), isqrt(bottom))
        if exact**2 == square.value:
            return _provenance(Quantity(exact, dimension), square)
    shift = precision() + _GUARD + max(0, bottom.bit_length() - top.bit_length())
    root = isqrt((top << 2 * shift) // bottom)
    # |sqrt(v + d) - sqrt(v)| = |d| / (sqrt(v + d) + sqrt(v)) <= |d| / sqrt(v). Rounding the
    # root down makes this larger, and the last two ulps cover rounding the root and this.
    reach = _spread(square, 2 * shift) // root
    return _provenance(_from_ball(balls.rounded(root, reach + 2, -shift), dimension, False), square)


class _Pi(Quantity):
    """Pi, worked out to as many digits as are kept wherever it is used."""

    __slots__ = ()

    @property
    def _ball(self) -> Ball:
        bits = precision() + _GUARD
        return balls.rounded(_pi(bits), 2, -bits)

    @_ball.setter
    def _ball(self, ball: Ball | None) -> None:
        """Making a quantity sets this, and pi has no need of it."""

    @property
    def _affine_form(self) -> tuple[Fraction, dict[int, Fraction]]:
        """Share pi's bounded cause at a given working precision."""
        return _shared_ball_affine(self._ball, precision() + _GUARD)

    @property
    def _retains_shared_causes(self) -> bool:
        """Pi's bounded cause is shared at each working precision."""
        return True

    def __reduce__(self) -> str:
        return "pi"  # So that a copy is this same number.


pi: Quantity = _Pi(Fraction(0))
"""The circumference of a circle over its diameter."""
