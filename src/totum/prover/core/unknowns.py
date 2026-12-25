"""A formula in unknown numbers, and the small readings of one that every rule needs.

`Unknown` is a polynomial over a product of others, with a unit. It has the arithmetic of numbers
and refuses what it cannot keep exact. Its comparisons give a `Claim`, and a proof of one is asked
for in `claims.py`, which imports this module, as do `search.py` and `waves.py` that `Unknown`
calls back. Those three calls are imported where they are made.

Below the class are the helpers that read a formula: its names, its parts, its text, and whether
it is a plain number or one unknown alone. `_formula` turns what a program writes into one.
These are the arithmetic that has to be trusted. `certificates/` checks them again without
this code.
"""

import re
from collections.abc import Container, Iterable, Mapping, Sequence
from fractions import Fraction
from functools import lru_cache
from itertools import count
from math import ceil, floor, isqrt
from typing import TYPE_CHECKING, Any

from totum.checking.evidence import UnknownEvidence, keep_let, note
from totum.errors import ChemError
from totum.numbers.dimensions import Dimension
from totum.numbers.units import OwnArithmetic, Quantity, as_quantity
from totum.prover.core.arithmetic import (
    _NO_PARTS,
    Shape,
    _Below,
    _has_waves,
    _Key,
    _multiply,
    _Pieces,
    _power,
    _reduce_waves,
    _times,
    _written_out,
)
from totum.prover.core.state import (
    _PLAIN,
    _exps,
    _inverses,
    _logs,
    _Name,
    _names,
    _new_names,
    _roots,
)
from totum.prover.polynomials import ONE, Polynomial, add, constant, divided, take_out
from totum.prover.proofs import FromName, _Fact, _Part

if TYPE_CHECKING:
    from totum.prover.core.claims import Claim
    from totum.prover.integrals.records import _Integral, _Open


class Scaled:
    """What a formula scales entry by entry: a vector or a matrix (see `vectors.py`).

    It is here, and not in `vectors.py`, because that module imports this one. A formula leaves
    the product with such a thing to it, as `Vector.__rmul__` and `Matrix.__rmul__` do the work.
    """

    __slots__ = ()
    kind = "an array"


def _claim(of: Unknown, kind: str, sides: tuple[Unknown, Unknown] | None = None) -> Claim:
    """A `Claim` that `of` is `kind` zero, which is what each comparison of formulas makes."""
    # `claims.py` imports this module for `Unknown`, so it cannot be imported at the top.
    from totum.prover.core.claims import Claim

    return Claim(of, kind, sides)


class Unknown(OwnArithmetic):
    """A formula in unknown numbers: one polynomial over a product of others.

    What it is divided by was shown to be above zero, or not zero if its power is even.
    """

    __slots__ = (
        "_construction",
        "_declaration",
        "_has_partial",
        "below",
        "dimension",
        "everywhere",
        "made_of",
        "named",
        "needs",
        "never_negative",
        "pieces",
        "shape",
        "top",
    )

    def __init__(
        self,
        top: Polynomial,
        below: Mapping[_Below, int],
        dimension: Dimension,
        never_negative: bool = False,
        pieces: _Pieces | None = None,
        everywhere: bool = False,
        needs: frozenset[int] = _NO_PARTS,
    ) -> None:
        """Make a formula. `never_negative` is for what was built so, as squares are.

        That may be so only here. With `y > 0` given, |2 / y| is written as 2 / y, which is below
        zero for other y. And sqrt(x)^2 is written as x where it is put under a root. `everywhere`
        says that it is so for every value of every unknown, wherever nothing is divided by zero,
        and that each root in it has a value for all of them. It is so for numbers that are not
        below zero, for even powers of what has only such roots, and for what is added, multiplied,
        or divided from these. The part about roots is checked here, whoever asks for the mark: a
        root may be left only in what the formula is divided by.

        `needs` holds the number of each root and log that the formula was made of, also those that
        cancelled: `sqrt(x) - sqrt(x)` is 0 only where `x` is not below zero, and has no value
        elsewhere. What it is divided by is kept in `below` for the same reason.
        """
        self.top, self.below, self.dimension = top, below, dimension
        self._declaration: UnknownEvidence | None = None
        self._has_partial = False
        self.needs = needs
        if _has_waves(top):
            # A sine squared is one less a cosine squared. Do it here, so that every formula,
            # and every proof about one, already holds the circle at a symbolic angle.
            self.top = _reduce_waves(top)
            pieces = None
        self.never_negative = never_negative
        self.everywhere = everywhere and self._has_sure_roots()
        # The same formula as the sum that it was written as, which shows a search what belongs
        # together: 1 / a - 1 / b rather than (b - a) / (a b).
        self.pieces: _Pieces = {frozenset(below.items()): self.top} if pieces is None else pieces
        self.made_of: tuple[Unknown, int] | None = None  # What it was made a power of.
        self.shape: Shape | None = None
        """How it was written, as a guide for `monotone.py`. A formula's meaning is its top and
        what it is divided by. A shape decides nothing, and a search that follows a wrong one
        only loses time: everything that it finds is shown from the top and the bottom."""
        self._construction: Shape | None = None
        """An operation whose inputs the certificate can replay directly."""
        self.named: tuple[int, str] | None = None
        """The name that `let` gave this formula, with the order in which it was given (ADR 124).
        Only the words of a statement read it, through `_Table.formula`: no proof does."""

    def as_quantity(self) -> Quantity | None:
        """There is no one number to give."""
        return None

    def agrees(self, other: object) -> bool | None:
        """Whether the two are the same in every case."""
        return bool(self == other)

    # --- Arithmetic. ---

    def _with(self, other: object, action: str) -> Unknown:
        value = _formula(other, partials=True)
        if value is None:
            if isinstance(other, Scaled):
                raise ChemError(
                    f"cannot {action} {other.kind} and an unknown: "
                    f"{action} {other.kind} only with {other.kind}, "
                    "or multiply it by the unknown to scale it"
                )
            raise ChemError(f"cannot {action} {other!r} and an unknown: it is not an exact number")
        if _is_plain_zero(value):
            # A plain 0, from which `sum` starts. It may be what is left of a root.
            return Unknown({}, {}, self.dimension, True, None, True, value.needs)
        if value.dimension != self.dimension:
            if _is_plain_zero(self):
                return value
            kinds = " and ".join(str(Quantity(Fraction(1), x.dimension)) for x in (self, value))
            raise ChemError(f"cannot {action}: the units are those of {kinds}")
        return value

    def __add__(self, other: object) -> Unknown:
        value = self._with(other, "add")
        below = dict(self.below)
        for key, power in value.below.items():
            below[key] = max(below.get(key, 0), power)
        tops: list[Polynomial] = []
        for one in (self, value):
            top = one.top
            for key, power in below.items():
                top = _multiply(top, _power(key.base, power - one.below.get(key, 0)))
            tops.append(top)
        both = self.never_negative and value.never_negative
        everywhere = self.everywhere and value.everywhere
        pieces = dict(self.pieces)
        for under, top in value.pieces.items():
            pieces[under] = add(pieces.get(under, {}), top)
        needs = self.needs | value.needs
        total = Unknown(
            add(tops[0], tops[1]), below, value.dimension, both, pieces, everywhere, needs
        )
        total.shape = ("+", self, value)
        total._has_partial = self._has_partial or value._has_partial
        return total

    __radd__ = __add__

    def __neg__(self) -> Unknown:
        pieces = {under: add({}, top, -1) for under, top in self.pieces.items()}
        flipped = Unknown(
            add({}, self.top, -1),
            self.below,
            self.dimension,
            not self.top,
            pieces,
            not self.top,
            self.needs,
        )
        flipped.shape = ("neg", self)
        flipped._has_partial = self._has_partial
        return flipped

    def __sub__(self, other: object) -> Unknown:
        return self + -self._with(other, "subtract")

    def __rsub__(self, other: object) -> Unknown:
        return -self + other

    def __mul__(self, other: object) -> Unknown:
        from totum.numbers.functions import pi

        # Imported here, not at the top: `waves.py` imports this module.
        from totum.prover.core.waves import pi_angle

        value = pi_angle if other is pi else _formula(other, partials=True)
        if value is None:
            if isinstance(other, Scaled):
                return NotImplemented  # `Vector.__rmul__` and `Matrix.__rmul__` scale it.
            raise ChemError(f"cannot multiply an unknown by {other!r}: it is not an exact number")
        below = dict(self.below)
        for key, power in value.below.items():
            below[key] = below.get(key, 0) + power
        dimension = tuple(a + b for a, b in zip(self.dimension, value.dimension, strict=True))
        both = self.never_negative and value.never_negative
        everywhere = self.everywhere and value.everywhere
        pieces = _times(self.pieces, value.pieces)
        needs = self.needs | value.needs
        product = Unknown(
            _multiply(self.top, value.top), below, dimension, both, pieces, everywhere, needs
        )
        product.shape = ("*", self, value)
        product._has_partial = self._has_partial or value._has_partial
        return product

    __rmul__ = __mul__

    def __pow__(self, power: object) -> Unknown:
        """This to a power, which is a whole number, another exact number, or a formula.

        A whole number is the product of that many of this, for any base, and that is what a
        polynomial has. No other power is a product. So a half is the root, `sqrt(p) ** k`, which
        is there for a base that is not below zero. All else is `exp(y * log(p))`, e to the power
        times the log of the base, which is there for a base that is shown to be above zero. A
        power that comes to a whole number is that whole power, however it is written.
        """
        if isinstance(power, bool):
            raise ChemError(f"a power is a whole number or a quantity, not {power}")
        if isinstance(power, int):
            return self._to_whole(power)
        value = _as_power(power)
        if any(value.dimension):
            raise ChemError(
                f"cannot raise {self} to the power {value}: "
                "the unit of a power is not 1, so divide by a unit"
            )
        number = _number_alone(value)
        if number is not None and number.denominator == 1:
            return self._to_whole(int(number))
        if number is not None and number.denominator == 2:
            return self._root_for_a_half(number)._to_whole(number.numerator)
        if any(self.dimension):
            raise ChemError(
                f"cannot raise {self} to the power {value}: its unit is not 1, so divide by a unit"
            )
        log_of_base = self._log_where_above_zero()
        if log_of_base is None:
            raise ChemError(
                f"cannot raise {self} to the power {value}: {self} is not shown to be above zero, "
                "and only a whole number as the power takes a base that may be zero or below; "
                "say when it is, as in `with given(x > 0):`"
            )
        return (value * log_of_base).exponential()

    def __rpow__(self, base: object) -> Unknown:
        """A number to this power. `2 ** n` is e to `n` times the exact log of 2."""
        if isinstance(base, float | complex):
            raise ChemError(
                f"{base!r} is a rounded float, so it cannot be raised to the power of an "
                "unknown; use exact(...)"
            )
        value = _formula(base)
        if value is None:
            raise ChemError(
                f"cannot raise {base!r} to the power of an unknown: it is not an exact number"
            )
        return value**self

    def _root_for_a_half(self, half: Fraction) -> Unknown:
        """The root of this, for a power that is a whole number of halves."""
        if any(power % 2 for power in self.dimension):
            raise ChemError(
                f"cannot raise {self} to the power {half}: its unit is not the square of a unit"
            )
        if not self.never_negative and not _is_shown(self >= self * 0):
            raise ChemError(
                f"cannot raise {self} to the power {half}: it could be below zero; "
                "say when it is not, as in `with given(x >= 0):`"
            )
        return self._root()

    def _to_whole(self, power: int) -> Unknown:
        """The product of `power` of this, or one over it for a power below zero."""
        if power < 0:
            return 1 / self._to_whole(-power)
        dimension = tuple(d * power for d in self.dimension)
        good = self.never_negative or power % 2 == 0
        everywhere = self.everywhere or power % 2 == 0
        if not power:
            # D^n / D^n, as x / x is: it has no value where D is zero.
            top = constant(1)
            for key, n in self.below.items():
                top = _multiply(top, _power(key.base, n))
            result = Unknown(top, dict(self.below), dimension, good, None, everywhere, self.needs)
            result.shape = ("^", self, power)
            result._has_partial = self._has_partial
            return result
        below = {key: n * power for key, n in self.below.items()}
        pieces: _Pieces = {frozenset(): constant(1)}
        for _ in range(power):
            pieces = _times(pieces, self.pieces)
        result = Unknown(
            _power(self.top, power), below, dimension, good, pieces, everywhere, self.needs
        )
        result._has_partial = self._has_partial
        result.made_of = (self, power) if power > 1 else None
        result.shape = ("^", self, power)
        return result

    def __truediv__(self, other: object) -> Unknown:
        value = _formula(other, partials=True)
        if value is None:
            if isinstance(other, Scaled):
                raise ChemError(
                    f"cannot divide an unknown by {other.kind}: "
                    f"divide {other.kind} by the unknown instead, which scales it"
                )
            raise ChemError(f"cannot divide an unknown by {other!r}: it is not an exact number")
        return self * value._inverse()

    def __rtruediv__(self, other: object) -> Unknown:
        value = _formula(other, partials=True)
        if value is None:
            raise ChemError(f"cannot divide {other!r} by an unknown: it is not an exact number")
        return value * self._inverse()

    def _inverse(self) -> Unknown:
        self._without_partial("divide by")
        result = self._inverted()
        result.shape = ("inv", self)
        return result

    def _inverted(self, *, formal: bool = False) -> Unknown:
        # Imported here, not at the top: `search.py` imports this module.
        from totum.prover.core.search import _is_not_zero, _sign

        top = constant(1)
        for key, power in self.below.items():
            top = _multiply(top, _power(key.base, power))
        dimension = tuple(-d for d in self.dimension)
        if self.made_of is not None:
            one, many = self.made_of
            if _sign(one.top):
                return one._inverse() ** many
            if many % 2 == 0 and _is_not_zero(one.top):
                under = {_Below(_key(one.top), False): many}
                return Unknown(top, under, dimension, True, None, self.everywhere, self.needs)
        if not self.top:
            raise ChemError("division by zero")
        number, factors = _factors(self.top)
        top = _multiply(top, constant(1 / number))
        below: dict[_Below, int] = {}
        for base, power in factors:
            sign = _sign(base)
            if sign:
                top = _multiply(top, constant(sign**power))
                base = base if sign > 0 else add({}, base, -1)
            elif not formal and not _is_not_zero(base):
                raise ChemError(
                    f"division by {_text(base)}, which could be zero; say when it is not, "
                    "as in `with given(x > 0):`"
                )
            elif power % 2:  # 1 / D is D / D^2, where D^2 is above zero.
                top, power = _multiply(top, base), power + 1
            key = _Below(_key(base), bool(sign))
            below[key] = below.get(key, 0) + power
        return Unknown(
            top, below, dimension, self.never_negative, None, self.everywhere, self.needs
        )

    def __abs__(self) -> Unknown:
        return (self**2).square_root()

    def square_root(self) -> Unknown:
        """The root, which is a new number whose square is this."""
        if any(power % 2 for power in self.dimension):
            raise ChemError(f"cannot take sqrt of {self}: its unit is not the square of a unit")
        if not self.never_negative and not (self >= self * 0)._is_so():
            raise ChemError(f"cannot take sqrt of {self}: it is below zero")
        return self._root()

    def _root(self) -> Unknown:
        """The root of what has the square of a unit and is shown not to be below zero."""
        # Imported here, not at the top: `claims.py` imports this module.
        from totum.prover.core.claims import _chose_a_sign

        self._without_partial("take the root of")
        half = tuple(power // 2 for power in self.dimension)
        top, below = self.top, dict(self.below)
        for key, power in self.below.items():
            base = key.base
            if key.signed:
                # sqrt(N / D^n) is sqrt(N) / D^(n/2), or sqrt(N D) / D^((n+1)/2) if n is odd. That
                # is so where D > 0, which may have been shown from what is given: a choice.
                _chose_a_sign(self, base)
                below[key] = (power + 1) // 2
                top = _multiply(top, _power(base, power % 2))
            else:  # D^n is above zero, but D need not be: sqrt(N / D^n) is sqrt(N D^n) / D^n.
                top = _multiply(top, _power(base, power))
        even = all(power % 2 == 0 for power in below.values())  # 1 / y can be below zero.
        top = _written_out(top)
        if set(top) <= {ONE}:
            number = top.get(ONE, Fraction(0))
            exact = Fraction(isqrt(number.numerator), isqrt(number.denominator))
            if exact**2 == number:
                rooted = Unknown(constant(exact), below, half, True, None, even, self.needs)
                rooted.shape = ("sqrt", self)
                return rooted
        root = _roots.get(_key(top))
        if root is None:
            inside = tuple(power // 2 for power in _dimension(top))
            root = _named(f"sqrt({_text(top)})", inside, square=top)
            _roots[_key(top)] = root
        # What is under this root is `self` times an even power of what `self` is divided by.
        root.sure |= self.everywhere
        one: Polynomial = {((root.number, 1),): Fraction(1)}
        needs = self.needs | {root.number}
        rooted = Unknown(one, below, half, True, None, root.sure and even, needs)
        rooted.shape = ("sqrt", self)
        return rooted

    def exponential(self) -> Unknown:
        """e to this power, which is a new number above zero. It is 1 for the power 0."""
        if any(self.dimension):
            raise ChemError(f"cannot take exp of {self}: its unit is not 1, so divide by a unit")
        self._without_partial("take the exponential of")
        power = _in_parts(self)
        if not power:
            folded = Unknown(constant(1), {}, _PLAIN, True, None, True, self.needs)
            folded._construction = ("exp", self)
            return folded
        one = _exps.get(_key(power))
        if one is None:
            one = _named(f"exp({_text(power)})", _PLAIN, exp=power, arg=self)
            _exps[_key(power)] = one
        # It is so for every value of what it is made of: nothing is divided by or rooted here.
        alone: Polynomial = {((one.number, 1),): Fraction(1)}
        result = Unknown(alone, {}, _PLAIN, True, None, self.everywhere, self.needs)
        result._construction = ("exp", self)
        return result

    def logarithm(self) -> Unknown:
        """The natural log, which has a value where this is above zero, and is refused otherwise.

        It is 0 for 1. It is only made where it is shown that this is above zero, so a log of what
        may be zero or below is not in the language. Where this is shown is not kept: the proof of
        each claim has to show it again, from what is given there.
        """
        if any(self.dimension):
            raise ChemError(f"cannot take log of {self}: its unit is not 1, so divide by a unit")
        found = self._log_where_above_zero()
        if found is None:
            raise ChemError(
                f"cannot take log of {self}: it is not shown to be above zero; "
                "say when it is, as in `with given(x > 0):`"
            )
        return found

    def _log_where_above_zero(self) -> Unknown | None:
        """The natural log of what has no unit, or `None` if it is not shown to be above zero."""
        self._without_partial("take the logarithm of")
        return self._log() if _is_shown(self > 0) else None

    def _log(self) -> Unknown:
        """The natural log of what is above zero, which the caller has shown."""
        number = _in_parts(self)
        if number == constant(1):
            found = Unknown({}, {}, _PLAIN, True, None, True, self.needs)
            found._construction = ("log", self)
            return found
        one = _logs.get(_key(number))
        if one is None:
            one = _named(f"log({_text(number)})", _PLAIN, log=number, arg=self)
            _logs[_key(number)] = one
        alone: Polynomial = {((one.number, 1),): Fraction(1)}
        found = Unknown(alone, {}, _PLAIN, needs=self.needs | {one.number})
        found._construction = ("log", self)
        return found

    @property
    def has_field(self) -> bool:
        """Whether this formula contains a field application or a retained field derivative."""
        return any(name.jet is not None for name in _all_names_in(*_parts_of(self)))

    def _has_sure_roots(self) -> bool:
        """Whether each root in this formula has a value in every case."""
        names = _all_names_in(self.top, *(key.base for key in self.below))
        return all(name.square is None or name.sure for name in names)

    def _without_partial(self, operation: str) -> None:
        """Refuse operations whose certificate cannot keep a partial derivative."""
        if self._has_partial:
            raise ChemError(f"cannot {operation} a partial derivative in this proof")

    # --- Change with time. ---

    def change(
        self,
        rates: Mapping[int, Unknown],
        *,
        formal: bool = False,
        _field_partial: bool = False,
    ) -> Unknown:
        """How fast this changes if each name changes at the rate given, and others not at all.

        This is the chain rule: the sum over names of how much each matters, times how fast it
        changes. A root changes by its square, over twice the root. What it was made of is kept.
        """
        # Imported here, not at the top: `waves.py` imports this module.
        from totum.prover.core.waves import _analytic_slope, _wave_change
        from totum.prover.integrals.records import _free_names
        from totum.prover.integrals.windows import _refuse_moving_window

        total = Unknown({}, {}, _PLAIN, needs=self.needs)
        for name in _names_in(self.top, *(key.base for key in self.below)):
            rate = rates.get(name.number)
            if name.jet is not None:
                if not _field_partial:
                    raise ChemError("differentiate fields with partial(formula, coordinate)")
                rate = name.jet.change(rates, formal=formal)
                # A field at fixed arguments contributes no term to the chain rule.
                # Keep the rate if it carries obligations from a cancelled derivative.
                if _is_plain_zero(rate) and not rate.needs:
                    continue
            elif name.follow is not None:
                rate = _follow_change(name, rates, formal, _field_partial)
            elif name.trig is not None:
                rate = _wave_change(name, rates, formal=formal, field_partial=_field_partial)
            elif name.square is not None:
                square = Unknown(name.square, {}, tuple(2 * d for d in name.dimension))
                root = Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension)
                rate = square.change(rates, formal=formal, _field_partial=_field_partial)
                rate = rate * (2 * root)._inverted(formal=formal) if rate.top else None
            elif name.integral is not None and name.integral.opaque:
                _refuse_moving_window(name, rates)
            elif name.integral is not None and name.integral.between:
                # Its value is shown for the ends as they are, so what it is made of may not move.
                one = name.integral
                parts = (one.of, one.antiderivative, one.at_from[one.by.number].top)
                for free in _all_names_in(*parts, one.at_to[one.by.number].top):
                    moved = rates.get(free.number)
                    if free.number != one.by.number and moved is not None and moved.top:
                        raise ChemError(
                            f"an integral with a log, a root, or a division depends on "
                            f"{free.text}, which changes here, and its value was shown only for "
                            "ends and names that stay as they are"
                        )
            elif name.integral is not None and name.integral.against is None:
                value = Unknown(name.integral.value, {}, name.dimension)
                rate = value.change(rates, _field_partial=_field_partial)
            elif name.opened is not None or name.integral is not None:
                if name.opened is not None:
                    inside = name.opened.free()
                else:
                    assert name.integral is not None
                    one = name.integral
                    inside = _free_names(
                        one.of, one.by, one.rates, one.at_from, one.at_to, one.antiderivative
                    )
                for free in inside:
                    moved = rates.get(free.number)
                    if moved is not None and (moved.top or moved.below):
                        raise ChemError(
                            f"an integral by parts depends on {free.text}, which changes here, "
                            "and how it changes is not known"
                        )
            elif name.complex_rule is not None:
                if any(
                    Unknown(arg, {}, _PLAIN).change(rates, _field_partial=_field_partial).top
                    for arg in name.complex_rule.arguments
                ):
                    raise ChemError("rates of complex Gamma and its integrals are not supported")
            elif name.analytic is not None:
                assert name.arg is not None
                inner = name.arg.change(rates, _field_partial=_field_partial)
                rate = _analytic_slope(name) * inner if inner.top else None
            elif name.arg is not None:
                # (e^p)' is e^p p', and (log p)' is p' / p, as p is above zero.
                inner = name.arg.change(rates, formal=formal, _field_partial=_field_partial)
                alone = Unknown({((name.number, 1),): Fraction(1)}, {}, _PLAIN)
                if not inner.top:
                    rate = None
                else:
                    rate = inner * (
                        alone if name.exp is not None else name.arg._inverted(formal=formal)
                    )
            elif name.least is not None:
                raise ChemError(
                    f"{name.text} has no rate: the least of some numbers is for claims about "
                    "numbers, and does not change smoothly"
                )
            if rate is not None:
                total = total + self._partly(name) * rate
        return total

    def _partly(self, name: _Name) -> Unknown:
        """How much this changes for each unit that one name does, with the others kept."""
        dimension = tuple(a - b for a, b in zip(self.dimension, name.dimension, strict=True))
        total = Unknown(_slope(self.top, name), self.below, dimension)
        for key, power in self.below.items():
            # (1 / D^n)' is -n D' / D^(n + 1).
            slope = _multiply(self.top, _slope(key.base, name))
            below = {**self.below, key: power + 1}
            if not key.signed:
                # D may be below zero, so its power has to stay even.
                slope, below[key] = _multiply(slope, key.base), power + 2
            total = total + Unknown(add({}, slope, -power), below, dimension)
        return total

    # --- Comparisons, which are claims about every case. ---

    def __eq__(self, other: object) -> Claim:  # type: ignore[override]
        return _claim(self - self._with(other, "compare"), "==")

    def __ne__(self, other: object) -> Claim:  # type: ignore[override]
        return _claim(self - self._with(other, "compare"), "!=")

    def __gt__(self, other: object) -> Claim:
        value = self._with(other, "compare")
        return _claim(self - value, ">", (self, value))

    def __ge__(self, other: object) -> Claim:
        value = self._with(other, "compare")
        return _claim(self - value, ">=", (self, value))

    def __lt__(self, other: object) -> Claim:
        value = self._with(other, "compare")
        return _claim(-(self - value), ">", (value, self))

    def __le__(self, other: object) -> Claim:
        value = self._with(other, "compare")
        return _claim(-(self - value), ">=", (value, self))

    __hash__ = None  # type: ignore[assignment]

    def __bool__(self) -> bool:
        raise ChemError(f"{self} is a number and not a claim; compare it, as in x != 0")

    def __str__(self) -> str:
        below = "".join(
            f" / ({_text(key.base)}){f'^{power}' if power > 1 else ''}"
            for key, power in self.below.items()
        )
        return f"({_text(self.top)}){below}" if below else _text(self.top)

    __repr__ = __str__


# --- Small helpers for polynomials of names. ---
def _named(
    text: str,
    dimension: Dimension,
    above: Fraction | None = None,
    square: Polynomial | None = None,
    inverse: Polynomial | None = None,
    integral: _Integral | None = None,
    opened: _Open | None = None,
    exp: Polynomial | None = None,
    log: Polynomial | None = None,
    arg: Unknown | None = None,
    least: tuple[Polynomial, ...] | None = None,
) -> _Name:
    """A name with a number that no other has, whichever thread asks."""
    with _new_names:
        name = _Name(
            len(_names),
            text,
            dimension,
            above,
            square,
            inverse=inverse,
            integral=integral,
            opened=opened,
            exp=exp,
            log=log,
            arg=arg,
            least=least,
        )
        _names.append(name)
        return name


def _key(a: Polynomial) -> _Key:
    return frozenset(a.items())


def _is_unknown(name: _Name) -> bool:
    """Whether nobody made this from other names: not a root, one over, an integral, e^, a log,
    a wave, pi, or a whole turn."""
    return (
        name.square is None
        and name.least is None
        and name.inverse is None
        and name.integral is None
        and name.opened is None
        and name.exp is None
        and name.log is None
        and name.trig is None
        and name.complex_rule is None
        and name.analytic is None
        and not name.pi_symbol
        and not name.whole_turn
        and name.box_root is None
        and name.jet is None
        and name.follow is None
    )


def _dimension(a: Polynomial) -> Dimension:
    """The dimension of any of its terms, as all have the same."""
    total = [0] * len(_PLAIN)
    for x, n in next(iter(a)):
        total = [t + n * d for t, d in zip(total, _names[x].dimension, strict=True)]
    return tuple(total)


def _slope(a: Polynomial, name: _Name) -> Polynomial:
    total: Polynomial = {}
    for monomial, number in a.items():
        power = dict(monomial).get(name.number, 0)
        if power:
            rest = take_out(monomial, ((name.number, 1),))
            total = add(total, {rest: number * power})
    return total


def _follow_change(
    name: _Name, rates: Mapping[int, Unknown], formal: bool, field_partial: bool
) -> Unknown | None:
    """The chain rule for a number that a motion defines, as `certificates/` has it (ADR 126).

    The sum, over each argument whose formula moves, of the derivative of the number in that
    argument, with the moment at which it ends moving too, times the change of the formula. Each
    derivative is a name of its own, which `ends` gives a value with its fact at the state.
    """
    applied = name.follow
    assert applied is not None
    d: Any = applied.definition
    total: Unknown | None = None
    for slot, arg in enumerate(applied.arguments):
        slope = arg.change(rates, formal=formal, _field_partial=field_partial)
        if not slope.top:
            continue
        if applied.by is not None:
            raise ChemError(
                f"{name.text} is a derivative of a number that a motion defines, and its change "
                "is a second derivative: a definition has order 1, so far"
            )
        x = d.unknowns[applied.unknown]
        if x not in d.base():
            raise ChemError(
                f"{name.text} is a number of a derivative of the motion {d.name}, and its change "
                "is a second derivative: a definition has order 1, so far"
            )
        axis = d.arguments[slot]
        if not any(i == slot for _, i, _ in d.tangents):
            raise ChemError(
                f"{name.text} changes as {axis.text} does here, and that needs its derivative in "
                f"{axis.text}: give {d.name} its derivatives along it, as "
                f"along=[({axis.text}, [(x, dx), ...])]"
            )
        term = d._entry(applied.unknown, slot, applied.arguments) * slope
        total = term if total is None else total + term
    return total


def _parts_of(formula: Unknown) -> tuple[Polynomial, ...]:
    """What a formula is made of: its top, what it is divided by, and each root or log that it was
    made of, also one that cancelled."""
    made: tuple[Polynomial, ...] = tuple(
        {((number, 1),): Fraction(1)} for number in sorted(formula.needs)
    )
    return (formula.top, *(key.base for key in formula.below), *made)


def _forgotten(formula: Unknown) -> list[_Name]:
    """Each root or log that a formula was made of and that is not in it now, which has a value
    only in some cases. A root of a sum of squares has one in every case, and is left out."""
    if not formula.needs:
        return []
    seen = {name.number for name in _all_names_in(formula.top, *(k.base for k in formula.below))}
    return [
        _names[number]
        for number in sorted(formula.needs)
        if number not in seen and (_names[number].log is not None or not _names[number].sure)
    ]


def _said_of_forgotten(name: _Name) -> str:
    """Why a root or a log that cancelled still counts, for a message."""
    if name.jet is not None:
        where = "its arguments are defined"
    elif name.inverse is not None:
        where = f"{_text(name.inverse)} is nonzero"
    elif name.log is not None:
        where = f"{_text(name.log)} is above zero"
    elif name.complex_rule is not None:
        where = "its complex Gamma domain conditions hold"
    elif name.analytic_of is not None:
        where = f"{_text(name.analytic_of)} is above zero"
    else:
        assert name.square is not None
        where = f"{_text(name.square)} is not below zero"
    return f"{name.text}, which is not in it now, but has a value only where {where}"


def _names_in(*polynomials: Polynomial) -> list[_Name]:
    """Every name in them, but not those that a root hides."""
    return [_names[x] for x in sorted({x for a in polynomials for m in a for x, _ in m})]


def _all_names_in(*polynomials: Polynomial) -> list[_Name]:
    """Every name in them, with those that a root hides, and those in an integral's value."""
    found: dict[int, _Name] = {}
    waiting = list(polynomials)
    while waiting:
        for name in _names_in(waiting.pop()):
            if name.number not in found:
                found[name.number] = name
                if name.integral is not None:
                    # Only the value is a formula in the state; the rest is how it was checked.
                    waiting.append(name.integral.value)
                    if name.integral.opaque:
                        # A window has no value, so what it is made of is its ends.
                        for end in (*name.integral.at_from.values(), *name.integral.at_to.values()):
                            waiting.append(end.top)
                elif name.opened is not None:
                    waiting += [
                        one.top
                        for one in (*name.opened.at_from.values(), *name.opened.at_to.values())
                    ]
                    waiting.append(name.opened.of)
                elif name.complex_rule is not None:
                    waiting.extend(name.complex_rule.arguments)
                elif name.least is not None:
                    waiting += list(name.least)
                elif name.jet is not None:
                    waiting.extend(part for arg in name.jet.arguments for part in _parts_of(arg))
                elif name.follow is not None:
                    waiting.extend(part for arg in name.follow.arguments for part in _parts_of(arg))
                else:
                    inside = (name.square, name.inverse, name.exp, name.log, name.analytic_of)
                    waiting += [a for a in inside if a is not None]
                if name.whole_turn_of is not None:
                    waiting.append(name.whole_turn_of)
                if name.wave_angle is not None:
                    waiting.append(name.wave_angle.top)
                    waiting += [key.base for key in name.wave_angle.below]
                if name.partner is not None:
                    waiting.append({((name.partner, 1),): Fraction(1)})
    return list(found.values())


def _note_measurements(names: Iterable[_Name]) -> None:
    """Record which measurements supplied the bounds of these names."""
    for name in names:
        if name.measured:
            note(measured=True, sources=name.sources, contexts=name.contexts)


def _text(a: Polynomial) -> str:
    parts = []
    for monomial, number in sorted(a.items()):
        powers = [_names[x].text + (f"^{n}" if n > 1 else "") for x, n in monomial]
        size = [str(abs(number))] if abs(number) != 1 or not powers else []
        parts.append(("- " if number < 0 else "+ ") + " ".join(size + powers))
    return " ".join(parts).removeprefix("+ ") or "0"


def _formula(value: object, *, partials: bool = False) -> Unknown | None:
    if isinstance(value, Unknown):
        if not partials:
            value._without_partial("use this operation with")
        return value
    number = None if isinstance(value, OwnArithmetic) else as_quantity(value)
    if number is None:
        return None
    if number.ball is not None:
        raise ChemError(f"{number} is not exact, so nothing can be proved for every case with it")
    return Unknown(
        constant(number.value), {}, number.dimension, number.value >= 0, None, number.value >= 0
    )


_LET_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


_LETS = count()
"""The order in which names are given, which is the order of their lines in the words."""


def _let(name: object, value: object) -> Unknown:
    """The same formula, with a name that the words of a statement print for it (ADR 124).

    It is a copy: the formula itself is not changed, and a proof reads the copy as it reads the
    formula, as nothing but `_Table` looks at the name. A plain number, or one unknown alone, is
    refused, as each prints as one word already, and so is a word that the printed lines are made
    of, such as `n` or `so`.
    """
    if type(name) is not str or _LET_NAME.fullmatch(name) is None:
        raise ChemError(
            f"a name for a formula is one word of ASCII letters, digits and _, that begins with a "
            f"letter, not {name!r}"
        )
    # Imported here: `certificates/` reads the names again, and refuses them in these words.
    from totum.certificates.atoms import _FUNCTION_WORDS
    from totum.certificates.lets import _A_NUMBER, _LINE_WORDS, _ONE_WORD

    if name in _FUNCTION_WORDS or name in _LINE_WORDS:
        raise ChemError(f"the name {name!r} is a word of the printed text; choose another")
    formula = _formula(value)
    if formula is None:
        raise ChemError(f"a name stands for a formula of unknowns, not {value!r}")
    if _number_alone(formula) is not None:
        raise ChemError(_A_NUMBER.format(name))
    alone = _alone(formula)
    if alone is not None and _is_unknown(alone):
        raise ChemError(_ONE_WORD.format(name))
    named = Unknown.__new__(Unknown)
    for slot in Unknown.__slots__:
        setattr(named, slot, getattr(formula, slot))
    named.named = (next(_LETS), name)
    keep_let(named)
    return named


def _as_power(power: object) -> Unknown:
    """What something is raised to, as a formula. A float and what is not a number are refused."""
    if isinstance(power, float | complex):
        raise ChemError(f"{power!r} is a rounded float, so it cannot be a power; use exact(...)")
    value = _formula(power, partials=True)
    if value is None:
        raise ChemError(f"the power of an unknown is an exact number or a formula, not {power!r}")
    value._without_partial("use as an exponent")
    return value


def _number_alone(formula: Unknown) -> Fraction | None:
    """The number that a formula comes to, if it has no name in it and is over nothing."""
    if formula.below or not set(formula.top) <= {ONE}:
        return None
    return formula.top.get(ONE, Fraction(0))


def _is_shown(claim: Claim) -> bool:
    """Whether a claim holds in every case that is given here. It takes no cases to find out."""
    try:
        return claim._is_so()
    except ChemError:
        return False


def _factors(a: Polynomial) -> tuple[Fraction, list[tuple[Polynomial, int]]]:
    """A number, and polynomials with their powers, whose product is `a`.

    Only what is easy to see is taken out: names that are in every term, and the square of a root.
    """
    shared = dict(next(iter(a)))
    for monomial in a:
        powers = dict(monomial)
        shared = {x: min(n, powers.get(x, 0)) for x, n in shared.items()}
    common = tuple((x, n) for x, n in shared.items() if n)
    rest = {}
    for monomial, number in a.items():
        left = take_out(monomial, common)
        rest[left] = number
    size = abs(rest[min(rest)])
    rest = {monomial: number / size for monomial, number in rest.items()}
    factors: list[tuple[Polynomial, int]] = [({((x, 1),): Fraction(1)}, n) for x, n in common]
    if set(rest) == {ONE}:
        return size * rest[ONE], factors
    for root in _roots.values():
        square = root.square
        if square and set(square) == set(rest):
            share = square[min(square)] / rest[min(rest)]
            if share > 0 and all(square[m] == share * rest[m] for m in rest):
                return size / share, [*factors, ({((root.number, 1),): Fraction(1)}, 2)]
    return size, [*factors, (rest, 1)]


def _expanded(part: _Part) -> Polynomial:
    number, facts, squares = part
    total = constant(number)
    for fact in facts:
        total = _multiply(total, fact.of)
    for one in squares:
        total = _multiply(total, _multiply(one, one))
    return _written_out(total)


def _adds_up(
    goal: Polynomial,
    strict: bool,
    parts: Sequence[_Part],
    known: list[_Fact],
    times: tuple[Polynomial, Polynomial] = ({}, {}),
) -> bool:
    """Whether the parts show the goal. This is the step that a proof rests on.

    With `times` as (g, p), they show that the goal is at least g times p, as `_found_but_for` asks.
    The two sides are compared as formulas are made: with each sine squared written as one less
    the cosine squared. `certificates/` compares them so too.
    """
    total = _written_out(_multiply(*times))
    above = False
    for number, facts, squares in parts:
        if number <= 0 or not all(any(fact is one for one in known) for fact in facts):
            return False
        total = add(total, _expanded((number, facts, squares)))
        above |= not squares and all(fact.strict for fact in facts)
    if total != goal and (_has_waves(total) or _has_waves(goal)):
        total, goal = _reduce_waves(total), _reduce_waves(goal)
    return total == goal and (above or not strict)


def _in_parts(formula: Unknown) -> Polynomial:
    """The formula with a name for one over each thing that it is over.

    N / D^2 becomes a + b / D + c / D^2, with `a`, `b`, and `c` as small as dividing N by D makes
    them. So fractions add up like anything else, where multiplying out would hide what they are.
    """
    whole: Polynomial = {}
    for under, top in formula.pieces.items():
        total = _written_out(top)
        for key, power in sorted(under, key=lambda one: sorted(one[0].terms)):
            base, many = key.base, power
            if not key.signed:  # What is not zero has a square that is above zero.
                base, many = _written_out(_multiply(base, base)), power // 2
            one_over = _one_over(base, None if key.signed else key.base)
            parts: Polynomial = {}
            for left in range(many, 0, -1):
                total, rest = divided(total, base)
                parts = add(parts, _multiply(rest, {((one_over, left),): Fraction(1)}))
            total = add(total, parts)
        whole = add(whole, _written_out(total))
    return whole


def _one_over(base: Polynomial, squared: Polynomial | None) -> int:
    """The name for one over something that is above zero."""
    name = _inverses.get(_key(base))
    if name is None:
        unit = tuple(-d for d in _dimension(base))
        name = _named(f"1/({_text(base)})", unit, inverse=base)
        _inverses[_key(base)] = name
    name.squared = name.squared or squared
    return name.number


@lru_cache(maxsize=256)
def _log_enclosure(argument: Fraction) -> tuple[Fraction, Fraction]:
    """Propose dyadic endpoints with room for the replay checker's separate series."""
    from totum.numbers.balls import Keeping
    from totum.numbers.functions import log

    with Keeping(160):
        number = log(argument)
    scale = 2**128
    # The replay enclosure has width below (1 + |k|) * 2^-145, where k is the
    # binary exponent of the argument. Reserve at least that much extra space.
    margin = 2 + abs(argument.numerator.bit_length() - argument.denominator.bit_length())
    return (
        Fraction(floor(number.least * scale) - margin, scale),
        Fraction(ceil(number.most * scale) + margin, scale),
    )


def _rational_log_facts(*formulas: Polynomial) -> list[_Fact]:
    """Offer numerical enclosures only after the exact identities have been tried."""
    facts = []
    for name in _all_names_in(*formulas):
        if name.log is None or set(name.log) != {ONE} or name.log[ONE] <= 0:
            continue
        low, high = _log_enclosure(name.log[ONE])
        alone = _one(name)
        facts.append(_Fact(add(alone, constant(-low)), False, FromName(name, "log lower")))
        facts.append(_Fact(add(constant(high), alone, -1), False, FromName(name, "log upper")))
    return facts


def _one(name: _Name) -> Polynomial:
    return {((name.number, 1),): Fraction(1)}


def _alone(one: Unknown) -> _Name | None:
    """The name, if this is a single unknown and nothing else."""
    names = _names_in(one.top)
    if len(names) != 1 or names[0].square or names[0].least is not None or one.below:
        return None
    return names[0] if dict(one.top) == {((names[0].number, 1),): Fraction(1)} else None


def _is_plain_zero(value: Unknown) -> bool:
    """Whether it is a 0 without a unit, which fits any unit. A 0 with a unit fits only that one."""
    return (
        not value._has_partial and not value.top and not value.below and value.dimension == _PLAIN
    )


def _unknowns_in(formulas: Iterable[Unknown]) -> list[_Name]:
    """Every unknown in some formulas, also inside a root or below a line, or in a root or a log
    that one was made of."""
    parts = (part for one in formulas for part in _parts_of(one))
    return [one for one in _all_names_in(*parts) if _is_unknown(one) and not one.whole]


def _wholes_in(formulas: Iterable[Unknown]) -> list[_Name]:
    """Every whole unknown in some formulas, found as `_unknowns_in` finds the others.

    A whole unknown has no rate (`_rates` refuses one), so in a motion it is a number that never
    changes.
    """
    parts = (part for one in formulas for part in _parts_of(one))
    return [one for one in _all_names_in(*parts) if _is_unknown(one) and one.whole]


def _is_plain(formula: Unknown) -> bool:
    """Whether it is a polynomial in unknowns, with no other kind of atom in it, nor one that it was
    made of and that may have no value."""
    if formula.below or _forgotten(formula):
        return False
    return all(_is_unknown(name) and not name.whole for name in _all_names_in(formula.top))


def _partial_sources(
    formula: Unknown, *, include_first_order: bool = False
) -> list[tuple[Unknown, _Name]]:
    """The sources and axes of partial derivatives composed into this formula."""
    found: list[tuple[Unknown, _Name]] = []
    waiting = [formula]
    seen: set[int] = set()
    while waiting:
        one = waiting.pop()
        if not one._has_partial or id(one) in seen:
            continue
        seen.add(id(one))
        operation, *operands = one._construction or one.shape or ()
        if operation == "partial":
            source, axis = operands
            assert isinstance(source, Unknown) and isinstance(axis, _Name)
            found.append((source, axis))
            waiting.append(source)
        elif operation == "first_order":
            if include_first_order:
                source, axis, _, _ = operands
                assert isinstance(source, Unknown) and isinstance(axis, _Name)
                found.append((source, axis))
                waiting.append(source)
        else:
            waiting.extend(part for part in operands if isinstance(part, Unknown))
    return found


def _is_ordinary_name(name: _Name) -> bool:
    """Whether this is an ordinary unknown, rather than a compound or exact-angle atom."""
    return (
        name.square is None
        and name.inverse is None
        and name.integral is None
        and name.opened is None
        and name.least is None
        and name.exp is None
        and name.log is None
        and name.trig is None
        and name.complex_rule is None
        and name.analytic is None
        and not name.pi_symbol
        and not name.whole
        and not name.whole_turn
        and name.box_root is None
        and name.jet is None
        and name.follow is None
    )


def _mentions(formula: Unknown, numbers: Container[int]) -> bool:
    """Whether any of these names is in a formula, also inside a root or below a line, or in a
    root or a log that it was made of."""
    return any(name.number in numbers for name in _all_names_in(*_parts_of(formula)))
