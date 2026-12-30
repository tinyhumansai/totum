"""Partial derivatives and fields: `partial`, `first_order`, `Field`, and `field`.

A `Field` is a scalar function of coordinate unknowns with a declared smoothness order. Its value
and derivatives at a point are shared jet entries (`_Jet`), each one a name. `partial`
differentiates a smooth formula in one real unknown. `first_order` gives the coefficient at zero,
or the value and the coefficient together as a `FirstOrder`. The domain that a derivative keeps
is asked about in `domains.py`.
"""

import threading
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Literal, overload

from totum.certificates.atom_reader import (
    _EVERY_ORDER_INDEX,
    _HIGHEST_ORDER,
    _TOO_HIGH_ORDER,
    _declarable,
)
from totum.certificates.atoms import _FUNCTION_WORDS, _at_least
from totum.errors import ChemError
from totum.numbers.dimensions import Dimension
from totum.numbers.unit_parsing import parse_unit
from totum.prover.core.arithmetic import _Below, _Key, _multiply
from totum.prover.core.constructors import _plain_name_or_refuse
from totum.prover.core.domains import (
    _are_defined,
    _first_order_domains_hold,
    _is_defined,
    _on_zero,
    _partial_domain,
    _partial_roots_are_positive,
    _root_checks,
    _zero_domain_holds,
    _zero_givens,
    _zero_point,
)
from totum.prover.core.state import _PLAIN, _Name, _names, _now
from totum.prover.core.substitution import _put_in
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_ordinary_name,
    _key,
    _named,
    _names_in,
    _one_over,
    _parts_of,
)
from totum.prover.polynomials import constant


def partial(formula: object, by: object) -> Unknown:
    """Differentiate a smooth formula in one real unknown, with every other unknown held fixed."""
    source = _formula(formula, partials=True)
    if source is None:
        raise ChemError("partial takes an exact formula to differentiate")
    axis = _partial_axis(by, "partial", "differentiates by")
    _require_smooth(source, "partial")
    if (
        not _are_defined(_partial_domain(source))
        or not _partial_roots_are_positive(source)
        or (source._has_partial and not _first_order_domains_hold(source))
    ):
        raise ChemError(
            "partial needs a defined formula with strictly positive square root arguments; "
            "give the domain before differentiating"
        )
    result = _differentiate(source, axis)
    result._construction = ("partial", source, axis)
    result._has_partial = True
    return result


def _partial_axis(by: object, word: str, action: str) -> _Name:
    axis = (
        _alone(by)
        if isinstance(by, Unknown) and by.shape is None and by._construction is None
        else None
    )
    if axis is None or not _is_ordinary_name(axis):
        raise ChemError(f"{word} {action} one independent real unknown")
    return axis


def _require_smooth(source: Unknown, word: str) -> None:
    parts = [poly for part in _partial_domain(source) for poly in _parts_of(part)]
    for name in _all_names_in(*parts):
        if not (
            _is_ordinary_name(name)
            or name.jet is not None
            or name.square is not None
            or name.inverse is not None
            or name.exp is not None
            or name.log is not None
            or name.trig is not None
            or name.pi_symbol
        ):
            raise ChemError(f"{word} needs a smooth formula in real unknowns")


def _differentiate(source: Unknown, axis: _Name, *, formal: bool = False) -> Unknown:
    rate = Unknown(constant(1), {}, _PLAIN)
    rates = {axis.number: rate}
    derivative = source.change(rates, formal=formal, _field_partial=True)
    # A jet can disappear from the polynomial before the chain rule is used.
    # Retain its required order and the domain of the derivative in that case too.
    visible = {name.number for name in _names_in(source.top, *(key.base for key in source.below))}
    needs = derivative.needs
    for number in sorted(source.needs - visible):
        jet = _names[number].jet
        if jet is not None:
            needs |= jet.change(rates, formal=formal).needs
    dimension = tuple(a - b for a, b in zip(source.dimension, axis.dimension, strict=True))
    assert not derivative.top or derivative.dimension == dimension
    return Unknown(
        derivative.top,
        derivative.below,
        dimension,
        derivative.never_negative,
        derivative.pieces,
        derivative.everywhere,
        needs,
    )


_ZERO_DOMAIN = "first_order needs an open domain at zero; give a formula defined and smooth at zero"


@dataclass(frozen=True, eq=False)
class FirstOrder:
    """The value and first coefficient of a factored expression at zero.

    Pairs add, subtract, negate and multiply, with another pair or a number. They cannot be
    divided or raised to a power, and a pair is not a number to compare: compare `.value` or
    `.coefficient`.
    """

    _at: Unknown
    coefficient: Unknown
    _axis: Unknown

    @property
    def value(self) -> Unknown:
        """Give the checked value at zero."""
        at = self._at
        result = Unknown(at.top, at.below, at.dimension, pieces=at.pieces, needs=at.needs)
        result._has_partial = True
        result._construction = ("first_order_value", self.coefficient)
        return result

    def _operand(self, other: object) -> FirstOrder:
        if isinstance(other, FirstOrder):
            if self._axis is not other._axis:
                raise ChemError("combine first_order factors in the same axis")
            return other
        result = first_order(other, self._axis, factored=True)
        return result

    def __add__(self, other: object) -> FirstOrder:
        if type(other) in (int, Fraction) and other == 0:
            return self
        right = self._operand(other)
        at = self._at + right._at
        coefficient = self.coefficient + right.coefficient
        coefficient._construction = ("first_order_sum", self.coefficient, right.coefficient)
        return FirstOrder(at, coefficient, self._axis)

    __radd__ = __add__

    def __mul__(self, other: object) -> FirstOrder:
        right = self._operand(other)
        at = self._at * right._at
        coefficient = self._at * right.coefficient + self.coefficient * right._at
        coefficient._construction = ("first_order_product", self.coefficient, right.coefficient)
        return FirstOrder(at, coefficient, self._axis)

    __rmul__ = __mul__

    def __neg__(self) -> FirstOrder:
        return self * -1

    def __sub__(self, other: object) -> FirstOrder:
        return self + -self._operand(other)

    def __rsub__(self, other: object) -> FirstOrder:
        raise ChemError(
            "subtract a first_order pair only from another pair: "
            "lift the number first with first_order(number, axis, factored=True)"
        )

    def __truediv__(self, other: object) -> FirstOrder:
        raise ChemError(
            "divide a first_order pair is not supported: "
            "lift the quotient as one formula with first_order(..., factored=True)"
        )

    __rtruediv__ = __truediv__

    def __pow__(self, other: object) -> FirstOrder:
        raise ChemError(
            "raise a first_order pair to a power is not supported: multiply it by itself, "
            "or lift the power as one formula with first_order(..., factored=True)"
        )

    __rpow__ = __pow__

    def __eq__(self, other: object) -> bool:
        raise ChemError(
            "compare the .value or the .coefficient of a first_order pair, not the pair"
        )

    __ne__ = __eq__


@overload
def first_order(formula: object, by: object, *, factored: Literal[False] = False) -> Unknown: ...


@overload
def first_order(formula: object, by: object, *, factored: Literal[True]) -> FirstOrder: ...


@overload
def first_order(formula: object, by: object, *, factored: bool) -> Unknown | FirstOrder: ...


def first_order(formula: object, by: object, *, factored: bool = False) -> Unknown | FirstOrder:
    """Give the coefficient at zero, or retain both terms for arithmetic with factored formulas."""
    source = _formula(formula, partials=True)
    if source is None:
        raise ChemError("first_order takes an exact formula to differentiate")
    if source._has_partial and any(
        part._construction and part._construction[0] == "first_order"
        for part in _partial_domain(source)
    ):
        raise ChemError("first_order takes a formula before other first_order steps")
    if source._has_partial and not _is_defined(source):
        raise ChemError("first_order needs the domain of its partial derivatives")
    axis = _partial_axis(by, "first_order", "takes")
    if (
        (axis.above is not None and axis.above >= 0)
        or (axis.below is not None and axis.below <= 0)
        or (axis.between is not None and not axis.between[0] < 0 < axis.between[1])
    ):
        raise ChemError(_ZERO_DOMAIN + " and declare bounds that put zero in their interior")
    _require_smooth(source, "first_order")
    before = _now.given[:]
    _now.given[:] = _zero_givens(before, axis)
    try:
        domain = []
        point = _zero_point(axis)
        positive = [_on_zero(part, axis) for part in _root_checks(source)]
        for part in _partial_domain(source):
            specialized = _on_zero(part, axis)
            domain.append(specialized)
            for name in _all_names_in(*_parts_of(part)):
                if name.square is not None:
                    positive.append(_put_in(name.square, point, True, specialize_jets=True))
        result = _on_zero(_differentiate(source, axis, formal=True), axis)
        if not _zero_domain_holds([result, *domain], positive):
            raise ChemError(_ZERO_DOMAIN)
    except ChemError as error:
        raise ChemError(_ZERO_DOMAIN) from error
    finally:
        _now.given[:] = before
    result._construction = ("first_order", source, axis, tuple(domain), tuple(positive))
    result._has_partial = True
    if factored:
        assert isinstance(by, Unknown)
        # The domain walk visits the source before its operands.
        return FirstOrder(domain[0], result, by)
    return result


class Field:
    """A scalar field with ordered coordinate slots and a declared smoothness order: None for a
    field of every order, whose jets have an index of at most 32 (ADR 160)."""

    def __init__(
        self, name: str, dimension: Dimension, coordinates: tuple[_Name, ...], order: int | None
    ):
        """Keep the declaration and its shared jet entries."""
        self._name = name
        self._dimension = dimension
        self._coordinates = coordinates
        self._order = order
        self._entries: dict[tuple[object, ...], _Name] = {}
        self._lock = threading.Lock()

    def __call__(self, *arguments: object) -> Unknown:
        """Apply the field to exact coordinate formulas in their declared order."""
        if len(arguments) != len(self._coordinates):
            raise ChemError(f"{self._name} takes {len(self._coordinates)} field arguments")
        values = []
        for argument, coordinate in zip(arguments, self._coordinates, strict=True):
            value = _formula(argument)
            if value is None or value.dimension != coordinate.dimension:
                raise ChemError(
                    f"give field coordinate {coordinate.text} an exact argument with matching units"
                )
            values.append(value)
        return self._entry(tuple(values), (0,) * len(values))

    def _entry(self, arguments: tuple[Unknown, ...], index: tuple[int, ...]) -> Unknown:
        """Intern an entry by its argument formulas and canonical mixed-partial index."""
        if self._order is None and sum(index) > _HIGHEST_ORDER:
            raise ChemError(_EVERY_ORDER_INDEX)
        if not _at_least(self._order, sum(index)):
            raise ChemError(
                f"field {self._name} has declared order {self._order}; need order {sum(index)}"
            )
        normalized = []
        obligations: set[int] = set()
        for arg in arguments:
            top = arg.top
            below: dict[_Below, int] = {}
            obligations.update(arg.needs)
            for denominator, power in arg.below.items():
                base = denominator.base
                if not top:
                    obligations.add(_one_over(base, None))
                    continue
                # Use one representation regardless of what is known of the divisor's sign.
                # An odd power can be made even by multiplying the top and bottom by the base.
                if power % 2:
                    top = _multiply(top, base)
                    power += 1
                unsigned = _Below(denominator.terms, False)
                below[unsigned] = below.get(unsigned, 0) + power
            normalized.append(Unknown(top, below, arg.dimension))
        argument_key = tuple((_key(arg.top), frozenset(arg.below.items())) for arg in normalized)
        key = (index, argument_key)
        with self._lock:
            name = self._entries.get(key)
            if name is None:
                dimension = tuple(
                    power
                    - sum(
                        n * coord.dimension[i]
                        for n, coord in zip(index, self._coordinates, strict=True)
                    )
                    for i, power in enumerate(self._dimension)
                )
                label = f"{self._name}({', '.join(map(str, arguments))})"
                if any(index):
                    label += f" jet {index}"
                name = _named(label, dimension)
                # Extra domain obligations belong to each application, not the shared atom.
                name.jet = _Jet(self, tuple(normalized), index, argument_key)
                self._entries[key] = name
        needs = frozenset(obligations | {name.number})
        return Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension, needs=needs)


_JetArguments = tuple[tuple[_Key, frozenset[tuple[_Below, int]]], ...]


@dataclass(frozen=True)
class _Jet:
    """One derivative of a field at a symbolic application point."""

    field: Field
    arguments: tuple[Unknown, ...]
    index: tuple[int, ...]
    argument_key: _JetArguments

    def change(self, rates: Mapping[int, Unknown], *, formal: bool = False) -> Unknown:
        """Multiply each argument's rate by the next jet in its slot."""
        total = Unknown({}, {}, _PLAIN)
        for slot, argument in enumerate(self.arguments):
            slope = argument.change(rates, formal=formal, _field_partial=True)
            if slope.top:
                higher = tuple(n + (i == slot) for i, n in enumerate(self.index))
                total += self.field._entry(self.arguments, higher) * slope
            else:
                total += Unknown({}, {}, _PLAIN, needs=slope.needs)
        return total


def field(name: str, unit: str = "1", *, of: Sequence[Unknown], order: int | None) -> Field:
    """Declare a real scalar field with continuous partial derivatives through `order`, at most 32,
    or of every order, a smooth field, with `order=None` (ADR 160)."""
    _plain_name_or_refuse(name, "give the field a name")
    if name in _FUNCTION_WORDS:
        raise ChemError(
            f"rename the field {name!r}: a proof prints F(x) as the name and its arguments, so "
            "the name of a function or an operation would make a field read as that word"
        )
    if order is not None and (type(order) is not int or order < 0):
        raise ChemError(
            "give the field a nonnegative integer order, or None for a field of every order"
        )
    if not _declarable(order):
        raise ChemError(_TOO_HIGH_ORDER)
    if not isinstance(unit, str):
        raise ChemError("give the field a unit as text")
    if not isinstance(of, Sequence) or not of:
        raise ChemError("give the field a nonempty sequence of coordinates")
    coordinates: list[_Name] = []
    for value in of:
        coordinate = (
            _alone(value)
            if isinstance(value, Unknown)
            and value.shape is None
            and value._construction is None
            and value._declaration is None
            and not value.needs
            else None
        )
        if (
            coordinate is None
            or not _is_ordinary_name(coordinate)
            or coordinate.measured
            or any(
                bound is not None
                for bound in (coordinate.above, coordinate.below, coordinate.between)
            )
            or coordinate in coordinates
        ):
            raise ChemError("declare field coordinates as distinct unbounded real unknowns")
        coordinates.append(coordinate)
    return Field(name, parse_unit("" if unit == "1" else unit).dimension, tuple(coordinates), order)
