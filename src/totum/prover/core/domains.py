"""Where a formula has a value: `_is_defined`, and the domains of partial derivatives.

A formula that is divided, or has the root or log of something, has a value only where each of
those is fine in every case that is open now. `_is_defined` asks, from what is shown, so that a
`given` or a claim is never about a formula that has no value. For a partial derivative or
`first_order` it also checks the domain that survives the derivative, which includes zero.
"""

from collections.abc import Iterable, Sequence
from fractions import Fraction
from typing import TYPE_CHECKING

from totum.prover.core.arithmetic import _Below
from totum.prover.core.search import _is_not_zero, _shown, _sign
from totum.prover.core.state import _PLAIN, _Name, _now
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _is_shown,
    _key,
    _mentions,
    _partial_sources,
    _parts_of,
)
from totum.prover.core.waves import _POSITIVE_ARGUMENT
from totum.prover.polynomials import Monomial, Polynomial

if TYPE_CHECKING:
    from totum.prover.core.claims import Claim


def _is_defined_value(formula: Unknown, divisors_shown: set[_Below] | None = None) -> bool:
    """Check the domain of an expanded formula and its retained roots and logarithms."""
    names = _all_names_in(*_parts_of(formula))
    # What a wave divides by is in its angle, so it is asked for as it is for the formula itself.
    divisors = [
        *formula.below,
        *(key for name in names if name.wave_angle is not None for key in name.wave_angle.below),
    ]
    divisors.extend(
        key
        for name in names
        if name.jet is not None
        for arg in name.jet.arguments
        for key in arg.below
    )
    divisors.extend(
        key
        for name in names
        if name.follow is not None
        for arg in name.follow.arguments
        for key in arg.below
    )
    for key in divisors:
        if divisors_shown is not None and key in divisors_shown:
            continue
        if not _had_a_value(key) and not (
            _sign(key.base) > 0 if key.signed else _is_not_zero(key.base)
        ):
            return False
        if divisors_shown is not None:
            divisors_shown.add(key)
    return all(
        (
            name.sure
            or name.square is None
            or _had_a_value(name.number)
            or _shown(name.square, False) is not None
        )
        and (name.log is None or _had_a_value(name.number) or _shown(name.log, True) is not None)
        and (
            name.complex_rule is None
            or all(_is_shown(claim) for claim in name.complex_rule.conditions)
        )
        and (
            name.analytic not in _POSITIVE_ARGUMENT
            or _shown(name.analytic_of or {}, True) is not None
        )
        and (
            name.inverse is None
            or _had_a_value(_Below(_key(name.inverse), False))
            or _is_not_zero(name.inverse)
            or (name.squared is not None and _is_not_zero(name.squared))
        )
        and (name.follow is None or _ended(name))
        for name in names
    )


def _had_a_value(part: int | _Below) -> bool:
    """Whether a root or a log, by its number, or one over a divisor, has a value by a fact of a
    step such as `ends`: each part of what was so when the motion ended had one (ADR 134)."""
    from totum.prover.proofs import Ended

    for claim in _now.given:
        if isinstance(claim.shown_by, Ended):
            defined = claim.shown_by.defined
            if part in defined:
                return True
            # What is above zero is not zero.
            if isinstance(part, _Below) and not part.signed and _Below(part.terms, True) in defined:
                return True
    return False


def _parts_with_a_value(formula: Unknown) -> frozenset[int | _Below]:
    """Each root and log in a formula, by its number, and each divisor, at any depth: what has
    a value where the formula does."""
    names = _all_names_in(*_parts_of(formula))
    found: set[int | _Below] = set(formula.below)
    for name in names:
        if name.square is not None or name.log is not None:
            found.add(name.number)
        if name.inverse is not None:
            found.add(_Below(_key(name.inverse), name.squared is None))
        for inside in (name.wave_angle, name.arg):
            if inside is not None:
                found.update(inside.below)
    return frozenset(found)


def _ended(name: _Name) -> bool:
    """Whether a number that a motion defines was given a value by a step such as `ends`.

    A claim that another theorem shows of it, used here, gives it one too: that theorem showed
    that it has a value wherever what it was given holds, and that was shown here.
    """
    from totum.prover.proofs import Ended, Use

    return (
        _now.reading
        or name.number in _now.rated
        or any(
            (isinstance(claim.shown_by, Ended) and name.number in claim.shown_by.valued)
            or (
                isinstance(claim.shown_by, Use)
                and name.number in {one.number for one in _all_names_in(*_parts_of(claim.of))}
            )
            for claim in _now.given
        )
        or any(
            any(claim is one for one in _now.given)
            and name.number in {one.number for one in _all_names_in(*_parts_of(claim.of))}
            for claim in _now.held
        )
    )


def _are_defined(parts: Iterable[Unknown]) -> bool:
    """Check the parts under the same givens, proving each shared divisor just once."""
    divisors_shown: set[_Below] = set()
    return all(_is_defined_value(part, divisors_shown) for part in parts)


def _is_defined(formula: Unknown) -> bool:
    """Whether it has a value in every case that is open now: no division by zero, no bad root.

    That was checked where it was made, but what was given there may no longer be given. So it is
    asked again of every part, however deep: of one over something in e to a power, in a log, or
    in a root, as of what the formula itself divides by.
    """
    if formula._has_partial:
        if not _are_defined(_partial_domain(formula)):
            return False
        if not all(_partial_roots_are_positive(source) for source, _ in _partial_sources(formula)):
            return False
        return _first_order_domains_hold(formula)
    return _is_defined_value(formula)


def _partial_domain(formula: Unknown) -> list[Unknown]:
    """The constructed operands whose domains survive algebraic normalization."""
    waiting: list[object] = [formula]
    seen: set[int] = set()
    found: list[Unknown] = []
    while waiting:
        part = waiting.pop()
        if isinstance(part, Unknown) and id(part) not in seen:
            seen.add(id(part))
            found.append(part)
            shape = part._construction or part.shape
            match shape:
                case ("first_order", _, _, tuple() as domain, tuple() as positive):
                    waiting.extend(domain)
                    waiting.extend(positive)
                case _:
                    waiting.extend(shape or ())
        elif isinstance(part, tuple):
            waiting.extend(part)
    return found


def _partial_roots_are_positive(source: Unknown) -> bool:
    """A root used for differentiation must have a strictly positive argument."""
    polynomials = [poly for part in _partial_domain(source) for poly in _parts_of(part)]
    return all(
        name.square is None or _shown(name.square, True) is not None
        for name in _all_names_in(*polynomials)
    )


def _zero_givens(given: Sequence[Claim], axis: _Name) -> list[Claim]:
    return [
        claim
        for claim in given
        if not any(_mentions(part, {axis.number}) for part in _partial_domain(claim.of))
    ]


def _zero_point(axis: _Name) -> dict[int, Unknown]:
    return {axis.number: Unknown({}, {}, axis.dimension, True, None, True)}


def _on_zero(formula: Unknown, axis: _Name) -> Unknown:
    bare = Unknown(
        formula.top, formula.below, formula.dimension, pieces=formula.pieces, needs=formula.needs
    )
    return _replaced(bare, _zero_point(axis), True, specialize_jets=True)


def _root_checks(source: Unknown) -> list[Unknown]:
    """Strict root arguments and denominator signs retained by normalized roots."""
    arguments = []
    signs: dict[frozenset[tuple[Monomial, Fraction]], Polynomial] = {}
    for part in _partial_domain(source):
        match part._construction or part.shape:
            case ("sqrt", Unknown() as radicand):
                arguments.append(radicand)
                signs.update((key.terms, key.base) for key in radicand.below if key.signed)
    return arguments + [Unknown(base, {}, _PLAIN) for base in signs.values()]


def _zero_domain_holds(domain: Sequence[Unknown], positive: Sequence[Unknown]) -> bool:
    return (
        _are_defined(domain)
        and all(_partial_roots_are_positive(part) for part in domain)
        and all(_is_shown(part > 0) for part in positive)
    )


def _first_order_domains_hold(formula: Unknown) -> bool:
    """Recheck specialized obligations if a coefficient is used under different givens."""
    for part in _partial_domain(formula):
        match part._construction:
            case (
                "first_order",
                Unknown() as source,
                _Name() as axis,
                tuple() as domain,
                tuple() as positive,
            ):
                if source._has_partial and not _is_defined(source):
                    return False
                before = _now.given[:]
                _now.given[:] = _zero_givens(before, axis)
                try:
                    if not _zero_domain_holds([part, *domain], positive):
                        return False
                finally:
                    _now.given[:] = before
    return True
