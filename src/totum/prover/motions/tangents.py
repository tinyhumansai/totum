"""Derivatives in the start: `tangent`, which adds to a motion how its state changes with its start.

The first variational equations of x' = f(x) are v' = Df(x) v, from v = d at the start; the
derivatives of higher orders, and those in a number that is moved wherever it is, obey equations
of the same kind (ADR 116, ADR 125). `tangent` works them out by the chain rule (`Unknown.change`)
and gives a `Tangent`, a `Motion` with the rates of all of them and a table of blocks, each with a
multi-index: how many times it is differentiated along each move. `joined`, `tells` and `goes`
give it its meaning: each starts each block where the derivative of the start is, holds every
unknown of the rates that has no rate, and writes the table into its statement, where the second
checker differentiates the rates again (`certificates/tangents.py`).
"""

from collections.abc import Sequence
from dataclasses import dataclass
from itertools import pairwise

from totum.certificates.atoms import _at_least
from totum.certificates.tangents import _MOST_ORDER, _SAID_NOT_SMOOTH, _TOO_LARGE
from totum.checking.evidence import note_derivatives
from totum.errors import ChemError
from totum.prover.core.claims import Claim
from totum.prover.core.state import _Name
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_plain_zero,
    _mentions,
    _parts_of,
    _unknowns_in,
)
from totum.prover.motion import InStartShown, Shown
from totum.prover.motions.system import Motion, _rates, motion


@dataclass(frozen=True)
class Move:
    """A way to move the start: a direction, a formula for each tracked unknown, or a number that
    is moved wherever it is, in the rates and in the start."""

    direction: tuple[Unknown, ...] | None = None
    parameter: Unknown | None = None


@dataclass(frozen=True)
class Tangent(Motion):
    """A motion with derivatives in its start, of any order (ADR 125).

    It is a `Motion` with the rates of the motion and of each derivative, and any word that takes
    rates takes it so. `tracked` are the unknowns whose start is moved, `moves` the ways in which
    it is, and each block a multi-index with a derivative of each tracked unknown. `joined`,
    `tells` and `goes` alone say what the blocks are: at each moment, how the state then changes
    with the start, moved so, with all else as it was.
    """

    tracked: tuple[Unknown, ...] = ()
    moves: tuple[Move, ...] = ()
    blocks: tuple[tuple[tuple[int, ...], tuple[Unknown, ...]], ...] = ()
    said: bool = False
    """Whether the blocks are said, and not worked out (ADR 155): the rates are those of the motion
    alone, no block has a start, and only a stated `goes` or `tells` takes it."""

    def starts(self, start: Sequence[Claim]) -> list[Claim]:
        """Where each block starts: the derivative of the start that it is.

        A block of the first order along a direction starts at it, and one along a direction and
        another move, or twice along one, at 0, as a direction is made of what never changes. A
        block of moved numbers alone starts at that derivative of the start of its tracked
        unknown, which `start` says once, as x == S, when a number is moved.
        """
        begins = self._moved_start(start)
        if self.said:
            # Said (ADR 155): the words define each block, which has no start of its own.
            return []
        claims: list[Claim] = []
        of_p: dict[tuple[int, ...], list[Unknown]] = {}
        for index, ws in sorted(self.blocks, key=lambda one: (sum(one[0]), one[0])):
            directions = sum(
                n for n, move in zip(index, self.moves, strict=True) if move.direction is not None
            )
            if directions == 1 and sum(index) == 1:
                direction = self.moves[index.index(1)].direction
                assert direction is not None
                claims += [w == d for w, d in zip(ws, direction, strict=True)]
                continue
            if directions:
                claims += [w == 0 for w in ws]
                continue
            i = max(j for j, n in enumerate(index) if n)
            lower = tuple(n - (j == i) for j, n in enumerate(index))
            below = of_p.get(lower) if sum(lower) else [begins[_number_of(x)] for x in self.tracked]
            assert below is not None
            parameter = self.moves[i].parameter
            assert parameter is not None
            one = _formula(1)
            assert one is not None
            of_p[index] = [at.change({_number_of(parameter): one}) for at in below]
            claims += [w == at for w, at in zip(ws, of_p[index], strict=True)]
        return claims

    def _moved_start(self, start: Sequence[Claim]) -> dict[int, Unknown]:
        """The start S of each tracked unknown, from its one claim x == S, if a number is moved."""
        if all(move.parameter is None for move in self.moves):
            return {}
        found: dict[int, Unknown] = {}
        for x in self.tracked:
            number = _number_of(x)
            naming = [claim for claim in start if _mentions(claim.of, {number})]
            at = None
            if len(naming) == 1 and naming[0].kind == "==":
                for candidate in (x - naming[0].of, x + naming[0].of):
                    if not _mentions(candidate, {number}):
                        at = candidate
            if at is None:
                raise ChemError(
                    f"when a number is moved, say the start of {x} once in `start`, as {x} == S, "
                    "and in no other claim at first"
                )
            if any(
                name.follow is not None or name.jet is not None
                for name in _all_names_in(*_parts_of(at))
            ):
                raise ChemError(_MOVED_START)
            found[number] = at
        return found

    def held(self, start: Sequence[Claim] = ()) -> list[Unknown]:
        """The rates of the motion itself, the directions, the moved numbers, and the start that
        they move: what has no rate in them is fixed."""
        derivatives = {_number_of(w) for _, ws in self.blocks for w in ws}
        held = [rate for state, rate in self.rates if _number_of(state) not in derivatives]
        for move in self.moves:
            held += [
                *(move.direction or ()),
                *([move.parameter] if move.parameter is not None else []),
            ]
        return held + list(self._moved_start(start).values())

    def note(self) -> None:
        """Record the rates of the derivatives in the evidence of the claim, as the words of the
        statement do not print them."""
        derivatives = {_number_of(w) for _, ws in self.blocks for w in ws}
        note_derivatives(
            [
                f"{state} changes at the rate {rate}"
                for state, rate in self.rates
                if _number_of(state) in derivatives
            ]
        )

    def order(self) -> int:
        """The largest order of a block."""
        return max(sum(index) for index, _ in self.blocks)

    def record(self) -> InStartShown:
        """What a statement writes of it, by the numbers of its unknowns."""
        return InStartShown(
            tuple(_number_of(x) for x in self.tracked),
            tuple(
                (move.direction, None if move.parameter is None else _number_of(move.parameter))
                for move in self.moves
            ),
            tuple((index, tuple(_number_of(w) for w in ws)) for index, ws in self.blocks),
            self.said,
        )


def _in_the_start(
    rates: object, start: Sequence[Claim], stated: bool = False
) -> tuple[list[Claim], InStartShown | None]:
    """For rates that are a `Tangent`: where each block starts, and what a statement writes. For
    any other rates, nothing. `tells` and `goes` take a tangent as `joined` does: the start says
    where each block begins, and the words say what it is. A said tangent (ADR 155) only when the
    statement is `stated`, and its blocks begin nowhere: the words say what they are."""
    if not isinstance(rates, Tangent):
        return [], None
    if rates.said and not stated:
        raise ChemError(_SAID_ONLY_STATED)
    rates.note()
    return rates.starts(start), rates.record()


def _said_blocks(found: InStartShown | None) -> set[int]:
    """The numbers of the blocks of a said tangent (ADR 155), which have no rate, are not fixed,
    and are only in what the ways or endings say; of any other, none."""
    return set(found.blocks_numbers()) if found is not None and found.said else set()


def _said_directions(found: InStartShown | None) -> list[Unknown]:
    """The formulas of the directions of a said tangent (ADR 155), which the statement speaks of:
    a worked tangent names them in the starts of its blocks, `w == d`, and a said one writes no
    start, so the numbers of a direction would be named nowhere else. Of any other, none."""
    if found is None or not found.said:
        return []
    return [d for direction, _ in found.moves for d in direction or ()]


def _as_checked(shown: Shown) -> Shown:
    """A statement about a motion, if the second checker takes its derivatives in the start: the
    prover asks what the checker asks of what it writes (`witness/in_start.py`)."""
    # Imported here: the writers import the words about motion, which import this module.
    from totum.prover.witness.in_start import _ask_in_start

    return _ask_in_start(shown)


def _number_of(one: Unknown) -> int:
    name = _alone(one)
    assert name is not None
    return name.number


_MOST_PROVER_TERMS = 20000
"""The most terms that the prover works out for the rates of derivatives in the start, in its own
forms, before it stops: the second checker, which the prover asks of what it writes, works out far
more from these (ADR 125)."""

_NOT_SMOOTH = (
    "a derivative in the start needs rates made of sums, products, roots, one over, waves, e, "
    "logs, atan, erf, Gamma of what never changes, whole numbers, and fields"
)

_SAID_ONLY_STATED = (
    "derivatives in the start that are said are only for a stated goes or tells: put it inside "
    "`stated`, or leave out said=True to have them worked out"
)

_DEFINED_IN_A_DIRECTION = (
    "a number that a motion defines is not in the direction of a derivative in the start, so far"
)
"""The second checker's words, as it refuses such a number in a direction (ADR 126)."""

_MOVED_START = (
    "the start of a tracked unknown, when a number is moved, is made of what never changes, with "
    "sums, products, roots, one over, waves, e, logs, atan, erf, Gamma of what never changes, and "
    "whole numbers"
)
"""The second checker's words, as it refuses a moved start with another atom, such as a number
that a motion defines (ADR 125)."""


def _smooth(name: _Name) -> bool:
    """Whether a name is of a kind that the second checker differentiates (`_is_smooth`)."""
    return _smooth_or_whole(name) and not name.whole


def _smooth_or_whole(name: _Name) -> bool:
    """Whether a name is of a kind that the second checker differentiates, or a whole number,
    which is fixed in a motion and has no rate (ADR 108), and no field: what `_smooth` and so a
    definition's rates, start and names take (ADR 119, 136)."""
    return name.jet is None and _smooth_whole_or_field(name)


def _smooth_whole_or_field(name: _Name) -> bool:
    """Whether a name may be in the rates of a motion with derivatives in the start: one that
    `_smooth_or_whole` takes, or a field at some arguments (ADR 138), which the chain rule
    differentiates up to its declared order. It is the second checker's `_smooth_whole_or_field`,
    for the rates of `tangent` alone: a definition's rates, its start and its names keep `_smooth`,
    which is this without a field, so that the two lists are one.
    """
    return (
        name.integral is None
        and name.opened is None
        and name.least is None
        and name.complex_rule is None
        and name.box_root is None
        and not name.whole_turn
    )


def _ask_fields_of_order(
    rates: Sequence[Unknown], tracked: set[int], moving: set[int], order: int
) -> None:
    """Refuse a field in the rates whose order is too low for derivatives of this order.

    The second checker differentiates each field whose arguments move, `order` times along each
    unknown that moves or is moved (`_levels`), and refuses past the field's declared order. So a
    field at an unknown that the start does not move, such as a clock, needs its own order and
    `order` more. One at what the start moves is in the rates of the derivatives `order` orders
    higher, and every rate needs one order more than the field there (ADR 112): it needs one
    more still. Said here, before the checker says it in its own words.
    """
    for name in _all_names_in(*(part for rate in rates for part in _parts_of(rate))):
        jet = name.jet
        if jet is None:
            continue
        held = {
            one.number
            for one in _all_names_in(*(part for a in jet.arguments for part in _parts_of(a)))
        }
        if not held & moving:
            continue
        own = sum(jet.index)
        if held & tracked:
            needed = own + order + 1
            if not _at_least(jet.field._order, needed):
                raise ChemError(
                    f"derivatives of order {order} in the start need field {jet.field._name} of "
                    f"order {needed}, one more than its derivatives in their rates: declare it so"
                )
        elif not _at_least(jet.field._order, own + order):
            raise ChemError(
                f"field {jet.field._name} is at what the start does not move; derivatives of order "
                f"{order} in the start still need it of order {own + order}: declare it so"
            )


def _inside_a_root(name: _Name, numbers: set[int]) -> bool:
    """Whether one of these unknowns is inside a root, a log, atan or Gamma that this name is.

    The derivative of such a name needs one over the root, one over what the log is of, or another
    atom. Along a tangent that atom is in the rates of the tangent. Along an unknown that has none,
    nothing puts it there, and the checker would not know that it has a value.
    """
    inside = [
        name.square,
        name.log,
        name.analytic_of if name.analytic in ("atan", "gamma", "gamma_prime") else None,
    ]
    return any(
        part is not None and any(one.number in numbers for one in _all_names_in(part))
        for part in inside
    )


def _tuples(along: Sequence[object]) -> list[tuple[Unknown, ...]]:
    """The tuples of `along`, each (x, w1, ..., wk) of single unknowns, all of one length."""
    pairs = list(along) if isinstance(along, list | tuple) else [along]
    if not pairs:
        raise ChemError("say which unknowns have a derivative in the start, as along=[(x, dx)]")
    found: list[tuple[Unknown, ...]] = []
    for pair in pairs:
        if not (
            isinstance(pair, tuple)
            and len(pair) >= 2
            and all(isinstance(one, Unknown) for one in pair)
        ):
            raise ChemError(
                "pair each unknown with its derivatives in the start, as (x, dx), or (x, dx, ddx) "
                "for two orders"
            )
        for one in pair:
            if _alone(one) is None:
                names = " and ".join(map(str, pair))
                raise ChemError(f"a derivative in the start pairs single unknowns, not {names}")
        found.append(tuple(pair))
    if len({len(one) for one in found}) != 1:
        raise ChemError("give each unknown of `along` the same number of derivatives")
    return found


def tangent(
    rates: object,
    along: Sequence[object],
    direction: Sequence[object] | None = None,
    moving: object = None,
    said: bool = False,
) -> Tangent:
    """Add to a motion how its state changes with its start, along a direction or in a number.

        q, w, u, z = unknown("q"), unknown("w"), unknown("u"), unknown("z")
        swing = tangent([(q, w), (w, -sin(q))], along=[(q, u), (w, z)], direction=[1, 0])

    `along` pairs each unknown x of the motion with new unknowns: `(x, dx)` for the first
    derivative, `(x, dx, ddx)` for the first and the second, and so on, up to order 12. Give either
    `direction`, where the start of each x is moved, or `moving=L`, an unknown that never changes,
    moved by h wherever it is: in the rates, and in the start, which `start` then says once for
    each x, as `x == S`. The rate of each derivative is worked out by the chain rule: here
    u' = z and z' = -cos(q) u, the first variational equations.

    A tangent of a tangent moves the start again, along another direction or in another number,
    and gives the mixed derivatives: pair every unknown of the inner one, each tracked unknown and
    each derivative, with 0 in the direction for each derivative.

    Pass it as the rates of `joined`, `tells` or `goes`, and of the theorems they join. Each
    starts each derivative where it has to, takes every unknown in the rates that has no rate as
    fixed, and says: at each moment, these are the derivatives at h = 0 of q, w at the same time
    after a start so moved, with all else as it was. Any other word takes it as rates, and says
    nothing more.

    An unknown of the motion that is not in `along`, such as a clock, starts where it did. Its rate
    may not lean on one that is in `along`, nor on a moved number, and it may not be inside a root,
    a log, atan or Gamma. The rates have to be made of sums, products, roots, one over, waves, e,
    logs, atan, erf, Gamma of what never changes, whole numbers and fields, so that they have
    derivatives wherever they have a value and what those need is in the rates. A field needs one
    order more than its derivatives in the rates of the derivatives in the start (ADR 112, 138):
    with V' in the rates, derivatives of order 2 need V of order 4. The meaning rests on no
    premise about the field: it is so for every field of that order. The moment is held: this is
    the state at a time, not at a moment that moves with the start, such as a return.

    With `said=True` the derivatives are said, and not worked out (ADR 155): no rate and no start
    of any of them is written, so any order up to 12 costs what order 1 does. Only a stated `goes`
    or `tells` takes it, which shows nothing, and their derivatives may only be in the `goal`,
    `always` or `so` of what a way or an ending says. The checker asks what makes them exist:
    the rates have derivatives through the order where the motion goes, with the fields of ADR
    138's orders, and no Gamma. A tangent of a said tangent is said too.
    """
    if (direction is None) == (moving is None):
        raise ChemError("give a direction, or a number that is moved, as moving=L: one of the two")
    if not isinstance(said, bool):
        raise ChemError(f"`said` is True or False, and not {said!r}")
    inner = rates if isinstance(rates, Tangent) else None
    if inner is not None and inner.said != said:
        raise ChemError(
            "a tangent of a tangent is said if, and only if, the one inside is: give both said=True"
        )
    base = rates if isinstance(rates, Motion) else motion(rates)
    changing = _rates(base, said=True)
    if not changing:
        raise ChemError("a derivative in the start is of a motion: give its rates")
    tuples = _tuples(along)
    if direction is not None and len(
        direction if isinstance(direction, list | tuple) else [direction]
    ) != len(tuples):
        raise ChemError("give one number of the direction for each pair of `along`")
    order = len(tuples[0]) - 1
    if order + (inner.order() if inner is not None else 0) > _MOST_ORDER:
        raise ChemError(f"a derivative in the start is of order {_MOST_ORDER} at most")
    numbers = [_number_of(one) for pair in tuples for one in pair]
    if len(numbers) != len(set(numbers)):
        raise ChemError("a derivative in the start names an unknown twice")
    # Said, the blocks of the one inside have no rates, and are moved again all the same.
    said_inner = _said_blocks(inner.record()) if inner is not None else set()
    for pair in tuples:
        x = pair[0]
        if _number_of(x) not in changing and _number_of(x) not in said_inner:
            raise ChemError(f"{x} has no rate in the motion, so it has no derivative in the start")
        for w in pair[1:]:
            if _number_of(w) in changing:
                raise ChemError(
                    f"{w} has a rate in the motion; name a new unknown for the derivative"
                )
    inner_derivatives = (
        {_number_of(w) for _, ws in inner.blocks for w in ws} if inner is not None else set()
    )
    inner_tracked = [_number_of(x) for x in inner.tracked] if inner is not None else []
    paired = [_number_of(pair[0]) for pair in tuples]
    if inner is not None and set(paired) != set(inner_tracked) | inner_derivatives:
        raise ChemError(
            "a motion with derivatives in its start is moved again only as a whole: pair each "
            "tracked unknown and each derivative of it"
        )
    tracked_here = set(paired) - inner_derivatives
    derivatives_here = {_number_of(w) for pair in tuples for w in pair[1:]}
    all_derivatives = inner_derivatives | derivatives_here
    others = set(changing) - tracked_here - inner_derivatives
    parameter = None
    if moving is not None:
        parameter = _parameter(moving, changing, all_derivatives, inner)
        for move in inner.moves if inner is not None else ():
            for d in move.direction or ():
                if _mentions(d, {_number_of(parameter)}):
                    raise ChemError(
                        f"a direction holds no moved number, and {d} does: move it on its own"
                    )
    moved = {
        _number_of(m.parameter)
        for m in (inner.moves if inner is not None else ())
        if m.parameter is not None
    }
    moved |= {_number_of(parameter)} if parameter is not None else set()
    for number, rate in changing.items():
        if number in inner_derivatives:
            continue
        if _mentions(rate, all_derivatives):
            raise ChemError("the motion's rates may not have a derivative in the start in them")
        names = _all_names_in(*_parts_of(rate))
        if not all(_smooth_whole_or_field(name) for name in names):
            raise ChemError(_SAID_NOT_SMOOTH if said else _NOT_SMOOTH)
        if said and any(name.analytic in ("gamma", "gamma_prime") for name in names):
            raise ChemError(_SAID_NOT_SMOOTH)
        if any(_inside_a_root(name, others) for name in names):
            raise ChemError(
                "an unknown that the start does not move is inside a root, a log, atan or Gamma, "
                "so its derivative may need what the rates do not have; give it a derivative too"
            )
        if number in others and _mentions(rate, tracked_here):
            raise ChemError(
                "an unknown that the start does not move changes with one that it does; "
                "give it a derivative in the start too"
            )
        if number in others and _mentions(rate, moved):
            raise ChemError(
                "an unknown that the start does not move changes with a moved number; give it a "
                "derivative in the start too"
            )
    turned = _direction(direction, tuples, changing, inner_derivatives, moved)
    _ask_fields_of_order(
        [rate for n, rate in changing.items() if n not in inner_derivatives],
        {*inner_tracked, *tracked_here, *moved},
        {*changing, *moved},
        order + (inner.order() if inner is not None else 0),
    )
    if parameter is not None:
        _units_in(parameter, tuples)
    # The derivatives of the first order along this move, and each one higher along it.
    one = _formula(1)
    assert one is not None
    chain: dict[int, Unknown] = {}
    for pair in tuples:
        for lower, upper in pairwise(pair):
            chain[_number_of(lower)] = upper
    if parameter is not None:
        chain[_number_of(parameter)] = one
    rates_of = list(base.rates)
    rate_of = {_number_of(state): rate for state, rate in base.rates}
    added: list[Unknown] = []
    # The terms in all of the prover's own forms: past this the second checker would refuse what
    # it works out from them, and the prover would only spend its time first.
    terms = 0 if said else sum(len(rate_of[n].top) for n in inner_derivatives)
    for pair in tuples if not said else ():
        for lower, upper in pairwise(pair):
            # A field is differentiated by the chain rule, one order higher in each slot whose
            # argument moves (ADR 138); `_ask_fields_of_order` asked that it has the orders.
            rate = rate_of[_number_of(lower)].change(chain, _field_partial=True)
            terms += len(rate.top)
            if terms > _MOST_PROVER_TERMS:
                raise ChemError(_TOO_LARGE)
            rate_of[_number_of(upper)] = rate
            rates_of.append((upper, rate))
            added.append(rate)
    motion_rates = [rate for n, rate in changing.items() if n not in inner_derivatives]
    _ask_no_more_than_the_motion(motion_rates, added)
    move = Move(direction=turned, parameter=parameter)
    return _merged(inner, tuples, move, tuple(rates_of), order, said)


def _parameter(
    moving: object, changing: dict[int, Unknown], derivatives: set[int], inner: Tangent | None
) -> Unknown:
    """The number that is moved: a single unknown, without a rate, moved once."""
    name = _alone(moving) if isinstance(moving, Unknown) else None
    if name is None or name.whole or name.pi_symbol or name.whole_turn or name.trig is not None:
        raise ChemError(f"a moved number is a single unknown, not {moving!r}")
    if name.number in changing or name.number in derivatives:
        raise ChemError(f"{moving} has a rate in the motion; a moved number never changes")
    if inner is not None and any(
        m.parameter is not None and _number_of(m.parameter) == name.number for m in inner.moves
    ):
        raise ChemError(
            f"{moving} is moved already; for a higher order, give more derivatives, as (x, dx, ddx)"
        )
    assert isinstance(moving, Unknown)
    return moving


def _direction(
    direction: Sequence[object] | None,
    tuples: list[tuple[Unknown, ...]],
    changing: dict[int, Unknown],
    inner_derivatives: set[int],
    moved: set[int],
) -> tuple[Unknown, ...] | None:
    """The direction for each tracked unknown, of what never changes, with the right units; and 0
    for each derivative of an inner tangent, as its start is a derivative of the start."""
    if direction is None:
        return None
    turns = list(direction) if isinstance(direction, list | tuple) else [direction]
    if len(turns) != len(tuples):
        raise ChemError("give one number of the direction for each pair of `along`")
    moving = set(changing) | {_number_of(one) for pair in tuples for one in pair}
    turned: list[Unknown] = []
    scale = None
    for pair, one in zip(tuples, turns, strict=True):
        x, v = pair[0], pair[1]
        d = _formula(one)
        if d is None:
            raise ChemError(f"a direction is a number or a formula, not {one!r}")
        if any(name.follow is not None for name in _all_names_in(*_parts_of(d))):
            raise ChemError(_DEFINED_IN_A_DIRECTION)
        if _mentions(d, moving) or any(name.number in moving for name in _unknowns_in([d])):
            raise ChemError(f"a direction is made of what never changes, and {d} changes")
        if _mentions(d, moved):
            raise ChemError(f"a direction holds no moved number, and {d} does: move it on its own")
        if _number_of(x) in inner_derivatives:
            if not _is_plain_zero(d):
                raise ChemError(
                    "the direction of a derivative of an inner tangent is 0: its start is a "
                    "derivative of the start, which the direction does not move"
                )
            continue
        # The unit of the move: x over its derivative along it, as v = dx/dh.
        unit = tuple(a - b for a, b in zip(x.dimension, v.dimension, strict=True))
        if scale not in (None, unit):
            raise ChemError(
                "each derivative in the start has the unit of its unknown over one unit, the same "
                "for each pair"
            )
        scale = unit
        if d.dimension != v.dimension and not _is_plain_zero(d):
            raise ChemError(f"the direction for {v} has another unit than {v}")
        turned.append(d)
    if scale is not None:
        _units(tuples, scale)
    return tuple(turned)


def _units_in(parameter: Unknown, tuples: list[tuple[Unknown, ...]]) -> None:
    """Each derivative in a moved number has the unit of its unknown over that of the number, once
    for each order."""
    _units(tuples, tuple(parameter.dimension))


def _units(tuples: list[tuple[Unknown, ...]], unit: tuple[int, ...]) -> None:
    """Each derivative of order k has the unit of its unknown over that of the move, k times."""
    for pair in tuples:
        x = pair[0]
        for k, w in enumerate(pair[1:], start=1):
            wanted = tuple(a - k * b for a, b in zip(x.dimension, unit, strict=True))
            if tuple(w.dimension) != wanted:
                raise ChemError(
                    f"{w} is a derivative of order {k} of {x}, so it has the unit of {x} over the "
                    f"unit of the move to the power {k}"
                )


def _merged(
    inner: Tangent | None,
    tuples: list[tuple[Unknown, ...]],
    move: Move,
    rates: tuple[tuple[Unknown, Unknown], ...],
    order: int,
    said: bool = False,
) -> Tangent:
    """The table of blocks: for a motion, the orders 1 to k along the move; for a tangent, each of
    its blocks, and the motion itself, that many times more along the new move."""
    if order > _MOST_ORDER:
        raise ChemError(f"a derivative in the start is of order {_MOST_ORDER} at most")
    by_number = {_number_of(pair[0]): pair for pair in tuples}
    if inner is None:
        tracked = tuple(pair[0] for pair in tuples)
        orders = tuple(((k,), tuple(pair[k] for pair in tuples)) for k in range(1, order + 1))
        return Tangent(rates, tracked, (move,), orders, said)
    tracked = inner.tracked
    if move.direction is not None:
        # `_direction` gave one formula for each tracked unknown, in the order of `along`.
        keep = [
            pair[0] for pair in tuples if _number_of(pair[0]) in {_number_of(x) for x in tracked}
        ]
        turned = {_number_of(x): d for x, d in zip(keep, move.direction, strict=True)}
        move = Move(direction=tuple(turned[_number_of(x)] for x in tracked))
        assert move.direction is not None
        for other in inner.moves:
            if other.direction is not None and all(
                _is_plain_zero(a - b) for a, b in zip(other.direction, move.direction, strict=True)
            ):
                raise ChemError(
                    "the start is moved along this direction already; for a higher order, give "
                    "more derivatives, as (x, dx, ddx)"
                )
    blocks: list[tuple[tuple[int, ...], tuple[Unknown, ...]]] = [
        ((*index, 0), ws) for index, ws in inner.blocks
    ]
    size = len(inner.moves)
    for index, ws in [((0,) * size, tracked), *inner.blocks]:
        for k in range(1, order + 1):
            blocks.append(((*index, k), tuple(by_number[_number_of(w)][k] for w in ws)))
    if max(sum(index) for index, _ in blocks) > _MOST_ORDER:
        raise ChemError(f"a derivative in the start is of order {_MOST_ORDER} at most")
    return Tangent(rates, tracked, (*inner.moves, move), tuple(blocks), said)


_MORE = (
    "the derivative of the rates divides by something, or has a root, a log or Gamma, that the "
    "motion's own rates do not have, so the motion of the derivatives could end before the motion "
    "does; write it into the motion's rates, as (1 + x**2) / sqrt(1 + x**2) for sqrt(1 + x**2)"
)


def _always_has_a_value(name: _Name) -> bool:
    """Whether a name has a value whatever is true: an unknown, pi, or a wave, e, atan or erf."""
    if name.square is not None or name.log is not None:
        return False
    return name.analytic is None or name.analytic in ("atan", "erf_integral")


def _ask_no_more_than_the_motion(motion_rates: list[Unknown], tangent_rates: list[Unknown]) -> None:
    """Refuse a tangent rate with a division, root, log or Gamma that the motion's rates lack.

    The checker asks the same: then the tangents have a value wherever the motion's rates do, and
    the motion of both goes on exactly as long as the motion does.
    """
    names = {name.number for rate in motion_rates for name in _all_names_in(*_parts_of(rate))}
    below = {tuple(sorted(key.base.items())) for rate in motion_rates for key in rate.below}
    for rate in tangent_rates:
        if any(tuple(sorted(key.base.items())) not in below for key in rate.below):
            raise ChemError(_MORE)
        for name in _all_names_in(*_parts_of(rate)):
            if name.number not in names and not _always_has_a_value(name):
                raise ChemError(_MORE)
