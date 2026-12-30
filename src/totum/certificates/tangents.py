"""Derivatives in the start: unknowns that say how the state at a time changes with the start.

A statement of "joined", "tells" or "goes" may carry `in_start` (ADR 125): moves of the start, each
a direction or an unknown that never changes and is moved wherever it is, and blocks of unknowns,
each with a multi-index. Its words then say that at each moment each unknown of a block is the
derivative at h = 0 of its tracked unknown at the same time, that many times in each h, after a
start moved so, with all else as it was. `_read_in_start` reads the field, `_read_tangent` reads
the older `tangent` of ADR 116 as one direction with the block (1), and `_check_in_start` asks
what makes the words true.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from dataclasses import replace
from typing import NamedTuple

from .atoms import Atom, _at_least
from .core import Claim, Json, Polynomial, _ask
from .follows import _VALUE_KINDS
from .formulas import (
    _Budget,
    _change,
    _has_a_value,
    _parts_for_a_value,
    _reachable,
    _unknowns,
    _vanishes,
)
from .polynomials import _add, _atom, _by_power, _number, _polynomial, _weight
from .statements import InStart, Move, Statement
from .work import _TERM, _keeping, _Kept, _pass_work, _spend, _within

_MOST_ORDER = 12
"""The largest order of a block: the sum of its multi-index."""

_MOST_WORK = 500_000
"""The most work that the checker may do for the derivatives in the start of one statement: the
products of two terms, and the terms of each sum and of each pass over a polynomial, in `_change`,
in `_vanishes` and in reading a claim at first as a start, each asked before it is done. Order 2 of
the 12 unknowns of three masses in the plane does 386,969, in 0.7 s; order 3 would do 5,557,495
(ADR 125)."""

_SMOOTH_OR_WHOLE = ("unknown", "pi", "sin", "cos", "root", "inverse", "exp", "log", "whole")
_ANALYTIC_SMOOTH = ("atan", "erf_integral", "gamma", "gamma_prime")
_FIELD = "jet"
"""A field and its derivatives at some arguments (ADR 112): in the rates, not in a moved start
(ADR 138). It is as smooth as its declared order less its own, which step 8 holds to the order
of the derivatives in the start."""

_NOT_SMOOTH = (
    "a derivative in the start needs rates made of sums, products, roots, one over, waves, e, "
    "logs, atan, erf, Gamma of what never changes, whole numbers, and fields"
)
_IN_START = "derivatives in the start too large to check"
"""The words of `_MOST_WORK` as a cap of its own (`work._within`): when the statement's own budget
runs out in the check of its derivatives in the start, its refusal says these first, and then its
own words."""
_TOO_LARGE = f"{_IN_START}: the checker would work out more than {_MOST_WORK:,} products of terms"
_MOTION_ITSELF = (
    "the rates may have no derivative where the motion goes: what that needs is not in the rates "
    "of the motion itself"
)

_SAID_ONLY_OPEN = (
    "derivatives in the start that are said, and not worked out, are only in a stated goes or "
    "tells, so far"
)
_SAID_HAS_NONE = (
    "a derivative in the start that is said has no rate, no start and is not fixed: the line "
    "after the start says what it is"
)
_SAID_IN_WAYS = (
    "a derivative in the start that is said is only in the goal, always or so of what a way or "
    "an ending says, so far"
)
_SAID_BOUND = "a derivative in the start that is said is a plain unknown with no bound"
_SAID_NOT_SMOOTH = (
    "a derivative in the start that is said needs rates made of sums, products, roots, one "
    "over, waves, e, logs, atan, erf, whole numbers and fields, and no Gamma, so far"
)
_SAID_MOVED_START = (
    "the start of a tracked unknown, when a number is moved and the derivatives are said, is made "
    "of what never changes, with sums, products, roots, one over, waves, e, logs, atan, erf and "
    "whole numbers"
)
_SAID_DIRECTION = (
    "a direction of derivatives in the start that are said has a value at every start: each part "
    "of it is in what is given or at first, has a value whatever is true, or is one over what is "
    "given as not 0, or a root or a log of what is given as above 0"
)
"""Why a said form is refused whose direction may have no value at a start that the statement
speaks of (ADR 155): the words define the blocks along it, and nothing else gives it one."""
_SAID_KINDS = (*_SMOOTH_OR_WHOLE, "atan", "erf_integral")
"""What the rates of a motion whose derivatives in the start are said are made of, beside fields
(ADR 155): each kind's derivatives of every order ask only for what its first derivative asks for
(ADR 149's closure), and whole numbers and pi have none. Gamma is left out: the derivative of
Gamma' is not one of these, so the walk of one order would not close."""


def _read_tangent(data: Json, atoms: Sequence[Atom]) -> InStart:
    """Read the older field of ADR 116, `[[x, vx, d], ...]`, as one direction and the block (1)."""
    _ask(isinstance(data, list) and bool(data), "a derivative in the start names its pairs")
    tracked, ws, direction = [], [], []
    for one in data:
        _ask(
            isinstance(one, list) and len(one) == 3 and all(type(n) is int for n in one[:2]),
            "a derivative in the start is an unknown, its derivative, and a direction",
        )
        x, v, d = one
        _ask(
            all(0 <= n < len(atoms) and atoms[n].kind == "unknown" for n in (x, v)),
            "a derivative in the start is of an unknown",
        )
        tracked.append(x)
        ws.append(v)
        direction.append(_polynomial(d, len(atoms)))
    return InStart(tuple(tracked), (Move(direction=tuple(direction)),), (((1,), tuple(ws)),))


def _read_in_start(data: Json, atoms: Sequence[Atom]) -> InStart:
    """Read `{"moves": [...], "blocks": [...]}`, each unknown by its number.

    A move is `{"along": [[x, d], ...]}`, a direction with a formula for each tracked unknown, or
    `{"unknown": p}`. A block is `[[a1, ..., am], [[x, w], ...]]`: a whole number for each move,
    and for each tracked unknown, in the same order in every block and direction, its derivative.
    """
    _ask(
        isinstance(data, dict) and set(data) - {"said"} == {"moves", "blocks"},
        "derivatives in the start are its moves and its blocks",
    )
    # One form for each (ADR 155): blocks that are said write `"said": true`, others leave it out.
    _ask(
        data.get("said", True) is True,
        "derivatives in the start that are said write said as true, and others leave it out",
    )
    moves_data, blocks_data = data["moves"], data["blocks"]
    _ask(
        isinstance(moves_data, list) and bool(moves_data),
        "derivatives in the start name their moves",
    )
    _ask(
        isinstance(blocks_data, list) and bool(blocks_data),
        "derivatives in the start name their blocks",
    )

    def unknown(n: object) -> int:
        _ask(
            type(n) is int and 0 <= n < len(atoms) and atoms[n].kind == "unknown",
            "a derivative in the start is of an unknown",
        )
        assert type(n) is int
        return n

    tracked: tuple[int, ...] | None = None
    blocks: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for one in blocks_data:
        _ask(
            isinstance(one, list)
            and len(one) == 2
            and isinstance(one[0], list)
            and isinstance(one[1], list)
            and bool(one[1]),
            "a block of derivatives in the start is a multi-index and its pairs",
        )
        index, pairs = one
        _ask(
            len(index) == len(moves_data)
            and all(type(n) is int and n >= 0 for n in index)
            and sum(index) > 0,
            "the multi-index of a block has a whole number for each move, none below 0, and not "
            "all 0",
        )
        _ask(
            all(isinstance(pair, list) and len(pair) == 2 for pair in pairs),
            "a block pairs each tracked unknown with its derivative",
        )
        xs = tuple(unknown(x) for x, _ in pairs)
        _ask(
            tracked is None or xs == tracked,
            "every block names the tracked unknowns in one order",
        )
        tracked = xs
        blocks.append((tuple(index), tuple(unknown(w) for _, w in pairs)))
    assert tracked is not None
    moves: list[Move] = []
    for one in moves_data:
        _ask(
            isinstance(one, dict) and len(one) == 1 and set(one) <= {"along", "unknown"},
            "a move is a direction along the tracked unknowns, or an unknown",
        )
        if "unknown" in one:
            # What kind of atom it is is asked by `_check_in_start`, with what else it may be.
            number = one["unknown"]
            _ask(type(number) is int and 0 <= number < len(atoms), "a moved number is an atom")
            moves.append(Move(parameter=number))
            continue
        along = one["along"]
        _ask(
            isinstance(along, list)
            and all(isinstance(pair, list) and len(pair) == 2 for pair in along)
            and tuple(unknown(x) for x, _ in along) == tracked,
            "a direction has a formula for each tracked unknown, in the order of the blocks",
        )
        moves.append(Move(direction=tuple(_polynomial(d, len(atoms)) for _, d in along)))
    return InStart(tracked, tuple(moves), tuple(blocks), said="said" in data)


def _start_of(
    atoms: Sequence[Atom], claim: Claim, unknown: int, budget: _Budget
) -> Polynomial | None:
    """S, if the claim is `c u - c S == 0` with c 1 or -1 wherever it has a value and no u in c or
    S, and else `None`. So `u - S == 0` is one, and so is `L u (1 / L) - (1 / L) == 0`, which the
    prover writes for `u == 1 / L` over its denominator. The claim holds at the start, so each of
    its atoms has a value there, c is 1 or -1, and u is S. What `_vanishes` works out to tell
    whether c is 1 is spent from the budget, as is the pass over the claim."""
    kind, of = claim
    budget.spend(len(of))
    parts = _by_power(of, unknown)
    if kind != "==" or not set(parts) <= {0, 1} or 1 not in parts:
        return None
    times, rest = parts[1], parts.get(0, {})
    if unknown in _unknowns(atoms, times, rest):
        return None
    for sign in (1, -1):
        if times == _number(sign) or _vanishes(atoms, _add(times, _number(sign), -1), budget):
            return _add({}, rest, -sign)
    return None


def _naming(atoms: Sequence[Atom], claims: Sequence[Claim]) -> dict[int, list[int]]:
    """For each unknown, the places of the claims that name it, at any depth: each claim is read
    once, and not once for each unknown that is asked of."""
    found: dict[int, list[int]] = {}
    for n, (_, of) in enumerate(claims):
        for unknown in sorted(_unknowns(atoms, of)):
            found.setdefault(unknown, []).append(n)
    return found


def _moved_start(
    s: Statement, naming: dict[int, list[int]], budget: _Budget
) -> dict[int, Polynomial]:
    """The start of each tracked unknown, from its one claim `x - S == 0`, when a number is moved.

    There has to be exactly one claim at first that names each, and it has that form, so this is
    what the words print as the start that is moved: `_check_in_start` keeps it for them.
    """
    found = s.in_start
    assert found is not None
    moved: dict[int, Polynomial] = {}
    for x in found.tracked:
        places = naming.get(x, [])
        start = _start_of(s.atoms, s.start[places[0]], x, budget) if len(places) == 1 else None
        _ask(
            start is not None,
            "when a number is moved, the start of each tracked unknown is one claim x - S == 0 at "
            "first, and no other claim at first names it",
        )
        assert start is not None
        moved[x] = start
    return moved


def _smooth_or_whole(atoms: Sequence[Atom], *formulas: Polynomial) -> bool:
    """Whether every atom of these formulas, at any depth, is one that `_change` differentiates
    where it has a value, or a whole number, which never changes in a motion (ADR 108)."""
    return all(
        atoms[atom].kind in (*_SMOOTH_OR_WHOLE, *_ANALYTIC_SMOOTH)
        for atom in _reachable(atoms, *formulas)
    )


def _smooth_whole_or_field(atoms: Sequence[Atom], *formulas: Polynomial) -> bool:
    """Whether every atom of these rates, at any depth, is one that `_smooth_or_whole` takes, or a
    field at some arguments (ADR 138). `_change` differentiates a field by the chain rule, one
    order higher in each slot whose argument moves, and refuses past its declared order, so step 8
    holds each field to the order of the derivatives. A moved start takes no field yet: it keeps
    `_smooth_or_whole`."""
    return all(
        atoms[atom].kind in (*_SMOOTH_OR_WHOLE, *_ANALYTIC_SMOOTH, _FIELD)
        for atom in _reachable(atoms, *formulas)
    )


def _said_kinds(atoms: Sequence[Atom], *formulas: Polynomial) -> bool:
    """Whether every atom of these rates, at any depth, is of `_SAID_KINDS` or a field at some
    arguments (ADR 155)."""
    return all(atoms[atom].kind in (*_SAID_KINDS, _FIELD) for atom in _reachable(atoms, *formulas))


def _ask_nothing_tied(atoms: Sequence[Atom], params: set[int], claims: Sequence[Claim]) -> None:
    """With moved numbers, a claim that is taken for true and holds one names nothing else.

    It would tie the two, and could be read as another start, or as moving what is held:
    `given: c - L == 0`, or `x - L - c t == 0` at every moment. A field is held too (ADR 138), so
    a claim that holds a moved number holds no field: `given: V(L) == 0` could be read as a field
    chosen again with L, so that V(L + h) = 0. Only the unknowns and whole numbers that a field's
    arguments hold are seen by `_unknowns_and_wholes`, so a field is asked of by itself.
    """
    for _, of in claims:
        reached = _reachable(atoms, of)
        held = {atom for atom in reached if atoms[atom].kind in ("unknown", "whole")}
        _ask(
            not held & params
            or (held <= params and all(atoms[atom].kind != _FIELD for atom in reached)),
            "when a number is moved, what is taken for true of it names nothing else, as that "
            "would tie it to what is held",
        )


def _unit(size: int, i: int) -> tuple[int, ...]:
    return tuple(int(j == i) for j in range(size))


def _below(index: tuple[int, ...], i: int) -> tuple[int, ...]:
    return tuple(n - (j == i) for j, n in enumerate(index))


def _levels(
    atoms: Sequence[Atom],
    start: set[int],
    along: Sequence[int],
    order: int,
    needed: set[int],
    budget: _Budget,
) -> None:
    """Add to `needed` what the derivatives of these atoms need, along each of `along`, through
    `order`: level 1 is what `_change` of each atom of `start` needs, and level j + 1 what that of
    each atom of level j needs. An atom whose derivatives are worked out once need not be again."""
    seen, frontier, moving = set(start), set(start), set(along)
    for _ in range(order):
        level: set[int] = set()
        for atom in sorted(frontier):
            # Along an unknown that it is not made of, an atom does not change, and all that
            # `_change` asks for then is the atom and what it is made of. The atom is asked for
            # already; if it is in the rates, so is what it is made of, and if it has a value
            # whatever is true, so has that. So only the unknowns that it holds are asked.
            for y in sorted(_unknowns(atoms, _atom(atom)) & moving):
                _change(atoms, _atom(atom), {y: _number(1)}, level, budget)
        needed |= level
        frontier = level - seen
        seen |= level
        if not frontier:
            return


def _check_in_start(s: Statement) -> InStart:
    """Ask what makes each block the derivative of its tracked unknown in the start, so moved, and
    give back the derivatives in the start with what the words need of the check: the start that
    is moved of each tracked unknown, when a number is moved, so that they never work it out again.

    With T the unknowns of the blocks, B the other unknowns that move, X the tracked ones, O the
    rest of B, P the moved numbers, and K the largest order, it asks:

    1. **Shape.** X and T are named once each, apart, and have rates; the multi-indices are apart,
       of order K at most `_MOST_ORDER`, hold the first order of each move, and are closed
       downwards: with a block, each block one below it in a move is there too. A moved number is a
       plain unknown that is fixed, not a limit, and moved once.
    2. No rate of B has an unknown of T in it, at any depth.
    3. Every unknown in the rates of B moves or is fixed, so B is a flow with fixed numbers.
    4. Every rate, of B and of T, is made of atoms that `_change` differentiates where they have a
       value, of whole numbers, which are fixed (ADR 108) and which `_change` passes over, or of
       fields at some arguments (ADR 138), which it differentiates up to their declared order.
    5. No rate of O has an unknown of X or of P in it. A direction is made of fixed unknowns that
       are not limits and not moved. With P, each x of X has one claim at first that names it,
       `x - S == 0`, with S made of such unknowns, smooth atoms and whole numbers; a claim at
       first that names P is one of those, or the start of a block; and a claim that is taken for
       true, given, at every moment, assumed or at every point, that names P names nothing else,
       and holds no field (`_ask_nothing_tied`).
    6. **The starts.** A block of the first order along a direction starts at that direction,
       written as it is, also over a denominator (`_starting_at`). A block with two or more units
       of directions, or one of a direction and one of P, starts at 0, as no direction holds P. A
       block of P alone starts at a formula V of fixed unknowns, `w - V == 0`, and V less the
       same derivative of S in P vanishes.
    7. **The rates are the derivative.** For each move i, Delta_i is `_change` with the slopes
       w_(e_i) for x, w_(b + e_i) for w_b, and 1 for the moved number. Each block's rate, from
       the lowest order up, is Delta_i of the one below it, worked out from that computed form
       and not from the written rate; the written rate less it vanishes. What is worked out has at
       most `_MOST_WORK` products of terms, each asked before it is made.
    8. **C^K where the motion goes, and no shorter.** Each atom that the derivatives through K of
       the atoms of the rates of B, along B and P, need, and each that step 7 needed, is in the
       rates of B or has a value whatever is true; so is each atom of the rates of T, whose
       unknowns are in B, T, or fixed. Each atom is asked that once for the statement, and the
       work of reading a root as a square is spent from the budget (`_has_a_value`).
    9. **The start is C^K in P.** Each atom that the derivatives through K of S along P need, and
       that step 6 needed, is in the claims at first or has a value whatever is true.

    **Why that is enough.** Let U be the states of B, with P near its value, at which every atom of
    the rates of B has a value. By 8 every atom that a derivative through K asks for has one there
    too. Each atom but a field is smooth on an open set where it and what it asks for have a value
    (ADR 116). A field is defined at every point, so it has a value wherever its arguments do, and
    one of index j of a field declared through order r is C^(r - j): its partial derivatives
    through that order exist and are continuous (ADR 105). Step 8 asks the field one order more
    at each of its K levels, along each unknown of B and P that its arguments hold, and `_change`
    refuses an order past the declared one, so j + K <= r for every field whose arguments move. So
    U is open and the rates are C^K in the state and P on it; no bound on a field is used, as the
    theorem below is local. A whole number is one fixed number.
    A motion of B stays in U. The flow from xi(h) = S(p + h_P) + sum h_i d_i, with the rates at
    p + h_P, is then C^K in h near 0 at each moment of the motion, and d/dt commutes with the
    derivatives in h (Hartman, Ordinary Differential Equations, chapter V, section 4, "Higher
    Order Differentiability"); xi is C^K by 9, as `_change` refuses every atom that it cannot
    differentiate. Differentiating x' = f in h gives W_a' = Delta^a f, by the chain rule along h,
    which is what `_change` with those slopes works out where the atoms it needs have a value;
    by 5 O does not move with h, and the other fixed numbers are "all else as it was". At the
    start W_a is the derivative of xi, which is what 6 asks. By 7 the written rates are that
    wherever the rates of B have a value. The system is triangular: the rate of w_a is Df w_a and
    terms of lower blocks, with coefficients that are continuous along the motion, so by induction
    on the order each block is the one solution from its start, and it goes on as long as B's.
    The meaning of the blocks rests on no premise at every point: it holds for every field of the
    declared order, and a premise only narrows which fields a claim is about (ADR 113, 138).

    **Work.** All of it is spent from the statement's budget too (ADR 129), as the walks and the
    primitives spend it, and the index of the atoms that `_MOST_WORK`'s budget holds is spent as a
    pass over them. A refusal of the statement's budget in here says `_IN_START` first, then its
    own words; `_MOST_WORK` itself refuses with `_TOO_LARGE` alone. The derivatives that the check
    keeps from one block to the next count as kept (`work._keeping`).
    """
    with _within(_IN_START), _keeping() as kept:
        return _checked_in_start(s, kept)


class _Shape(NamedTuple):
    """What steps 1 to 5 of `_check_in_start` find, but the starts: the moved numbers, the unknowns
    of the blocks, those of the motion itself and their rates, what never changes and is no limit,
    and each block by its multi-index."""

    params: set[int]
    ts: set[int]
    base: set[int]
    rates: dict[int, Polynomial]
    still: set[int]
    table: dict[tuple[int, ...], tuple[int, ...]]


def _ask_shape(s: Statement, said: bool) -> _Shape:
    """Steps 1 to 5 of `_check_in_start` but the starts, which a said form asks as its own: with
    `said` (ADR 155), the blocks have no rate and are not fixed, and the rates hold no Gamma."""
    found = s.in_start
    assert found is not None
    atoms: Sequence[Atom] = s.atoms
    tracked, moves, blocks = found.tracked, found.moves, found.blocks
    derivatives = found.derivatives()
    named = [*tracked, *derivatives]
    _ask(len(set(named)) == len(named), "a derivative in the start names an unknown twice")
    if said:
        _ask(
            set(tracked) <= s.rates.keys(), "a derivative in the start is of an unknown that moves"
        )
        _ask(not set(derivatives) & (s.rates.keys() | s.fixed), _SAID_HAS_NONE)
    else:
        _ask(set(named) <= s.rates.keys(), "a derivative in the start is of an unknown that moves")
    indices = [index for index, _ in blocks]
    table = dict(blocks)
    _ask(len(table) == len(blocks), "two blocks of derivatives in the start have one multi-index")
    _ask(
        found.order() <= _MOST_ORDER,
        f"a derivative in the start is of order {_MOST_ORDER} at most",
    )
    size = len(moves)
    _ask(
        all(_unit(size, i) in table for i in range(size)),
        "each move of a derivative in the start has a block of the first order",
    )
    _ask(
        all(
            sum(_below(index, i)) == 0 or _below(index, i) in table
            for index in indices
            for i in range(size)
            if index[i]
        ),
        "a block of derivatives in the start needs each block one below it in a move",
    )
    moved = [move.parameter for move in moves if move.parameter is not None]
    still = s.fixed - s.limits.keys()
    for p in moved:
        _ask(atoms[p].kind == "unknown", "a moved number is a plain unknown")
        _ask(
            p in s.fixed and p not in s.rates,
            "a moved number is one that never changes in the motion: it is fixed",
        )
        _ask(p not in s.limits, "a moved number is not where something settles")
    _ask(len(set(moved)) == len(moved), "a number is moved twice")
    # A number of a way, of what is assumed, or of a premise at every point is no one number.
    bound = {
        n
        for ending in (*s.endings, *s.assumed)
        for n in (*ending.some, *(m for part in ending.says for m in part.each))
    } | {n for premise in s.everywhere for n in premise.at}
    _ask(not set(moved) & bound, "a moved number is one number, not one that a claim binds")
    params = set(moved)
    ts = set(derivatives)
    base = s.rates.keys() - ts
    rates = {atom: s.rates[atom] for atom in sorted(base)}
    _ask(
        not _unknowns(atoms, *rates.values()) & ts,
        "the motion leans on a derivative in its start",
    )
    _ask(
        _unknowns(atoms, *rates.values()) <= base | s.fixed,
        "an unknown in the rates has no rate and is not fixed, so there is no derivative in the "
        "start",
    )
    if said:
        _ask(_said_kinds(atoms, *s.rates.values()), _SAID_NOT_SMOOTH)
    else:
        _ask(_smooth_whole_or_field(atoms, *s.rates.values()), _NOT_SMOOTH)
    others = base - set(tracked)
    unmoved = _unknowns(atoms, *(rates[atom] for atom in others))
    _ask(
        not unmoved & set(tracked),
        "an unknown that the start does not move changes with one that it does",
    )
    _ask(
        not unmoved & params, "an unknown that the start does not move changes with a moved number"
    )
    for move in moves:
        for d in move.direction or ():
            # It has a value at the start, where its block is it, and it is one number throughout.
            _ask(_unknowns(atoms, d) <= still, "a direction is made of what never changes")
            _ask(
                not _unknowns(atoms, d) & params,
                "a direction holds no moved number: move the number on its own",
            )
    return _Shape(params, ts, base, rates, still, table)


def _checked_in_start(s: Statement, kept: _Kept) -> InStart:
    """`_check_in_start`, with what it keeps counted in `kept`."""
    found = s.in_start
    assert found is not None
    atoms: Sequence[Atom] = s.atoms
    tracked, moves, blocks = found.tracked, found.moves, found.blocks
    derivatives = found.derivatives()
    indices = [index for index, _ in blocks]
    size = len(moves)
    params, ts, base, rates, still, table = _ask_shape(s, said=False)
    order = found.order()
    # The index of the budget is made of every atom, by its kind and what it is made of.
    _spend(sum(_pass_work(one.of) + sum(map(_pass_work, one.members)) for one in atoms))
    budget = _Budget(_MOST_WORK, _TOO_LARGE, atoms)
    # From here on the atoms are the budget's tuple of them, whose index `_change` reads.
    assert budget.atoms is not None
    atoms = budget.atoms
    used: set[int] = set()
    begins: dict[int, Polynomial] = {}
    needed_start: set[int] = set()
    naming = _naming(atoms, s.start)
    if params:
        begins = _moved_start(s, naming, budget)
        for x, at in begins.items():
            _ask(
                _unknowns(atoms, at) <= still and _smooth_or_whole(atoms, at),
                "the start of a tracked unknown, when a number is moved, is made of what never "
                "changes, with sums, products, roots, one over, waves, e, logs, atan, erf, Gamma "
                "of what never changes, and whole numbers",
            )
            used |= set(naming.get(x, []))
    # The derivatives of each start in P, through each block of P alone.
    of_p: dict[tuple[int, ...], list[Polynomial]] = {
        (0,) * size: [begins.get(x, {}) for x in tracked]
    }
    for index in sorted(indices, key=lambda one: (sum(one), one)):
        ws = table[index]
        directions = sum(n for n, move in zip(index, moves, strict=True) if move.parameter is None)
        if directions == 1 and sum(index) == 1:
            i = index.index(1)
            direction = moves[i].direction
            assert direction is not None
            for w, d in zip(ws, direction, strict=True):
                starting = _starting_at(atoms, s.start, naming, w, d, budget)
                _ask(bool(starting), "a derivative in the start does not start at its direction")
                used |= starting
            continue
        if directions:
            for w in ws:
                starting = _starting_at(atoms, s.start, naming, w, {}, budget)
                _ask(
                    bool(starting),
                    "a derivative in the start along a direction and another move, or twice "
                    "along a direction, does not start at 0",
                )
                used |= starting
            continue
        i = max(j for j, n in enumerate(index) if n)
        number = moves[i].parameter
        assert number is not None
        lower = of_p[_below(index, i)]
        of_p[index] = [
            _change(atoms, one, {number: _number(1)}, needed_start, budget) for one in lower
        ]
        kept.add(sum(map(_weight, of_p[index])))
        for w, expected in zip(ws, of_p[index], strict=True):
            starts = [
                (n, value)
                for n in naming.get(w, [])
                if (value := _start_of(atoms, s.start[n], w, budget)) is not None
                and _unknowns(atoms, value) <= still
                and _vanishes(atoms, _add(value, expected, -1), budget)
            ]
            _ask(
                bool(starts),
                "a derivative in a moved number does not start at that derivative of the start",
            )
            used |= {n for n, _ in starts}
    holding = {n for number in params for n in naming.get(number, [])}
    _ask(
        holding <= used,
        "a claim at first that holds a moved number is the start of a tracked unknown or of a "
        "derivative",
    )
    if params:
        # What is taken for true is of the motion as it is (`_ask_nothing_tied`).
        taken = [
            *s.given,
            *s.throughout,
            *(
                claim
                for one in s.assumed
                for part in one.says
                for claim in (*part.goal, *part.always)
            ),
            *(claim for premise in s.everywhere for claim in (*premise.where, *premise.claims)),
        ]
        _ask_nothing_tied(atoms, params, taken)
    needed: set[int] = set()
    slopes = []
    for i, move in enumerate(moves):
        slope = {x: _atom(w) for x, w in zip(tracked, table[_unit(size, i)], strict=True)}
        for index, ws in blocks:
            up = tuple(n + (j == i) for j, n in enumerate(index))
            if up in table:
                slope |= {w: _atom(v) for w, v in zip(ws, table[up], strict=True)}
        if move.parameter is not None:
            slope[move.parameter] = _number(1)
        slopes.append(slope)
    worked: dict[tuple[int, ...], list[Polynomial]] = {(0,) * size: [rates[x] for x in tracked]}
    for index in sorted(indices, key=lambda one: (sum(one), one)):
        i = max(j for j, n in enumerate(index) if n)
        lower = worked[_below(index, i)]
        _ask(
            all(_unknowns(atoms, one) & ts <= slopes[i].keys() for one in lower),
            "a derivative in the start is of a block that has no block above it",
        )
        worked[index] = [_change(atoms, one, slopes[i], needed, budget) for one in lower]
        kept.add(sum(map(_weight, worked[index])))
        for w, expected in zip(table[index], worked[index], strict=True):
            _ask(
                _vanishes(atoms, _add(s.rates[w], expected, -1), budget),
                "the rate of a derivative in the start is not the derivative of the rates along it",
            )
    there = _reachable(atoms, *rates.values())
    _levels(atoms, there, sorted(base | params), order, needed, budget)
    # In the motion's own rates, so that the motion with its derivatives goes on exactly as long.
    # Each atom once for the statement, and the work of a root's square from the budget.
    known = s.values
    _ask(
        all(atom in there or _has_a_value(atoms, atom, known, budget) for atom in needed),
        _MOTION_ITSELF,
    )
    _ask(
        all(
            atom in there or _has_a_value(atoms, atom, known, budget)
            for atom in _reachable(atoms, *(s.rates[w] for w in derivatives))
        ),
        "the rate of a derivative in the start has what the rates of the motion itself do not have",
    )
    _ask(
        _unknowns(atoms, *(s.rates[w] for w in derivatives)) <= s.rates.keys() | s.fixed,
        "the rate of a derivative in the start has an unknown that has no rate and is not fixed",
    )
    if params:
        _levels(
            atoms, _reachable(atoms, *begins.values()), sorted(params), order, needed_start, budget
        )
        at_first = _reachable(atoms, *(of for _, of in s.start))
        _ask(
            all(
                atom in at_first or _has_a_value(atoms, atom, known, budget)
                for atom in needed_start
            ),
            "the start may have no derivative in a moved number: what that needs is not in the "
            "claims at first",
        )
        return replace(found, moved_start=tuple(begins[x] for x in tracked))
    return found


def _check_said_in_start(s: Statement) -> InStart:
    """Ask what makes the derivatives in the start exist when they are said, and not worked out
    (ADR 155), and give back the derivatives in the start with the start that is moved, if any.

    The statement is an open "goes" or "tells" (the reader asks it), so nothing is shown of it,
    and no rule takes it for shown. With T, B, X, O, P and K as in `_check_in_start`, it asks:

    1. **Shape.** Steps 1 to 5 of `_check_in_start` but the starts (`_ask_shape`), with no rate for
       any block, no block fixed, and no Gamma in the rates (`_SAID_KINDS`). Each block is a plain
       unknown with no bound.
    2. **Where a block is.** Only in the goal, always or so of what a way of "goes", or an ending
       of "tells", says (`_ask_said_placed`): in no claim at first, so it has no start but its
       meaning, and in nothing else that a check of the motion would read.
    3. **The moved start.** With P, each x of X has one claim `x - S == 0` at first, S made of
       what never changes and `_SAID_KINDS`; a claim at first that holds P is one of those; and a
       claim taken for true that names P names nothing else (`_ask_nothing_tied`).
    4. **C^K where the motion goes.** Each atom that the first derivative of each atom of the
       rates of B asks for, along B and P, is in those rates or has a value whatever is true. Each
       derivative F^(i) of a field there, at any depth, of declared order r, has |i| + K + 1 <= r
       where its arguments hold an unknown of X or of P, and |i| + K <= r where they hold only
       unknowns of O: ADR 138's two rules (`_ask_said_fields`).
    5. **The start is C^K in P.** Each atom that the first derivative of S along P asks for is in
       the claims at first or has a value whatever is true.
    6. **Each direction has a value at every start** (`_ask_said_directions`), as the start of its
       block gives a worked form.

    **Why that is enough.** Each kind of `_SAID_KINDS` is C^infinity wherever it has a value, but
    a root at 0, and each atom that its derivatives of any order ask for is one that its first
    asks for: one over a root, one over p, the other wave, e itself, one over 1 + p^2 (ADR 149's
    closure, which a test walks for these kinds). A whole number and pi have no rate. So by 4 the
    rates of B are C^infinity, off the fields, on the open set U where every atom of them has a
    value; a field's derivative F^(i) with |i| + K <= r is C^K at smooth arguments (ADR 105, 138).
    So the rates are C^K in the state and P on U, and S is C^K in P by 5. A motion of B stays in
    U, each d_i is one number by 6, and the flow from xi(h) = S(p + h_P) + sum h_i d_i is C^K in h
    near 0 at each moment of the motion (Hartman, Ordinary Differential Equations, chapter V,
    section 4). So each block, which
    the words define as that derivative, has a value at each moment that the motion has, and it is
    one number. Nothing of this needs the rates of the blocks: in `_check_in_start` they are only
    how a proof reasons about them, and a said statement has no proof. ADR 138's +1 where the start
    moves asks one order more than the meaning needs, which is sound, and keeps one rule for both.

    **Work** (ADR 129). The shape is spent for each block and each move of each block before it is
    walked; the walk of 4 is of one order, spent per atom as `_change` spends; no term depends on
    K, so order 12 costs what order 2 does. A program without `"said"` never comes here.
    """
    found = s.in_start
    assert found is not None
    tracked, moves, blocks = found.tracked, found.moves, found.blocks
    _spend(_TERM * len(blocks) * (1 + len(moves)))
    params, ts, base, rates, still, _ = _ask_shape(s, said=True)
    atoms: Sequence[Atom] = s.atoms
    _ask(
        all(
            atoms[w].above is None and atoms[w].below is None and atoms[w].range is None
            for w in sorted(ts)
        ),
        _SAID_BOUND,
    )
    _ask_said_placed(s, ts)
    order = found.order()
    there = _reachable(atoms, *rates.values())
    _ask_said_fields(atoms, there, set(tracked) | params, base | params, order)
    # The index of the budget is made of every atom, by its kind and what it is made of.
    _spend(sum(_pass_work(one.of) + sum(map(_pass_work, one.members)) for one in atoms))
    budget = _Budget(_MOST_WORK, _TOO_LARGE, atoms)
    assert budget.atoms is not None
    atoms = budget.atoms
    naming = _naming(atoms, s.start)
    begins: dict[int, Polynomial] = {}
    if params:
        begins = _moved_start(s, naming, budget)
        used: set[int] = set()
        for x, at in begins.items():
            _ask(
                _unknowns(atoms, at) <= still
                and all(atoms[atom].kind in _SAID_KINDS for atom in _reachable(atoms, at)),
                _SAID_MOVED_START,
            )
            used |= set(naming.get(x, []))
        holding = {n for number in params for n in naming.get(number, [])}
        _ask(
            holding <= used,
            "a claim at first that holds a moved number is the start of a tracked unknown",
        )
        taken = [
            *s.given,
            *s.throughout,
            *(
                claim
                for one in s.assumed
                for part in one.says
                for claim in (*part.goal, *part.always)
            ),
            *(claim for premise in s.everywhere for claim in (*premise.where, *premise.claims)),
        ]
        _ask_nothing_tied(atoms, params, taken)
    needed: set[int] = set()
    _levels(atoms, there, sorted(base | params), 1, needed, budget)
    known = s.values
    _ask(
        all(atom in there or _has_a_value(atoms, atom, known, budget) for atom in needed),
        _MOTION_ITSELF,
    )
    _ask_said_directions(s, atoms, moves, budget)
    if not params:
        return found
    needed_start: set[int] = set()
    _levels(atoms, _reachable(atoms, *begins.values()), sorted(params), 1, needed_start, budget)
    at_first = _reachable(atoms, *(of for _, of in s.start))
    _ask(
        all(atom in at_first or _has_a_value(atoms, atom, known, budget) for atom in needed_start),
        "the start may have no derivative in a moved number: what that needs is not in the "
        "claims at first",
    )
    return replace(found, moved_start=tuple(begins[x] for x in tracked))


def _ask_said_directions(
    s: Statement, atoms: Sequence[Atom], moves: Sequence[Move], budget: _Budget
) -> None:
    """Each direction of a said form has a value at every start that the statement speaks of.

    The flow from xi(h) = S + sum h_i d_i of `_check_said_in_start` needs each d_i to be one
    number, and in a worked form the start of its block, `w - d == 0`, is a claim at first, so a
    start at which d has none is no start of the statement. A said form writes no such start, so
    this asks it: each atom of each direction is in what is given or in a claim at first, which
    are taken for true and so have a value; or it has one wherever what it is made of does
    (`_parts_for_a_value`), which is asked of those parts in turn; or it is one over, a root or a
    log of a formula that a given claim, word for word, says is not 0 or above 0, as
    `follows._VALUE_KINDS` reads the start of a definition. A direction is made of what never
    changes (`_ask_shape`), so each of these holds at every moment if it holds at the start.

    **Work** (ADR 129): each atom that the directions reach, and each given compared with one,
    is spent before it is looked at. A direction of numbers alone reaches none, and spends
    nothing."""
    reached = sorted(_reachable(atoms, *(d for move in moves for d in move.direction or ())))
    if not reached:
        return
    _spend(_TERM * len(reached))
    taken = _reachable(atoms, *(of for _, of in (*s.given, *s.start)))
    for atom in reached:
        if atom in taken:
            continue
        one = atoms[atom]
        kinds = _VALUE_KINDS.get(one.kind, ())
        if kinds:
            _spend(_TERM * len(s.given))
            if any(kind in kinds and not _add(of, one.of, -1) for kind, of in s.given):
                continue
        _ask(_parts_for_a_value(atoms, atom, budget) is not False, _SAID_DIRECTION)


def _ask_said_placed(s: Statement, ts: set[int]) -> None:
    """A block of a said form is only in the goal, always or so of what a way or an ending says
    (ADR 155): in no claim at first, as its meaning is its start, and in nothing else that a check
    of the motion reads, so that no rule meets it as a number that is free, fixed, or chosen."""
    atoms = s.atoms
    _ask(not _unknowns(atoms, *(of for _, of in s.start)) & ts, _SAID_HAS_NONE)
    elsewhere = [of for _, of in (*s.given, *s.throughout)]
    elsewhere += [_atom(n) for premise in s.everywhere for n in premise.at]
    elsewhere += [of for p in s.everywhere for _, of in (*p.where, *p.claims)]
    elsewhere += list(s.examples.values())
    numbers: set[int] = set()
    parts = [(one, True) for one in s.endings]
    parts += [(one, False) for one in (*s.assumed, *s.past)]
    for one, way in parts:
        numbers |= one.some
        for part in one.says:
            numbers |= part.each
            if not way:
                elsewhere += [of for _, of in (*part.goal, *part.always, *part.so)]
            elsewhere += [of for _, of in part.when]
            elsewhere += [*(part.by or ()), *([part.first[1]] if part.first is not None else [])]
            for moment in part.moments:
                elsewhere += [of for _, of in (*moment.goal, *moment.up_to)]
                elsewhere += [moment.first[1]] if moment.first is not None else []
    _ask(not numbers & ts and not _unknowns(atoms, *elsewhere) & ts, _SAID_IN_WAYS)


def _ask_said_fields(
    atoms: Sequence[Atom], there: set[int], moved: set[int], moving: set[int], order: int
) -> None:
    """ADR 138's order rule for each derivative of a field in the rates of a motion whose
    derivatives in the start are said, at any depth, as written (ADR 155): with i its index and r
    its field's order, |i| + K + 1 <= r where its arguments hold a tracked unknown or a moved
    number (`moved`), and |i| + K <= r where they hold only other unknowns that move. In the
    prover's words, which refuse it first."""
    jets = sorted(atom for atom in there if atoms[atom].kind == _FIELD)
    _spend(_TERM * len(jets))
    for atom in jets:
        one = atoms[atom]
        jet = one.jet
        assert jet is not None
        held = _unknowns(atoms, *one.members)
        own = sum(jet.index)
        if held & moved:
            _ask(
                _at_least(jet.order, own + order + 1),
                f"derivatives of order {order} in the start need field {one.name} of order "
                f"{own + order + 1}, one more than its derivatives in their rates: declare it so",
            )
        elif held & moving:
            _ask(
                _at_least(jet.order, own + order),
                f"field {one.name} is at what the start does not move; derivatives of order "
                f"{order} in the start still need it of order {own + order}: declare it so",
            )


def _starting_at(
    atoms: Sequence[Atom],
    claims: Sequence[Claim],
    naming: dict[int, list[int]],
    unknown: int,
    value: Polynomial,
    budget: _Budget,
) -> set[int]:
    """The places of the claims that start an unknown at exactly this formula: `u - V == 0` as
    written, with V the formula as a polynomial, also over a denominator (`_start_of`), as the
    prover writes `u == 1 / a`. V is the formula itself, not one equal to it by `_vanishes`, so
    the start says what the words print. Only the claims that name the unknown can say so."""
    return {
        n for n in naming.get(unknown, []) if _start_of(atoms, claims[n], unknown, budget) == value
    }
