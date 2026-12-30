"""Writers of the statements about motions: `lasts`, `eventually`, `happens`, `settles`, and more.

Each `_write_*` function takes a `Shown` record (see `totum.prover.motion`) and gives the statement
for the checker: the rates, the unknown that runs, and the proofs at each moment. `_motion`,
`_rate_of`, and `_in_proportion` are what they share. `book.py` looks the writers up by the name
of the rule.
"""

from collections.abc import Mapping
from fractions import Fraction
from typing import TYPE_CHECKING, Any

from totum.certificates.atom_reader import _HIGHEST_ORDER
from totum.certificates.atoms import _COMPLEX_GAMMA, _at_least, _atoms_in
from totum.certificates.formulas import _change, _has_a_value, _reachable, _window_parts
from totum.certificates.polynomials import _times
from totum.motions.joins import _deadline_of, _method_initial_claims
from totum.prover.core.claims import Claim
from totum.prover.core.placement import _itself
from totum.prover.core.state import _Name, _names
from totum.prover.core.unknowns import Unknown
from totum.prover.core.unknowns import _alone as _alone_in
from totum.prover.motion import Assumption, Jump, Moment, Reached, Shown
from totum.prover.motions.eventually import InProportion
from totum.prover.proofs import ByRates
from totum.prover.witness.table import _ONE, NotWritten, Polynomial, Step, _alone, _data, _Table
from totum.prover.witness.writer import (
    _one_of,
    _proofs,
    _runner_number,
    _witness_names,
    _write_witness,
    _Writer,
)

if TYPE_CHECKING:
    from totum.prover.witness.book import Book


def _motion(table: _Table, shown: Shown) -> tuple[dict[int, Polynomial], dict[str, Any]]:
    """The rates as polynomials in atoms, and as `json` can write them, with what is fixed."""
    written = table.sum if shown.rule in ("reaches", "periodic_orbit") else table.formula
    rates = {
        table.name(_names[number]): written(rate) for number, rate in (shown.rates or {}).items()
    }
    fixed = sorted(table.name(_names[number]) for number in sorted(shown.fixed))
    data: dict[str, Any] = {
        "rates": [[n, _data(rate)] for n, rate in rates.items()],
        "fixed": fixed,
    }
    if shown.in_start is not None:
        data["in_start"] = _in_start(table, shown, rates)
    return rates, data


def _in_start(table: _Table, shown: Shown, rates: dict[int, Polynomial]) -> dict[str, Any]:
    """The derivatives in the start as the file writes them, with what the checker needs.

    The checker differentiates each atom of the rates of the motion along each unknown that moves
    in it and each moved number, as many times as the largest order, and each start of a tracked
    unknown along the moved numbers (`_check_in_start`). The other wave of an angle, and what a
    root or a log is divided by, are put in the table here, as for any rate that is read.
    """
    found = shown.in_start
    assert found is not None
    number = {n: table.name(_names[n]) for n in (*found.tracked, *found.blocks_numbers())}
    derivatives = {number[w] for _, ws in found.blocks for w in ws}
    moved = [table.name(_names[p]) for _, p in found.moves if p is not None]
    moving = [n for n in rates if n not in derivatives]
    # Said (ADR 155), the checker walks one order, as the derivatives of every higher one ask for
    # nothing more but the orders of the fields, which it asks of each.
    order = 1 if found.said else max(sum(index) for index, _ in found.blocks)
    _levels_in(table, [rates[n] for n in moving], [*moving, *moved], order)
    if moved:
        tracked = {number[x] for x in found.tracked}
        starts = [
            table.formula(claim.of)
            for claim in shown.start
            if _reachable(table.atoms, table.formula(claim.of)) & tracked
        ]
        _levels_in(table, starts, moved, order)
    moves: list[dict[str, Any]] = []
    for direction, p in found.moves:
        if p is not None:
            moves.append({"unknown": table.name(_names[p])})
        else:
            assert direction is not None
            moves.append(
                {
                    "along": [
                        [number[x], _data(table.formula(d))]
                        for x, d in zip(found.tracked, direction, strict=True)
                    ]
                }
            )
    blocks = [
        [list(index), [[number[x], number[w]] for x, w in zip(found.tracked, ws, strict=True)]]
        for index, ws in found.blocks
    ]
    written: dict[str, Any] = {"moves": moves, "blocks": blocks}
    if found.said:
        written["said"] = True
    return written


def _levels_in(table: _Table, formulas: list[Polynomial], along: list[int], order: int) -> None:
    """Put in the table what the derivatives of the atoms of some formulas need, through `order`."""
    seen: set[int] = set()
    frontier = {atom for one in formulas for atom in _atoms_in(one)}
    for _ in range(order):
        level: set[int] = set()
        for atom in sorted(frontier):
            for y in along:
                found, needed = _rate_of(table, {((atom, 1),): Fraction(1)}, {y: _ONE})
                level |= needed | _atoms_in(found)
        seen |= frontier
        frontier = level - seen
        if not frontier:
            return


def _rate_of(
    table: _Table, formula: Polynomial, rates: dict[int, Polynomial]
) -> tuple[Polynomial, set[int]]:
    """How fast a formula changes, as the checker works it out, and which atoms that needs."""
    waiting, seen = list(_atoms_in(formula)), set()
    while waiting:
        atom = waiting.pop()
        if atom not in seen:
            seen.add(atom)
            one = table.atoms[atom]
            if one.kind == "integral":
                waiting += [*_atoms_in(one.value), *(_window_parts(one) if one.opaque else [])]
            elif one.kind in (*_COMPLEX_GAMMA, "jet", "follow"):
                waiting += [part for arg in one.members for part in _atoms_in(arg)]
                if one.jet is not None:
                    _next_jets(table, atom, rates)
                if one.follow is not None:
                    _follow_jets(table, atom, rates)
            else:
                waiting += _atoms_in(one.of)
            # The other wave of an angle, one over a root, and the like, which may be used
            # nowhere else in this statement: put in before the rate is read.
            table.ready_for_change(atom)
    needed: set[int] = set()
    return _change(table.atoms, formula, rates, needed), needed


def _next_jets(table: _Table, atom: int, rates: dict[int, Polynomial]) -> None:
    """Put in the table the jets that the chain rule needs for a field at moving arguments.

    For each argument that is made of something that moves, the checker multiplies its change by
    the jet one order higher in that slot, at the same arguments (`_jet_change`). One above the
    field's order is left out: the checker refuses that change, as it has to.
    """
    one, made = table.atoms[atom], table.made_of[atom]
    assert one.jet is not None and isinstance(made, _Name) and made.jet is not None
    jet = made.jet
    for slot, argument in enumerate(one.members):
        if not _reachable(table.atoms, argument) & rates.keys():
            continue
        index = tuple(count + (i == slot) for i, count in enumerate(jet.index))
        # Of a field of every order, up to the index that the second checker reads (ADR 160).
        if _at_least(jet.field._order, sum(index)) and sum(index) <= _HIGHEST_ORDER:
            higher = _alone_in(jet.field._entry(jet.arguments, index))
            assert higher is not None
            table.name(higher)


def _follow_jets(table: _Table, atom: int, rates: dict[int, Polynomial]) -> None:
    """Put in the table the derivatives that the chain rule needs for a number that a motion
    defines at arguments that move (`_follow_change`, ADR 126): one in each such argument, at the
    same arguments. One that the definition has no tangents for is left out, and the checker
    refuses the change, as it has to."""
    made = table.made_of[atom]
    assert isinstance(made, _Name) and made.follow is not None
    applied = made.follow
    # A least or greatest over a window has no derivative: the checker refuses one that moves, in
    # its words (`formulas._follow_steps`, ADR 148).
    if applied.by is not None or applied.unknown is None:
        return
    d = applied.definition
    for slot, argument in enumerate(table.atoms[atom].members):
        if not _reachable(table.atoms, argument) & rates.keys():
            continue
        if any(i == slot for _, i, _ in d.tangents) and d.unknowns[applied.unknown] in d.base():
            jet = _alone_in(d._entry(applied.unknown, slot, applied.arguments))
            assert jet is not None
            table.name(jet)


def _asked(shown: Shown, rates: dict[int, Polynomial], table: _Table) -> set[int]:
    """The atoms of the rates, if a proof was asked to lean on their values, and else none.

    A number that a motion defines in a rate has a value at a moment only as the motion obeys its
    rates there (ADR 120), so then a proof may lean on them too.
    """
    proofs = [one.rest if isinstance(one, InProportion) else one for one in shown.proofs]
    used = any(isinstance(claim.shown_by, ByRates) for one in proofs for claim in one.given)
    used = used or any(
        table.atoms[atom].kind == "follow" for atom in _reachable(table.atoms, *rates.values())
    )
    return {atom for rate in rates.values() for atom in _atoms_in(rate)} if used else set()


def _in_flight(shown: Shown) -> list[Claim]:
    """What is true at every moment of a flight of `lasts`: `throughout`, and that the level of an
    event that has to happen is not above zero."""
    return [*shown.throughout, *(jump.below for jump in shown.events if jump.below is not None)]


def _write_lasts(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """The proofs of what does not fall, of what lasts, of what follows, and for each event."""
    rates, data = _motion(table, shown)
    moving = frozenset(shown.rates or {})
    lasting = shown.start
    weak = [claim for claim in lasting if claim.kind == ">="]
    asked = _asked(shown, rates, table)
    flight = _in_flight(shown)
    proofs: list[Any] = []
    for n, proof in enumerate(shown.proofs):
        if isinstance(proof, InProportion):
            proofs.append(_in_proportion(book, table, shown, proof, rates))
        elif n < len(weak):
            goal = table.formula(weak[n].of)
            whole = _one_of([*shown.given, *flight, *lasting])
            writer = _Writer(book, table, whole, moving, asked)
            proofs.append(writer.end(proof, _rate_of(table, goal, rates)[1]))
        elif n < len(lasting):
            whole = _one_of([*shown.given, *flight])
            proofs.append(_Writer(book, table, whole, moving, asked).end(proof))
        else:
            whole = _one_of([*shown.given, *flight, *lasting, *shown.so_when])
            proofs.append(_Writer(book, table, whole, moving).end(proof))
    values = _values(book, table, shown)
    events = []
    for jump in shown.events:
        before = [*shown.given, *flight, *lasting, *jump.when]
        steps = {table.name(_names[n]): table.formula(one) for n, one in jump.steps.items()}
        written: dict[str, Any] = {
            "steps": [[atom, _data(one)] for atom, one in steps.items()],
            "when": [table.claim(claim) for claim in jump.when],
        }
        if jump.guards:
            # An event that chooses: its guards, each case's formulas, and its proofs (ADR 142).
            written["choose"] = {
                "guards": [table.claim(guard) for guard in jump.guards],
                "steps": [
                    [table.name(_names[n]), [_data(table.formula(one)) for one in values]]
                    for n, values in jump.chosen.items()
                ],
            }
            written["cases"] = [_write_case(book, table, shown, case, rates) for case in jump.cases]
        case = {} if jump.guards else _write_case(book, table, shown, jump, rates)
        if "proofs" in case:
            written["proofs"] = case["proofs"]
        written["witness"] = _write_witness(table, _witness_names(before), jump.case)
        written |= _has_to_happen(book, table, shown, jump, rates)
        if "leaves" in case:
            written["leaves"] = case["leaves"]
        events.append(written)
    return {
        **data,
        "proofs": proofs,
        "events": events,
        **({"values": values} if any(values) else {}),
        **({"when": [table.claim(claim) for claim in shown.so_when]} if shown.so_when else {}),
    }


def _write_case(
    book: Book, table: _Table, shown: Shown, jump: Jump, rates: dict[int, Polynomial]
) -> dict[str, Any]:
    """The proofs that an event, or one case of one that chooses, keeps each claim, and for one
    that has to happen that its level is left. Each takes what is true just before the event, and
    the facts of its case."""
    moving = frozenset(shown.rates or {})
    flight = _in_flight(shown)
    whole = _one_of([*shown.given, *flight, *shown.start, *jump.when, *jump.facts])
    steps = {table.name(_names[n]): table.formula(one) for n, one in jump.steps.items()}
    needed = {atom for one in steps.values() for atom in _atoms_in(one)}
    written = []
    for claim, proof in zip(shown.start, jump.proofs, strict=True):
        writer = _Writer(book, table, whole, moving)
        into = writer.into(table, [table.formula(claim.of)], jump.steps, proof.given, motion=True)
        written.append({"into": into, "steps": writer.end(proof, needed)})
    found: dict[str, Any] = {"proofs": written}
    if jump.level is None:
        return found
    level = table.formula(jump.level)
    change, _ = _rate_of(table, level, rates)
    made = {atom for one in steps.values() for atom in _atoms_in(one)}
    leaves = []
    for claim, proof in jump.leaves:
        writer = _Writer(book, table, whole, moving)
        into = writer.into(table, [table.formula(claim.of), change], dict(jump.steps), proof.given)
        leaves.append({"into": into, "steps": writer.end(proof, made)})
    found["leaves"] = leaves
    return found


def _has_to_happen(
    book: Book, table: _Table, shown: Shown, jump: Jump, rates: dict[int, Polynomial]
) -> dict[str, Any]:
    """For an event that has to happen: its level, and why that has a value. Nothing for any
    other event. Why it is below zero just after the event is in `_write_case`."""
    if jump.level is None:
        return {}
    moving = frozenset(shown.rates or {})
    level = table.formula(jump.level)
    change, needed = _rate_of(table, level, rates)
    value = _Writer(book, table, _one_of([*shown.given, *shown.throughout]), moving)
    valued = _atoms_in(level) | _atoms_in(change) | needed
    if jump.value is not None:
        steps_of_value = value.end(jump.value, valued)
    elif all(_has_a_value(table.atoms, atom) for atom in valued):
        steps_of_value = []  # Each has a value whatever is true.
    else:
        raise NotWritten(f"nothing shows that '{jump.level}' has a value at every moment")
    return {"first": _data(level), "value": steps_of_value}


def _values(book: Book, table: _Table, shown: Shown) -> list[list[Step]]:
    """For each claim with > that lasts, in its order, why it has a value at every moment.

    That is from `given`, `throughout`, and the claims with > before it, taken as they are. A claim
    whose atoms have a value whatever is true has no steps, so that a file of polynomials is as it
    was. An earlier claim with an atom of this one is taken first, as it gives that atom its value.
    """
    moving = frozenset(shown.rates or {})
    strict = [claim for claim in shown.start if claim.kind == ">"]
    found: list[list[Step]] = []
    for n, claim in enumerate(strict):
        before = [*shown.given, *_in_flight(shown), *strict[:n]]
        writer = _Writer(book, table, _one_of(before), moving)
        atoms = _atoms_in(table.formula(claim.of))
        if not all(_has_a_value(table.atoms, atom) for atom in atoms):
            mine = writer._closed(atoms)
            for one in strict[:n]:
                theirs = writer._closed(_atoms_in(table.formula(one.of)))
                if any(not _has_a_value(table.atoms, atom) for atom in mine & theirs):
                    writer.claim(one, before)
            writer.let_exist(atoms, before)
        found.append(writer.steps)
    return found


def _in_proportion(
    book: Book, table: _Table, shown: Shown, proof: InProportion, rates: dict[int, Polynomial]
) -> dict[str, Any]:
    """That `p > 0` lasts as it changes in proportion to itself: the share, and why it may be used.

    The rest is shown while all that lasts is true. That the share has a value is shown from what
    is true where those are only just true, which the checker allows as `then`.
    """
    moving = frozenset(shown.rates or {})
    share = table.formula(proof.share)
    _, needed = _rate_of(table, table.formula(proof.claim.of), rates)
    flight = _in_flight(shown)
    whole = _one_of([*shown.given, *flight, *shown.start])
    asked = _asked(shown, rates, table)
    rest = _Writer(book, table, whole, moving, asked).end(proof.rest, needed | _atoms_in(share))
    value = _Writer(book, table, _one_of([*shown.given, *flight]), moving, asked)
    value.let_exist(_atoms_in(share), proof.given)
    return {
        "lasts": table.claim(proof.claim),
        "share": _data(share),
        "rest": rest,
        "value": value.steps,
    }


def _write_eventually(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """That the distance to the goal falls at a fixed rate, so the goal is reached and stays."""
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    gap, rate = (table.formula(one) for one in shown.counts)
    _, needed = _rate_of(table, gap, rates)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(_proofs(shown), (set(), needed), strict=True)
    ]
    return {**data, "counts": [_data(gap), _data(rate)], "proofs": proofs}


def _write_happens(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    count, rate = (table.formula(one) for one in shown.counts)
    _, needed = _rate_of(table, count, rates)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    # The checker asks in each proof that what counts down has a value, so each one shows it.
    valued = _atoms_in(count)
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(_proofs(shown), (valued, valued, needed), strict=True)
    ]
    return {**data, "counts": [_data(count), _data(rate)], "proofs": proofs}


def _write_returns(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    cycle, by = (table.formula(one) for one in shown.counts)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    # The one proof is that the net change over the cycle is zero. The checker works that
    # integral out again from the rates, so it needs the cycle variable and its length.
    _, goal = shown.goal
    rate, needed = _rate_of(table, table.formula(goal.of), rates)
    proofs = [
        _Writer(book, table, whole, moving).end(proof, needed | _atoms_in(rate))
        for proof in _proofs(shown)
    ]
    return {**data, "counts": [_data(cycle), _data(by)], "proofs": proofs}


def _write_hits(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """That the rise is above zero, that the level rises that fast, and that it has a value."""
    rates, data = _motion(table, shown)
    assert shown.counts is not None
    level, rise = (table.formula(one) for one in shown.counts)
    _, needed = _rate_of(table, level, rates)
    clocked = None
    deadline: Polynomial = {}
    if shown.clocked is not None:
        clock, deadline = (table.formula(one) for one in shown.clocked)
        clocked = [_data(clock), _data(deadline)]
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(
            _proofs(shown),
            (set(), needed, _atoms_in(level) | _atoms_in(deadline)),
            strict=True,
        )
    ]
    return {**data, "counts": [_data(level), _data(rise)], "clocked": clocked, "proofs": proofs}


def _write_root(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """What the root is of, where it runs, the ends and the rise, and the five proofs."""
    told = shown.root
    if told is None:
        raise NotWritten("a root does not say what it is the root of")
    whole = _one_of(shown.given)
    proofs = [_Writer(book, table, whole).end(proof) for proof in _proofs(shown)]
    return {
        "by": table.name(_names[_runner_number(told.runner)]),
        "at": table.name(_names[_runner_number(told.at)]),
        "of": _data(table.formula(told.of)),
        "low": _data(table.formula(told.start)),
        "high": _data(table.formula(told.end)),
        "rise": _data(table.formula(told.rise)),
        "proofs": proofs,
    }


def _write_settles(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """That the formula never passes its bound, and that it never turns back."""
    rates, data = _motion(table, shown)
    told = shown.settling
    assert told is not None
    [formula] = shown.limits.values()
    of, bound = table.formula(formula), table.formula(told.bound)
    _, needed = _rate_of(table, of, rates)
    whole, moving = _one_of([*shown.given, *shown.throughout]), frozenset(shown.rates or {})
    proofs = [
        _Writer(book, table, whole, moving).end(proof, atoms)
        for proof, atoms in zip(
            _proofs(shown), (_atoms_in(of) | _atoms_in(bound), needed), strict=True
        )
    ]
    margin = table.name(_names[told.margin])
    return {**data, "margin": margin, "bound": _data(bound), "falls": told.falls, "proofs": proofs}


def _write_settles_at(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the closed-box invariant and the Lyapunov arguments in the same atom table."""
    told = shown.convergence
    assert told is not None
    _, data = _motion(table, shown)
    invariant = _write_lasts(book, table, told.invariant)
    whole = _one_of(shown.given)
    return {
        **data,
        "box": [
            [table.name(_names[n]), _data(table.formula(low)), _data(table.formula(high))]
            for n, (low, high) in told.box.items()
        ],
        "point": [
            [table.name(_names[n]), _data(table.formula(value))] for n, value in told.point.items()
        ],
        "formula": _data(table.formula(told.formula)),
        "margin": table.name(_names[told.margin]),
        "lyapunov": _data(table.formula(told.lyapunov)),
        "order": told.order,
        "at_limit": [table.claim(claim) for claim in told.at_limit],
        "invariant": invariant["proofs"],
        "proofs": [
            _Writer(book, table, whole, frozenset(shown.rates or {})).end(proof)
            for proof in _proofs(shown)
        ],
    }


def _write_lasts_for(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """The clock, the box, the `lasts` that keeps the state in it, and why the rates are smooth."""
    told = shown.stretch
    assert told is not None
    rates, data = _motion(table, shown)
    moving = frozenset(shown.rates or {})
    moves = {atom for rate in rates.values() for atom in _atoms_in(rate)}
    invariant = _write_lasts(book, table, told.invariant)
    # Nothing moves in the proof that the rates are smooth: it may not lean on the motion.
    smooth = _Writer(book, table, _one_of(told.smooth_given), moving)
    for proof in told.smooth:
        smooth.proof(proof)
    smooth.let_exist(moves, told.smooth_given)
    at_end = [
        _Writer(book, table, _one_of(told.end_given), moving, moves).end(proof)
        for proof in _proofs(shown)
    ]
    return {
        **data,
        "clock": table.name(_names[told.clock]),
        "until": _data(table.formula(told.until)),
        "box": [
            [table.name(_names[n]), _data(table.formula(low)), _data(table.formula(high))]
            for n, (low, high) in told.box.items()
        ],
        "long": _Writer(book, table, _one_of(shown.given), moving).end(told.long),
        "inside": [
            _Writer(book, table, _one_of([*shown.given, *shown.start]), moving).end(proof)
            for proof in told.inside
        ],
        "invariant": invariant["proofs"],
        **({"values": invariant["values"]} if "values" in invariant else {}),
        # The event, with the proofs of the `lasts` about it (ADR 144).
        **({"events": invariant["events"]} if invariant["events"] else {}),
        "smooth": smooth.steps,
        "proofs": at_end,
    }


def _write_repeats(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    steps = shown.steps
    assert steps is not None
    begins, half = _one_of(shown.given), len(shown.always)
    whole = _one_of([*shown.given, *shown.always, *shown.throughout])
    proofs = []
    for n, proof in enumerate(_proofs(shown)):
        by = steps.first if n < half else steps.after
        writer = _Writer(book, table, begins if n < half else whole, frozenset(steps.after))
        claim = shown.always[n % half]
        into = writer.into(table, [table.formula(claim.of)], by, proof.given)
        needed = {atom for one in by.values() for atom in _atoms_in(table.formula(one))}
        proofs.append({"into": into, "steps": writer.end(proof, needed)})

    def pairs(values: Mapping[int, Unknown]) -> list[Any]:
        return [[table.name(_names[n]), _data(table.formula(one))] for n, one in values.items()]

    first, after = pairs(steps.first), pairs(steps.after)
    new = [table.name(_names[number]) for number in sorted(steps.fresh)]
    data: dict[str, Any] = {"first": first, "after": after, "new": new, "proofs": proofs}
    if steps.indexed is not None:
        position, families, folds = steps.indexed

        def atom(variable: Unknown) -> int:
            return table.name(_names[_runner_number(variable)])

        data["indexed"] = {
            "position": atom(position),
            "families": [
                [atom(current), atom(seed), atom(next_one)] for current, seed, next_one in families
            ],
            "folds": [
                [kind, atom(total), _data(table.formula(term))] for kind, total, term in folds
            ],
        }
    return data


def _write_no_closed_orbit(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """The rates and the weight, and the proof that the divergence keeps its sign in the region.

    The checker works the divergence out itself, so the proof is written to end with it.
    """
    if shown.weight is None:
        raise NotWritten("a proof that there is no closed orbit does not say its weight")
    rates, data = _motion(table, shown)
    weight = table.formula(shown.weight)
    (x, p), (y, q) = sorted(rates.items())
    needed: set[int] = {atom for formula in (weight, p, q) for atom in _atoms_in(formula)}
    for place, rate in ((x, p), (y, q)):
        needed |= _rate_of(table, _times(weight, rate), {place: _ONE})[1]
    whole = _one_of([*shown.given, *shown.throughout])
    [proof] = _proofs(shown)
    writer = _Writer(book, table, whole, frozenset(rates))
    return {**data, "weight": _data(weight), "proofs": [writer.end(proof, needed)]}


def _moment_data(table: _Table, one: Moment) -> dict[str, Any]:
    """One of moments one after another, as `json` can write it: each field only when it says
    something (ADR 130)."""
    data: dict[str, Any] = {"goal": [table.claim(claim) for claim in one.goal()]}
    if one.first is not None:
        data["first"] = [one.first.kind, _data(table.formula(one.first.of))]
    if one.after:
        data["after"] = True
    if one.comes:
        data["comes"] = True
    if one.up_to:
        data["up_to"] = [table.claim(claim) for claim in one.up_to]
    if one.by is not None:
        data["by"] = [_data(table.formula(formula)) for formula in one.by]
    return data


def _marker(
    table: _Table,
    link: Reached,
    rates: dict[int, Polynomial],
    writer: Any,
) -> dict[str, Any]:
    """The end of the stretch of a moment, with its proofs, each taking for true only what the
    second checker lets it: what is so at the moment reached for the sign, what is given and at
    every moment for the value, and `then` with those for what is so at the moment."""
    one = link.moment
    written: dict[str, Any] = {"moment": link.number}
    if one.first is None:
        written["goal"] = [writer(False).end(proof) for proof in link.goal]
        return written
    level = table.formula(one.first.of)
    if link.sign is not None:
        written["sign"] = writer(link.start).end(link.sign)
    valued = _atoms_in(level)
    if one.after:
        change, needed = _rate_of(table, level, rates)
        valued |= _atoms_in(change) | needed
    assert link.value is not None
    written["value"] = writer(False).end(link.value, valued)
    if link.comes is not None:
        written["comes"] = writer(False).end(link.comes)
    if link.leaves:
        written["leaves"] = [writer(link.start).end(proof) for proof in link.leaves]
    if link.up_to:
        written["up_to"] = [writer(False, *link.below).end(proof) for proof in link.up_to]
    written["goal"] = [writer(False, *link.then, *one.up_to).end(proof) for proof in link.goal]
    return written


def _write_joined(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Each link, with why it fits, and the proofs of what is shown.

    With `first`, the proofs of `goal` take `g == 0` for true, and not `start`, and the last two
    are that `-g >= 0` at the start and that `g` has a value. With `by`, each link that waits has
    the proof that its deadline is not after that of the join, from what is given alone. With `so`,
    for a part of an ending or a way, the last proofs are of its claims, which take `so_when` for
    true, and not `start`.
    """
    rates, data = _motion(table, shown)
    moving = frozenset(shown.rates or {})
    moves = {atom for rate in rates.values() for atom in _atoms_in(rate)}

    def writer(moment: bool, *more: Claim) -> _Writer:
        whole = [*shown.given, *shown.throughout, *(shown.start if moment else ()), *more]
        return _Writer(book, table, _one_of(whole), moving, moves)

    links: list[dict[str, Any]] = []
    for link in shown.links:
        if isinstance(link, Reached):
            links.append(_marker(table, link, rates, writer))
            continue
        if isinstance(link, Assumption):
            # A part of what "goes" assumes, with what each number of its `for_each` is.
            one = writer(False)
            values = [table.formula(value) for value in link.each.values()]
            one.let_exist({atom for value in values for atom in _atoms_in(value)}, link.known)
            links.append(
                {
                    "assumed": list(link.which),
                    "each": [
                        [table.name(_names[n]), _data(value)]
                        for n, value in zip(link.each, values, strict=True)
                    ],
                    "value": one.steps,
                }
            )
            continue
        number = book.number(link.shown)
        there, other, fits = book.tables[number], link.shown, writer(False)
        # All these proofs have the same given, up to what was shown on the way.
        proofs = [*link.given, *link.throughout, *link.rates.values(), *link.bounds.values()]
        given = max((proof.given for proof in proofs), key=len, default=link.known)
        lasting = _method_initial_claims(other) if other.rule == "tells" else other.always
        claims = (*other.given, *other.throughout, *other.start, *lasting, *other.goal)
        followed = [_names[n] for n in (*(other.rates or {}), *sorted(other.fixed))]
        needed = [
            *(there.formula(claim.of) for claim in claims),
            *(there.formula(rate) for rate in (other.rates or {}).values()),
            *(_alone(there.name(name)) for name in followed),
            *(there.formula(of) for of in other.limits.values()),
            *(there.formula(of) for of in _deadline_of(other) or ()),
            # What it takes for true at every point is here too, at the same points.
            *(there.formula(of) for premise in other.everywhere for of in premise.formulas()),
            *(_alone(there.name(point)) for premise in other.everywhere for point in premise.at),
        ]
        for name in followed:
            value = table.formula(link.by.get(name.number, _itself(name)))
            fits.let_exist(_rate_of(table, value, rates)[1], given)
        for limit in other.limits:
            here = _alone_in(link.by.get(limit, _itself(_names[limit])))
            assert here is not None
            fits.let_exist(_atoms_in(table.formula(shown.limits[here.number])), given)
        begins = writer(True)
        written: dict[str, Any] = {
            "statement": number,
            "into": fits.into(there, needed, link.by, given, motion=True),
            "given": [fits.proof(one) for one in link.given],
            "throughout": [fits.proof(one) for one in link.throughout],
            "changes": [[there.name(_names[n]), fits.proof(one)] for n, one in link.rates.items()],
            "bounds": fits.bounds(there, link.bounds),
            "fits": fits.steps,
            "start": [begins.proof(one) for one in link.start],
            "begins": begins.steps,
            "goal": [table.claim(claim) for claim in link.goal],
            "always": [table.claim(claim) for claim in link.always],
        }
        if link.first:
            written["first"] = True
        if link.comes:
            written["comes"] = True
        if link.deadline is not None:
            alone = _Writer(book, table, _one_of(shown.given), moving, moves)
            written["deadline"] = alone.end(link.deadline)
        links.append(written)
    many, proofs = len(shown.always), _proofs(shown)
    # The last are of `so`, at the moments of `so_when`, from what is so at every moment then.
    at_some = len(proofs) - len(shown.so)
    proofs, at_some_moments = proofs[:at_some], proofs[at_some:]
    more: dict[str, Any] = {}
    if shown.moments:
        more["moments"] = [_moment_data(table, one) for one in shown.moments]
    if shown.by is not None:
        more["by"] = [_data(table.formula(one)) for one in shown.by]
    if shown.first is None:
        proofs_of = [writer(n >= many).end(proof) for n, proof in enumerate(proofs)]
    else:
        # `always` is empty. The moment may be a later one, so what is so at the start is not taken.
        comparison, zero = shown.first
        *said, sign, exists = proofs
        proofs_of = [writer(False, zero).end(proof) for proof in said]
        proofs_of.append(writer(True).end(sign))
        level = table.formula(comparison.of)
        proofs_of.append(writer(False).end(exists, _atoms_in(level)))
        more["first"] = [comparison.kind, _data(level)]
    proofs_of += [writer(False, *shown.so_when).end(proof) for proof in at_some_moments]
    return {**data, "at_once": shown.at_once, "links": links, "proofs": proofs_of, **more}
