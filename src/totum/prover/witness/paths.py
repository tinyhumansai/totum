"""Writers of the statements that follow a motion through boxes: orbits, enclosures, emergence.

`Stride` and `Path` are what `orbits.py` follows, `Enclosure` and `EmergencePath` what `flows.py`
and `centres.py` follow. `atoms_to_follow`, `motion_unknowns`, `motion_denominators`, and
`enclosure_rates` collect what they need from a motion. The `_write_*` functions here write
`reaches` and `periodic_orbit`, `encloses`, `emerges`, `comes_back`, `handover`, `tells`, and
`goes`.
"""

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING, Any

from totum.certificates import Interval, Tube
from totum.certificates.atoms import _atoms_in
from totum.motions.goes import Split, SplitFixed
from totum.motions.methods import (
    Answered,
    Asked,
    Method,
    MovedOn,
    Place,
    Stepped,
    Went,
    WentBy,
)
from totum.prover.core.claims import Claim
from totum.prover.core.state import _Name, _names
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import Unknown, _all_names_in, _forgotten, _is_unknown, _unknowns_in
from totum.prover.motion import Shown
from totum.prover.proofs import Proof
from totum.prover.witness.motions import _moment_data, _motion, _rate_of, _write_joined
from totum.prover.witness.table import NotWritten, Polynomial, Step, _alone, _data, _Table
from totum.prover.witness.writer import _one_of, _Writer

if TYPE_CHECKING:
    from totum.prover.witness.book import Book


@dataclass(frozen=True)
class Stride:
    """One step of time in which a motion is followed."""

    time: Fraction
    start: list[Tube]
    """What holds each atom, if its width were still that of the first moment."""
    grow: list[int]
    """How much wider each tube may get during the step."""
    turned: list[list[int]] | None = None
    """How to find the errors in these tubes from the end of the step before, if they are new."""

    def tubes(self) -> list[Tube]:
        """What holds each atom during all of the step."""
        return [
            Tube(tube.terms, tube.off + more, tube.one)
            for tube, more in zip(self.start, self.grow, strict=True)
        ]


@dataclass(frozen=True)
class Path:
    """The steps in which a motion was followed, for the atoms that `atoms_to_follow` gives."""

    many: int
    """How many unknowns start anywhere between two numbers, and how many errors there are."""
    most: tuple[int, int, int]
    bits: int
    steps: list[Stride]
    when: Tube | None = None
    """When the equality of the goal comes true in the last step, from 0 to 1."""
    gaps: Sequence[Polynomial] = ()
    """Sums of unknowns, such as x - y, that the formulas below are written with."""
    changes: Sequence[Polynomial] = ()
    """How fast each atom changes, where a gap is numbered after all atoms."""
    of: Sequence[Polynomial] = ()
    """What each root is of, and what each one over something is over."""


def motion_denominators(formulas: Iterable[Unknown]) -> list[Polynomial]:
    """Divisors whose domains are needed even if arithmetic removed their reciprocal."""
    pending: list[object] = list(formulas)
    seen: set[int] = set()
    found: dict[tuple[tuple[Any, Fraction], ...], Polynomial] = {}
    while pending:
        part = pending.pop()
        if isinstance(part, tuple):
            pending.extend(part)
        elif isinstance(part, Unknown) and id(part) not in seen:
            seen.add(id(part))
            for key in part.below:
                found.setdefault(tuple(sorted(key.base.items())), dict(key.base))
            construction = part._construction or part.shape
            if construction is not None:
                pending.extend(construction[1:])
    return list(found.values())


def motion_unknowns(formulas: Sequence[Unknown]) -> list[_Name]:
    """The state variables of a motion including those in cancelled divisors."""
    names = {name.number: name for name in _unknowns_in(formulas)}
    for name in _all_names_in(*motion_denominators(formulas)):
        if _is_unknown(name) and not name.whole:
            names[name.number] = name
    return list(names.values())


def atoms_to_follow(
    shown: Shown, more: Sequence[Unknown] = (), table: _Table | None = None
) -> tuple[_Table, list[Polynomial]]:
    """All atoms of a motion that is followed, always in one order, and how fast each changes."""
    table = table or _Table()
    rates, _ = _motion(table, shown)
    for claim in [*shown.given, *shown.start, *shown.goal]:
        table.formula(claim.of)
    for formula in more:
        table.formula(formula)
    # A root that a rate or a claim was made of is followed too, even where it cancelled, as one
    # over something is. So it has to have a value all the way, as it would if it were still there.
    made = [*(shown.rates or {}).values(), *(c.of for c in [*shown.start, *shown.goal]), *more]
    for one in made:
        for part in _forgotten(one):
            if part.square is not None or part.log is not None:
                table.name(part)
    for of in motion_denominators(made):
        table.inverse(of)
    changes: list[Polynomial] = []
    while len(changes) < len(table.atoms):  # The change of a root needs one over it.
        changes.append(_rate_of(table, _alone(len(changes)), rates)[0])
    return table, changes


def _write_reaches(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    path = shown.path
    assert isinstance(path, Path)
    atoms_to_follow(shown, table=table)

    def written(tube: Tube) -> list[Any]:
        return [[[list(powers), number] for powers, number in tube.terms.items()], tube.off]

    steps = [
        {
            "time": str(step.time),
            "grow": step.grow,
            "tubes": [written(tube) for tube in step.start],
            **({} if step.turned is None else {"turned": step.turned}),
        }
        for step in path.steps
    ]
    size: dict[str, Any] = {"many": path.many, "most": list(path.most), "bits": path.bits}
    if shown.section is not None:
        axis, level, low, high = shown.section
        size["section"] = [table.name(_names[axis]), str(level), str(low), str(high)]
    if path.when:
        size["when"] = written(path.when)
    if path.gaps:
        size["gaps"] = {
            "each": [_data(one) for one in path.gaps],
            "rates": [_data(one) for one in path.changes],
            "of": [_data(one) for one in path.of],
        }
    return {**_motion(table, shown)[1], **size, "steps": steps}


@dataclass(frozen=True)
class Enclosure:
    """For "encloses": the steps of time, each with a box for every unknown that has a rate."""

    time: Fraction
    steps: tuple[tuple[Fraction, Mapping[int, Interval], Mapping[int, Interval]], ...]


def enclosure_rates(
    shown: Shown, table: _Table | None = None
) -> tuple[_Table, dict[int, Polynomial]]:
    """Write enclosure rates with domain obligations and atoms needed by their derivatives."""
    table = table or _Table()
    rates, _ = _motion(table, shown)
    for rate in (shown.rates or {}).values():
        for part in _forgotten(rate):
            if part.log is not None:
                table.name(part)
    for of in motion_denominators((shown.rates or {}).values()):
        table.inverse(of)
    for polynomial in rates.values():
        _rate_of(table, polynomial, rates)
    return table, rates


def _write_encloses(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    path = shown.path
    if not isinstance(path, Enclosure):
        raise NotWritten("an enclosure does not say in which boxes the motion is")
    enclosure_rates(shown, table)
    data = _motion(table, shown)[1]
    atoms = {number: table.name(_names[number]) for number in shown.rates or {}}
    # The checker reads the box of each unknown that moves in the order of its atom.
    order = [number for number, _ in sorted(atoms.items(), key=lambda pair: pair[1])]
    steps = [
        {
            "time": str(time),
            "box": [[str(box[number][0]), str(box[number][1])] for number in order],
            "end": [[str(end[number][0]), str(end[number][1])] for number in order],
        }
        for time, box, end in path.steps
    ]
    return {**data, "time": str(path.time), "steps": steps}


@dataclass(frozen=True)
class EmergencePath:
    """For "emerges": the clock, the series, and a box of what is left of each unknown."""

    clock: int
    until: Fraction
    series: Mapping[int, Unknown]
    orders: Mapping[int, int]
    boxes: Mapping[int, tuple[Fraction, Fraction]]
    remainders: Mapping[int, int]


def _write_emerges(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    path = shown.path
    if not isinstance(path, EmergencePath):
        raise NotWritten("a motion from a singular point does not say what its series are")
    enclosure_rates(shown, table)
    data = _motion(table, shown)[1]
    atom = {number: table.name(_names[number]) for number in (*path.series, path.clock)}
    series = [[atom[n], _data(table.formula(of))] for n, of in path.series.items()]
    errors = [
        [atom[n], path.orders[n], str(low), str(high)] for n, (low, high) in path.boxes.items()
    ]
    remainders = [[atom[n], table.name(_names[m])] for n, m in path.remainders.items()]
    return {
        **data,
        "clock": atom[path.clock],
        "until": str(path.until),
        "series": sorted(series),
        "errors": sorted(errors),
        "remainders": sorted(remainders),
    }


def _write_comes_back(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    if shown.back is None:
        raise NotWritten("a motion that goes round does not say what shows that it is back")
    # That one is written first, so that this one can name it by its number.
    return {"back": book.number(shown.back), **_motion(table, shown)[1]}


def _write_handover(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Name the two motions, and where each of their atoms is among those of this statement."""
    links = []
    for part in shown.parts:
        number = book.number(part)  # Written first, so that this one can name it by its number.
        other = book.tables[number]
        into = [
            table.name(made) if atom.kind == "unknown" and isinstance(made, _Name) else None
            for atom, made in zip(other.atoms, other.made_of, strict=True)
        ]
        links.append({"statement": number, "into": into})
    return {"links": links}


def _write_tells(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    method = shown.method
    assert isinstance(method, Method)
    rates, data = _motion(table, shown)
    moving = frozenset(shown.rates or {})

    def writer(known: Sequence[Claim]) -> _Writer:
        # No motion is at hand where a method works out its numbers, so it has no rates to lean on.
        return _Writer(book, table, _one_of(known), moving)

    def pairs(values: Mapping[int, Unknown]) -> list[Any]:
        return [[table.name(_names[n]), _data(table.formula(one))] for n, one in values.items()]

    def values(known: Sequence[Claim], formulas: Iterable[Unknown]) -> list[Step]:
        """That each of these formulas has a value."""
        one = writer(known)
        one.let_exist({atom for of in formulas for atom in _atoms_in(table.formula(of))}, known)
        return one.steps

    def put_in(
        known: Sequence[Claim],
        of: Unknown,
        to: Mapping[int, Unknown],
        proof: Proof,
        whole: Sequence[Claim] | None = None,
    ) -> dict[str, Any]:
        """A proof about a formula, once each number is what a step makes it.

        Only what is in `whole`, if it is given, may be taken for true without its value shown.
        """
        one = writer(known if whole is None else whole)
        into = one.into(table, [table.formula(of)], to, proof.given, motion=True)
        needed = {atom for new in to.values() for atom in _atoms_in(table.formula(new))}
        needed |= _atoms_in(table.formula(proof.claim.of))
        return {"into": into, "steps": one.end(proof, needed)}

    def went(node: Went, word: str) -> dict[str, Any]:
        """A step that makes new numbers: that they have a value, what it keeps, and the count."""
        assert method.count is not None
        count, _ = method.count
        known = node.known
        kept = zip(method.keeps, node.keeps, strict=True)
        return {
            word: pairs(node.after),
            "value": values(known, node.after.values()),
            "keeps": [put_in(known, claim.of, node.after, proof) for claim, proof in kept],
            "count": writer(known).end(node.count),
            "falls": put_in(known, count, node.after, node.falls),
        }

    def stepped(link: Stepped) -> dict[str, Any]:
        """A theorem that a step which moves on cites, put in here."""
        number = book.number(link.shown)
        there, other, one = book.tables[number], link.shown, writer(link.known)
        claims = (*other.given, *other.start, *other.throughout, *other.always, *other.goal)
        needed = [there.formula(claim.of) for claim in claims]
        needed += [there.formula(rate) for rate in (other.rates or {}).values()]
        needed += [_alone(there.name(_names[n])) for n in (*(other.rates or {}), *other.fixed)]
        if other.stretch is not None:
            needed.append(there.formula(other.stretch.until))
        given = [one.proof(proof) for proof in link.given]
        start = [one.proof(proof) for proof in link.start]
        bounds = one.bounds(there, {})
        # The rates there have a value along this motion, which obeys its own rates.
        moves = {atom for rate in rates.values() for atom in _atoms_in(rate)}
        fits = _Writer(book, table, _one_of(link.facts), moving, moves)
        into = fits.into(there, needed, link.by, link.facts)
        for rate in (other.rates or {}).values():
            here = table.formula(_replaced(rate, link.by, True))
            fits.let_exist(_atoms_in(here), link.facts)
        # What does not move there is made of the numbers here, which have a value by themselves.
        for n, value in link.by.items():
            if n not in (other.rates or {}):
                one.let_exist(_atoms_in(table.formula(value)), link.known)
        return {
            "statement": number,
            "into": into,
            "given": given,
            "bounds": bounds,
            "start": start,
            "steps": one.steps,
            "fits": fits.steps,
        }

    def moved(node: MovedOn) -> dict[str, Any]:
        """A step that follows the motion: as `go_on`, with the two theorems and the new place."""
        step = node.went
        found = went(step, "move_on")
        found["by"] = _data(table.formula(node.by))
        found["clock"] = table.name(_names[node.clock])
        found["stays"] = stepped(node.stays)
        found["arrives"] = stepped(node.arrives)
        found["place"] = [
            put_in(node.then, claim.of, step.after, proof)
            for claim, proof in zip(method.place, step.place, strict=True)
        ]
        found["so_far"] = [
            [
                put_in(node.before, claim.of, step.after, old),
                put_in(node.during, claim.of, step.after, new),
            ]
            for claim, (old, new) in zip(method.so_far, node.so_far, strict=True)
        ]
        return found

    def place(node: Place) -> dict[str, Any]:
        if isinstance(node, MovedOn):
            return moved(node)
        known = node.known
        if isinstance(node, Asked):
            return {
                "ask": table.claim(node.claim),
                "value": values(known, [node.claim.of]),
                "yes": place(node.yes),
                "no": place(node.no),
            }
        if isinstance(node, Went):
            found = went(node, "go_on")
            if method.place or method.so_far:
                found["place"] = [
                    put_in(node.place_known, claim.of, node.after, proof)
                    for claim, proof in zip(method.place, node.place, strict=True)
                ]
                found["so_far"] = [
                    put_in(node.so_far_known, claim.of, node.after, proof)
                    for claim, proof in zip(method.so_far, node.so_far, strict=True)
                ]
            return found
        if isinstance(node, WentBy):
            number = book.number(node.shown)
            there, one = book.tables[number], writer(known)
            given = [one.proof(proof) for proof in node.given]
            needed = [there.formula(claim.of) for claim in node.shown.given]
            needed += [
                *(there.formula(of) for p in node.shown.everywhere for of in p.formulas()),
                *(_alone(there.name(point)) for p in node.shown.everywhere for point in p.at),
            ]
            return {
                "statement": number,
                "into": one.into(there, needed, {}, known, motion=True),
                "given": given,
                "bounds": one.bounds(there, {}),
                "steps": one.steps,
            }
        assert isinstance(node, Answered)
        return _answered(book, table, moving, node, "say")

    first = zip(method.keeps, method.first, strict=True)
    count = None
    if method.count is not None:
        count = [_data(table.formula(one)) for one in method.count]
    told: dict[str, Any] = {
        "starts": pairs(method.begins),
        "value": values(shown.given, method.begins.values()),
        "keeps": [table.claim(claim) for claim in method.keeps],
        "first": [put_in(shown.given, claim.of, method.begins, proof) for claim, proof in first],
        "count": count,
        "sure": [] if method.sure is None else writer(shown.given).end(method.sure),
        "tree": place(method.tree),
    }
    if method.place or method.so_far or method.tau is not None:
        told["place"] = [table.claim(claim) for claim in method.place]
        told["so_far"] = [table.claim(claim) for claim in method.so_far]
        told["tau"] = None if method.tau is None else table.name(_names[method.tau])
        told["placed"] = [
            # The start gives nothing a value: what is in it is shown to have one from `given`.
            put_in(method.placed_known, claim.of, method.begins, proof, shown.given)
            for claim, proof in zip([*method.place, *method.so_far], method.placed, strict=True)
        ]
    return {**data, "endings": _endings(table, shown.endings), "method": told}


def _answered(
    book: Book, table: _Table, moving: frozenset[int], node: Answered, word: str
) -> dict[str, Any]:
    """An answer of a method, or a way of `goes` (`word` "way"), with the joined for each part."""
    one = _Writer(book, table, _one_of(node.known), moving)
    parts = []
    for part in node.parts:
        joined = _write_joined(book, table, part)
        limits = [
            [table.name(_names[n]), _data(table.formula(of))] for n, of in part.limits.items()
        ]
        proof = {name: joined[name] for name in ("at_once", "links", "proofs")}
        parts.append({**proof, "limits": limits})
    if node.later:
        # What each part says from the start on, shown of the moments before from `so_far`.
        known = _one_of(node.before_known)
        for proof, steps in zip(parts, node.before, strict=True):
            if steps:
                proof["before"] = [_Writer(book, table, known, moving).end(one) for one in steps]
    less = [claim.of for claim in node.named]
    pairs = [[table.name(_names[n]), _data(table.formula(of))] for n, of in node.some.items()]
    formulas = [*node.some.values(), *less]
    one.let_exist({atom for of in formulas for atom in _atoms_in(table.formula(of))}, node.known)
    return {
        word: node.which,
        "some": [[*pair, _data(table.formula(of))] for pair, of in zip(pairs, less, strict=True)],
        "value": one.steps,
        "says": parts,
        **({"later": True} if node.later else {}),
    }


def _write_goes(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """What a motion does for the rest of its life, and how that is shown: see `goes.py`."""
    data = _stated(table, shown)
    moving = frozenset(shown.rates or {})
    record = shown.method
    if isinstance(record, Answered):
        return {**data, "by": _answered(book, table, moving, record, "way")}
    assert isinstance(record, SplitFixed | Split)
    sides = [book.number(side) for side in record.sides]
    claim = record.claim
    value: list[Step] = []
    if isinstance(record, SplitFixed):
        one = _Writer(book, table, _one_of(record.known), frozenset())
        one.let_exist(_atoms_in(table.formula(claim.of)), record.known)
        by: dict[str, Any] = {"either_fixed": table.claim(claim), "value": one.steps}
        return {**data, "by": {**by, "sides": sides}}
    formula = table.formula(claim.of)
    if not all(table.atoms[atom].kind == "unknown" for atom in _atoms_in(formula)):
        rates, _ = _motion(table, shown)
        moves = {atom for rate in rates.values() for atom in _atoms_in(rate)}
        one = _Writer(book, table, _one_of(record.known), moving, moves)
        one.let_exist(_atoms_in(formula), record.known)
        value = one.steps

    def name(number: int | None) -> int | None:
        return None if number is None else table.name(_names[number])

    return {
        **data,
        "by": {
            "either": table.claim(claim),
            "form": record.form,
            "number": name(record.number),
            "clock": name(record.clock),
            "after": name(record.after),
            "value": value,
            "sides": sides,
        },
    }


def _endings(table: _Table, endings: Iterable[Any], named: bool = True) -> list[dict[str, Any]]:
    """The answers that a method may give, or what `goes` assumes, as `json` can write them."""
    return [
        {
            **({"name": one.name} if named else {}),
            "some": [table.name(_names[n]) for n in one.some],
            "says": [_part_of(table, part) for part in one.parts],
        }
        for one in endings
    ]


def _part_of(table: _Table, part: Any) -> dict[str, Any]:
    """One thing that an ending says. With `by`, its goal ends with the claim that the clock is not
    past the deadline, as that of the joined that shows it does; and the clock and deadline are
    written, and so are the comparison of `first`, `so` and `when` where it has them, and `sure`,
    by which the moment is assumed to come."""
    goal = [table.claim(claim) for claim in part.once]
    moment: dict[str, Any] = {}
    if part.by is not None:
        clock, late = part.by
        goal.append(table.claim(Claim(late - clock, ">=")))
        moment["by"] = [_data(table.formula(clock)), _data(table.formula(late))]
    if part.first is not None:
        moment["first"] = [part.first.kind, _data(table.formula(part.first.of))]
    if part.moments:
        # Moments one after another (ADR 130): what is so at each is in its moment.
        moment["moments"] = [_moment_data(table, one) for one in part.moments]
    if part.so:
        # Together, and only when there are some, so that a part has one form in a file.
        moment["so"] = [table.claim(claim) for claim in part.so]
        moment["when"] = [table.claim(claim) for claim in part.when]
    if part.sure:
        moment["sure"] = True
    return {
        "each": [table.name(_names[n]) for n in part.for_each],
        "goal": goal,
        "always": [table.claim(claim) for claim in part.always],
        **moment,
    }


def _stated(table: _Table, shown: Shown) -> dict[str, Any]:
    """What a statement that is open says beside its claims: its motion and its endings, if any.

    It has no proof. Only "numbers", "tells", "goes" and "whether" can be stated (`stated`).
    """
    if shown.rule in ("numbers", "whether"):
        return {}
    _, data = _motion(table, shown)
    if shown.rule == "goes":
        exact = {"exact": True} if shown.exact else {}
        assumed = {"assuming": _endings(table, shown.assuming, False)} if shown.assuming else {}
        return {**data, "ways": _endings(table, shown.endings), **assumed, **exact}
    assert shown.rule == "tells", shown.rule
    return {**data, "endings": _endings(table, shown.endings)}


def _placed_in(method: dict[str, Any]) -> list[Any]:
    """Every proof in a method that puts formulas in for its own unknowns."""
    found, waiting = [*method["first"], *method.get("placed", [])], [method["tree"]]
    while waiting:
        node = waiting.pop()
        if "ask" in node:
            waiting += [node["yes"], node["no"]]
        elif "go_on" in node or "move_on" in node:
            found += [*node["keeps"], node["falls"], *node.get("place", [])]
            for one in node.get("so_far", []):
                found += one if "move_on" in node else [one]
    return found
