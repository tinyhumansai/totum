"""What holds at every point: premises about fields, an example that meets them, and instances.

A statement about a motion may take for true that a claim about its fields holds at every point
of some set (ADR 113): `F(y)^2 <= eps^2` at every y. `_read_premises` reads them, and
`_check_premises` asks that they mean something and can be met: each is a polynomial in unknowns,
whole numbers and jets, with e to a power of fixed numbers in its claims (ADR 123), it has a value
wherever it holds, its points are any numbers that nothing else speaks of, and one polynomial for
each field meets all of them, which a proof for each claim shows. `_instance` is a premise at a
point, with formulas put in for its points all at once, which the steps `at_point` and
`differentiated` of `steps.py` take for true, is in `points.py`.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Container, Sequence
from dataclasses import dataclass

from .atoms import _KINDS_READ, _UNKNOWN_KIND, Atom, _atoms_in
from .bounded_partials import _example_goals
from .bounds_shape import _holds_a_bound
from .claimed_values import _ask_valued_shape, _valued
from .core import _KINDS, _PREMISES_IN, _PREMISES_REFUSED, Claim, Json, Polynomial, _ask, _only
from .formulas import _change, _reachable, _unknowns_and_wholes
from .points import _premise_formulas
from .polynomials import _number, _polynomial, _put_atoms, _weight
from .statements import Premise, Statement
from .steps import Run
from .witnesses import _allow, _shows
from .words import _chain_of, _moment_of
from .work import _TERM, _keeping, _Kept, _spend


def _read_premises(data: Json, atoms: Sequence[Atom]) -> list[Premise]:
    """Read `everywhere`: for each premise its points, where it holds, and what holds there."""
    _ask(isinstance(data, list), "what holds at every point is not a list")
    n = len(atoms)

    def claims(found: Json) -> tuple[Claim, ...]:
        _ask(isinstance(found, list), "a premise has no list of claims")
        read = tuple((kind, _polynomial(of, n)) for kind, of in found)
        _ask(all(kind in _KINDS for kind, _ in read), "a claim is of no known kind")
        return read

    premises = []
    for one in data:
        _only(one, ("at", "where", "claims"), "a premise has a field that is not read")
        _ask(isinstance(one, dict) and isinstance(one.get("at"), list), "a premise has no points")
        at = tuple(one["at"])
        _ask(
            bool(at) and all(type(p) is int and 0 <= p < n for p in at),
            "a premise is at no such point",
        )
        premises.append(Premise(at, claims(one.get("where", [])), claims(one.get("claims"))))
    return premises


def _read_examples(data: Json, atoms: Sequence[Atom]) -> dict[str, Polynomial]:
    """Read one polynomial for each field, by the name of the field."""
    _ask(isinstance(data, list), "the examples are not a list")
    examples: dict[str, Polynomial] = {}
    for pair in data:
        _ask(isinstance(pair, list) and len(pair) == 2, "an example names a field and a polynomial")
        name, of = pair
        _ask(type(name) is str and name not in examples, "an example names a field twice")
        examples[name] = _polynomial(of, len(atoms))
    return examples


def _check_premises(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    open_ones: Container[int] = (),
    taken: Sequence[Claim] | None = None,
    about: Callable[[Json, Sequence[Claim]], Run] | None = None,
    witnessed: Container[str] = (),
    *,
    stated: bool = False,
    of_the_lists: Container[int] = (),
) -> None:
    """What holds at every point means something, is about what never changes, and can be met.

    1. Each premise is a polynomial in unknowns, whole numbers and jets, which have a value at
       every point, and its claims may have e to a power and logs of fixed numbers alone
       (`_ask_shape`). Each has a value wherever its `where` holds, by a proof for each premise
       (`_check_defined`). So "at every point of `where`" says nothing of where it has a value.
    2. Its points are distinct unknowns without a bound, and in no other part of the statement, nor
       in another premise. So it says something of every number, and nothing else of them.
    3. Each other unknown and whole number in it is fixed, so it is one number for all of the
       motion: not a number of a way or of what "goes" assumes, which is another for each motion.
       Around a claim about numbers it is steady (`_steady`, ADR 150): one number of the claim,
       not a coordinate, nor a name that an atom binds.
    4. An example gives each field of the statement a polynomial in the field's coordinates and in
       what is fixed. With its jets put in, worked out here, each claim of each premise is shown
       for every point at which its `where` is, and with what is given: so there are fields that
       meet all premises, at each start that meets what is given. A premise that no field meets,
       as `F(y)^2 + 1 <= 0`, would else make any claim follow. What is given is about no field,
       as the example says nothing of a value that is given.

    `open_ones` are the places of premises that are claimed in a statement of "same_for_all" (ADR
    121): in a shown one each is shown with the witness put in, from what is given of the lists
    alone, and in an open one it is what is still to be shown. They have no example proofs here,
    and `about` runs the proof that each has a value, from what is given of the lists alone. All
    else is asked of them. `taken` is what is given that the example proofs and the proofs of a
    value may take for true, if not all of it: in "same_for_all" it leaves out the formulas of the
    numbers (ADR 122), so that a stated goal and its proof pass one check.
    `witnessed` are the fields whose example is the witness of a chosen field, which
    `_check_field_choice` asked to be of its shape.

    With `stated`, the statement is the one inside a stated `same_for_all`: then what `open_ones`
    claims may hold numbers that a motion defines, whose value is claimed (ADR 156,
    `claimed_values`). Each such premise's place is noted in `s.valued`, with those atoms, which
    `_check_defined` does not ask a value of, and which the words say have one.

    `of_the_lists` are the places of the premises of the lists of a stated `same_for_all` whose
    lists hold fields (ADR 157): they print before the line of what is chosen, so `about` runs
    their example proofs and the proofs of their value, from what is given of the lists alone and
    their `where`, and not from `taken`.
    """
    _ask(s.rule in _PREMISES_IN, _PREMISES_REFUSED)
    atoms = s.atoms
    steady = _steady(s)
    said = [*s.rates.values(), *s.limits.values()]
    said += [of for _, of in [*s.given, *s.always, *s.start, *s.throughout, *s.goal]]
    # The events are read by the rule, after this, so they are read here from the file.
    events = data.get("events", [])
    for event in events if isinstance(events, list) else []:
        _ask(isinstance(event, dict), "an event is not written as its fields")
        for word in ("steps", "when"):
            pairs = event.get(word, [])
            _ask(isinstance(pairs, list), "an event is not written as its fields")
            for pair in pairs:
                _ask(
                    isinstance(pair, list) and len(pair) == 2,
                    "an event is not written as its fields",
                )
                said.append(_polynomial(pair[1], len(atoms)))
        # The guards of an event that chooses, and what each case makes (ADR 142).
        choose = event.get("choose", {})
        _ask(isinstance(choose, dict), "an event is not written as its fields")
        for pair in choose.get("guards", []) if isinstance(choose.get("guards"), list) else []:
            _ask(isinstance(pair, list) and len(pair) == 2, "an event is not written as its fields")
            said.append(_polynomial(pair[1], len(atoms)))
        for pair in choose.get("steps", []) if isinstance(choose.get("steps"), list) else []:
            _ask(
                isinstance(pair, list) and len(pair) == 2 and isinstance(pair[1], list),
                "an event is not written as its fields",
            )
            said += [_polynomial(of, len(atoms)) for of in pair[1]]
        # The level of an event that has to happen, which the rule reads as `must` (ADR 117).
        if "first" in event:
            said.append(_polynomial(event["first"], len(atoms)))
    # So is the `when` of `so` (ADR 117): a point of a premise is not one of its unknowns either.
    when = data.get("when", [])
    _ask(isinstance(when, list), "`when` is a list of claims")
    for pair in when:
        _ask(isinstance(pair, list) and len(pair) == 2, "a claim is of no known kind")
        said.append(_polynomial(pair[1], len(atoms)))
    said += [of for one in s.endings for part in one.says for _, of in [*part.goal, *part.always]]
    said += [of for one in s.endings for part in one.says for _, of in [*part.so, *part.when]]
    # And what "goes" assumes of each motion (ADR 122): a point of a premise is not one of its
    # unknowns either. An assumption says no moment, as `_read_assumed` asks.
    said += [of for one in s.assumed for part in one.says for _, of in [*part.goal, *part.always]]
    # And the moments: of "joined" by a deadline or at the first moment (ADR 109), and of the
    # parts of an ending that say one.
    said += [*(s.by or ()), *([s.first[1]] if s.first is not None else [])]
    said += [of for one in s.endings for part in one.says for of in _moment_of(part)]
    # And moments one after another, of a "joined" and of parts (ADR 130).
    said += [of for one in s.endings for part in one.says for of in _chain_of(part.moments)]
    said += _chain_of(s.moments)
    elsewhere = _reachable(atoms, *said) | s.rates.keys() | s.fixed
    elsewhere |= {
        n for one in [*s.endings, *s.assumed] for part in one.says for n in (*one.some, *part.each)
    }
    points: set[int] = set()
    for place, premise in enumerate(s.everywhere):
        _ask(bool(premise.claims), "a premise says nothing")
        _ask(len(set(premise.at)) == len(premise.at), "a premise has one point twice")
        for point in premise.at:
            atom = atoms[point]
            _ask(
                atom.kind == "unknown"
                and atom.above is None
                and atom.below is None
                and atom.range is None,
                "a point of a premise is an unknown that may be any number",
            )
            # Around a claim about numbers, the words would bind it twice: "at every point t" and
            # "... dt" (ADR 150). A motion takes it as before.
            _ask(point not in steady.binders, _POINT_IS_BOUND)
            # Nor a name that a motion that defines numbers binds: "motion top of (y1, v1)" and
            # "at every point y1" (review C1). One that holds a field is refused as it is read.
            _ask(point not in steady.own, _POINT_OF_A_DEFINITION)
            _ask(
                point not in elsewhere and point not in points,
                "a point of a premise is in no other part of the statement",
            )
        points |= set(premise.at)
        _ask_shape(s, premise, steady, place if stated and place in open_ones else None)
    _ask(
        all(atoms[n].jet is None for n in _reachable(atoms, *(of for _, of in s.given))),
        "with a premise at every point, what is given is about no field: say it in a premise",
    )
    given = s.given if taken is None else taken
    _check_defined(s, data, before, open_ones, about, given, of_the_lists)
    _check_examples(
        s, data, before, points, open_ones, given, witnessed, steady.numbers, of_the_lists, about
    )


_AT_A_COORDINATE = (
    "a premise at every point around a claim about numbers names no coordinate of a field but at "
    "its points: name it apart"
)
"""Why a premise around a claim about numbers names a coordinate of a field only at its points
(ADR 150): the example is a polynomial in the coordinates and in the steady numbers, and the
coordinate would be both."""


_NAMES_A_BINDER = (
    "a premise at every point names a number that the claim binds, or that changes inside an "
    "integral: name it apart"
)
"""Why a premise around a claim about numbers names no number that an atom of the claim binds or
changes (ADR 150): outside that atom the name means no one number. That keeps the words clear;
that a premise is not read where one of its numbers runs is `points._premise`."""


_NEVER_CHANGES = "a premise at every point is about what never changes"


_POINT_IS_BOUND = (
    "a point of a premise is no name that the claim binds, as the variable of an integral: name it "
    "apart"
)
"""Why a point of a premise around a claim about numbers is no name that an atom binds (ADR 150):
the words would say "at every point t" and bind t again inside the integral."""


_POINT_OF_A_DEFINITION = (
    "a point of a premise is no unknown or argument of a motion that defines numbers: name it apart"
)
"""Why a point of a premise around a claim about numbers is no unknown or argument of a motion that
defines numbers (ADR 150): its words bind each, "motion top of (y1, v1)" and "low.m of (u2, t2) is
the greatest number that z is not below", and "at every point y1" would bind it again. A motion
takes it as before."""


@dataclass(frozen=True)
class _Steady:
    """The numbers that a premise may name beside its points: each is one number of the statement.

    For a motion they are its `fixed` numbers, and nothing else is asked. For a claim about
    numbers (ADR 150) they are worked out from the atoms and the premises alone, with the
    coordinates of the fields and the names that an atom binds kept apart, so that a premise that
    names one of those is refused in its own words. `own`, the unknowns and arguments of each
    motion that defines numbers, is kept apart too, for the points.
    """

    numbers: set[int]
    coordinates: frozenset[int] = frozenset()
    binders: frozenset[int] = frozenset()
    own: frozenset[int] = frozenset()


def _steady(s: Statement) -> _Steady:
    """What a premise of `s` may name beside its points: what is one number for all of `s`.

    For a motion, `s.fixed`. For a claim about numbers, which has no `fixed` (`_check_numbers`
    refuses one, after this, so none may widen this set first), every unknown and whole number
    but (a) the points of each premise, (b) each coordinate of each field, (c) each unknown and
    argument of each motion that defines numbers, and (d, e) each name that an atom binds or
    changes (`_binders`): the slots of a bound on partial derivatives, the parameter of an
    integral, and what changes along one by parts with the rate of each. Each of those is bound
    in its own atom, or quantified by the premise, and so is no one number of the claim. It
    spends 10 for each atom, before the walk, and only for a claim about numbers.
    """
    if s.rule != "numbers":
        return _Steady(s.fixed)
    atoms = s.atoms
    _spend(_TERM * len(atoms))
    points = {n for premise in s.everywhere for n in premise.at}
    coordinates = frozenset(
        axis for one in atoms if one.jet is not None for axis, _ in one.jet.coordinates
    )
    own = frozenset(x for d in s.follows for x in (*d.unknowns, *d.arguments))
    binders = frozenset(n for one in atoms for n in _binders(one))
    plain = {n for n, one in enumerate(atoms) if one.kind in ("unknown", "whole")}
    return _Steady(plain - points - coordinates - own - binders, coordinates, binders, own)


def _binders(one: Atom) -> set[int]:
    """The names that one atom binds or changes, inside it alone.

    An integral, closed or open, binds its parameter `by`. One by parts also changes the unknowns
    of its `rates` along it, and the rate of each is one other unknown, which is any continuous
    function there (`atom_reader._check_motion`), and so bound too: as `frees._Frees._made` counts
    them. A plain integral's other rates are zero, of fixed names. A bound on partial
    derivatives binds its slots (ADR 147). Each other kind that `atom_reader` reads binds nothing,
    and a kind that is not known here is refused, as ADR 147 asks of each walk over kinds.
    """
    if one.kind in ("integral", "open"):
        assert one.by is not None
        if one.kind == "open" or one.against is not None:
            drivers = {n for rate in one.rates.values() for n in _atoms_in(rate)}
            return {one.by, *one.rates, *drivers}
        return {one.by}
    if one.kind == "partials":
        assert one.bound is not None
        return set(one.bound.slots)
    _ask(one.kind in _KINDS_READ, _UNKNOWN_KIND)
    return set()


def _ask_steady(named: set[int], steady: _Steady) -> None:
    """The numbers that a premise names beside its points are steady, or it is refused: for a
    claim about numbers first in the words for a coordinate, and for a name that is bound."""
    _ask(not named & steady.coordinates, _AT_A_COORDINATE)
    _ask(not named & steady.binders, _NAMES_A_BINDER)
    _ask(named <= steady.numbers, _NEVER_CHANGES)


_CONSTANT = ("unknown", "whole", "exp", "log")
"""What e to a power, or a log, in a premise may be made of, all the way down (ADR 123)."""


def _ask_shape(s: Statement, premise: Premise, steady: _Steady, claimed: int | None = None) -> None:
    """1 and 3 of `_check_premises`, for one premise.

    `where` is a polynomial in unknowns, whole numbers and jets. A claim may also have e to a
    power, and logs, made of fixed unknowns, fixed whole numbers and exact numbers alone, as
    `exp(2 N log(p))` for p^(2N) (ADR 123). Such a constant reads no point and no field, so it is
    one number at every point and every moment, and at a point it is rightly left as it is
    (`_instance`). One that reached a point would be left as it is too, and so stand for one free
    number at every instance: `F(y) <= exp(y)` and `exp(y) - e <= F(y)` at two points would give
    `F(x1) - F(x2) <= e`. So what it reaches is asked to be in `fixed`, with the points of the
    premise counted, and a jet under it is refused: no formula is put in for one there. For a
    claim about numbers, `steady` stands for `fixed` (`_steady`).

    `claimed` is the place of a premise that a stated `same_for_all` claims, or `None`. Its claims
    may also hold numbers that a motion defines, in the shape that `_ask_valued_shape` asks, whose
    value is claimed (ADR 156): they and the jets at them are noted in `s.valued`.
    """
    atoms = s.atoms
    inside = _reachable(atoms, *_premise_formulas(premise))
    _ask(
        all(
            atoms[n].kind in ("unknown", "whole") or atoms[n].jet is not None
            for n in _reachable(atoms, *(of for _, of in premise.where))
        ),
        "where a premise holds is a polynomial in unknowns, whole numbers and fields",
    )
    for n in inside:
        if atoms[n].kind not in ("exp", "log"):
            continue
        under = _reachable(atoms, atoms[n].of)
        _ask(
            all(atoms[m].jet is None for m in under),
            "a premise with e to a power or a log of a field is not taken yet",
        )
        _ask(
            all(atoms[m].kind in _CONSTANT for m in under),
            "e to a power or a log in a premise is of fixed numbers alone, so far: not of a root, "
            "a division, a wave or another function",
        )
        fixed = {m for m in under if atoms[m].kind in ("unknown", "whole")}
        _ask(not fixed & set(premise.at), "a premise with a power of a point is not taken yet")
        _ask_steady(fixed, steady)
    # In what a stated `same_for_all` claims, numbers that a motion defines (ADR 156). Only there
    # is this looked for, so a premise without them spends what it spent before.
    numbers, jets = _valued(atoms, inside) if claimed is not None else ([], [])
    if numbers:
        assert claimed is not None
        _ask_valued_shape(atoms, inside, [*numbers, *jets])
        s.valued[claimed] = tuple(sorted({*numbers, *jets}))
    held = set(numbers)
    # A bound on partial derivatives of polynomials in jets is taken too: its members are read
    # here as any formula of the premise, and its template by `bounded_partials`, with its slots
    # in the place of the points (ADR 147, review R2-6).
    _ask(
        all(
            atoms[n].kind in _CONSTANT
            or atoms[n].jet is not None
            or atoms[n].kind == "partials"
            or n in held
            for n in inside
        ),
        "a premise at every point is a polynomial in unknowns, whole numbers and fields, with e "
        "to a power or a log of fixed numbers alone",
    )
    others = {n for n in inside if atoms[n].kind in ("unknown", "whole")} - set(premise.at)
    _ask_steady(others, steady)
    # A limit is a number only once a link has shown that there is one, and nothing that is
    # taken for true of it before may be used (`_check_joined`).
    _ask(not others & s.limits.keys(), "a premise at every point is not about a limit")


def _check_defined(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    open_ones: Container[int],
    about: Callable[[Json, Sequence[Claim]], Run] | None,
    taken: Sequence[Claim],
    of_the_lists: Container[int] = (),
) -> None:
    """2 of `_check_premises`: each premise has a value wherever it is said to hold.

    `everywhere_defined` has a proof for each premise, in order, the witnesses and the claimed
    ones too. It is a proof with the points as free numbers and the jets as they are, with no
    example put in, and with no other premise at hand: it may take for true `taken` of what is
    given, as the example proofs do (ADR 122), and the premise's `where`, and nothing else, and
    nothing moves. For a premise that is claimed of what `same_for_all` chooses, `about` runs
    it, from what is given of the lists alone (ADR 121). It ends with every atom of each claim
    among those that have a value. So "at every point of `where`, the claim" means what it says,
    for every field: `F(y)^2 <= exp(2 N log(p))` with nothing given of p would else hold of no
    field at p <= 0, and say nothing there. In a premise that a stated `same_for_all` claims, the
    numbers that a motion defines and the jets at them, which `s.valued` notes, are left out, and
    nothing else: their value is claimed, and the words say so (ADR 156). A comparison with a
    number that has no value is not so, so a field at which one has none meets no such claim.
    """
    proofs = data.get("everywhere_defined")
    _ask(
        isinstance(proofs, list) and len(proofs) == len(s.everywhere),
        "each premise needs a proof that it has a value where it holds",
    )
    for place, (premise, steps) in enumerate(zip(s.everywhere, proofs, strict=True)):
        _ask(isinstance(steps, list), "a proof is a list of steps")
        if place in open_ones or place in of_the_lists:
            # A premise of the lists too (ADR 157): from what is given of the lists alone.
            assert about is not None
            run = about(steps, premise.where)
        else:
            run = Run(s.atoms, before)
            run.go(steps)
            _allow(run, [*taken, *premise.where])
            s.bounds |= run.bounds
        _ask("moving" not in {step[0] for step in steps}, "nothing moves here")
        run._waves_follow()
        claimed = set(s.valued.get(place, ()))
        _ask(
            {atom for _, of in premise.claims for atom in _atoms_in(of)} - claimed <= run.exist,
            "a premise at every point may have no value where it holds: show that each of its "
            "parts has one, from what is given and where it holds",
        )


def _check_examples(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    points: set[int],
    open_ones: Container[int],
    taken: Sequence[Claim],
    witnessed: Container[str] = (),
    steady: set[int] | None = None,
    of_the_lists: Container[int] = (),
    about: Callable[[Json, Sequence[Claim]], Run] | None = None,
) -> None:
    """4 of `_check_premises`: the example meets each premise, by a proof of each claim, from
    `taken` of what is given and the premise's `where`. Of a premise of the lists (ADR 157),
    `about` runs it, from what is given of the lists alone and the premise's `where`.

    `witnessed` are the fields whose example is the witness of a chosen field (ADR 121). `steady`
    is what an example may be a polynomial in beside the coordinates (`_steady`, worked out here
    if not given): `fixed` for a motion. That a coordinate is not fixed too is asked of a motion
    alone: for a claim about numbers no coordinate is steady."""
    atoms = s.atoms
    steady = _steady(s).numbers if steady is None else steady
    fields = {one.name: one.jet for one in atoms if one.jet is not None}
    _ask(s.examples.keys() == fields.keys(), "an example gives each field a polynomial")
    for name, of in s.examples.items():
        jet = fields[name]
        assert jet is not None
        coordinates = {axis for axis, _ in jet.coordinates}
        # A witness of a chosen field may have powers of exact numbers, which
        # `_check_field_choice` asked to be of that shape, and the example of it is the witness.
        powers = ("exp", "log") if name in witnessed else ()
        _ask(
            all(atoms[n].kind in ("unknown", "whole", *powers) for n in _reachable(atoms, of))
            and _unknowns_and_wholes(atoms, of) <= coordinates | (steady - points),
            "an example is a polynomial in the field's coordinates and in what never changes",
        )
        _ask(not coordinates & s.fixed, "a coordinate of a field with an example is not fixed too")
    with _keeping() as kept:
        values = _example_values(atoms, s.examples, kept)
        shown = data.get("examples_shown")
        _ask(
            isinstance(shown, list) and len(shown) == len(s.everywhere),
            "each premise needs proofs that the example meets it",
        )
        for place, (premise, proofs) in enumerate(zip(s.everywhere, shown, strict=True)):
            if place in open_ones:
                _ask(
                    proofs == [],
                    "what is claimed at every point has no proof that an example meets it: it "
                    "is shown with the witness put in, or it is open",
                )
                continue
            _ask(
                isinstance(proofs, list) and len(proofs) == len(premise.claims),
                "each claim of a premise needs a proof that the example meets it",
            )
            where = [(kind, _put_atoms(of, values, keep=True)) for kind, of in premise.where]
            for (kind, of), steps in zip(premise.claims, proofs, strict=True):
                if _holds_a_bound(atoms, of):
                    # A bound is met by each partial of the example in its range (ADR 147).
                    _ask(
                        isinstance(steps, dict)
                        and set(steps) == {"partials"}
                        and isinstance(steps["partials"], list),
                        "a bound on partial derivatives at every point needs a proof for each "
                        "partial derivative of the example in its range",
                    )
                    goals = _example_goals(atoms, of, values)
                    _ask(
                        len(steps["partials"]) == len(goals),
                        "each partial derivative of the example in the range of a bound needs "
                        "its proof, and B one more past the example's degree",
                    )
                    met = [
                        (">=", goal, one)
                        for goal, one in zip(goals, steps["partials"], strict=True)
                    ]
                else:
                    met = [(kind, _put_atoms(of, values, keep=True), steps)]
                for goal_kind, goal, one in met:
                    _ask(isinstance(one, list), "a proof is a list of steps")
                    if place in of_the_lists:
                        assert about is not None
                        run = about(one, where)
                        _ask("moving" not in {step[0] for step in one}, "nothing moves here")
                        _shows(run, goal_kind, goal)
                        continue
                    run = Run(s.atoms, before)
                    run.go(one)
                    _ask("moving" not in {step[0] for step in one}, "nothing moves here")
                    _allow(run, [*taken, *where])
                    _shows(run, goal_kind, goal)
                    s.bounds |= run.bounds


def _example_values(
    atoms: Sequence[Atom], examples: dict[str, Polynomial], kept: _Kept
) -> dict[int, Polynomial]:
    """Each jet of the statement, as the polynomial that it is for the example fields.

    The jet with an index is the example differentiated by each coordinate as often as its count,
    at the arguments of the jet. An argument may itself have a jet in it, which is worked out
    before, as an atom comes after what it is made of. Each is kept in `kept` by its weight, for
    as long as the caller holds them.
    """
    values: dict[int, Polynomial] = {}
    for number, one in enumerate(atoms):
        jet = one.jet
        if jet is None:
            continue
        found = examples[one.name]
        for (axis, _), count in zip(jet.coordinates, jet.index, strict=True):
            for _ in range(count):
                found = _change(atoms, found, {axis: _number(1)}, set())
        arguments = {
            axis: _put_atoms(argument, values, keep=True)
            for (axis, _), argument in zip(jet.coordinates, one.members, strict=True)
        }
        values[number] = _put_atoms(found, arguments, keep=True)
        kept.add(_weight(values[number]))
    return values
