"""A bound on every partial derivative of order a to b at once (ADR 147).

A statement may hold an atom of the kind "partials" (`atoms.Bound`): P, the largest size of the
partial derivatives d^alpha T(zeta) over each formula T of a template and each multi-index alpha
over some of its slots, a <= |alpha| <= b, with zeta the atom's `members`, a formula for each slot.
It is held only in a claim `B - P >= 0`, which is then the finite conjunction of |d^alpha T| <= B
over those alpha, and that each has a value. This module reads what such a statement may be, and
gives the two steps that read and show such a claim:

- `_check_bounds` asks, once a statement is read, where such atoms are, in what shape, of what
  templates, with fresh slots; `_ask_bounds_in_rule` refuses one anywhere in the atoms of a rule
  that takes none.
- `["partial", fact, k, alpha]` gives from a fact `B' - P >= 0` the conjunct at alpha of the k-th
  formula: `B' - D >= 0` and `B' + D >= 0`, with D worked out by `_change` and put in at the
  members by looking each atom up as it is written (`_at_members`). Nothing of D is read from the
  file. It gives nothing a value: it asks that the formula at the members, D, and what D is
  written with on the way, have one already (`_domain_at`, as `all_partials` asks).
- `["all_partials", P, B]` gives `B - P >= 0` once each conjunct is a fact; their count is spent
  first, worked out by the binomial in exact whole numbers.
- `_example_goals` lists what an example has to meet of such a claim in a premise (ADR 113).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterator, Sequence
from math import comb
from typing import TYPE_CHECKING

from .atom_reader import _parts
from .atoms import Atom, Bound, _at_least, _atoms_in
from .bounds_shape import _BOUND, _bound_split, _holds_a_bound
from .core import _FIELDS_IN_MOTION, Json, Polynomial, _ask
from .formulas import _change, _reachable, _unknowns
from .polynomials import _add, _atom, _number, _put_atoms
from .shapes import _Step, _waited
from .statements import Definition, Statement
from .words import _said
from .work import _TERM, _pass_work, _spend

if TYPE_CHECKING:
    from .steps import Run

_BOUNDS_IN = ("numbers", *_FIELDS_IN_MOTION)
"""The rules whose statements may hold a bound on partial derivatives: a claim of `show`, and
what holds at every point of a motion of these (ADR 113)."""

_NOT_IN_RULE = (
    "a bound on partial derivatives is only for a claim about numbers that `show` makes, and for "
    "what holds at every point of a motion of " + ", ".join(_FIELDS_IN_MOTION) + ", so far"
)

_NOT_HERE = (
    "a bound on partial derivatives is only in a claim of show, or in a claim of what holds at "
    "every point, so far"
)

_SHAPE = "a bound on partial derivatives is claimed as B - partials(...) >= 0, with B free of it"

_INSIDE = "a bound on partial derivatives is in no atom: it is a claim's alone"

_FRESH = (
    "the slots of a bound on partial derivatives are unknowns of it alone, in no other part of "
    "the statement, with no bound of their own"
)

_ITS_SLOTS = "the formulas of a bound on partial derivatives are made of its slots alone"

_KINDS_IN = (
    *("unknown", "pi", "sin", "cos", "exp", "log", "inverse", "root", "atan", "erf_integral"),
    *("jet", "follow"),
)
"""What the template of a bound in a claim of show may be made of (ADR 147, class C): each is
smooth where it has a value, a root where what it is of is above zero, a jet within its field's
order, and a number that a motion defines through order 1."""

_NOT_ITS_KIND = (
    "a bound on partial derivatives is of sums, products, roots, one over, waves, e, logs, atan, "
    "erf, fields and numbers that a motion defines, of its slots"
)

_AT_EVERY_POINT = (
    "a bound on partial derivatives at every point is of a polynomial in its slots and in jets of "
    "fields at polynomials of its slots, so far"
)

_NEEDS = (
    "a partial derivative of a bound is made of what may have no value at its members: show "
    "first that each atom of the formula there, and each one over a root or a log, e to a power "
    "and derivative of a number that a motion defines in its partial, has one"
)

_HELD = (
    "a bound on partial derivatives is of a number of a motion that holds no number of another "
    "motion and no field, so far"
)
"""A definition whose rates hold another's numbers (ADR 145) or a field (ADR 146) has a derivative
in an argument that its own rules check, but no argument yet says what the partials of such a
number are as a bound reads them: no text needs it, and the steps `partial` and `all_partials` were
argued for a definition of `_OWN` alone. Of order 1 alone: of order K >= 2 ADR 151's rule says
it."""

_NO_EXTREME = (
    "a bound on partial derivatives is of no least or greatest over a window: it need not be "
    "differentiable, nor continuous"
)

_ONE_ORDER = (
    "a number that a motion defines has derivatives through order 1, so far: a bound on its "
    "partial derivatives is of order 1 at most"
)
"""Of a motion of order 1. Of a motion of order K (ADR 149), a bound is of order K at most."""

_OF_THE_MOTION = (
    "a bound on partial derivatives of order 2 or more is of a number of the motion itself, and "
    "not of one of its derivatives in an argument, so far"
)

_ITSELF = (
    "a bound on partial derivatives is of a number that a motion defines itself, and not of a "
    "derivative of it, so far"
)


def _ask_bounds_in_rule(atoms: Sequence[Atom], about: str, rule: str) -> None:
    """No bound on partial derivatives is anywhere in the atoms of a rule that takes none.

    `about` is the rule that the atoms fit (that of the statement inside `same_for_all`), and
    `rule` the statement's own. So every walk over the whole list of atoms of any other rule
    meets none, whatever part it reads (review R2-1)."""
    if any(atom.kind == _BOUND for atom in atoms):
        _ask(about in _BOUNDS_IN and rule != "whether", _NOT_IN_RULE)


def _check_bounds(s: Statement) -> None:
    """Where each bound on partial derivatives of a statement is, its shape and its template.

    1. No atom holds one: it is in claims alone, as a whole atom of a formula.
    2. It is only in a claim of `show` (`always` of "numbers"), or of what holds at every point of
       a motion, and there only as `B - P >= 0`, with B free of any.
    3. Its slots are unknowns of it alone: in no other part of the statement, no point, nothing
       fixed and nothing that moves, no unknown of a definition, with no bound, in no bound's
       members, and in no other template unless the templates are one. The template's unknowns are
       its slots.
    4. Of what its template is made. In a claim of `show` (class C): sums, products, roots, one
       over, waves, e, logs, atan, erf, jets and numbers that a motion defines, with each jet at
       an argument that holds a slot of `of` within its field's order by b more, and such a number
       only itself, of order b <= 1, of a definition that holds no other's numbers and no field,
       or b <= K for a definition of order K (ADR 149): of a tangent unknown b <= 1, or b <= K - 1
       if the definition holds a field or another's numbers (ADR 151).
       At every point (class P): a polynomial in its slots and in jets at polynomials of its slots
       (`Bound.total`), with the same orders of jets.
    """
    atoms = s.atoms
    bounds = [n for n, atom in enumerate(atoms) if atom.kind == _BOUND]
    if not bounds:
        return
    known = set(bounds)
    _spend(_TERM * len(atoms))
    for atom in atoms:
        _ask(not _parts(atom) & known, _INSIDE)
    in_show = [(kind, of) for kind, of in s.always] if s.rule == "numbers" else []
    at_points = [claim for premise in s.everywhere for claim in premise.claims]
    allowed = [*in_show, *at_points]
    for formula in _said(s):
        if _holds_a_bound(atoms, formula):
            _ask(any(formula is of for _, of in allowed), _NOT_HERE)
    shown: set[int] = set()
    premised: set[int] = set()
    for place, (kind, of) in enumerate(allowed):
        if not _holds_a_bound(atoms, of):
            continue
        split = _bound_split(atoms, of)
        _ask(kind == ">=" and split is not None, _SHAPE)
        assert split is not None
        (shown if place < len(in_show) else premised).add(split[0])
    _ask_fresh(s, bounds)
    for number in bounds:
        bound = atoms[number].bound
        assert bound is not None
        _ask_template(atoms, bound, at_every_point=number in premised, follows=s.follows)


def _ask_fresh(s: Statement, bounds: Sequence[int]) -> None:
    """3 of `_check_bounds`: the slots of each template are its own, and in no bound's members."""
    atoms = s.atoms
    owner: dict[int, Bound] = {}
    for number in bounds:
        bound = atoms[number].bound
        assert bound is not None
        for slot in bound.slots:
            _ask(owner.setdefault(slot, bound) == bound, _FRESH)
    slots = set(owner)
    _ask(
        all(atoms[slot].above is None and atoms[slot].below is None for slot in slots)
        and all(atoms[slot].range is None for slot in slots),
        _FRESH,
    )
    defined = [*(rate for d in s.follows for rate in d.rates), *(d.until for d in s.follows)]
    defined += [at for d in s.follows for at in d.start]
    # The members of every bound too: a walk of what is said stops at a bound, and a slot of one
    # in another's members would be left in a partial put in there (review X2).
    members = [member for number in bounds for member in atoms[number].members]
    reached = _reachable(atoms, *_said(s), *defined, *members)
    others = reached | s.fixed | s.rates.keys() | s.limits.keys()
    others |= {point for premise in s.everywhere for point in premise.at}
    others |= {one for d in s.follows for one in (*d.unknowns, *d.arguments)}
    _ask(not slots & others, _FRESH)


def _ask_template(
    atoms: Sequence[Atom], bound: Bound, *, at_every_point: bool, follows: Sequence[Definition]
) -> None:
    """4 of `_check_bounds`: what one template is made of, and the orders of what is in it. A
    number that a motion defines is of a definition that holds no other's numbers and no field, or
    of one of order 2 or more, whose tangents' numbers are one order short (ADR 151)."""
    own = set(bound.slots)
    _ask(_unknowns(atoms, *bound.formulas) <= own, _ITS_SLOTS)
    reached = _reachable(atoms, *bound.formulas)
    _ask(all(atoms[atom].kind != "whole" for atom in reached), _ITS_SLOTS)
    if at_every_point:
        _ask(bound.total, _AT_EVERY_POINT)
    differentiated = {bound.slots[place] for place in bound.of}
    for atom in sorted(reached):
        one = atoms[atom]
        _ask(one.kind in _KINDS_IN, _NOT_ITS_KIND)
        # A least or greatest over a window has no partial derivatives to bound (ADR 148).
        _ask(one.follow is None or one.follow.extreme is None, _NO_EXTREME)
        if one.follow is not None and follows:
            # The statement around same_for_all holds no definitions: the one inside, and each
            # claim under one choice, which hold them, ask this of the same atoms (ADR 126, 140).
            # Of order 2 or more, such a definition has its own order rule below (ADR 151).
            held = follows[one.follow.definition]
            _ask(held.order != 1 or (not held.holds and not held.fields), _HELD)
        if not _reachable(atoms, _atom(atom)) & differentiated:
            continue
        if one.jet is not None:
            needed = sum(one.jet.index) + bound.most
            _ask(
                _at_least(one.jet.order, needed),
                f"a bound on partial derivatives of order {bound.most} of field {one.name} "
                f"needs it of order {needed}: declare it so",
            )
        if one.follow is None or not follows:
            # Around same_for_all the atoms have no order yet, as the statement inside reads the
            # definitions after this: it asks the rest of the same atoms, with them (ADR 149).
            continue
        if one.follow.order == 1:
            _ask(one.follow.by is None and bound.most <= 1, _ONE_ORDER)
            continue
        # A number of a motion of order K has its partials through order K (ADR 149): one of the
        # motion itself, which is what the words say of order K.
        _ask(one.follow.by is None, _ITSELF)
        d = follows[one.follow.definition]
        held_by = bool(d.holds or d.fields)
        tangent = one.follow.unknown is not None and d.unknowns[one.follow.unknown] not in d.base()
        if held_by and tangent:
            # A tangent's number of such a definition is C^(K - 1), as its words say (ADR 151).
            _ask(
                1 + bound.most <= one.follow.order,
                _tangent_past(bound.most, one.name, one.follow.order),
            )
            continue
        _ask(
            bound.most <= one.follow.order,
            _base_past(bound.most, one.name.partition(".")[0]),
        )
        _ask(held_by or bound.most <= 1 or not tangent, _OF_THE_MOTION)


def _base_past(most: int, motion: str) -> str:
    """Why a bound of order `most` of a number of `motion` is refused, when the motion's order is
    below it (ADR 149). The prover refuses it in these words too."""
    return (
        f"a bound on partial derivatives of order {most} of a number of motion {motion} needs a "
        f"motion of order {most}: declare it so"
    )


def _tangent_past(most: int, name: str, order: int) -> str:
    """Why a bound of order `most` of `name`, a tangent's number of a motion of this order that
    holds a field or another's numbers, is refused: it is one order short (ADR 151). The prover
    refuses it in these words too."""
    return (
        f"a bound on partial derivatives of order {most} of {name}, a derivative of a motion of "
        f"order {order} in an argument, needs a motion of order {most + 1}: declare it so"
    )


# --- Multi-indices. ---


def _count(n: int, least: int, most: int) -> int:
    """How many multi-indices over n slots have an order from `least` to `most`: exact."""
    return comb(n + most, n) - (comb(n + least - 1, n) if least > 0 else 0)


def _indices(n: int, least: int, most: int) -> Iterator[tuple[int, ...]]:
    """Each multi-index over n slots of an order from `least` to `most`: by order, then with the
    first slot's count highest. Its count is spent by the caller first."""
    for order in range(least, most + 1):
        yield from _of_order(n, order)


def _of_order(n: int, order: int) -> Iterator[tuple[int, ...]]:
    """Each multi-index over n slots of exactly this order, the first slot's count highest, then
    the next's, and so on: from (order, 0, ..., 0) to (0, ..., 0, order). With no call for each
    slot, as the count lets any number of slots be of order 0. From one index, the next takes one
    from the last slot but the last that has any, and puts it with all that came after it in the
    slot after that one."""
    counts = [order, *([0] * (n - 1))]
    while True:
        yield tuple(counts)
        last = next((i for i in range(n - 2, -1, -1) if counts[i] > 0), None)
        if last is None:
            return
        after = sum(counts[last + 1 :]) + 1
        counts[last] -= 1
        counts[last + 1 :] = [after, *([0] * (n - last - 2))]


def _index(bound: Bound, data: Json) -> tuple[int, ...]:
    """A multi-index of a step: a whole number for each slot of `of`, of an order in range."""
    _ask(
        isinstance(data, list)
        and len(data) == len(bound.of)
        and all(type(count) is int and count >= 0 for count in data),
        "a partial derivative of a bound is a count for each slot that it is in",
    )
    _ask(
        bound.least <= sum(data) <= bound.most,
        "a partial derivative of a bound is of an order that it bounds",
    )
    return tuple(data)


# --- What a partial derivative is, at the members. ---


def _derivative(
    atoms: Sequence[Atom], bound: Bound, k: int, index: Sequence[int]
) -> tuple[Polynomial, set[int]]:
    """d^alpha of the k-th formula of a template, in its slots, by `_change` along each slot of
    `of` with the rate 1 and every other slot still (ADR 94's replay), and the atoms that each
    `_change` needs to have a value for its result to be the derivative: one over what a log or a
    root is of, the other wave, the next jet (`formulas._change`). Each holds slots, and is put in
    at the members as the derivative is (review B2)."""
    found, needed = bound.formulas[k], set[int]()
    for place, count in zip(bound.of, index, strict=True):
        for _ in range(count):
            found = _change(atoms, found, {bound.slots[place]: _number(1)}, needed)
    return found, needed


def _domain_at(run: Run, number: int, k: int, needed: set[int]) -> set[int]:
    """The atoms that have to have a value for a partial of the k-th formula of a bound to be the
    partial at its members: each atom of the formula as written, at any depth, and each that its
    derivatives needed, each put in at the members alone, and the atoms of the formula there.

    So "the formula has a value at the members" means that each atom of it as written does, with
    the members put in, before the formula is made simpler: s * sqrt(t) at (0, -1) is 0, but
    sqrt(-1) has no value, and sin(s * (1/t)) at (0, y) is sin(0), but 1/y has none at y = 0
    (review A1). Order 0 asks the same as an order above 0, where `_change` adds each atom it
    walks to `needed`. The derivative of log(x) leaves the log out, which is still asked (B2)."""
    bound = run.atoms[number].bound
    assert bound is not None
    formula = bound.formulas[k]
    found = _atoms_in(_at_members(run, number, formula))
    return found | _needed_at(run, number, needed | _reachable(run.atoms, formula))


def _needed_at(run: Run, number: int, needed: set[int]) -> set[int]:
    """The atoms of a template that `_change` needed on the way to a derivative, each put in at
    the members of the bound: one over what a log or a root is of, the other wave, e to -x**2 for
    erf, the next jet, a derivative of a number that a motion defines, and each atom of each
    derivative on the way (`formulas._change`)."""
    found: set[int] = set()
    for atom in sorted(needed):
        found |= _atoms_in(_at_members(run, number, _atom(atom)))
    return found


def _all_slots(atoms: Sequence[Atom]) -> set[int]:
    """The slots of every template of a list of atoms, once a pass over them is spent."""
    _spend(_TERM * len(atoms))
    return {slot for atom in atoms if atom.bound is not None for slot in atom.bound.slots}


def _at_members(run: Run, number: int, formula: Polynomial) -> Polynomial:
    """A formula of a template's slots, with the members of the bound put in for them.

    Each atom that holds a slot is looked up among the atoms, with the members put in its
    arguments first, inner ones first: a jet by its field, index and arguments, a number that a
    motion defines by its key, unknown, `by` and arguments, and a wave, e, a log, a root, one over,
    atan or erf by its kind and what it is of. Each is compared as it is written, not by `same`,
    which holds only where every atom has a value: sin(x**2 * (1/x)) is not sin(x) at 0, and was
    found for it (review Y1). None is made; a missing one is refused. Then no slot of any template
    is left in it, at any depth (review F3)."""
    atoms = run.atoms
    one = atoms[number]
    bound = one.bound
    assert bound is not None
    put = dict(zip(bound.slots, one.members, strict=True))
    slots = _all_slots(atoms)
    found = _rebuilt(atoms, formula, put, slots)
    # A second guard: `_rebuilt` finds each atom that holds a slot again at the members, and so
    # leaves none (review n1).
    _ask(
        not _reachable(atoms, found) & slots,
        "a partial derivative of a bound is not one at its members: a slot is left in it",
    )
    return found


def _rebuilt(
    atoms: Sequence[Atom],
    formula: Polynomial,
    put: dict[int, Polynomial],
    slots: set[int],
) -> Polynomial:
    """`formula` with `put` in for the slots, each atom that holds one found again here, holding
    none and with what it is of, or its arguments, exactly those put in, as `follows._again`
    finds one."""
    known: dict[int, Polynomial] = {}
    holds: dict[int, bool] = {}

    def reaches(number: int) -> bool:
        if number not in holds:
            holds[number] = bool(_reachable(atoms, _atom(number)) & slots)
        return holds[number]

    def ready(number: int) -> Polynomial | None:
        if number in put:
            return put[number]
        if number in known:
            return known[number]
        return None if reaches(number) else _atom(number)

    def put_in(a: Polynomial) -> _Step:
        values: dict[int, Polynomial] = {}
        for n in _atoms_in(a):
            found = ready(n)
            values[n] = (yield n) if found is None else found
        return _put_atoms(a, values, keep=True)

    def value(number: int) -> _Step:
        one = atoms[number]
        if one.kind in ("jet", "follow"):
            arguments = []
            for argument in one.members:
                arguments.append((yield from put_in(argument)))
            _spend(_TERM * len(atoms))
            match = next(
                (
                    n
                    for n, atom in enumerate(atoms)
                    if atom.kind == one.kind
                    and atom.name == one.name
                    and atom.jet == one.jet
                    and _same_follow(atom, one)
                    and not reaches(n)
                    and _compared(sum(map(_pass_work, arguments)), atom.members == tuple(arguments))
                ),
                None,
            )
        else:
            _ask(one.kind in _KINDS_IN, _NOT_ITS_KIND)
            inside = yield from put_in(one.of)
            _spend(_TERM * len(atoms))
            match = next(
                (
                    n
                    for n, atom in enumerate(atoms)
                    if atom.kind == one.kind
                    and not reaches(n)
                    and _compared(_pass_work(inside), atom.of == inside)
                ),
                None,
            )
        _ask(
            match is not None,
            "a partial derivative of a bound needs an atom at its members: write it",
        )
        assert match is not None
        known[number] = _atom(match)
        return known[number]

    return _waited(put_in(formula), value)


def _compared(work: int, equal: bool) -> bool:
    """Whether two formulas, compared term by term, are equal: the comparison is spent, 10 and a
    pass over the formula put in, each factor of each term (`_pass_work`, ADR 129; review Z4)."""
    _spend(_TERM + work)
    return equal


def _same_follow(atom: Atom, one: Atom) -> bool:
    """Whether two atoms are the same number that a motion defines, or neither is one."""
    if atom.follow is None or one.follow is None:
        return atom.follow is None and one.follow is None
    mine, theirs = atom.follow, one.follow
    return (mine.definition, mine.unknown, mine.by, mine.key, mine.extreme_key) == (
        theirs.definition,
        theirs.unknown,
        theirs.by,
        theirs.key,
        theirs.extreme_key,
    )


# --- The steps. ---


def _partial(run: Run, step: Sequence[Json]) -> None:
    """`["partial", fact, k, alpha]`: one conjunct of a bound that is a fact (ADR 147).

    The fact is `B' - P >= 0`, P once with the number -1, and P has a value in the run: an upper
    bound on P is a true one however it was found. It gives `B' - D >= 0` and `B' + D >= 0`, with
    D the partial derivative at alpha of the k-th formula, at the members.

    It gives a value to nothing. It asks that what `all_partials` asks has a value already: each
    atom of the formula at the members, of D, and of what `_change` wrote on the way to D, one over
    a root or a log, e to -x**2 for erf, a derivative of a number that a motion defines
    (`_domain_at`). Where all of it has one, D is the partial derivative. A proof shows them with
    `exists`, `exp` and the like, or they follow, as a jet and a wave do (`Run._waves_follow`).

    Four reviews in a row found a false file through what this step gave a value to: the atoms of
    a derivative (X1), an atom only `same` as the formula's (Y1, Y2), and an atom that the members
    drop, as 1/x in s * (1/t) at (0, x) (Z1). So it gives none: the slope of sqrt(x**4) is 2 x,
    a number at 0, but it is written 2 x**3 / sqrt(x**4), whose one over the root has no value
    there, and a bound of the formula says nothing of it.
    """
    _ask(len(step) == 4, "a partial step names a fact, a formula and a multi-index")
    _, fact, k, alpha = step
    kind, of = run.fact(fact)
    split = _bound_split(run.atoms, of)
    _ask(kind == ">=" and split is not None, "a partial step is of a fact B - partials(...) >= 0")
    assert split is not None
    number, rest = split
    # A second guard: a fact with P is a claim in which P has a value already (review n1).
    _ask(number in run.exist, "a bound on partial derivatives there may have no value")
    bound = run.atoms[number].bound
    assert bound is not None
    _ask(type(k) is int and 0 <= k < len(bound.formulas), "a bound has no such formula")
    index = _index(bound, alpha)
    derivative, needed = _derivative(run.atoms, bound, k, index)
    found = _at_members(run, number, derivative)
    # Asked, as `all_partials` asks it, and given nothing (review Z1).
    _ask(_atoms_in(found) | _domain_at(run, number, k, needed) <= run.exist, _NEEDS)
    run.facts.append((">=", _add(rest, found, -1)))
    run.facts.append((">=", _add(rest, found)))


def _all_partials(run: Run, step: Sequence[Json]) -> None:
    """`["all_partials", P, B]`: `B - P >= 0`, once each conjunct is a fact (ADR 147).

    For each formula and each multi-index in range, `B - D >= 0` and `B + D >= 0` are facts of
    the run, with the atoms of D among those that have a value; then so is P, and so is B - P. The
    count of the conjuncts is spent before any is listed (ADR 129)."""
    _ask(len(step) == 3, "an all_partials step names a bound and what it is at most")
    _, number, data = step
    atoms = run.atoms
    _ask(
        type(number) is int and 0 <= number < len(atoms) and atoms[number].kind == _BOUND,
        "an all_partials step names a bound on partial derivatives",
    )
    one = atoms[number]
    bound = one.bound
    assert bound is not None
    _ask(
        all(_atoms_in(member) <= run.exist for member in one.members),
        "the members of a bound may have no value",
    )
    most = run.read(data)
    _ask(not _holds_a_bound(atoms, most), _SHAPE)
    n = len(bound.of)
    _spend(_TERM * len(bound.formulas) * _count(n, bound.least, bound.most))
    for k in range(len(bound.formulas)):
        for index in _indices(n, bound.least, bound.most):
            derivative, needed = _derivative(atoms, bound, k, index)
            found = _at_members(run, number, derivative)
            _ask(
                _atoms_in(found) | _domain_at(run, number, k, needed) <= run.exist,
                "a partial derivative of a bound may have no value",
            )
            for sign in (-1, 1):
                _ask(
                    _is_a_fact(run, _add(most, found, sign)),
                    "a partial derivative of a bound is not shown",
                )
    run.exist.add(number)
    run.facts.append((">=", _add(most, _atom(number), -1)))


def _is_a_fact(run: Run, goal: Polynomial) -> bool:
    """Whether `goal >= 0` is a fact of the run, as `>=` or `>`; each fact compared is spent."""
    _spend(_TERM * len(run.facts))
    return any(kind in (">=", ">") and run.same(of, goal) for kind, of in run.facts)


_BOUND_STEPS = {"partial": _partial, "all_partials": _all_partials}
"""The steps of a proof about a bound on partial derivatives (`steps.Run.go`)."""


# --- Examples. ---


def _example_goals(
    atoms: Sequence[Atom], of: Polynomial, values: dict[int, Polynomial]
) -> list[Polynomial]:
    """What an example has to meet of a claim `B - P >= 0` of a premise, each `goal >= 0`.

    `values` are the jets with the example fields put in (`premises._example_values`), so each
    formula of the template is a polynomial E in its slots. Its partials past its degree in the
    slots of `of` are 0: for each formula, each multi-index in range up to that degree gives
    `B - D >= 0` and `B + D >= 0`, D the partial of E at the members; and if some multi-index of
    the range is past the degree of some formula, `B >= 0` once more (review R2-7). Each count is
    spent before it is listed."""
    split = _bound_split(atoms, of)
    assert split is not None
    number, rest = split
    one = atoms[number]
    bound = one.bound
    assert bound is not None
    most = _put_atoms(rest, values, keep=True)
    members = [_put_atoms(member, values, keep=True) for member in one.members]
    put = dict(zip(bound.slots, members, strict=True))
    differentiated = {bound.slots[place] for place in bound.of}
    goals: list[Polynomial] = []
    past = False
    for formula in bound.formulas:
        example = _put_atoms(formula, values, keep=True)
        # A second guard: a template at every point is `total`, so its jets are all it holds but
        # its slots, and the example makes each a polynomial (review n1).
        _ask(
            not _reachable(atoms, example) - set(bound.slots) - _fixed_in(atoms, example),
            _AT_EVERY_POINT,
        )
        degree = max(
            (sum(power for atom, power in term if atom in differentiated) for term in example),
            default=0,
        )
        top = min(bound.most, degree)
        past = past or bound.most > degree
        _spend(_TERM * _count(len(bound.of), bound.least, top) if top >= bound.least else _TERM)
        if top < bound.least:
            continue
        for index in _indices(len(bound.of), bound.least, top):
            found = example
            for place, count in zip(bound.of, index, strict=True):
                for _ in range(count):
                    found = _change(atoms, found, {bound.slots[place]: _number(1)}, set())
            at = _put_atoms(found, put, keep=True)
            goals += [_add(most, at, -1), _add(most, at)]
    if past:
        goals.append(most)
    return goals


def _fixed_in(atoms: Sequence[Atom], formula: Polynomial) -> set[int]:
    """The unknowns and whole numbers of a formula of an example: what the example is made of
    beside its coordinates, which `premises._check_examples` asks to be fixed."""
    return {atom for atom in _atoms_in(formula) if atoms[atom].kind in ("unknown", "whole")}
