"""Numbers that a motion defines: how long it takes, and where it is when it ends (ADR 119).

A statement about numbers may hold `follows`, motions that define numbers. `flight.s(u, h)` is
what the unknown s of the motion `flight` is at the moment at which the motion from its start at
the arguments (u, h) ends: the first moment at which a formula `until` is not below zero.
`_read_definitions` reads them and `_check_definitions` asks, before any proof is read, what
makes such a number one number, and which parts of a statement may hold one. Three steps of a
proof give facts about them (`follow_steps`), and what such an atom stands for, as written, is in
`follow_keys`.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import re
from collections.abc import Sequence
from dataclasses import replace
from typing import TYPE_CHECKING

from .atoms import _FUNCTION_WORDS, Atom, _at_least, _atoms_in
from .core import Json, Polynomial, _ask, _only
from .follow_keys import _OWN, _key, _places, _written
from .formulas import (
    _change,
    _Changes,
    _formula_change,
    _has_a_value,
    _reachable,
    _run_change,
    _Steps,
    _unknowns,
    _vanishes,
)
from .names import _ask_short
from .polynomials import _add, _atom, _by_power, _number, _polynomial
from .statements import Definition, Ending, Extreme, Moment, Statement
from .words import _said
from .work import _TERM, _spend

if TYPE_CHECKING:
    pass

_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*", re.ASCII)
"""The name of a definition. It is printed before a dot and the name of an unknown."""


def _read_definitions(data: Json, atoms: list[Atom]) -> list[Definition]:
    """Read the definitions of a statement, and name each atom that one of them defines."""
    _ask(isinstance(data, list) and bool(data), "the motions that define numbers are a list")
    n = len(atoms)
    found: list[Definition] = []
    for one in data:
        _only(
            one,
            (
                *("name", "unknowns", "of", "rates", "start", "clock", "until", "timed"),
                *("tangents", "extremes", "order"),
            ),
            "a motion that defines numbers has a field that is not read",
        )
        _ask(isinstance(one, dict), "a motion that defines numbers is written as its fields")
        unknowns, arguments = one.get("unknowns"), one.get("of")
        rates, start = one.get("rates"), one.get("start")
        tangents, timed = one.get("tangents", []), one.get("timed", False)
        _ask(
            isinstance(unknowns, list)
            and isinstance(arguments, list)
            and isinstance(rates, list)
            and isinstance(start, list)
            and isinstance(tangents, list)
            and type(timed) is bool
            and type(one.get("clock")) is int
            and all(type(atom) is int for atom in (*unknowns, *arguments)),
            "a motion that defines numbers has unknowns, arguments, rates, a start, and a clock",
        )
        _ask(
            len(rates) == len(start) == len(unknowns) > 0,
            "each unknown of a motion that defines numbers has one rate and one start",
        )
        pairs = []
        for pair in tangents:
            _ask(
                isinstance(pair, list) and len(pair) == 3 and all(type(n) is int for n in pair),
                "a derivative in an argument is an unknown, the place of the argument, and the "
                "unknown that it is",
            )
            pairs.append((pair[0], pair[1], pair[2]))
        extremes = _read_extremes(one["extremes"], n) if "extremes" in one else ()
        order = one.get("order", 1)
        _ask("order" not in one or _an_order(order), _ORDER_OF_A_MOTION)
        found.append(
            Definition(
                one.get("name"),
                tuple(unknowns),
                tuple(arguments),
                tuple(_polynomial(rate, n) for rate in rates),
                tuple(_polynomial(at, n) for at in start),
                one["clock"],
                _polynomial(one.get("until"), n),
                timed,
                tuple(pairs),
                extremes=extremes,
                order=order,
            )
        )
    for number, atom in enumerate(atoms):
        follow = atom.follow
        if follow is None:
            continue
        _ask(follow.definition < len(found), "a number is defined by no motion of the statement")
        definition = found[follow.definition]
        if follow.extreme is not None:
            # A least or greatest over a window (ADR 148): named by its motion and its own name.
            _ask(
                follow.extreme < len(definition.extremes)
                and len(atom.members) == len(definition.arguments),
                "a least or greatest of a motion names none of its own, or not one argument for "
                "each of the motion's",
            )
            named = definition.extremes[follow.extreme].name
            atoms[number] = replace(atom, name=f"{definition.name}.{named}")
            continue
        assert follow.unknown is not None
        _ask(
            follow.unknown < len(definition.unknowns)
            and len(atom.members) == len(definition.arguments)
            and (
                follow.by is None
                or isinstance(follow.by, tuple)
                or follow.by < len(definition.arguments)
            ),
            "a number of a motion names no unknown of it, or not one argument for each of its own",
        )
        if isinstance(follow.by, tuple):
            _ask(len(follow.by) == len(definition.arguments), _ONE_COUNT_EACH)
            _ask_jet_order(sum(follow.by), definition.order)
        x = definition.unknowns[follow.unknown]
        _ask(
            all(
                type(atom) is int and 0 <= atom < n and atoms[atom].kind == "unknown"
                for atom in (x, *definition.arguments)
            ),
            "the unknowns and arguments of a motion that defines numbers are unknowns",
        )
        names = [atoms[a].name for a in definition.arguments]
        atoms[number] = replace(
            atom,
            name=f"{definition.name}.{atoms[x].name}",
            follow=replace(follow, by_name=_index_name(follow.by, names), order=definition.order),
        )
    return found


def _read_extremes(data: Json, n: int) -> tuple[Extreme, ...]:
    """The least and greatest numbers of a definition, `[[name, "least" or "greatest", f], ...]`
    (ADR 148). Only their shape is read here; `extremes._check_extremes` asks the rest."""
    _ask(
        isinstance(data, list) and bool(data),
        "the least and greatest numbers of a motion are a list, of at least one",
    )
    found = []
    for one in data:
        _ask(
            isinstance(one, list)
            and len(one) == 3
            and type(one[0]) is str
            and one[1] in ("least", "greatest"),
            "a least or greatest of a motion is its name, least or greatest, and its formula",
        )
        # Its name is printed after the motion's, so it is held to the length of a name first.
        _ask_short(one[0])
        found.append(Extreme(one[0], one[1] == "least", _polynomial(one[2], n)))
    return tuple(found)


_OF_ITSELF = "only a number of the motion itself has a derivative in an argument, so far"
"""Why a number of a derivative of the motion, a tangent's, has no derivative of any order: the
prover refuses it in these words too."""


def _in_no_rate(order: int) -> str:
    """Why a derivative of a number that a motion defines is in no rate, by the order of its
    motion: the prover refuses it in these words too (ADR 120, 149)."""
    if order == 1:
        return (
            "a derivative of a number that a motion defines is in no rate: it needs a motion of "
            "order 2, so far"
        )
    return "a derivative of a number that a motion defines is in no rate, so far"


_MOST_ORDER = 12
"""The highest order that a motion that defines numbers may have (ADR 149): ADR 125's cap of the
orders of derivatives in the start."""

_ORDER_OF_A_MOTION = (
    f"a motion that defines numbers has an order of 2 to {_MOST_ORDER}, or none, which is 1"
)

_ONE_COUNT_EACH = (
    "a derivative of order 2 or more of a number that a motion defines has one count for each "
    "argument of its motion"
)


def _an_order(order: object) -> bool:
    """Whether the order that a file writes for a motion is one: a whole number from 2 to 12, and
    not 1, which is written by leaving it out, so that a motion of order 1 has one form."""
    return type(order) is int and 2 <= order <= _MOST_ORDER


def _ask_jet_order(total: int, order: int) -> None:
    """A derivative of a number that a motion defines is of an order its motion has (ADR 149).

    The prover asks this of `end(x, by=[...])` too, so that both refuse in these words."""
    _ask(
        total <= order,
        f"a derivative of order {total} of a number of a motion of order {order}: declare "
        f"order={total}",
    )


def _index_name(by: int | tuple[int, ...] | None, names: Sequence[str]) -> str:
    """How the words name the index of a derivative: the name of its argument, for an int; for a
    tuple each count with the name of its argument, in the order of the arguments, those of 0
    left out, as the counts of a field's jet print (ADR 112). So two indices never print alike,
    and an index written in any order of its arguments prints one way."""
    if by is None:
        return ""
    if isinstance(by, int):
        return names[by]
    return ", ".join(f"{name}={count}" for name, count in zip(names, by, strict=True) if count)


def _check_definition(
    atoms: Sequence[Atom],
    definition: Definition,
    names: set[str],
    seen: set[int],
    known: dict[int, bool],
    index: int,
) -> frozenset[int]:
    """What `_check_definitions` asks of one definition by itself: its name, its unknowns and
    arguments, and its motion (steps 1 to 4 there).

    `names` and `seen` are the names, and the unknowns and arguments, of the definitions before it
    in the statement, and this one's are added. `known` is the statement's record of which atoms
    have a value whatever is true. The prover's `follow` runs this too, on the definition as it
    writes it, so that it refuses what is refused here, in the same words (ADR 134). `index` is
    its place in the list: it may hold numbers of the definitions before it alone (ADR 145); it
    has no default, so that a caller says which. It gives back those numbers, their first jets in
    its derivatives' rates, and the derivatives of fields that it holds (ADR 146).
    """
    _ask(
        type(definition.name) is str
        and _NAME.fullmatch(definition.name) is not None
        and definition.name not in _FUNCTION_WORDS,
        "a motion that defines numbers has a plain name of letters, digits and _",
    )
    _ask(definition.name not in names, "two motions that define numbers have one name")
    names.add(definition.name)
    own = (*definition.unknowns, *definition.arguments)
    _ask(
        all(0 <= atom < len(atoms) and atoms[atom].kind == "unknown" for atom in own),
        "the unknowns and arguments of a motion that defines numbers are unknowns",
    )
    _ask(len(set(own)) == len(own), "a motion that defines numbers names an unknown twice")
    _ask(not set(own) & seen, "two motions that define numbers share an unknown")
    seen |= set(own)
    _ask(
        all(
            atoms[atom].above is None and atoms[atom].below is None and atoms[atom].range is None
            for atom in own
        ),
        "an unknown or an argument of a motion that defines numbers has no bound: say it in "
        "what is given",
    )
    held = _check_motion(atoms, definition, known, index)
    if definition.extremes:
        _check_extremes(atoms, definition, known, held)
    if definition.order != 1:
        _ask_smooth(atoms, definition, held)
    return held


_EXTREME_TIMED = (
    "a least or greatest over a window needs at_time: the window is from the start to the moment "
    "at which the clock is that time, so far"
)

_EXTREME_PLAIN = (
    "a least or greatest over a window is of a motion whose rates, start and end hold no number of "
    "another motion and no field, so far"
)

_EXTREME_NAME = (
    "a least or greatest of a motion has a plain name of letters, digits and _, of none of its "
    "unknowns and arguments, and of no other least or greatest of it"
)

_EXTREME_OF = (
    "the formula of a least or greatest of a motion is made of the unknowns of the motion itself, "
    "not of its derivatives, and of its arguments"
)

_EXTREME_KINDS = (
    "the formula of a least or greatest of a motion is made of sums, products, roots, one over, "
    "waves, e, logs, atan and erf, each in the rates of the motion itself or with a value whatever "
    "is true"
)


def _check_extremes(
    atoms: Sequence[Atom], d: Definition, known: dict[int, bool], held: frozenset[int]
) -> None:
    """What a definition's least and greatest numbers need (ADR 148).

    The definition ends at `at_time` (`timed`), so the window is every moment from the start to
    the moment at which the clock is that time, while the motion goes on: a window up to the first
    moment of another `until` would need the moment before it, which no step reads yet. Its rates
    hold no number of another definition and no field (`held`), so the motion that a step cites is
    one of `_OWN` alone. Each has a plain name of its own. Its formula f is made of the base
    unknowns, the clock too, and the arguments, each atom of `_OWN` at any depth, and in the base
    rates or with a value whatever is true. So f has a value at every moment of the motion, as the
    motion obeys its rates only where they have one, and at its start where the rates do.

    Each is spent first, as it is asked of once.
    """
    _spend(_TERM * len(d.extremes))
    _ask(d.timed, _EXTREME_TIMED)
    _ask(not held, _EXTREME_PLAIN)
    taken = {atoms[x].name for x in (*d.unknowns, *d.arguments)}
    base = d.base()
    own = {*base, *d.arguments}
    there = _reachable(atoms, *(d.rate(x) for x in base))
    for one in d.extremes:
        _ask(
            _NAME.fullmatch(one.name) is not None
            and one.name not in _FUNCTION_WORDS
            and one.name not in taken,
            _EXTREME_NAME,
        )
        taken.add(one.name)
        _ask(_unknowns(atoms, one.formula) <= own, _EXTREME_OF)
        reached = _reachable(atoms, one.formula)
        _ask(
            all(
                atoms[atom].kind in _OWN and (atom in there or _has_a_value(atoms, atom, known))
                for atom in sorted(reached)
            ),
            _EXTREME_KINDS,
        )


_OF_EVERY_ORDER = _OWN
"""The kinds of atom of which a motion of order 2 or more is made (ADR 149), beside the numbers of
other definitions and the derivatives of fields that it holds (ADR 151): those that are smooth,
C^infinity, wherever they have a value. Each kind of `_OWN` is so off a root of 0, and a root that
moves is kept off 0 by step 3, as its derivative needs one over it in the rates. A kind that is
added to `_OWN` has to be smooth too, or this has to leave it out: a test walks the derivatives of
a motion of each kind to order 6 and finds no atom that order 1 does not ask for. Any kind that is
not proven smooth is left out. A least or greatest over a window never comes here: `_check_motion`
refuses it first, in the rates or `until` by `_held_numbers` (`_EXTREME_IN_RATES`), and in the start
as a kind that a start is not made of."""


def _field_past(order: int, name: str, needed: int) -> str:
    """Why a derivative of a field is refused in a motion of order 2 or more (ADR 151)."""
    return (
        f"in a motion that defines numbers through order {order}, field {name} is needed through "
        f"order {needed} here: declare it so"
    )


def _inner_past(order: int, name: str) -> str:
    """Why a number of another motion is refused in a motion of order 2 or more (ADR 151)."""
    return (
        f"a motion that defines numbers through order {order} holds numbers of motions of order "
        f"{order} or more: declare {name} with order={order}"
    )


def _ask_smooth(atoms: Sequence[Atom], d: Definition, held: frozenset[int]) -> None:
    """Step 6 of `_check_definitions`, for a motion of order K >= 2 (ADR 149, 151): each atom of
    its rates, `until` and start, at any depth, is of `_OF_EVERY_ORDER`, a number of another
    definition that it holds, or a derivative of a field. Asked of each atom as it is written, and
    not of a formula made simpler, in the order of the atoms. Nothing is asked, or spent, of a
    motion of order 1. `held` is what `_check_motion` gave back: the numbers of earlier
    definitions in its rates, their first jets in its derivatives' rates, and the fields' jets of
    its base rates, `until` and start.

    - A number held, or its first jet, is of a definition of order K at least (`Follow.order`, its
      definition's, which no file writes at a number). Its own check asked the same of what it
      holds, so by induction on the list it is C^K wherever it has a value.
    - A derivative F^(i) of a field of order r in the base rates, `until` or the base's start has
      |i| + K <= r, so that it is C^K at smooth formulas; one only in a tangent's rate or start
      |i| + K - 1 <= r, as a tangent is one order short. The tangents are pinned to the derivatives
      of the base by step 4, and the base numbers do not depend on them, so this second rule is a
      guard and no argument rests on it. One only in a tangent's rate is at no coordinate of the
      definition's own, as `_fields_held` asks of the others.

    Then, for each choice of the fields, the rates, `until` and start of the base are C^K where they
    have a value, and so is each number of the motion itself, on the open set where it has one, and
    each tangent's number is C^(K - 1) there (ADR 151). Each atom asked of is spent first."""
    base: set[int] | None = None
    for atom in sorted(_reachable(atoms, *d.rates, d.until, *d.start)):
        one = atoms[atom]
        if one.kind in _OF_EVERY_ORDER:
            continue
        follow, jet = one.follow, one.jet
        if follow is not None and atom in held:
            _spend(_TERM)
            _ask(follow.order >= d.order, _inner_past(d.order, one.name.partition(".")[0]))
            continue
        if jet is not None:
            _spend(_TERM)
            if base is None:
                motion = d.base()
                base = _reachable(
                    atoms, *(d.rate(x) for x in motion), d.until, *(d.begins(x) for x in motion)
                )
            needed = sum(jet.index) + d.order - (0 if atom in base else 1)
            _ask(_at_least(jet.order, needed), _field_past(d.order, one.name, needed))
            if atom not in held:
                own = {*d.unknowns, *d.arguments}
                _ask(not {axis for axis, _ in jet.coordinates} & own, _COORDINATE)
            continue
        _ask(
            False,
            "a motion of order 2 or more is made of atoms that are smooth wherever they have a "
            f"value, and one of the kind {one.kind} is not proven so, so far",
        )


def _check_definitions(s: Statement, *, keyed: bool = False) -> None:
    """Ask what makes each number that a definition gives one number, wherever it has a value.

    1. **Shape.** A plain name, one for each definition. Its unknowns and arguments are distinct
       unknowns of no other definition, with no declared bound, each unknown has one rate and one
       start, and one of them is a clock: the rate the number 1, the start 0, in no other rate.
    2. **Closed.** The rates and `until` are made of its unknowns and arguments, the start of the
       arguments alone, and with `timed` the time at which it ends too. So each number that it
       defines is made of its arguments alone.
    3. **Smooth.** Every atom of the rates and of `until` is of `_OWN`, or a number of an earlier
       definition by its value at plain unknowns, which the walk holds as a variable, as it is C^1
       wherever it has a value (`_held_numbers`, ADR 145), or a derivative of a field of the
       statement of one order less than the field (`_fields_held`, ADR 146); the start is made of
       the same kinds of the arguments, the time of `_OWN` alone. Each atom that the derivative of a
       rate, or of `until`, along each unknown and each argument needs, and each atom of `until`,
       is in the rates of the motion itself, at any depth, or has a value whatever is true. So
       where the rates have a value, they and `until` are continuously differentiable in the
       state and the arguments together.
    4. **Derivatives in an argument** (`tangents`). For an argument, each unknown x of the base
       but the clock has one unknown w, whose rate is the change of x's rate as each such y moves
       at its w and the argument at 1, and whose start is the change of x's start as the argument
       moves. No rate of the base, nor `until`, has one in it. Each atom of their rates is in the
       rates of the base or has a value whatever is true, as `_check_in_start` asks (ADR 125).
    5. **Fresh.** No unknown or argument of a definition is in any other part of the statement,
       nor in the arguments of a number, but of one that a definition's own rates hold (ADR 145).
       What is given speaks of no number that a motion defines.
    6. **Order** (ADR 149, 151). A motion of order K >= 2 is made of `_OF_EVERY_ORDER`, of
       numbers of definitions of order K or more, and of derivatives F^(i) of fields with
       |i| + K at most the field's order, or |i| + K - 1 only in a tangent (`_ask_smooth`): its
       numbers are C^K where they have a value, and its tangents' numbers C^(K - 1).
       A derivative of one of its numbers of order 2 or more is of a number of the motion itself,
       of an order at most the motion's (`_read_definitions`), and asks for no tangents: no step
       gives it a value, so far. A first derivative needs its tangents, at any order, in a
       statement that is shown; in an open one it is said, and asks for none either (ADR 155),
       and its argument is kept in `Definition.said_along` for the words.

    With `keyed`, the keys of the numbers are not worked out again: a claim under one choice
    after the first shares the definitions of the first, whose keys were worked out with it.

    Then the motion of the base from the start at A is the only one (its rates are C^1 where they
    have a value), and goes on as long as it does with the tangents beside it. See `_ends` for
    when a number has a value, and `_jet` for its derivative.
    """
    atoms, seen = s.atoms, set[int]()
    names = set[str]()
    numbers: dict[int, list[int]] = {}
    for number, atom in enumerate(atoms):
        if atom.follow is not None:
            numbers.setdefault(atom.follow.definition, []).append(number)
    inside: set[int] = set()
    nested: set[int] = set()
    derivatives: set[int] = set()
    held_fields: set[str] = set()
    for index, definition in enumerate(s.follows):
        held = _check_definition(atoms, definition, names, seen, s.values, index)
        numbers_held = {atom for atom in held if atoms[atom].follow is not None}
        derivatives |= held - numbers_held
        if numbers_held:
            inside |= numbers_held
            nested |= {*definition.unknowns, *definition.arguments}
        fields = frozenset(atoms[atom].name for atom in held if atoms[atom].jet is not None)
        # Each name is of a derivative that `_fields_held` spent for, so the union is paid.
        held_fields |= fields
        if numbers_held or fields:
            s.follows[index] = replace(
                definition, holds=frozenset({"follow"} if numbers_held else ()), fields=fields
            )
        # Each key is worked out once, right after its definition is checked, so that a later
        # definition that holds its numbers names them by it (ADR 145). It is read across
        # statements as the whole definition (`steps._atom_key`), as in `Placed`. With `keyed`,
        # the shared atoms already hold the keys that the first claim worked out.
        if index in numbers and not keyed:
            whole = _key(atoms, definition)
            extremes = _extreme_keys(atoms, definition)
            for number in numbers[index]:
                follow = atoms[number].follow
                assert follow is not None
                extreme = () if follow.extreme is None else extremes[follow.extreme]
                atoms[number] = replace(
                    atoms[number], follow=replace(follow, key=whole, extreme_key=extreme)
                )
    s.nested = frozenset(nested)
    s.held = frozenset(held_fields)
    # A least or greatest over a window is only in what `show` claims (ADR 148): no other rule
    # reads it, so no motion rule, link, way or question meets a number with no rate.
    if any(d.extremes for d in s.follows):
        _ask(s.rule == "numbers", _EXTREME_ONLY)
    # A field's coordinates are no unknown or argument of any definition of the statement, which
    # the definition's first line binds, beside the field's line (ADR 146): `_fields_held` asks
    # it of the definition's own, and this of the others.
    if derivatives:
        _spend(_TERM * len(derivatives))
        for derivative in sorted(derivatives):
            jet = atoms[derivative].jet
            assert jet is not None
            _ask(not {axis for axis, _ in jet.coordinates} & seen, _COORDINATE)
    outside = [*_said(s), *s.rates.values(), *(_atom(x) for x in (*s.rates, *s.fixed))]
    # The numbers in a definition's rates are at its own unknowns: they are inside it.
    outside += [
        member
        for number, atom in enumerate(atoms)
        if atom.follow is not None and number not in inside
        for member in atom.members
    ]
    _ask(
        not _reachable(atoms, *outside) & seen,
        "an unknown or an argument of a motion that defines numbers is in another part of the "
        "statement",
    )
    _ask(
        all(atoms[atom].kind != "follow" for atom in _reachable(atoms, *(of for _, of in s.given))),
        "what is given speaks of no number that a motion defines: say it in the claim",
    )
    _ask_where_they_are(s)
    said: dict[int, set[int]] = {}
    for atom in atoms:
        follow = atom.follow
        if follow is None or follow.by is None:
            continue
        definition = s.follows[follow.definition]
        assert follow.unknown is not None
        x = definition.unknowns[follow.unknown]
        _ask(x in definition.base(), _OF_ITSELF)
        if isinstance(follow.by, tuple):
            # Of order 2 or more (ADR 149): it has a meaning, and no value from any step, so it
            # asks for no tangents. Its order was asked as it was read.
            continue
        _spend(_TERM * len(definition.tangents))
        if any(i == follow.by for _, i, _ in definition.tangents):
            continue
        # In an open statement a first derivative is said, and asks for no tangents either (ADR
        # 155): the number is C^1 where it has a value without them, and only the step `jet`,
        # which no open statement runs, reads them.
        _ask(
            bool(s.open),
            "a derivative in an argument needs the derivatives of the motion in it: give them",
        )
        said.setdefault(follow.definition, set()).add(follow.by)
    # The words move each such argument after the definition's lines, as they do one with tangents
    # (ADR 136): so a name over it is refused. Kept beside `holds`, as no part of the key.
    for index, places in sorted(said.items()):
        definition = s.follows[index]
        s.follows[index] = replace(definition, said_along=definition.said_along | places)


_EXTREME_ONLY = (
    "a least or greatest over a window is only for a claim about numbers that show makes, so far: "
    "it has no rate, and need not be reached"
)

_EXTREME_IN_RATES = (
    "a least or greatest over a window is in no rate and in no formula at which a motion ends: it "
    "need not be differentiable, nor continuous"
)


def _extreme_keys(atoms: Sequence[Atom], d: Definition) -> list[tuple[object, ...]]:
    """What each least or greatest of a definition is, as written (ADR 148): its name, whether it
    is a least, and the shape of its formula with the unknowns named by their place. Not its place
    in the list, so that two lists in two orders name the same numbers (`_same_number`)."""
    if not d.extremes:
        return []
    written = _written(atoms, _places(d))
    return [(one.name, one.least, written.formula(one.formula)) for one in d.extremes]


_IN_RATES = ("lasts", "happens", "hits", "eventually", "joined", "goes")
"""The rules whose rates may hold a number that a motion defines, by its value: the five of
ADR 120, and `goes` (ADR 137), whose ways are shown by a `joined` with the same rates and whose
splits read the rates only by their keys. `tells` is not one: a method works its numbers out
exactly, and these numbers cannot be."""

_POLYNOMIAL_ARGUMENTS = (
    "in the rates of goes, a number that a motion defines is at arguments that are polynomials in "
    "plain unknowns, moving or fixed, so far: make any other argument, such as a root, pi or a "
    "whole number, a plain unknown of its own, with its rate or what is given of it"
)
"""Why such a number in the rates of `goes` is at plain arguments (ADR 137): a limit of scope,
which no argument for `goes` rests on.

No rule of `goes` needs a motion from a start to be the only one. Each argues for every motion
that obeys the rates (ADR 120), and the one reader that needs a motion to be unique, `_carried`
in `rules_joined`, takes no rate that is not a polynomial in what moves and what is fixed. So the
rates may hold `sqrt(F)` or `sqrt(sqrt(x**2))`, which have no derivative where what is under the
root is 0, as any rate may. A root, a wave or pi as an argument is taken by nothing that needs it
yet. A field, or another such number, as an argument is not argued for: what a premise at every
point says at the arguments, and how a key and `_change` read a number inside another one's
arguments. The same motion can be written with such an argument as an unknown of its own."""


def _without_held(s: Statement) -> Statement:
    """The statement with the parts that may hold a number that a motion defines left empty, by
    its rule (ADR 126). What `_said` names of the rest holds none.

    One row for each rule. A number in the rates is asked of apart (ADR 120).

    - "numbers": its claims.
    - "lasts": what lasts (`start`, which is also the first of `always`), what follows from it,
      and what holds at every moment; with no event, as an event's exact witness meets the start
      and what holds at every moment, and cannot work such a number out.
    - "happens", "hits", "eventually": what holds at every moment. What counts down, the goal of
      "eventually", the level and rise of "hits" (its start and goal), and the goal of "happens"
      are read beside the rates, or have no argument yet.
    - "joined": its start, what holds at every moment, and what it shows (`always`, `once`, and
      what is so at each of its moments); not the moment of `by` or `first`, nor the deadline or
      the formula of the first moment of each of its moments, nor a limit.
    - "goes": its start, what holds at every moment, and what its ways and what it assumes say;
      not the moment of a way's `by` or `first`, nor that of a moment of a way, nor the `when` of
      its `so`.
    - "tells": what its endings say, but for the moment of `by` or `first`, or of a moment, and
      `when`.

    Everything else that the words name holds none. Nothing given ever does. The parts are left
    out by their fields, and not by which formulas they are, so a formula that two parts share
    is still asked of in the one that holds none.
    """

    def said_less(endings: Sequence[Ending]) -> list[Ending]:
        """Each ending, with what it says left out, but the moment of its `by` or `first`, the
        deadline or the first moment of each of its moments one after another (ADR 130), and the
        `when` of its `so`, which a joined takes for true where it is so."""
        return [
            replace(
                one,
                says=[
                    replace(part, goal=[], always=[], so=[], moments=chain_less(part.moments))
                    for part in one.says
                ],
            )
            for one in endings
        ]

    def chain_less(moments: Sequence[Moment]) -> list[Moment]:
        """Each moment, with what is so at it, and up to it, left out."""
        return [replace(one, goal=[], up_to=[]) for one in moments]

    if s.rule == "numbers":
        return replace(s, always=[], goal=[])
    if s.rule == "lasts":
        return replace(s, start=[], always=[], throughout=[])
    if s.rule in ("happens", "hits", "eventually"):
        return replace(s, throughout=[])
    if s.rule == "joined":
        return replace(
            s, start=[], throughout=[], always=[], goal=[], moments=chain_less(s.moments)
        )
    if s.rule == "goes":
        # What it says of the past is left in, so a number that a motion defines is not in it, so
        # far (ADR 141).
        return replace(
            s, start=[], throughout=[], endings=said_less(s.endings), assumed=said_less(s.assumed)
        )
    if s.rule == "tells":
        return replace(s, endings=said_less(s.endings))
    return s


def _ask_where_they_are(s: Statement) -> None:
    """Decision 1 of ADR 126: a number that a motion defines is only in the parts that
    `_without_held` leaves out, and in the rates of the rules of `_IN_RATES`, by its value and not
    as a derivative. In the rates of `goes` it is at polynomials in plain unknowns, moving or fixed
    (ADR 137).
    """
    atoms = s.atoms

    def defines(*formulas: Polynomial) -> bool:
        return any(atoms[atom].kind == "follow" for atom in _reachable(atoms, *formulas))

    _ask(
        not defines(*_said(replace(_without_held(s), rates={}))),
        f"a number that a motion defines is not in this part of what the rule {s.rule} says, so "
        "far",
    )
    _ask(
        s.rule in _IN_RATES or not defines(*s.rates.values()),
        "a number that a motion defines is in the rates of "
        + ", ".join(_IN_RATES)
        + " alone, so far",
    )
    jets = [
        follow
        for atom in sorted(_reachable(atoms, *s.rates.values()))
        if (follow := atoms[atom].follow) is not None and follow.by is not None
    ]
    # A first derivative of a motion of order 1 is only C^0, and so would not make one motion of
    # the rates; of a motion of a higher order no rule argues for it yet. The words of order 1 if
    # any is of order 1, as the prover picks them (ADR 149).
    _ask(not jets, _in_no_rate(min((one.order for one in jets), default=1)))
    if s.rule == "goes":
        numbers = [atom for atom in _reachable(atoms, *s.rates.values()) if atoms[atom].follow]
        members = [one for number in numbers for one in atoms[number].members]
        # Each term of each argument is looked at once, and charged before it is.
        _spend(_TERM * sum(len(one) for one in members))
        _ask(
            all(atoms[part].kind == "unknown" for one in members for part in _atoms_in(one)),
            _POLYNOMIAL_ARGUMENTS,
        )


def _ask_in_rates_alone(atoms: Sequence[Atom], *formulas: Polynomial) -> None:
    """A number that a motion defines is in no formula that a rule of a motion reads beside its
    rates and claims, such as what counts down, a share, the level of an event, or `when`
    (ADRs 120, 126)."""
    _ask(
        all(atoms[atom].kind != "follow" for atom in _reachable(atoms, *formulas)),
        "a number that a motion defines is not in what a rule reads beside its rates and claims, "
        "such as what counts down, a share, the level of an event or when, so far",
    )


_WORKED_OUT = (
    "a method works out exact fractions, and a number that a motion defines is none: it is not in "
    "what a method keeps, asks, works out, counts, or where it is, so far"
)
"""Why a method, the `some` of an ending, and a split on fixed numbers hold no such number.

Their proofs are about exact numbers, with no motion at hand (`rules_methods._Method.about`), and
take what they read for true whole. A claim with such a number, taken whole, would give it a
value at arguments where it has none, and with `at_end` any claim would follow (ADR 126).
They are refused by name, and not only because those proofs have no definitions."""


def _ask_none_defined(atoms: Sequence[Atom], why: str, *formulas: Polynomial) -> None:
    """No formula here has a number that a motion defines in it, at any depth."""
    _ask(all(atoms[atom].kind != "follow" for atom in _reachable(atoms, *formulas)), why)


def _check_motion(
    atoms: Sequence[Atom], d: Definition, known: dict[int, bool], index: int
) -> frozenset[int]:
    """Steps 1 to 4 of `_check_definitions`, for one definition. `known` is the statement's
    record of which atoms have a value whatever is true (`_has_a_value`), and `index` the
    place of the definition in its list. It gives back the numbers of earlier definitions
    that its rates hold, with their jets (`_held_numbers`), and the derivatives of fields that
    its rates, `until` and start hold (`_fields_held`)."""
    base = d.base()
    tangents = {w for _, _, w in d.tangents}
    _ask(d.clock in base, "a motion that defines numbers has a clock among its unknowns")
    _ask(d.rate(d.clock) == _number(1), "the clock of a motion that defines numbers has the rate 1")
    _ask(not d.begins(d.clock), "the clock of a motion that defines numbers starts at 0")
    others = [d.rate(x) for x in d.unknowns if x != d.clock]
    _ask(d.clock not in _reachable(atoms, *others), "the clock is in no other rate")
    own, arguments = set(d.unknowns) | set(d.arguments), set(d.arguments)
    _ask(
        _unknowns(atoms, *d.rates, d.until) <= own,
        "a motion that defines numbers is made of its unknowns and arguments alone",
    )
    _ask(
        _unknowns(atoms, *d.start) <= arguments,
        "the start of a motion that defines numbers is made of its arguments",
    )
    started = _reachable(atoms, *d.start)
    written = _reachable(atoms, *d.rates, d.until)
    there = _reachable(atoms, *(d.rate(x) for x in base))
    ending = _reachable(atoms, d.until)
    inner, jets = _held_numbers(atoms, d, index, written, there | ending)
    _ask(
        all(
            atoms[atom].kind in _IN_A_DEFINITION or atom in inner or atom in jets
            for atom in written
        ),
        "a motion that defines numbers has rates made of sums, products, roots, one over, waves, "
        "e, logs, atan and erf",
    )
    _ask(not inner - there, _IN_ITS_RATES)
    fields = _fields_held(atoms, d, there | ending | started)
    _ask(
        all(atoms[atom].kind in _IN_A_DEFINITION for atom in started),
        "the start of a motion that defines numbers is made of sums, products, roots, one over, "
        "waves, e, logs, atan and erf of its arguments",
    )
    if d.timed:
        time, clock = _time(d), _clock_part(d)
        _ask(
            set(_by_power(d.until, d.clock)) <= {0, 1}
            and d.clock not in _reachable(atoms, clock)
            and _vanishes(atoms, _add(clock, _number(1), -1))
            and _reachable(atoms, clock) <= _reachable(atoms, time),
            "with `timed`, the formula at which a motion that defines numbers ends is its clock "
            "less the time, as written: the clock is times 1, or times what is 1 wherever the "
            "time has a value",
        )
        _ask(
            _unknowns(atoms, time) <= arguments
            and all(atoms[atom].kind in _OWN for atom in _reachable(atoms, time)),
            "the time at which a motion that defines numbers ends is made of sums, products, "
            "roots, one over, waves, e, logs, atan and erf of its arguments",
        )
    _ask(
        not _unknowns(atoms, *(d.rate(x) for x in base), d.until) & tangents,
        "the motion leans on a derivative in an argument",
    )
    needed: set[int] = set()
    for formula in (*(d.rate(x) for x in base), d.until):
        for y in (*base, *d.arguments):
            _held_change(atoms, formula, {y: _number(1)}, needed, inner, None)
        for n in sorted(inner):
            _held_change(atoms, formula, {}, needed, inner, n)
    # With `timed`, the time, and what the clock is times, are made of the arguments alone, which
    # are fixed along the motion. At the arguments A of `ends`, `values` shows that each root and
    # log that they are made of is of what is above zero, and each one over something of what is
    # not zero (ADR 126). Then each atom that a derivative of the time asks for has a value at A
    # too: one over a root, or over what a log is of, is one over what is not zero; one over
    # 1 + p^2, e to the -p^2, and the other wave of an angle have one wherever p has. All of them
    # are strict and continuous, so the time is smooth near A, the moment t*(A) = time(A) is C^1,
    # and each of these atoms has a value at every moment of the motion from A: also where the
    # derivative of a rate asks for one, as `sqrt(k1) * x` does with the time `sqrt(k1)`. So
    # they are taken as if they were in the rates.
    if d.timed:
        held: set[int] = set()
        for a in d.arguments:
            _change(atoms, _time(d), {a: _number(1)}, held)
        timed = _reachable(atoms, _time(d), *(_atom(atom) for atom in held))
    else:
        timed = set()
    _ask(
        all(
            atom in there or atom in timed or _has_a_value(atoms, atom, known)
            for atom in needed | ending
        ),
        _NO_DERIVATIVE,
    )
    _check_tangents(atoms, d, there | jets, known)
    return frozenset(inner | jets | fields)


_IN_A_DEFINITION = (*_OWN, "jet")
"""The kinds of atom of a definition's rates, `until` and start: those of `_OWN`, and a derivative
of a field of the statement (ADR 146), which has a value at every point."""

_ORDER = (
    "in a motion that defines numbers, a field needs one order more than its derivatives there: "
    "declare it so"
)

_COORDINATE = (
    "a field's coordinate is no unknown or argument of a motion that defines numbers: name it apart"
)


def _fields_held(atoms: Sequence[Atom], d: Definition, held: set[int]) -> set[int]:
    """The derivatives of fields in a definition's base rates, `until` and start (ADR 146).

    Each has an index i with |i| + 1 at most the field's declared order r. A field of order r has
    continuous partials through order r at every point, so a derivative of order |i| at arguments
    that are smooth formulas is C^(r - |i|), C^1 here: the rates, `until` and start are then C^1,
    as ADR 119's argument asks, for each field of the declaration; of a definition of order K,
    `_ask_smooth` asks |i| + K (ADR 151), and this set is the same at every K. It is asked directly
    of each such atom, and not by a walk: the walk of the rates and `until` refuses a jet past r
    anyway, but nothing walks a start without derivatives in an argument. A field's coordinates
    are not the definition's own unknowns or arguments, which its first line binds. Each is spent
    first.
    """
    found = {atom for atom in held if atoms[atom].jet is not None}
    if not found:
        return found
    _spend(_TERM * len(found))
    own = {*d.unknowns, *d.arguments}
    for atom in found:
        jet = atoms[atom].jet
        assert jet is not None
        _ask(_at_least(jet.order, sum(jet.index) + 1), _ORDER)
        _ask(not {axis for axis, _ in jet.coordinates} & own, _COORDINATE)
    return found


_BEFORE = "a definition holds only numbers of definitions before it, so far"

_BY_VALUE = (
    "a definition holds a number of another by its value, of that motion itself, so far: a "
    "derivative, or the value of a derivative of its motion, needs a definition of order 2"
)

_PLAIN = (
    "in a definition, a number of another is at arguments made of plain unknowns alone, so far: "
    "make any other argument a plain unknown of its own, with its rate"
)

_IN_ITS_RATES = "a number of another motion in where a definition ends is in its rates too"

_HIGHER_HELD = (
    "a definition holds no derivative of order 2 or more of a number of another motion, so far"
)


def _held_numbers(
    atoms: Sequence[Atom], d: Definition, index: int, written: set[int], held: set[int]
) -> tuple[set[int], set[int]]:
    """The numbers of earlier definitions that a definition holds, and their first jets (ADR 145).

    `written` is every atom of its rates and `until`, and `held` those of its base rates and
    `until`. A number there is of a definition before it (so the definitions are read in one pass
    and none holds itself, at any depth), of that definition's motion itself and with no `by`, and
    at arguments made of plain unknowns alone. Such a number is C^1 wherever it has a value (ADR
    119), and C^K of a definition of order K (ADR 149, 151, which `_ask_smooth` asks of an outer of
    order 2 or more), and so is a polynomial in unknowns: the walk of `_check_motion` holds it as a
    variable, and never looks inside it or its arguments. A tangent's value at the end, or a jet,
    is only C^0 for a definition of order 1, and a root in an argument may be of 0. A first jet of
    such a number, at the same arguments, may be in the rates of the derivatives in an argument,
    where the chain rule puts it: it has a value wherever the number does.

    Each atom asked of is spent first, and each jet is matched through an index of the numbers.
    """
    found = sorted(atom for atom in written if atoms[atom].follow is not None)
    if not found:
        return set(), set()
    _spend(_TERM * len(found))
    inner: set[int] = set()
    numbers: dict[tuple[int, int], list[int]] = {}
    for atom in found:
        follow = atoms[atom].follow
        assert follow is not None
        _ask(follow.extreme is None, _EXTREME_IN_RATES)
        _ask(follow.definition < index, _BEFORE)
        _ask(bool(follow.key), "a number that a motion defines has no definition yet")
        # Of order 2 or more (ADR 149): in no rate of a definition, of the motion itself or of
        # its derivatives, as nothing argues for what such a number does there yet.
        _ask(not isinstance(follow.by, tuple), _HIGHER_HELD)
        if atom not in held:
            continue
        tangents: tuple[tuple[int, int, int], ...] = follow.key[-1]  # type: ignore[assignment]
        _ask(follow.by is None and all(w != follow.unknown for _, _, w in tangents), _BY_VALUE)
        _ask(
            all(atoms[part].kind == "unknown" for part in _reachable(atoms, *atoms[atom].members)),
            _PLAIN,
        )
        inner.add(atom)
        assert follow.unknown is not None
        numbers.setdefault((follow.definition, follow.unknown), []).append(atom)
    jets: set[int] = set()
    for atom in found:
        follow = atoms[atom].follow
        assert follow is not None
        if atom in held or follow.by is None:
            continue
        # Each comparison is spent by the size of what it compares, as `_again` spends it.
        members = atoms[atom].members
        assert follow.unknown is not None
        for n in numbers.get((follow.definition, follow.unknown), []):
            _spend(_TERM + sum(len(member) for member in members))
            if atoms[n].follow.key == follow.key and atoms[n].members == members:  # type: ignore[union-attr]
                jets.add(atom)
                break
    return inner, jets


def _held_change(
    atoms: Sequence[Atom],
    formula: Polynomial,
    rates: dict[int, Polynomial],
    needed: set[int],
    held: set[int],
    along: int | None,
) -> Polynomial:
    """`_change`, with each number in `held` as a variable: still, or moving at 1 if it is `along`.

    With nothing held it is `_change` itself. Else it is the chain rule through the held numbers,
    each C^1 wherever it has a value, at plain arguments (`_held_numbers`): what the change of the
    rest needs is asked as for any formula, and their own derivatives need no atom (ADR 145).
    """
    if not held:
        return _change(atoms, formula, rates, needed)
    # Each held number is made a variable for each change, which the walk does not charge.
    _spend(_TERM * len(held))

    def first(run: _Changes) -> _Steps:
        for n in held:
            run.known[n] = _number(1) if n == along else {}
        return (yield from _formula_change(run, formula, None))

    return _run_change(atoms, rates, needed, first)


def _time(d: Definition) -> Polynomial:
    """With `timed`, the time at which a definition ends: `until` is the clock less it.

    As the prover writes a time with a division, the clock may be times what is 1 wherever the
    time has a value, such as `s * sqrt(pi) / sqrt(pi)` beside `2 erf(k1) / sqrt(pi)`. So the time
    is all of `until` but the clock's part, less (`_check_motion` asks for the rest).
    """
    return _add({}, _by_power(d.until, d.clock).get(0, {}), -1)


def _clock_part(d: Definition) -> Polynomial:
    """With `timed`, what the clock is times in `until`: 1, or what is 1 where the time has a
    value (`_check_motion`)."""
    return _by_power(d.until, d.clock).get(1, {})


_NO_DERIVATIVE = (
    "the rates, or the formula at which it ends, may have no derivative where the motion goes: "
    "what that needs is not in the rates of the motion itself"
)

_VALUE_KINDS = {"root": (">",), "inverse": (">", "!="), "log": (">",)}
"""The atoms of a start or a time that have a value only somewhere, with the facts that give one
at the arguments: a root of what is above zero, one over what is not zero, a log of what is above
zero. A root of zero has a value and no derivative, so a fact `>=` does not do (ADR 126)."""


def _values_needed(atoms: Sequence[Atom], d: Definition) -> list[int]:
    """The atoms of Decision 3 of ADR 126, inner ones first: what `values` of `ends` speaks of.

    Each root, one over something, and log of what is written, at any depth: the start of each
    unknown, tangents too, and the time with `timed`; and of what their derivatives in each
    argument with tangents need (`_change`), the base's start and the time. Read from what is
    written, and not from the derivatives alone: a tangent may start at `(a - 1) / (a - 1)`,
    which is the derivative 1 wherever it has a value, and has none at a = 1.
    """
    written = [*d.start, *([_time(d)] if d.timed else [])]
    found = _reachable(atoms, *written)
    for i in {i for _, i, _ in d.tangents}:
        for formula in [*(d.begins(x) for x in d.base()), *([_time(d)] if d.timed else [])]:
            needed: set[int] = set()
            _change(atoms, formula, {d.arguments[i]: _number(1)}, needed)
            found |= _reachable(atoms, *(_atom(atom) for atom in needed))
    return sorted(atom for atom in found if atoms[atom].kind in _VALUE_KINDS)


def _check_tangents(
    atoms: Sequence[Atom], d: Definition, there: set[int], known: dict[int, bool]
) -> None:
    """Step 4 of `_check_definitions`: each derivative in an argument is the variational one."""
    base = d.base()
    moved = [x for x in base if x != d.clock]
    pairs = {(x, i): w for x, i, w in d.tangents}
    _ask(len(pairs) == len(d.tangents), "a derivative in an argument is named twice")
    tangents = [w for _, _, w in d.tangents]
    _ask(
        len(set(tangents)) == len(tangents) and set(tangents) == set(d.unknowns) - set(base),
        "each derivative in an argument is one unknown of the motion",
    )
    for x, i, _ in d.tangents:
        _ask(
            x in moved and 0 <= i < len(d.arguments),
            "a derivative in an argument is of an unknown of the motion, but the clock",
        )
    for i in {i for _, i, _ in d.tangents}:
        _ask(
            all((x, i) in pairs for x in moved),
            "a derivative in an argument is of each unknown of the motion, but the clock",
        )
        along = {x: _atom(pairs[x, i]) for x in moved}
        along[d.arguments[i]] = _number(1)
        for x in moved:
            w = pairs[x, i]
            # What the derivative needs to have a value is asked of the rates in `_check_motion`.
            expected = _change(atoms, d.rate(x), along, set())
            _ask(
                _vanishes(atoms, _add(d.rate(w), expected, -1)),
                "the rate of a derivative in an argument is not the derivative of the rates "
                "along it",
            )
            _ask(
                _vanishes(
                    atoms,
                    _add(
                        d.begins(w),
                        _change(atoms, d.begins(x), {d.arguments[i]: _number(1)}, set()),
                        -1,
                    ),
                ),
                "a derivative in an argument does not start at the derivative of the start",
            )
    _ask(
        all(
            atom in there or _has_a_value(atoms, atom, known)
            for atom in _reachable(atoms, *(d.rate(w) for _, _, w in d.tangents))
        ),
        "the rate of a derivative in an argument has what the rates of the motion itself do not "
        "have",
    )
