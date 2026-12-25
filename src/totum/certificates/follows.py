"""Numbers that a motion defines: how long it takes, and where it is when it ends (ADR 119).

A statement about numbers may hold `follows`, motions that define numbers. `flight.s(u, h)` is
what the unknown s of the motion `flight` is at the moment at which the motion from its start at
the arguments (u, h) ends: the first moment at which a formula `until` is not below zero.
`_read_definitions` reads them and `_check_definitions` asks, before any proof is read, what
makes such a number one number. Three steps of a proof give facts about them: `_ends` gives the
numbers a value and what a `joined` with `first` says of that moment, `_at_end` what more such
statements say, and `_jet` the derivative of a number in an argument, with the moment moving.

An atom of a definition stands only for an atom of a definition that is the same as written:
`_key` is the whole of it, and `_shape` a formula of it with the unknowns named by their place.

Each look through the atoms of a statement for one that is there (`_again`, `_number_at`, `_jets`)
is charged `work._TERM` an atom before it is made, and what `_carried` makes again is kept by its
weight while it works (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import replace
from typing import TYPE_CHECKING

from .atoms import _FUNCTION_WORDS, Atom, _atoms_in
from .core import Json, Polynomial, _ask, _only
from .formulas import (
    _MOST_TIMES,
    _change,
    _exact_angle_wave,
    _exact_square_root,
    _has_a_value,
    _reachable,
    _settle_waves,
    _unknowns,
    _vanishes,
    _wave_by_laws,
)
from .polynomials import _add, _atom, _by_power, _number, _polynomial, _power, _times, _weight
from .shapes import Shape, _AsWritten, _Step, _waited
from .statements import Definition, Ending, Moment, Statement
from .words import _said
from .work import _TERM, _keeping, _spend

if TYPE_CHECKING:
    from .steps import Run

_OWN = ("unknown", "pi", "sin", "cos", "root", "inverse", "exp", "log", "atan", "erf_integral")
"""The kinds of atom that a definition, and a claim that `ends` puts in, may be made of.

Each is smooth wherever it has a value, and a root, a log, and one over something only where what
it is of is above zero, or not zero. Gamma has poles, and a floor, a least, an integral, a whole
number, and a field are not taken: what they mean at the end of another motion is not argued."""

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
            ("name", "unknowns", "of", "rates", "start", "clock", "until", "timed", "tangents"),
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
            )
        )
    for number, atom in enumerate(atoms):
        follow = atom.follow
        if follow is None:
            continue
        _ask(follow.definition < len(found), "a number is defined by no motion of the statement")
        definition = found[follow.definition]
        _ask(
            follow.unknown < len(definition.unknowns)
            and len(atom.members) == len(definition.arguments)
            and (follow.by is None or follow.by < len(definition.arguments)),
            "a number of a motion names no unknown of it, or not one argument for each of its own",
        )
        x = definition.unknowns[follow.unknown]
        _ask(
            all(
                type(atom) is int and 0 <= atom < n and atoms[atom].kind == "unknown"
                for atom in (x, *definition.arguments)
            ),
            "the unknowns and arguments of a motion that defines numbers are unknowns",
        )
        by = "" if follow.by is None else atoms[definition.arguments[follow.by]].name
        atoms[number] = replace(
            atom, name=f"{definition.name}.{atoms[x].name}", follow=replace(follow, by_name=by)
        )
    return found


def _check_definition(
    atoms: Sequence[Atom],
    definition: Definition,
    names: set[str],
    seen: set[int],
    known: dict[int, bool],
) -> None:
    """What `_check_definitions` asks of one definition by itself: its name, its unknowns and
    arguments, and its motion (steps 1 to 4 there).

    `names` and `seen` are the names, and the unknowns and arguments, of the definitions before it
    in the statement, and this one's are added. `known` is the statement's record of which atoms
    have a value whatever is true. The prover's `follow` runs this too, on the definition as it
    writes it, so that it refuses what is refused here, in the same words (ADR 134).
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
    _check_motion(atoms, definition, known)


def _check_definitions(s: Statement) -> None:
    """Ask what makes each number that a definition gives one number, wherever it has a value.

    1. **Shape.** A plain name, one for each definition. Its unknowns and arguments are distinct
       unknowns of no other definition, with no declared bound, each unknown has one rate and one
       start, and one of them is a clock: the rate the number 1, the start 0, in no other rate.
    2. **Closed.** The rates and `until` are made of its unknowns and arguments, the start of the
       arguments alone, and with `timed` the time at which it ends too. So each number that it
       defines is made of its arguments alone.
    3. **Smooth.** Every atom of the rates and of `until` is of `_OWN`; the start and the time are
       sums of products of the arguments, numbers, and pi. Each atom that the derivative of a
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
       nor in the arguments of a number. What is given speaks of no number that a motion defines.

    Then the motion of the base from the start at A is the only one (its rates are C^1 where they
    have a value), and goes on as long as it does with the tangents beside it. See `_ends` for
    when a number has a value, and `_jet` for its derivative.
    """
    atoms, seen = s.atoms, set[int]()
    names = set[str]()
    for definition in s.follows:
        _check_definition(atoms, definition, names, seen, s.values)
    outside = [*_said(s), *s.rates.values(), *(_atom(x) for x in (*s.rates, *s.fixed))]
    outside += [member for atom in atoms if atom.follow is not None for member in atom.members]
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
    # Each definition's key is worked out once, however many numbers it defines.
    keys: dict[int, tuple[object, ...]] = {}
    for number, atom in enumerate(atoms):
        if atom.follow is not None:
            # Read across statements as the whole definition (`steps._atom_key`), as in `Placed`.
            index = atom.follow.definition
            if index not in keys:
                keys[index] = _key(atoms, s.follows[index])
            atoms[number] = atom = replace(atom, follow=replace(atom.follow, key=keys[index]))
        follow = atom.follow
        if follow is None or follow.by is None:
            continue
        definition = s.follows[follow.definition]
        x = definition.unknowns[follow.unknown]
        _ask(
            x in definition.base(),
            "only a number of the motion itself has a derivative in an argument, so far",
        )
        _spend(_TERM * len(definition.tangents))
        _ask(
            any(i == follow.by for _, i, _ in definition.tangents),
            "a derivative in an argument needs the derivatives of the motion in it: give them",
        )


_IN_RATES = ("lasts", "happens", "hits", "eventually", "joined")
"""The rules whose rates may hold a number that a motion defines, by its value (ADR 120)."""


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
        return replace(
            s, start=[], throughout=[], endings=said_less(s.endings), assumed=said_less(s.assumed)
        )
    if s.rule == "tells":
        return replace(s, endings=said_less(s.endings))
    return s


def _ask_where_they_are(s: Statement) -> None:
    """Decision 1 of ADR 126: a number that a motion defines is only in the parts that
    `_without_held` leaves out, and in the rates of the five rules of ADR 120, by its value and
    not as a derivative.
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
    _ask(
        all(
            atoms[atom].follow is None or atoms[atom].follow.by is None  # type: ignore[union-attr]
            for atom in _reachable(atoms, *s.rates.values())
        ),
        "a derivative of a number that a motion defines is in no rate: it needs a motion of "
        "order 2, so far",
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


def _check_motion(atoms: Sequence[Atom], d: Definition, known: dict[int, bool]) -> None:
    """Steps 1 to 4 of `_check_definitions`, for one definition. `known` is the statement's
    record of which atoms have a value whatever is true (`_has_a_value`)."""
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
    _ask(
        all(atoms[atom].kind in _OWN for atom in _reachable(atoms, *d.rates, d.until)),
        "a motion that defines numbers has rates made of sums, products, roots, one over, waves, "
        "e, logs, atan and erf",
    )
    _ask(
        all(atoms[atom].kind in _OWN for atom in _reachable(atoms, *d.start)),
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
    there = _reachable(atoms, *(d.rate(x) for x in base))
    needed: set[int] = set()
    for formula in (*(d.rate(x) for x in base), d.until):
        for y in (*base, *d.arguments):
            _change(atoms, formula, {y: _number(1)}, needed)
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
            for atom in needed | _reachable(atoms, d.until)
        ),
        _NO_DERIVATIVE,
    )
    _check_tangents(atoms, d, there, known)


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


# --- As written. ---


def _written(atoms: Sequence[Atom], names: Mapping[int, object]) -> _AsWritten:
    """The shapes of the formulas of a list of atoms as written, with each unknown named by
    `names` and each other atom by what it is (`shapes._AsWritten`), each atom worked out once.

    Two formulas of two statements have one shape exactly when they are the same as written: the
    same atoms, with the same polynomial in them. A formula that is the same only where both have
    a value has another shape, as `1` and `(v - 5) / (v - 5)` do. Only the kinds of `_OWN` are
    taken.
    """
    return _AsWritten(atoms, names, _OWN)


def _shape(atoms: Sequence[Atom], a: Polynomial, names: Mapping[int, object]) -> Shape:
    """A formula, with each unknown named by `names` and each other atom by what it is: see
    `_written`, for many formulas of one list."""
    return _written(atoms, names).formula(a)


def _places(d: Definition) -> dict[int, object]:
    """Each unknown and argument of a definition, named by its place."""
    named: dict[int, object] = {x: ("u", k) for k, x in enumerate(d.unknowns)}
    named |= {a: ("a", j) for j, a in enumerate(d.arguments)}
    return named


def _key(atoms: Sequence[Atom], d: Definition) -> tuple[object, ...]:
    """The whole of a definition, as written: two definitions are one exactly if this is one.

    Its last part is the derivatives in arguments, by place (`formulas._change` reads them).
    """
    written = _written(atoms, _places(d))
    places = {x: k for k, x in enumerate(d.unknowns)}
    return (
        d.name,
        len(d.unknowns),
        len(d.arguments),
        tuple(written.formula(rate) for rate in d.rates),
        tuple(written.formula(at) for at in d.start),
        places[d.clock],
        written.formula(d.until),
        d.timed,
        tuple(sorted((places[x], i, places[w]) for x, i, w in d.tangents)),
    )


def _same_number(run: Run, there: Statement, atom: Atom, value: Polynomial) -> Polynomial:
    """A number that a motion defines there stands only for one of the same definition here.

    It is the same number of a definition with the same key, and at the arguments put in. A
    definition that has another rate, start or end is another motion, so its numbers are others,
    whatever its name is (ADR 119). Gives the atom here.
    """
    assert atom.follow is not None
    lone = _only_atom(value)
    here = None if lone is None else run.atoms[lone]
    _ask(
        here is not None and here.follow is not None,
        "a number that a motion defines may stand only for the same number",
    )
    assert here is not None and here.follow is not None and lone is not None
    mine, theirs = here.follow, atom.follow
    _ask(
        0 <= mine.definition < len(run.definitions),
        "a number that a motion defines stands for one whose motion is not defined here",
    )
    _ask(
        (mine.unknown, mine.by) == (theirs.unknown, theirs.by)
        and _key(run.atoms, run.definitions[mine.definition])
        == _key(there.atoms, there.follows[theirs.definition]),
        "a number that a motion defines may stand only for the same number of the same motion, "
        "as written",
    )
    return _atom(lone)


def _placed_number(
    run: Run, there: Statement, atom: Atom, entry: Json, put: Callable[[Polynomial], Polynomial]
) -> Polynomial:
    """What `Placed` puts in for a number that a motion defines there: the same number here.

    It need not have a value yet: a claim that uses it there gives it one. Its arguments do.
    """
    found = _polynomial(entry, len(run.atoms))
    _ask(
        all(
            _atoms_in(member) <= run.exist
            for n in _atoms_in(found)
            for member in run.atoms[n].members
        ),
        "it uses what may have no value",
    )
    value = _same_number(run, there, atom, found)
    number = run.atoms[next(iter(_atoms_in(value)))]
    _ask(
        all(
            run.same(mine, put(theirs))
            for mine, theirs in zip(number.members, atom.members, strict=True)
        ),
        "a number that a motion defines is put in at other arguments",
    )
    return value


def _only_atom(value: Polynomial) -> int | None:
    if len(value) != 1:
        return None
    [(monomial, number)] = value.items()
    if number != 1 or len(monomial) != 1 or monomial[0][1] != 1:
        return None
    return monomial[0][0]


# --- One formula of a table in another, with formulas for its unknowns. ---


def _carried(
    there: Sequence[Atom], here: Sequence[Atom], a: Polynomial, put: Mapping[int, Polynomial]
) -> Polynomial:
    """A formula there, with `put` for each of its unknowns, and each other atom made again here.

    An atom that is made of others is the atom here of the same kind, and of exactly what it is of
    there with all of that put in, or the exact value at a known angle or number, as `_at` makes
    one at an end. A wave that has no atom of its own is made by the laws of `_wave_by_laws`. Only
    the kinds of `_OWN` are made again, and an unknown with nothing in `put` is refused.

    Each atom is made once. Each step that needs an atom made asks for it (`yield`), and waits on
    a list of its own while it is made, not in a call: so the atoms are made, and refused, in the
    order of the steps, and no depth of atoms reaches Python's limit on nested calls. What each is
    made into is kept by its weight while this works, as the memo holds it.
    """
    made: dict[int, Polynomial] = {}
    on_the_way: set[int] = set()
    with _keeping() as kept:

        def atom(n: int) -> _Step:
            if n not in made:
                _spend(_TERM)
                one = there[n]
                if n in put:
                    made[n] = put[n]
                elif one.kind == "unknown":
                    _ask(n in put, "it speaks of an unknown that is not of the motion")
                    made[n] = put[n]
                elif one.kind == "pi":
                    _spend(_TERM * len(here))
                    pi = next((k for k, b in enumerate(here) if b.kind == "pi"), None)
                    _ask(pi is not None, "an atom at the end is not in the list of atoms")
                    assert pi is not None
                    made[n] = _atom(pi)
                else:
                    _ask(
                        one.kind in _OWN,
                        "it speaks of an atom of a kind that the motion does not take",
                    )
                    _ask(n not in on_the_way, "an atom is made of itself")
                    on_the_way.add(n)
                    of = yield from formula(one.of)
                    on_the_way.discard(n)
                    made[n] = _again(here, one.kind, of)
                kept.add(_weight(made[n]))
            return made[n]

        def formula(p: Polynomial) -> _Step:
            total: Polynomial = {}
            for monomial, number in p.items():
                part = _number(number)
                for n, power in monomial:
                    value = made[n] if n in made else (yield n)
                    part = _times(part, _power(value, power))
                total = _add(total, part)
            return total

        return _waited(formula(a), atom)


def _again(here: Sequence[Atom], kind: str, of: Polynomial) -> Polynomial:
    """The atom here of a kind, of a formula: its exact value, or the one in the list."""
    exact = _exact_angle_wave(here, kind, of) if kind in ("sin", "cos") else None
    if exact is not None:
        return _number(exact)
    if kind == "inverse" and set(of) <= {()}:
        _ask(bool(of), "one over zero has no value")
        return _number(1 / of[()])
    if kind == "root" and (square := _exact_square_root(of)) is not None:
        return _number(square)
    if kind == "root" and not of:
        return {}
    if kind in ("atan", "erf_integral") and not of:
        return {}
    if kind == "exp" and not of:
        return _number(1)
    if kind == "log" and of == _number(1):
        return {}
    # A look through the atoms, and a comparison, term by term, with each of the kind.
    _spend(_TERM * len(here))
    same = None
    for n, b in enumerate(here):
        if b.kind == kind:
            _spend(_TERM + len(of))
            if b.of == of:
                same = n
                break
    if same is None and kind in ("sin", "cos"):
        # A wave of many times an angle is as many uses of the addition law: as at an end, it is
        # refused past `formulas._MOST_TIMES`.
        return _settle_waves(here, _wave_by_laws(here, kind, of, most=_MOST_TIMES))
    _ask(same is not None, "an atom at the end is not in the list of atoms")
    assert same is not None
    return _atom(same)


# --- The steps. ---


def _definition(run: Run, number: Json) -> tuple[int, Definition]:
    _ask(
        type(number) is int and 0 <= number < len(run.definitions),
        "the statement has no such motion that defines numbers",
    )
    return number, run.definitions[number]


def _arguments(run: Run, d: Definition, at: Json) -> tuple[Polynomial, ...]:
    _ask(
        isinstance(at, list) and len(at) == len(d.arguments),
        "a number of a motion is at one formula for each of its arguments",
    )
    return tuple(run.read(one) for one in at)


def _number_at(
    run: Run, number: int, unknown: int, at: Sequence[Polynomial], by: int | None
) -> int | None:
    """The atom of the number of a definition's unknown at these arguments, if there is one."""
    _spend(_TERM * len(run.atoms))
    for n, one in enumerate(run.atoms):
        follow = one.follow
        if (
            follow is not None
            and (follow.definition, follow.unknown, follow.by) == (number, unknown, by)
            and all(_atoms_in(member) <= run.exist for member in one.members)
            and all(run.same(mine, theirs) for mine, theirs in zip(one.members, at, strict=True))
        ):
            return n
    return None


def _at_the_end(
    run: Run, number: int, d: Definition, at: Sequence[Polynomial]
) -> dict[int, Polynomial]:
    """Each unknown of a definition as its number at these arguments, and each argument as its
    formula, for those that the list of atoms has."""
    put: dict[int, Polynomial] = dict(zip(d.arguments, at, strict=True))
    for k, x in enumerate(d.unknowns):
        found = _number_at(run, number, k, at, None)
        if found is not None:
            put[x] = _atom(found)
    return put


def _cited(
    run: Run, d: Definition, number: Json, names: Json, word: str
) -> tuple[Statement, dict[int, int], dict[int, object]]:
    """A statement that a step cites about the motion of a definition, and which unknown is which.

    `names` has, for each unknown of the definition and then each argument, the unknown there, or
    null for one that is not there. The unknowns that are there are those of the base or all of
    them, and their rates are the definition's as written. Its fixed unknowns are the arguments that
    are there, nothing else is in it, and none has a bound. It takes nothing for true at every
    moment, and no premise at every point.
    """
    _ask(type(number) is int and 0 <= number < len(run.statements), "no such statement yet")
    other = run.statements[number]
    own = (*d.unknowns, *d.arguments)
    _ask(
        isinstance(names, list) and len(names) == len(own),
        f"`{word}` names the unknown there of each unknown and argument of the motion",
    )
    which: dict[int, int] = {}
    for mine, theirs in zip(own, names, strict=True):
        if theirs is None:
            continue
        _ask(
            type(theirs) is int
            and 0 <= theirs < len(other.atoms)
            and other.atoms[theirs].kind == "unknown"
            and other.atoms[theirs].above is None
            and other.atoms[theirs].below is None
            and other.atoms[theirs].range is None,
            f"`{word}` names unknowns there that are plain unknowns with no bound",
        )
        which[mine] = theirs
    _ask(len(set(which.values())) == len(which), f"`{word}` names one unknown there twice")
    moving = [x for x in d.unknowns if x in which]
    _ask(
        set(moving) in (set(d.base()), set(d.unknowns)),
        f"what `{word}` cites is about the motion itself, or about it with its derivatives",
    )
    named = {which[x]: place for x, place in _places(d).items() if x in which}
    _ask(
        other.rates.keys() == {which[x] for x in moving},
        f"what `{word}` cites is about another motion: it has other unknowns that move",
    )
    there, here = _written(other.atoms, named), _written(run.atoms, _places(d))
    for x in moving:
        _ask(
            there.formula(other.rates[which[x]]) == here.formula(d.rate(x)),
            f"what `{word}` cites is about another motion, as written: the rate of "
            f"{run.atoms[x].name} is another",
        )
    _ask(
        other.fixed == {which[a] for a in d.arguments if a in which},
        f"what `{word}` cites holds other numbers fixed than the arguments of the motion",
    )
    said = [*_said(other), *([other.stretch[1]] if other.stretch is not None else [])]
    _ask(
        _unknowns(other.atoms, *said) <= set(named),
        f"what `{word}` cites speaks of an unknown that is not of the motion",
    )
    _ask(
        not other.throughout and not other.everywhere and not other.limits and not other.at_once,
        f"what `{word}` cites takes something for true at every moment",
    )
    _ask(not other.open, f"what `{word}` cites is not shown")
    return other, which, named


def _ask_given(
    run: Run, other: Statement, which: dict[int, int], at: Mapping[int, Polynomial], facts: Json
) -> None:
    """What the cited statement is given, with the arguments put in, is a fact here."""
    put = {which[a]: value for a, value in at.items() if a in which}
    _ask(
        isinstance(facts, list) and len(facts) == len(other.given),
        "each claim that is needed has to be shown",
    )
    for (kind, of), number in zip(other.given, facts, strict=True):
        _ask_fact(run, kind, _carried(other.atoms, run.atoms, of, put), number)


def _ask_fact(run: Run, kind: str, formula: Polynomial, number: Json) -> None:
    known, here = run.fact(number)
    good = known == kind or (known, kind) in ((">", ">="), ("==", ">="), (">", "!="))
    _ask(good and run.same(formula, here), "a claim that is needed is missing")


def _ask_first(run: Run, d: Definition, other: Statement, named: dict[int, object]) -> None:
    """A `joined` with `first`, from exactly the start of the definition, at its end formula."""
    _ask(
        other.rule == "joined" and other.first is not None and other.first[0] == ">=",
        "`ends` cites a joined with first=g >= 0 about the moment at which the motion ends",
    )
    assert other.first is not None
    mine = _places(d)
    theirs, ours = _written(other.atoms, named), _written(run.atoms, mine)
    _ask(
        theirs.formula(other.first[1]) == ours.formula(d.until),
        "what `ends` cites is about the first moment of another formula",
    )
    moving = [x for x in d.unknowns if mine[x] in named.values()]
    sides = [
        (
            ours.formula(_add(_atom(x), d.begins(x), -1)),
            ours.formula(_add(d.begins(x), _atom(x), -1)),
        )
        for x in moving
    ]
    begun: set[int] = set()
    for kind, of in other.start:
        found = theirs.formula(of)
        which = [k for k, pair in enumerate(sides) if found in pair]
        _ask(
            kind == "==" and bool(which), "what `ends` cites starts somewhere else than the motion"
        )
        begun.add(which[0])
    _ask(
        len(other.start) == len(moving) == len(begun),
        "what `ends` cites starts somewhere else than the motion",
    )


def _ends(run: Run, step: Sequence[Json]) -> None:
    """`["ends", d, at, first, names, given, goes, names, given, start, below]` (ADR 119).

    The numbers of the definition at the arguments `at` get a value, and the facts are: the clock
    at the end is above 0, and not past the time h of `goes`; and each claim of `first` at that
    moment, with the numbers put in for the unknowns.

    `first` is a `joined` with `first=g >= 0`, where g is `until`, about the motion as written
    (`_cited`), from exactly its start, with one claim of what is so at the moment that is, as
    written there, the rate of g above zero. `goes` is a `lasts_for` about it, as written, whose
    clock is the clock, with `g >= 0` among what is so when the clock is its time h. The given of
    each, with the arguments put in, is a fact here, and so is each claim of the start of `goes`
    (but that the clock is 0), at the start of the definition at `at`; `below` is the fact that g
    is below zero at that start.

    **Why that is enough.** Let A be `at`. The start of the definition at A is one state, and the
    motion from it is the only one (`_check_definitions`). By `goes`, it goes on at least until
    the clock is h, and g >= 0 then. At the start g < 0. The moments at which g >= 0 are closed,
    as g has a value along the motion and no jump (its atoms are in the rates), so there is a
    first one, t*, with 0 < t* <= h. `first` speaks of this motion: its rates, start and g are the
    definition's as written, so its motion is this one, and is not one that goes on where this
    one ends. It takes nothing for true at every moment, so at t* its claims hold, and one says
    that g rises there: g crosses zero and does not only touch it. So A is where the numbers have
    a value, and each is what its unknown is at t*. The tangents go on as long as the motion does
    (ADR 116). Each claim is made of the unknowns and arguments, with atoms of `_OWN` (`_carried`
    refuses others), so with the numbers put in it says of them what it said of the motion at t*.
    Each atom of such a claim has a value at t*, as it has one in its proof there.
    """
    _ask(len(step) in (11, 12), "the step `ends` has ten parts, or eleven with `values`")
    _, number, at, first, names, given, goes, goes_names, goes_given, begins, below = step[:11]
    index, d = _definition(run, number)
    values = _arguments(run, d, at)
    at_args = dict(zip(d.arguments, values, strict=True))
    _ask_start_has_values(run, d, at_args, step[11] if len(step) == 12 else None)
    other, which, named = _cited(run, d, first, names, "ends")
    _ask_first(run, d, other, named)
    _ask_given(run, other, which, at_args, given)
    rate = _change(run.atoms, d.until, {x: d.rate(x) for x in d.base()}, set())
    # With `timed`, the rate of `until` is what the clock is times, which is 1 wherever the time
    # has a value (`_check_motion`), and `values` shows that it has one at `at`.
    steady = d.timed and _vanishes(run.atoms, _add(rate, _number(1), -1))
    if not (set(rate) == {()} and rate[()] > 0) and not steady:
        mine = {theirs: _atom(own) for own, theirs in which.items()}
        crossing = [
            of
            for kind, of in other.goal
            if kind == ">"
            and _vanishes(run.atoms, _add(_carried(other.atoms, run.atoms, of, mine), rate, -1))
        ]
        _ask(
            bool(crossing),
            "the first moment has to be a crossing: say in `once` that the rate of the formula "
            "is above zero then",
        )
    lasting, lasting_which, lasting_named = _cited(run, d, goes, goes_names, "goes")
    _ask(
        lasting.rule == "lasts_for" and lasting.stretch is not None,
        "`goes` cites a lasts_for, that the motion goes on for a time",
    )
    assert lasting.stretch is not None
    clock, time = lasting.stretch
    _ask(clock == lasting_which[d.clock], "the clock of what `goes` cites is the clock")
    theirs, ours = _written(lasting.atoms, lasting_named), _written(run.atoms, _places(d))
    _ask(
        any(
            kind == ">=" and theirs.formula(of) == ours.formula(d.until)
            for kind, of in lasting.goal
        ),
        "what `goes` cites says that the formula at which the motion ends is not below zero when "
        "the clock is its time",
    )
    _ask_given(run, lasting, lasting_which, at_args, goes_given)
    start = {x: _carried(run.atoms, run.atoms, d.begins(x), at_args) for x in d.unknowns}
    put = {lasting_which[x]: start[x] for x in lasting_which if x in start}
    put |= {lasting_which[a]: value for a, value in at_args.items() if a in lasting_which}
    # The first claim of its start is that the clock is 0, which `_check_lasts_for` asks
    # (stretches.py), and the clock starts at 0 here too. Each other claim is shown below.
    _ask(
        bool(lasting.start) and lasting.start[0] == ("==", _atom(clock)),
        "what `goes` cites starts with its clock at 0",
    )
    _ask(
        isinstance(begins, list) and len(begins) == len(lasting.start) - 1,
        "each claim that is needed has to be shown",
    )
    for (kind, of), fact in zip(lasting.start[1:], begins, strict=True):
        _ask_fact(run, kind, _carried(lasting.atoms, run.atoms, of, put), fact)
    level = _carried(run.atoms, run.atoms, d.until, {**at_args, **start})
    _ask_fact(run, ">", _add({}, level, -1), below)
    deadline = _carried(lasting.atoms, run.atoms, time, put)
    found = {
        n
        for k in range(len(d.unknowns))
        if (n := _number_at(run, index, k, values, None)) is not None
    }
    run.exist |= found
    run._waves_follow()
    end = _number_at(run, index, d.unknowns.index(d.clock), values, None)
    _ask(
        end is not None,
        f"the moment at which it ends, {d.name}.{run.atoms[d.clock].name}, is not in the list of "
        "atoms",
    )
    assert end is not None
    run.facts.append((">", _atom(end)))
    run.facts.append((">=", _add(deadline, _atom(end), -1)))
    _put_claims(run, other, which, _at_the_end(run, index, d, values))


def _ask_start_has_values(
    run: Run, d: Definition, at: Mapping[int, Polynomial], facts: Json | None
) -> None:
    """`values` of `ends`: at the arguments, each atom of `_values_needed` has a value (ADR 126).

    One fact for each, in their order: of what a root or a log is of, that it is above zero; of
    what one over something is of, that it is above zero or not zero. Each is compared with what
    the atom is of, with the arguments put in, as it is written: a root of an exact 0 is still
    asked for `0 > 0`, which no proof shows. A file whose start and time have none has no
    `values`, as before.

    **Why.** These are strict and continuous, so they hold near the arguments, and there the start
    and the time, and their derivatives, are smooth: so the set where the numbers have a value is
    open, and the numbers are C^1 on it, as ADR 119 argues for a start that is a polynomial.
    """
    wanted = _values_needed(run.atoms, d)
    if not wanted:
        _ask(facts is None, "a start and a time without roots, one over or logs need no `values`")
        return
    _ask(
        isinstance(facts, list) and len(facts) == len(wanted),
        "`values` has one fact for each root, one over something and log of the start and the "
        "time, in their order",
    )
    assert isinstance(facts, list)
    for atom, number in zip(wanted, facts, strict=True):
        one = run.atoms[atom]
        known, shown = run.fact(number)
        _ask(
            known in _VALUE_KINDS[one.kind]
            and run.same(shown, _carried(run.atoms, run.atoms, one.of, at)),
            "the start or the time may have no value at these arguments: show that each root and "
            "log there is of what is above zero, and each one over something of what is not zero",
        )


def _put_claims(
    run: Run, other: Statement, which: dict[int, int], put: dict[int, Polynomial]
) -> None:
    """Each claim of what a `joined` with `first` says at the moment, of the numbers here."""
    there = {which[x]: value for x, value in put.items() if x in which}
    for kind, of in other.goal:
        claim = _carried(other.atoms, run.atoms, of, there)
        # It holds at the end, where each atom of it had a value in its proof.
        run.exist |= _reachable(run.atoms, claim)
        run._waves_follow()
        run.facts.append((kind, claim))


def _at_end(run: Run, step: Sequence[Json]) -> None:
    """`["at_end", d, at, first, names, given]`: what more a `joined` with `first` says.

    The numbers at `at` have a value already (`_ends`). `first` is about the motion as written,
    from its start, at the moment at which it ends, as for `_ends`, but with no claim of a
    crossing: that moment is the one that `_ends` showed to be the first. Its claims are facts,
    with the numbers put in.
    """
    _ask(len(step) == 6, "the step `at_end` has five parts")
    _, number, at, first, names, given = step
    index, d = _definition(run, number)
    values = _arguments(run, d, at)
    end = _number_at(run, index, d.unknowns.index(d.clock), values, None)
    _ask(
        end is not None and end in run.exist,
        "the numbers of the motion at these arguments have no value: show that it ends first",
    )
    other, which, named = _cited(run, d, first, names, "at_end")
    _ask_first(run, d, other, named)
    _ask_given(run, other, which, dict(zip(d.arguments, values, strict=True)), given)
    _put_claims(run, other, which, _at_the_end(run, index, d, values))


def _jet(run: Run, step: Sequence[Json]) -> None:
    """`["jet", atom]`: the derivative of a number in an argument, with the moment moving.

    Let t*(a) be the moment at which the motion ends, x(t, a) the unknown at the time t after the
    start at the arguments a, f the rates, G the gradient of g in the state, and w the tangents
    along the argument a_i. The derivative of x(t*(a), a) in a_i is w_x + f_x dt*/da_i, and g = 0
    at t* gives (G . f) dt*/da_i + G . w + dg/da_i = 0. So the fact is, at the end:

    - for the clock, whose number is t*: `J (G . f) + G . w + dg/da_i == 0`;
    - for another unknown: `J - w_x - f_x J_s == 0`, with J_s that of the clock, which has to have
      a value first.

    **Why.** The numbers have a value at A (`_ends`), so A is in the set where they do, which is
    open, and on it they are continuously differentiable: the rates and g are C^1 in the state and
    the arguments together (`_check_definitions`), the flow is C^1 in the start and the arguments
    (Hartman, ODE, V, Theorem 3.1), and G . f is above zero at t*, so the implicit function theorem
    gives t* as a C^1 function near A. The derivative of the flow in a_i at a fixed time is the
    tangent w, from the derivative of the start, as the rates of w are the variational equations
    with the term df/da_i (`_check_tangents`). The chain rule gives the formulas. At the end, each
    atom of the rates has a value, as the motion obeys them there, and each atom that the
    derivative of g needs is in the rates or always has one, so each atom of the facts has one.
    """
    _ask(len(step) == 2 and type(step[1]) is int and 0 <= step[1] < len(run.atoms), "no such atom")
    atom = step[1]
    one = run.atoms[atom]
    follow = one.follow
    _ask(
        follow is not None and follow.by is not None, "a jet step is of a derivative in an argument"
    )
    assert follow is not None and follow.by is not None
    index, d = _definition(run, follow.definition)
    values = tuple(one.members)
    _ask(all(_atoms_in(member) <= run.exist for member in values), "it uses what may have no value")
    end = _number_at(run, index, d.unknowns.index(d.clock), values, None)
    _ask(
        end is not None and end in run.exist,
        "the numbers of the motion at these arguments have no value: show that it ends first",
    )
    put = _at_the_end(run, index, d, values)
    i, base = follow.by, d.base()
    moved = [x for x in base if x != d.clock]
    tangents = {x: w for x, j, w in d.tangents if j == i}
    _ask(
        all(y in put for y in base) and all(tangents[x] in put for x in moved),
        "the numbers of the motion and of its derivatives at the end are not all in the list of "
        "atoms",
    )
    along = {x: _atom(tangents[x]) for x in moved}
    along[d.arguments[i]] = _number(1)
    x = d.unknowns[follow.unknown]
    if x == d.clock:
        crossing = _change(run.atoms, d.until, {y: d.rate(y) for y in base}, set())
        moves = _change(run.atoms, d.until, along, set())
        fact = _add(_times(_atom(atom), crossing), moves)
    else:
        moment = _number_at(run, index, d.unknowns.index(d.clock), values, i)
        _ask(
            moment is not None and moment in run.exist,
            "the derivative of a number needs that of the moment at which it ends first",
        )
        assert moment is not None
        fact = _add(_atom(atom), _atom(tangents[x]), -1)
        fact = _add(fact, _times(d.rate(x), _atom(moment)), -1)
    shown = _carried(
        run.atoms, run.atoms, fact, put | {atom: _atom(atom)} | _jets(run, index, i, values)
    )
    # The fact says what the derivative is only if it is in it: the rate of g is not 0 at the end.
    _ask(atom in _atoms_in(shown), "the derivative is not in what it would be")
    run.exist |= _reachable(run.atoms, shown) | {atom}
    run._waves_follow()
    run.facts.append(("==", shown))


def _jets(run: Run, index: int, by: int, at: Sequence[Polynomial]) -> dict[int, Polynomial]:
    """Each derivative atom in the argument at `by`, at these arguments, as itself."""
    _spend(_TERM * len(run.atoms))
    return {
        n: _atom(n)
        for n, one in enumerate(run.atoms)
        if one.follow is not None
        and (one.follow.definition, one.follow.by) == (index, by)
        and all(run.same(mine, theirs) for mine, theirs in zip(one.members, at, strict=True))
    }
