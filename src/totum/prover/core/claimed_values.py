"""Numbers that a motion defines in what `claimed_everywhere` claims, asked as `certificates/` asks.

In a stated `same_for_all`, what is claimed at every point of a chosen field may hold a number
that a motion defines, as `drift.end(x)(Z(q), q) - Z(q) == 0` (ADR 156). `_ask_claimed_values`
asks of such a premise what `certificates.fields_chosen._ask_premises_claimed` and
`certificates.claimed_values` ask of it, in their words and their order, before the file is
written: no chosen number inside one; no field read through its motion; not in a shown
`same_for_all`; and a polynomial around each and in its arguments. The rule of names of
`claimed_everywhere` leaves such a number, a function of one, and what they are made of, to this
(`_left_to_the_shape`),
unless it names a plain unknown outside the lists: that is refused by its name, as before W8-D,
where the checker says its words of the lists.
"""

from collections.abc import Container, Iterable, Sequence

from totum.certificates.claimed_values import (
    _NOT_AT_POLYNOMIALS,
    _SAID_NOT_SHOWN,
    _read_through,
)
from totum.errors import ChemError
from totum.prover.core.bounds import _ask_template_tangents, _Bounded
from totum.prover.core.claims import Claim, _ask_its_tangents
from totum.prover.core.state import _Name
from totum.prover.core.unknowns import Unknown, _all_names_in, _is_unknown, _parts_of
from totum.prover.polynomials import Polynomial

_PLAIN_FACTOR = (
    "what is claimed of the numbers has one inside a root, a division, or another atom, so far: "
    "write each as a plain factor"
)
"""As `certificates.fields_chosen._ask_premises_claimed` says it of a chosen number inside an
atom."""


def _names_of(formulas: Iterable[Unknown]) -> list[_Name]:
    """Every name that these formulas reach, as the checker's walk of their atoms does."""
    return _all_names_in(*(part for one in formulas for part in _parts_of(one)))


def _defined_names(formulas: Iterable[Unknown]) -> list[_Name]:
    """The numbers that a motion defines among the names of these formulas, at any depth, also
    under a root, a wave or another function, as the checker's walk of atoms finds them."""
    return [name for name in _every_name(formulas) if name.follow is not None]


def _arguments_of(name: _Name) -> tuple[Unknown, ...]:
    """The arguments of a number that a motion defines, or of a jet of a field."""
    if name.follow is not None:
        return name.follow.arguments
    assert name.jet is not None
    return tuple(name.jet.arguments)


def _inside(name: _Name) -> list[Polynomial]:
    """What one name is made of beside what `_all_names_in` walks: under a root, one over, e to a
    power, a log, a wave or another function."""
    found = [
        one
        for one in (name.square, name.inverse, name.exp, name.log, name.analytic_of)
        if one is not None
    ]
    found += list(name.least or ())
    found += [
        part for one in (name.wave_angle, name.arg) if one is not None for part in _parts_of(one)
    ]
    return found


def _every_argument(names: Iterable[_Name]) -> list[Unknown]:
    """The arguments of these numbers that a motion defines and jets, and of each such number
    and jet in them, at any depth, each name once: what the checker reaches under them."""
    found: list[Unknown] = []
    seen: set[int] = set()
    waiting = list(names)
    while waiting:
        name = waiting.pop()
        if name.number in seen:
            continue
        seen.add(name.number)
        arguments = _arguments_of(name)
        found += arguments
        waiting += [
            one for one in _names_of(arguments) if one.follow is not None or one.jet is not None
        ]
    return found


def _every_name(formulas: Iterable[Unknown]) -> list[_Name]:
    """Every name that these formulas reach, also under a root, a log, a wave or another
    function, each once, in the order of their numbers."""
    found: dict[int, _Name] = {}
    waiting = [part for one in formulas for part in _parts_of(one)]
    while waiting:
        for one in _all_names_in(waiting.pop()):
            if one.number not in found:
                found[one.number] = one
                waiting += _inside(one)
    return [found[n] for n in sorted(found)]


def _beneath(name: _Name) -> list[_Name]:
    """Every name that one name is made of, at any depth: its arguments, and what is under it."""
    arguments = (
        [part for one in _arguments_of(name) for part in _parts_of(one)]
        if name.follow is not None or name.jet is not None
        else []
    )
    found: dict[int, _Name] = {}
    waiting = [*_inside(name), *arguments]
    while waiting:
        for one in _all_names_in(waiting.pop()):
            if one.number not in found:
                found[one.number] = one
                waiting += _inside(one)
    return [found[n] for n in sorted(found)]


def _left_to_the_shape(formulas: Iterable[Unknown], allowed: Container[int]) -> set[int]:
    """The names that `claimed_everywhere`'s rule of names leaves to `_ask_claimed_values`: each
    number that a motion defines, or function of one, whose plain unknowns are all allowed, and
    all that it is made of. The checker asks the lists of every atom first, and the shape of
    these after (ADR 156); one that names a plain unknown outside the lists is named there. A
    field that is not chosen was refused before, at any depth."""
    everything = _every_name(formulas)
    defined = {name.number for name in everything if name.follow is not None}
    left: set[int] = set()
    if not defined:
        return left
    for name in everything:
        if name.follow is None and not _reaches(name, defined):
            continue
        beneath = _beneath(name)
        if all(not _is_unknown(part) or part.number in allowed for part in beneath):
            left |= {name.number, *(part.number for part in beneath)}
    return left


def _reaches(name: _Name, numbers: set[int]) -> bool:
    """Whether a name is made of one of `numbers`, at any depth."""
    waiting, seen = _inside(name), {name.number}
    while waiting:
        for one in _all_names_in(waiting.pop()):
            if one.number in numbers:
                return True
            if one.number not in seen:
                seen.add(one.number)
                waiting += _inside(one)
    return False


def _ask_tangents_when_shown(formulas: Iterable[Unknown]) -> None:
    """In a shown `same_for_all`, refuse a first derivative with no tangents of a number that a
    motion defines in what is claimed, before anything else is asked of the premise. The statement
    inside is not open, so the checker refuses it as it reads the motion, before it reads what is
    claimed (`follows._check_definitions`, ADR 155); in a stated one it is said, and taken. So
    also in a bound's template, which is refused after this (review F4)."""
    formulas = list(formulas)
    for name in _defined_names(formulas):
        _ask_its_tangents(name)
    for name in _every_name(formulas):
        if isinstance(name.bound, _Bounded):
            _ask_template_tangents(name.bound)


def _ask_claimed_values(
    claims: Sequence[Claim],
    where: Sequence[Claim],
    lists: Iterable[int],
    shown: bool,
    listed: Container[int] = (),
) -> frozenset[int]:
    """Ask what the checker asks of the numbers that a motion defines in a claimed premise.

    `lists` are the numbers that `same_for_all` chooses, and `shown` that it is shown. `listed`
    are the ids of the fields that the lists of the chosen fields it names hold (ADR 157), which
    a motion in it may read. Gives the
    numbers of those names and of the jets at them, which the premise's shape may hold. A premise
    without such a number is not asked, and gives none.
    """
    formulas = [claim.of for claim in (*where, *claims)]
    defined = _defined_names(formulas)
    if not defined:
        return frozenset()
    chosen = set(lists)
    numbers = {name.number for name in defined}
    # A chosen number inside such a number, or inside a function of one, as the checker asks it
    # of every atom: e to a power or a log of one was refused before, in the prover's words.
    for name in _every_name(formulas):
        if _is_unknown(name) or name.jet is not None:
            continue
        inside = name.follow is not None or _reaches(name, numbers)
        if inside and any(_is_unknown(part) and part.number in chosen for part in _beneath(name)):
            raise ChemError(_PLAIN_FACTOR)
    why = _field_through(defined, listed)
    if why is not None:
        raise ChemError(why)
    if shown:
        raise ChemError(_SAID_NOT_SHOWN)
    names = _names_of(claim.of for claim in claims)
    jets = [
        name
        for name in names
        if name.jet is not None
        and any(one.number in numbers for one in _names_of(name.jet.arguments))
    ]
    valued = numbers | {name.number for name in jets}
    for name in [*defined, *jets]:
        for part in _names_of(_arguments_of(name)):
            if not (_is_unknown(part) or part.jet is not None or part.number in numbers):
                raise ChemError(_NOT_AT_POLYNOMIALS)
    # A division in an argument, at any depth through the jets and such numbers there, is one
    # over its divisor in the file, which the checker refuses under these (review W8 CR): the
    # names above walk what is divided and the divisor alike.
    if any(argument.below for argument in _every_argument([*defined, *jets])):
        raise ChemError(_NOT_AT_POLYNOMIALS)
    # One over such a number, and a root, a wave or another function of one. E to a power or a
    # log of one is refused after this, by `_ask_polynomial`, in the words that the checker says
    # first.
    for claim in claims:
        below = [part for key in claim.of.below for part in _all_names_in(key.base)]
        if any(part.number in valued or _reaches(part, valued) for part in below):
            raise ChemError(_NOT_AT_POLYNOMIALS)
    for name in _every_name(claim.of for claim in claims):
        if _is_unknown(name) or name.jet is not None or name.follow is not None:
            continue
        if name.exp is None and name.log is None and _reaches(name, valued):
            raise ChemError(_NOT_AT_POLYNOMIALS)
    return frozenset(valued)


def _field_through(defined: Sequence[_Name], listed: Container[int] = ()) -> str | None:
    """The checker's refusal of a field that these numbers read through their motions, at any
    depth, or `None` (`certificates.claimed_values._field_through`): the first field by name, of
    the first motion by name that holds it, among the motions met from these numbers through the
    numbers that their rates and ends hold, each once. A field whose id is in `listed`, of the
    lists of the chosen fields that the premise names (ADR 157), is not refused."""
    waiting = [name.follow.definition for name in defined]  # type: ignore[union-attr]
    met: dict[int, object] = {}
    found: list[tuple[str, str]] = []
    while waiting:
        definition = waiting.pop()
        if id(definition) in met:
            continue
        met[id(definition)] = definition
        base = [definition.rates[one.number] for one in definition.base()]
        held = _every_name([*base, definition.until])
        found += [
            (name.jet.field._name, definition.name)
            for name in [*held, *_every_name(definition.start.values())]
            if name.jet is not None and id(name.jet.field) not in listed
        ]
        waiting += [name.follow.definition for name in held if name.follow is not None]
    return _read_through(*min(found)) if found else None
