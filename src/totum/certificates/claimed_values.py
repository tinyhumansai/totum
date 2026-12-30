"""Numbers that a motion defines in what is claimed of a chosen field or number (ADR 156).

In a stated `same_for_all`, what is claimed at every point of a chosen field may hold a number
that a motion defines, at arguments made of the points, the chosen fields, the lists and other
such numbers: `drift.x(Z(q), q) - Z(q) == 0` says that Z(q) is a place that the motion comes back
to. It is said, and not shown: a shown `same_for_all` refuses it by name, and no proof reads an
open statement. Its value is claimed, and the words say so: a comparison with a number that has
no value is not so (ADR 156), so a field at which the number has no value meets no such claim.

- `_valued` finds, in one premise as the checker reads it, the atoms whose value is claimed: each
  such number, and each jet of a field at arguments that hold one, as `Z(drift.x(a, q))`.
- `_ask_valued_shape` asks that they stand in a polynomial, at arguments that are polynomials in
  unknowns, whole numbers, jets and other such numbers alone.
- `_field_through` finds a field that such a number reads through its motion, at any depth of the
  list of definitions, which what is claimed may not read, so far.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Container, Iterable, Sequence

from .atoms import Atom
from .core import _ask
from .formulas import _reachable
from .polynomials import _atom
from .statements import Definition
from .work import _TERM, _spend

_NOT_AT_POLYNOMIALS = (
    "a number that a motion defines, in what is claimed at every point, is in a polynomial at "
    "arguments made of the points, the fields, the lists and other such numbers, so far: no root, "
    "one over, wave, e to a power or log around it or inside it"
)
"""Why such a number is refused in a claimed premise that is not a polynomial around it and in its
arguments (ADR 156): "has a value" is then asked of these numbers alone, and claimed."""

_SAID_NOT_SHOWN = (
    "a number that a motion defines, in what is claimed of what same_for_all chooses, is said, "
    "not shown, so far"
)
"""Why a shown `same_for_all` refuses such a number in what it claims (ADR 156): no step gives it
a value at a witness's values, as `ends` takes no field."""


def _read_through(field: str, motion: str) -> str:
    """Why what is claimed of what is chosen may not read a field through a motion (ADR 156)."""
    return (
        f"what is claimed of what same_for_all chooses reads field {field} through motion "
        f"{motion}: a field that a motion holds is not read there, so far"
    )


_PLAIN = ("unknown", "whole")


def _valued(atoms: Sequence[Atom], inside: Iterable[int]) -> tuple[list[int], list[int]]:
    """Of the atoms reachable from a premise, the numbers that a motion defines, in order, and
    the jets of fields whose arguments reach one, in order. Each jet's arguments are walked, and
    charged, only where there is such a number."""
    numbers = sorted(n for n in inside if atoms[n].follow is not None)
    if not numbers:
        return [], []
    held = set(numbers)
    jets = []
    for n in sorted(inside):
        if atoms[n].jet is not None and _reachable(atoms, *atoms[n].members) & held:
            jets.append(n)
    return numbers, jets


def _ask_valued_shape(atoms: Sequence[Atom], inside: set[int], valued: Sequence[int]) -> None:
    """The numbers in `valued`, and the jets at them, are at arguments made of unknowns, whole
    numbers, jets and such numbers alone, and nothing that is not a polynomial is around them.

    `inside` is all that the premise reaches, `valued` what `_valued` found there. Around them:
    no atom that reaches one but a jet. So a premise that holds them is a polynomial in them, and
    they are the only atoms of it whose value is not shown (`premises._check_defined`). None is a
    least or greatest over a window: fields are chosen only around a motion (`statement_reader`),
    and such a number is only in a claim about numbers (`follows._EXTREME_ONLY`).
    """
    _spend(_TERM * len(valued))
    held = set(valued)
    under = _reachable(atoms, *(member for n in valued for member in atoms[n].members))
    _ask(
        all(atoms[n].kind in _PLAIN or atoms[n].jet is not None or n in held for n in under),
        _NOT_AT_POLYNOMIALS,
    )
    for n in sorted(inside):
        if atoms[n].kind in _PLAIN or atoms[n].jet is not None or n in held:
            continue
        _ask(not _reachable(atoms, _atom(n)) & held, _NOT_AT_POLYNOMIALS)


def _definitions_of(atoms: Sequence[Atom], found: Iterable[int]) -> list[int]:
    """The places of the definitions of the numbers among these atoms, each once, in order."""
    places = {one.definition for one in (atoms[n].follow for n in found) if one is not None}
    return sorted(places)


def _field_through(
    atoms: Sequence[Atom],
    definitions: Sequence[Definition],
    numbers: Iterable[int],
    listed: Container[str] = (),
) -> str | None:
    """The refusal for a field that these numbers read through their motions, or `None`.

    It starts from each number's definition, and goes to each definition whose numbers the base
    rates or `until` of one met hold (ADR 145), each once, each charged before it is looked at.
    A definition's start holds no such number. Of the fields that the definitions met hold (ADR
    146), the first by name is named, with the first by name of the motions that hold it: so the
    words do not depend on the order of the list, and the prover finds the same. Chosen fields are
    never held by a definition, so that is any field but those in `listed`, the union of the lists
    of the chosen fields that the premise names (ADR 157), as ADR 121 takes their unknowns: those
    are bound before what is chosen, which is made of them.
    """
    waiting = _definitions_of(atoms, numbers)
    met: set[int] = set()
    while waiting:
        index = waiting.pop()
        if index in met:
            continue
        met.add(index)
        _spend(_TERM)
        d = definitions[index]
        if "follow" not in d.holds:
            continue
        reached = _reachable(atoms, *(d.rate(x) for x in d.base()), d.until)
        waiting += _definitions_of(atoms, reached)
    found = [
        (field, definitions[index].name)
        for index in met
        for field in definitions[index].fields
        if field not in listed
    ]
    return _read_through(*min(found)) if found else None
