"""What the words of formulas name: the unknowns that they name freely, and the fields.

An unknown is named freely where the words do not bind it, as an integral binds its parameter
(`_free`), and a field is named by a jet of it at any depth (`_fields_named`). Each is asked of
many formulas of one statement: what its names may not reach (`words._ask_names_bind_nothing`), and
what "same_for_all" says there is. So what each atom of a list names is worked out once and kept
(`_Table`), from the first atom up, however many paths lead to it and however many formulas ask,
and each step of that is spent before it is taken (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence

from .atoms import _COMPLEX_GAMMA, Atom, _atoms_in
from .core import Polynomial
from .formulas import _parts_reached
from .printing import _by_parts
from .work import _TERM, _current, _Kept, _pass_work, _spend


def _atoms_in_all(*formulas: Polynomial) -> set[int]:
    """The atoms of some formulas, once a pass over each is spent, if a budget is open."""
    budget = _current()
    if budget is not None:
        budget.spend(sum(map(_pass_work, formulas)))
    return {atom for one in formulas for atom in _atoms_in(one)}


class _Table[T]:
    """What each atom of one list of atoms names, each worked out once and kept: `_Frees` and
    `_Fields` are its two kinds.

    Each atom is worked out from what it reaches, and kept: one walk of each atom, however many
    paths lead to it, and however many formulas ask. The reader asks each atom to refer only to
    atoms before it, but a statement made in another way may list an atom before what it is made
    of, as a program that numbers a statement's atoms in an order of its own does: the walk takes
    them in any order, and refuses atoms made of each other in a circle. It waits on a list of its
    own, not in a call. One table serves every question about one list of atoms: a rule that asks of
    many claims, as `same_for_all` does, makes one for the statement and hands it to each. What
    each atom reaches, and each set of names put together, is spent before it is made. What the
    table holds counts against what the statement may keep (`work._Kept`), one for each atom and
    one for each name, for as long as the table lasts: a chain of atoms each with a name of its
    own holds the square of its length.
    """

    def __init__(self, atoms: Sequence[Atom]) -> None:
        """No atom worked out yet."""
        self.atoms = atoms
        self.known: dict[int, frozenset[T]] = {}
        self.kept = _Kept()

    def __del__(self) -> None:
        """Keep none of it any more: the table is gone."""
        self.kept.drop(self.kept.weight)

    def of(self, *formulas: Polynomial) -> set[T]:
        """What the atoms of some formulas name, together."""
        parts = [self.atom(atom) for atom in _atoms_in_all(*formulas)]
        _spend(sum(_TERM + len(part) for part in parts))
        found: set[T] = set()
        for part in parts:
            found |= part
        return found

    def atom(self, number: int) -> frozenset[T]:
        """What one atom names, with each atom that it reaches worked out first."""
        known = self.known
        if number not in known:
            waiting = [number]
            opened: set[int] = set()
            while waiting:
                atom = waiting[-1]
                if atom in known:
                    waiting.pop()  # Reached on two paths, and worked out on the first.
                    continue
                missing = [n for n in self._reached(atom) if n not in known]
                if missing:
                    # What waits above an opened atom is what it is made of: to meet it again there
                    # is to meet a circle.
                    assert atom not in opened, "atoms are made of each other"
                    opened.add(atom)
                    waiting += missing
                    continue
                waiting.pop()
                opened.discard(atom)
                made = self._made(atom)
                self.kept.add(1 + len(made))
                known[atom] = made
        return known[number]

    def _reached(self, atom: int) -> Iterable[int]:
        """The atoms that one atom goes into, once that is spent."""
        raise NotImplementedError

    def _made(self, atom: int) -> frozenset[T]:
        """What one atom names, from what the atoms that it reaches name, each worked out."""
        raise NotImplementedError


class _Frees(_Table[int]):
    """The unknowns that the words of each atom name freely, but not as names inside integrals,
    each worked out once (`_free`). `fields` is the table of the fields that the same atoms name,
    for the same questions (`_fields_named`)."""

    def __init__(self, atoms: Sequence[Atom]) -> None:
        """No atom worked out yet."""
        super().__init__(atoms)
        self.fields = _Fields(atoms)

    def _reached(self, atom: int) -> set[int]:
        """The atoms that the words of one atom go into."""
        one = self.atoms[atom]
        if one.kind in ("unknown", "whole"):
            return set()
        if one.kind in ("integral", "open"):
            inside = [one.of, one.factor, *one.at_from.values(), *one.at_to.values()]
            if _by_parts(one):
                inside += one.rates.values()
            return _atoms_in_all(*inside)
        if one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
            return _atoms_in_all(*one.members)
        return _atoms_in_all(one.of)

    def _made(self, atom: int) -> frozenset[int]:
        """What one atom names freely, from what the atoms that it reaches name."""
        one = self.atoms[atom]
        if one.kind in ("unknown", "whole"):
            return frozenset({atom})
        if one.kind in ("integral", "open"):
            assert one.by is not None
            inside = [one.of, one.factor]
            bound = {one.by}
            if _by_parts(one):
                inside += one.rates.values()
                bound |= one.rates.keys() | _atoms_in_all(*one.rates.values())
            ends = self._union(*one.at_from.values(), *one.at_to.values())
            return frozenset((self._union(*inside) - bound) | ends)
        if one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
            return frozenset(self._union(*one.members))
        return frozenset(self._union(one.of))

    def _union(self, *formulas: Polynomial) -> set[int]:
        """What the atoms of some formulas name freely, each worked out already."""
        parts = [self.known[atom] for atom in _atoms_in_all(*formulas)]
        _spend(sum(_TERM + len(part) for part in parts))
        found: set[int] = set()
        for part in parts:
            found |= part
        return found


def _free(atoms: Sequence[Atom], *formulas: Polynomial, frees: _Frees | None = None) -> set[int]:
    """The unknowns that the words of some formulas name, but not as a name inside an integral.

    The parameter of an integral is such a name, and so are, in one by parts, what changes along
    it and the rate of each. Each stands for a number at each point of the integral. With `frees`,
    the table of those atoms that others asked for already is used, and filled.
    """
    return (frees if frees is not None else _Frees(atoms)).of(*formulas)


class _Fields(_Table[str]):
    """The fields that each atom names, as a jet of each at any depth, each worked out once.

    It goes down by what each atom depends on, as `formulas._reachable` does, so it names the jets
    that that walk reaches (`_fields_named`).
    """

    def _reached(self, atom: int) -> list[int]:
        """What one atom depends on, as `_reachable` goes down from it."""
        parts = _parts_reached(self.atoms, atom)
        _spend(_TERM * (1 + len(parts)))
        return parts

    def _made(self, atom: int) -> frozenset[str]:
        """The fields that one atom names: its own, if it is a jet, and those of its parts."""
        parts = [self.known[n] for n in self._reached(atom)]
        _spend(sum(_TERM + len(part) for part in parts))
        one = self.atoms[atom]
        found = {one.name} if one.jet is not None else set()
        for part in parts:
            found |= part
        return frozenset(found)


def _fields_named(
    atoms: Sequence[Atom], *formulas: Polynomial, fields: _Fields | None = None
) -> set[str]:
    """The fields that some formulas name, as a jet of each, also inside an argument. With
    `fields`, the table of those atoms that others asked for already is used, and filled."""
    return (fields if fields is not None else _Fields(atoms)).of(*formulas)
