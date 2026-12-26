"""Keys, shapes and walks over atoms: each atom worked out once and flat, with the old answers.

`shapes` gives each atom and each formula one `Shape`, `follows._key` works each definition out
once, and `follows._carried`, `points._instance` and `Run._let_exist_with_parts` walk with a list
of their own. Each is held here to what the code before it gave, copied below as `then_...`, on
random lists of atoms that share parts and hold the same atom twice. Then the hostile files that
took minutes, and chains of atoms nested deeper than Python nests calls.
"""

import copy
import json
import pickle
import random
import subprocess
import sys
import threading
from collections.abc import Callable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from conftest import add_normalized_construction
from reference_time import within_seconds

from totum import certificates
from totum.certificates import follows, shapes
from totum.certificates.atom_reader import _DEEPEST_ATOMS, _read_atoms
from totum.certificates.atoms import _COMPLEX_GAMMA, Atom, Follow, Jet, _atoms_in, _CheckedBox
from totum.certificates.core import Claim, Polynomial, Refused, _ask
from totum.certificates.follows import _OWN, _again, _carried, _key, _places, _read_definitions
from totum.certificates.formulas import _window_parts
from totum.certificates.points import _instance
from totum.certificates.polynomials import _add, _atom, _number, _power, _put_atoms, _times
from totum.certificates.rules_methods import _claim_keys
from totum.certificates.shapes import Shape, _interned, _Keys
from totum.certificates.statements import Definition
from totum.certificates.steps import Run, _atom_key, _formula_key

Data = dict[str, Any]
OldKey = tuple[object, ...]


# --- The code before, as it was: nested tuples, and a call in a call for each part. ---


def then_atom_key(
    atoms: Sequence[Atom], atom: int, known: dict[int, OldKey] | None = None
) -> OldKey:
    known = {} if known is None else known
    if atom in known:
        return known[atom]
    one = atoms[atom]
    if one.kind in ("unknown", "whole"):
        found: OldKey = (one.kind, one.name)
    elif one.jet is not None:
        jet = one.jet
        found = (
            one.kind,
            one.name,
            jet.dimension,
            jet.order,
            jet.index,
            tuple((then_atom_key(atoms, axis, known), unit) for axis, unit in jet.coordinates),
            tuple(then_formula_key(atoms, arg, known) for arg in one.members),
        )
    elif one.follow is not None:
        follow = one.follow
        _ask(bool(follow.key), "a number that a motion defines has no definition yet")
        found = (
            one.kind,
            follow.key,
            follow.unknown,
            follow.by,
            tuple(then_formula_key(atoms, arg, known) for arg in one.members),
        )
    elif one.kind == "integral":
        assert one.by is not None
        parts: list[object] = [
            then_formula_key(atoms, one.of, known),
            then_formula_key(atoms, one.value, known),
            then_atom_key(atoms, one.by, known),
            then_formula_key(atoms, one.antiderivative, known),
        ]
        for ends in (one.rates, one.at_from, one.at_to):
            parts.append(
                tuple(
                    sorted(
                        (then_atom_key(atoms, n, known), then_formula_key(atoms, f, known))
                        for n, f in ends.items()
                    )
                )
            )
        parts.append(() if one.against is None else then_atom_key(atoms, one.against, known))
        parts += [one.wave, then_formula_key(atoms, one.factor, known), repr(one.opaque)]
        found = (one.kind, *parts)
    elif one.kind == "open":
        assert one.by is not None
        parts = [then_formula_key(atoms, one.of, known), then_atom_key(atoms, one.by, known)]
        for ends in (one.rates, one.at_from, one.at_to):
            parts.append(
                tuple(
                    sorted(
                        (then_atom_key(atoms, n, known), then_formula_key(atoms, f, known))
                        for n, f in ends.items()
                    )
                )
            )
        found = (one.kind, *parts)
    elif one.box_root is not None:
        root = one.box_root
        equations = tuple(tuple(sorted(poly.items())) for poly in root.equations)
        found = (one.kind, root.bounds, equations, one.coordinate)
    elif one.kind in _COMPLEX_GAMMA:
        found = (
            one.kind,
            one.side,
            one.abel,
            tuple(then_formula_key(atoms, m, known) for m in one.members),
        )
    elif one.kind == "least":
        found = (one.kind, tuple(then_formula_key(atoms, m, known) for m in one.members))
    else:
        found = (one.kind, then_formula_key(atoms, one.of, known))
    known[atom] = found
    return found


def then_formula_key(
    atoms: Sequence[Atom], a: Polynomial, known: dict[int, OldKey] | None = None
) -> OldKey:
    known = {} if known is None else known
    terms = []
    for monomial, number in a.items():
        powers = tuple(
            sorted((then_atom_key(atoms, atom, known), power) for atom, power in monomial)
        )
        terms.append((str(number), powers))
    return tuple(sorted(terms))


def then_shape(atoms: Sequence[Atom], a: Polynomial, names: Mapping[int, object]) -> OldKey:
    terms: dict[tuple[object, ...], Fraction] = {}
    for monomial, number in a.items():
        powers: dict[object, int] = {}
        for atom, power in monomial:
            key = then_atom_shape(atoms, atom, names)
            powers[key] = powers.get(key, 0) + power
        term = tuple(sorted(powers.items(), key=repr))
        terms[term] = terms.get(term, Fraction(0)) + number
    return tuple(sorted(((term, n) for term, n in terms.items() if n), key=repr))


def then_atom_shape(atoms: Sequence[Atom], atom: int, names: Mapping[int, object]) -> object:
    one = atoms[atom]
    if one.kind == "unknown":
        _ask(atom in names, "it speaks of an unknown that is not of the motion")
        return names[atom]
    if one.kind == "pi":
        return ("pi",)
    _ask(one.kind in _OWN, "it speaks of an atom of a kind that the motion does not take")
    return (one.kind, then_shape(atoms, one.of, names))


def then_key(atoms: Sequence[Atom], d: Definition) -> OldKey:
    named = _places(d)
    places = {x: k for k, x in enumerate(d.unknowns)}
    return (
        d.name,
        len(d.unknowns),
        len(d.arguments),
        tuple(then_shape(atoms, rate, named) for rate in d.rates),
        tuple(then_shape(atoms, at, named) for at in d.start),
        places[d.clock],
        then_shape(atoms, d.until, named),
        d.timed,
        tuple(sorted((places[x], i, places[w]) for x, i, w in d.tangents)),
    )


def then_carried(
    there: Sequence[Atom], here: Sequence[Atom], a: Polynomial, put: Mapping[int, Polynomial]
) -> Polynomial:
    made: dict[int, Polynomial] = {}

    def atom(n: int) -> Polynomial:
        if n not in made:
            one = there[n]
            if n in put:
                made[n] = put[n]
            elif one.kind == "unknown":
                _ask(n in put, "it speaks of an unknown that is not of the motion")
                made[n] = put[n]
            elif one.kind == "pi":
                pi = next((k for k, b in enumerate(here) if b.kind == "pi"), None)
                _ask(pi is not None, "an atom at the end is not in the list of atoms")
                assert pi is not None
                made[n] = _atom(pi)
            else:
                _ask(
                    one.kind in _OWN, "it speaks of an atom of a kind that the motion does not take"
                )
                made[n] = _again(here, one.kind, formula(one.of))
        return made[n]

    def formula(p: Polynomial) -> Polynomial:
        total: Polynomial = {}
        for monomial, number in p.items():
            part = _number(number)
            for n, power in monomial:
                part = _times(part, _power(atom(n), power))
            total = _add(total, part)
        return total

    return formula(a)


def then_instance(
    atoms: Sequence[Atom],
    formula: Polynomial,
    put: dict[int, Polynomial],
    same: Callable[[Polynomial, Polynomial], bool],
) -> Polynomial:
    known: dict[int, Polynomial] = {}

    def value(number: int) -> Polynomial:
        if number in put:
            return put[number]
        if number in known:
            return known[number]
        one = atoms[number]
        if one.jet is None:
            return _atom(number)
        arguments = [
            _put_atoms(argument, {n: value(n) for n in _atoms_in(argument)}, keep=True)
            for argument in one.members
        ]
        found = next(
            (
                n
                for n, atom in enumerate(atoms)
                if atom.name == one.name
                and atom.jet == one.jet
                and all(same(a, b) for a, b in zip(atom.members, arguments, strict=True))
            ),
            None,
        )
        _ask(found is not None, "a premise at that point needs a jet that is not an atom here")
        assert found is not None
        known[number] = _atom(found)
        return known[number]

    return _put_atoms(formula, {n: value(n) for n in _atoms_in(formula)}, keep=True)


class ThenRun(Run):
    """A run whose atoms get a value as they did: by a call for the parts of each."""

    def _let_exist_with_parts(self, atoms: set[int]) -> None:
        for atom in atoms - self.exist:
            self.exist.add(atom)
            one = self.atoms[atom]
            if one.kind == "integral" and one.opaque:
                self._let_exist(set(_window_parts(one)))
            elif one.kind == "integral" and one.between:
                pass
            elif one.kind == "integral":
                self._let_exist_with_parts(_atoms_in(one.value))
            elif one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
                self._let_exist_with_parts({a for member in one.members for a in _atoms_in(member)})
            else:
                self._let_exist_with_parts(_atoms_in(one.of))


# --- Random lists of atoms, and what to compare. ---


def poly(
    numbers: random.Random, atoms: Sequence[int], terms: int = 2, degree: int = 2
) -> Polynomial:
    """Up to `terms` terms, each a whole number times atoms of the list, of degree `degree` at
    most."""
    found: Polynomial = {}
    for _ in range(numbers.randint(1, terms)):
        powers: dict[int, int] = {}
        for _ in range(numbers.randint(0, degree) if atoms else 0):
            one = numbers.choice(atoms)
            powers[one] = powers.get(one, 0) + 1
        term = {tuple(sorted(powers.items())): Fraction(numbers.choice((-3, -1, 1, 2, 5)))}
        found = _add(found, term)
    return found


def near(numbers: random.Random, n: int) -> list[int]:
    """A few atoms just before the n-th, and one anywhere before it: so that atoms share parts."""
    return [*range(max(0, n - 3), n), numbers.randrange(n)]


def one_atom(atom: int) -> Polynomial:
    """The formula that is one atom, with the number 1 and the power 1."""
    return {((atom, 1),): Fraction(1)}


def moved(where: Sequence[int], p: Polynomial) -> Polynomial:
    """A formula of one list in another, where each atom n is atom `where[n]`."""
    return {tuple(sorted((where[a], k) for a, k in m)): c for m, c in p.items()}


_DEFINED = (("rise", 2), ("rise", 3), ("fall", 2))
"""Keys of definitions, as `Follow.key` holds them: two print alike, as numbers of `rise`."""

_MADE = ("sin", "cos", "exp", "log", "root", "inverse", "atan", "erf_integral", "floor", "pi")


def random_keyed(numbers: random.Random, size: int) -> list[Atom]:
    """A list of atoms of each kind that a key reads, many made of the ones just before them, some
    the same as one before at another place, and some that print alike and are not alike."""
    atoms = [Atom("unknown", name="x"), Atom("unknown", name="y")]
    while len(atoms) < size:
        n = len(atoms)
        parts = near(numbers, n)
        unknowns = [k for k, one in enumerate(atoms) if one.kind == "unknown"]
        roll = numbers.random()
        if roll < 0.1:
            atoms.append(atoms[numbers.randrange(n)])
        elif roll < 0.18:
            atoms.append(Atom(numbers.choice(("unknown", "whole")), numbers.choice("xyz")))
        elif roll < 0.55:
            atoms.append(Atom(numbers.choice(_MADE), of=poly(numbers, parts)))
        elif roll < 0.6:
            members = tuple(poly(numbers, parts) for _ in range(numbers.randint(1, 2)))
            atoms.append(Atom("least", members=members))
        elif roll < 0.66:
            kind, side, abel = numbers.choice(_COMPLEX_GAMMA), numbers.randint(0, 1), roll < 0.63
            members = (poly(numbers, parts),)
            atoms.append(Atom(kind, side=side, abel=abel, members=members))
        elif roll < 0.74:
            jet = Jet(((numbers.choice(unknowns), (1,)),), (0,), numbers.randint(0, 1), (0,), (0,))
            members = (poly(numbers, parts),)
            atoms.append(Atom("jet", numbers.choice("FG"), members=members, jet=jet))
        elif roll < 0.82:
            follow = Follow(0, numbers.randint(0, 1), None, "", numbers.choice(_DEFINED))
            members = (poly(numbers, parts),)
            atoms.append(Atom("follow", "rise.x", members=members, follow=follow))
        elif roll < 0.92:
            atoms.append(random_integral(numbers, atoms, parts, unknowns))
        else:
            end = Fraction(numbers.randint(1, 2))
            box = _CheckedBox(({((0, 2),): Fraction(1), (): -end},), ((Fraction(0), end),))
            atoms.append(Atom("box_root", box_root=box))
    return atoms


def random_integral(
    numbers: random.Random, atoms: Sequence[Atom], parts: Sequence[int], unknowns: Sequence[int]
) -> Atom:
    """An integral or an open one, with all that a key holds of each."""
    by = numbers.choice(unknowns)
    opens = [k for k, one in enumerate(atoms) if one.kind == "open"]
    at_from, at_to = {by: poly(numbers, parts)}, {by: poly(numbers, parts)}
    rates = {numbers.choice(unknowns): poly(numbers, parts)}
    if numbers.random() < 0.4:
        of = poly(numbers, parts)
        return Atom("open", of=of, by=by, rates=rates, at_from=at_from, at_to=at_to)
    return Atom(
        "integral",
        of=poly(numbers, parts),
        value=poly(numbers, parts),
        by=by,
        antiderivative=poly(numbers, parts),
        rates=rates,
        against=numbers.choice(opens) if opens else None,
        wave=numbers.choice(("", "sin")),
        factor=poly(numbers, parts),
        opaque=numbers.random() < 0.3,
        at_from=at_from,
        at_to=at_to,
    )


def parts_of(one: Atom) -> set[int]:
    """Every atom that an atom names, in any field."""
    found = set().union(
        *(_atoms_in(f) for f in (one.of, one.value, one.antiderivative, one.factor, *one.members))
    )
    for ends in (one.rates, one.at_from, one.at_to):
        found |= set(ends) | {n for f in ends.values() for n in _atoms_in(f)}
    found |= {n for n in (one.by, one.against) if n is not None}
    if one.jet is not None:
        found |= {axis for axis, _ in one.jet.coordinates}
    return found


def renumbered(numbers: random.Random, atoms: Sequence[Atom]) -> tuple[list[Atom], list[int]]:
    """The same atoms in another order, each still after its parts, with the terms of each formula
    in another order too; and where each atom went."""
    order: list[int] = []
    ready = [n for n, one in enumerate(atoms) if not parts_of(one)]
    while ready:
        order.append(ready.pop(numbers.randrange(len(ready))))
        done = set(order)
        ready += [
            n
            for n, one in enumerate(atoms)
            if n not in done and n not in ready and parts_of(one) <= done
        ]
    where = {old: new for new, old in enumerate(order)}
    places = [where[n] for n in range(len(atoms))]

    def shuffled(p: Polynomial) -> Polynomial:
        terms = list(moved(places, p).items())
        numbers.shuffle(terms)
        return dict(terms)

    def ends(found: dict[int, Polynomial]) -> dict[int, Polynomial]:
        return {where[n]: shuffled(f) for n, f in found.items()}

    table = []
    for old in order:
        one = atoms[old]
        jet = one.jet
        if jet is not None:
            jet = replace(jet, coordinates=tuple((where[a], u) for a, u in jet.coordinates))
        table.append(
            replace(
                one,
                of=shuffled(one.of),
                value=shuffled(one.value),
                antiderivative=shuffled(one.antiderivative),
                factor=shuffled(one.factor),
                members=tuple(shuffled(m) for m in one.members),
                rates=ends(one.rates),
                at_from=ends(one.at_from),
                at_to=ends(one.at_to),
                by=None if one.by is None else where[one.by],
                against=None if one.against is None else where[one.against],
                jet=jet,
            )
        )
    return table, places


class Refusal(str):
    """The words of a refusal, as `outcome` gives them."""


def outcome(work: Callable[..., object], *arguments: object) -> object:
    """What a piece of work gives, a polynomial as its terms in their order, or the words with
    which it is refused."""
    try:
        found = work(*arguments)
    except Refused as error:
        return Refusal(error)
    return list(found.items()) if isinstance(found, dict) else found


def same_pairs(then: Sequence[object], now: Sequence[object]) -> None:
    """Two values of the old code are equal exactly when the two of the new code are, and each
    refusal has the same words."""
    for a, x in zip(then, now, strict=True):
        assert isinstance(a, Refusal) == isinstance(x, Refusal)
        assert not isinstance(a, Refusal) or a == x
    for i, (a, x) in enumerate(zip(then, now, strict=True)):
        for b, y in zip(then[i:], now[i:], strict=True):
            assert (a == b) == (x == y)


# --- Keys: what `Placed`, `goes` and `tells` compare. ---


@pytest.mark.parametrize("seed", range(4))
def test_keys_tell_atoms_apart_exactly_as_the_nested_tuples_did(seed: int) -> None:
    """Of two lists, one the other in another order, with atoms that print alike, the same atom
    twice and terms in another order: two keys are one exactly when the nested tuples were one,
    and each atom keeps its key in the other order, as terms are sorted by what they are."""
    numbers = random.Random(seed)
    for _ in range(40):
        atoms = random_keyed(numbers, 18)
        other, where = renumbered(numbers, atoms)
        then = [then_atom_key(atoms, n) for n in range(len(atoms))]
        then += [then_atom_key(other, n) for n in range(len(other))]
        here, there = _Keys(atoms), _Keys(other)
        now = [here.atom(n) for n in range(len(atoms))]
        now += [there.atom(n) for n in range(len(other))]
        same_pairs(then, now)
        assert all(now[n] == now[len(atoms) + where[n]] for n in range(len(atoms)))
        formulas = [poly(numbers, range(len(atoms)), 3) for _ in range(8)]
        shifted = [moved(where, f) for f in formulas]
        then_formulas = [then_formula_key(atoms, f) for f in formulas]
        then_formulas += [then_formula_key(other, f) for f in shifted]
        now_formulas = [_formula_key(atoms, f) for f in formulas]
        now_formulas += [_formula_key(other, f) for f in shifted]
        same_pairs(then_formulas, now_formulas)
        assert now_formulas[:8] == now_formulas[8:]
        # One record of a list for many questions, in any order, gives the same keys.
        known: dict[int, Shape] = {}
        places = list(range(len(atoms)))
        numbers.shuffle(places)
        assert [_atom_key(atoms, n, known) for n in places] == [now[n] for n in places]


def test_a_number_with_no_definition_yet_has_no_key_as_before() -> None:
    follow = Follow(0, 0, None, "", ())
    a: Polynomial = {((0, 1),): Fraction(1)}
    atoms = [Atom("unknown", name="a"), Atom("follow", "rise.x", members=(a,), follow=follow)]
    atoms.append(Atom("sin", of={((1, 1),): Fraction(1)}))
    then = outcome(then_atom_key, atoms, 2)
    assert then == "a number that a motion defines has no definition yet"
    assert isinstance(then, Refusal) and outcome(_atom_key, atoms, 2) == then


def test_a_sine_of_one_defined_number_is_not_the_sine_of_another_that_prints_alike() -> None:
    """Two numbers `rise.x(a)`, of two definitions with one name and other rates, print alike; so
    do their sines. Their keys differ, as each holds its whole definition; with the same
    definition, read again, they are one."""
    atoms = [Atom("unknown", name=n) for n in ("a", "x", "s", "x1")]

    def defined(rate: Fraction) -> Definition:
        rates: tuple[Polynomial, ...] = ({((1, 1),): rate}, {(): Fraction(1)})
        until: Polynomial = {((2, 1),): Fraction(1), ((3, 1),): Fraction(-1)}
        start: tuple[Polynomial, ...] = ({((3, 1),): Fraction(1)}, {})
        return Definition("rise", (1, 2), (3,), rates, start, 2, until, True)

    one, again, other = defined(Fraction(1)), defined(Fraction(1)), defined(Fraction(2))
    for d in (one, again, other):
        follow = Follow(0, 0, None, "", _key(atoms, d))
        atoms.append(Atom("follow", "rise.x", members=({((0, 1),): Fraction(1)},), follow=follow))
        atoms.append(Atom("sin", of={((len(atoms) - 1, 1),): Fraction(1)}))
    sines = [_atom_key(atoms, n) for n in (5, 7, 9)]
    assert sines[0] == sines[1] != sines[2]
    old = [then_key(atoms, d) for d in (one, again, other)]
    assert old[0] == old[1] != old[2]


def test_claims_over_waves_that_share_their_angles_are_compared_at_once() -> None:
    """What `goes` and `tells` compare of two statements: claims, by their keys, in sets. Hashing
    the nested tuples of 60 levels of waves that share their angles went down every path."""
    atoms, other = _read_atoms(waves_that_share(60)), _read_atoms(waves_that_share(60))
    claims: list[Claim] = [(">=", {((n, 1),): Fraction(1)}) for n in range(len(atoms))]
    with within_seconds(1):
        assert set(_claim_keys(_Keys(atoms), claims)) == set(_claim_keys(_Keys(other), claims))


# --- Shapes: what `follows` compares, as written. ---

_SHAPED = ("sin", "cos", "root", "inverse", "exp", "log", "atan", "erf_integral", "pi")


def random_written(numbers: random.Random, size: int) -> list[Atom]:
    """Atoms of the kinds that a motion takes, and now and then one that it does not, an unknown
    that it does not name, or the same atom again at another place."""
    atoms = [Atom("unknown", name=n) for n in ("u", "v", "w")]
    while len(atoms) < size:
        n = len(atoms)
        roll = numbers.random()
        if roll < 0.15:
            atoms.append(atoms[numbers.randrange(n)])
        elif roll < 0.2:
            atoms.append(Atom(numbers.choice(("floor", "least", "unknown")), name="q"))
        else:
            atoms.append(Atom(numbers.choice(_SHAPED), of=poly(numbers, near(numbers, n))))
    return atoms


@pytest.mark.parametrize("seed", range(4))
def test_shapes_tell_formulas_apart_exactly_as_the_nested_tuples_did(seed: int) -> None:
    """Two shapes are one exactly when the old ones were: also where two atoms of one shape make
    one factor of a term, as x_a x_b and x_a^2 do when x_a and x_b are the same atom, and where
    terms add up to nothing. A formula that the old code refused, the new one refuses with the
    same words: an unknown that is not of the motion, or a kind that it does not take."""
    numbers = random.Random(seed)
    for _ in range(60):
        atoms = random_written(numbers, 12)
        other, where = renumbered(numbers, atoms)
        names: dict[int, object] = {0: ("u", 0), 1: ("a", 0)}
        if numbers.random() < 0.7:
            names[2] = ("u", 1)
        formulas = [poly(numbers, range(len(atoms)), 3) for _ in range(6)]
        twins = [(a, b) for a in range(len(atoms)) for b in range(a) if atoms[a] == atoms[b]]
        for a, b in twins[:2]:
            formulas += [{((b, 1), (a, 1)): Fraction(1)}, {((b, 2),): Fraction(1)}]
            formulas += [{((a, 1),): Fraction(1), ((b, 1),): Fraction(-1)}]
        then = [outcome(then_shape, atoms, f, names) for f in formulas]
        now = [outcome(follows._shape, atoms, f, names) for f in formulas]
        same_pairs(then, now)
        # In the other order a formula has the same shape, or is refused too: maybe at another
        # atom first, as the atoms of a term are read in the order of their numbers.
        written = follows._written(other, {where[n]: name for n, name in names.items()})
        for f, n in zip(formulas, now, strict=True):
            found = outcome(written.formula, moved(where, f))
            assert isinstance(found, Refusal) == isinstance(n, Refusal)
            assert isinstance(n, Refusal) or found == n


@pytest.mark.parametrize("seed", range(3))
def test_a_definition_has_the_key_of_another_exactly_when_it_had(seed: int) -> None:
    """Keys of definitions over two lists, one the other in another order: one exactly when the old
    keys were, and the last part is still the derivatives in arguments, as `_change` reads it."""
    numbers = random.Random(seed)
    for _ in range(40):
        atoms = random_written(numbers, 10)
        other, where = renumbered(numbers, atoms)
        pool = [n for n, one in enumerate(atoms) if one.kind != "unknown" or n < 3]
        definitions = []
        for _ in range(4):
            rates = (poly(numbers, pool, 2, 1), poly(numbers, pool, 2, 1))
            d = Definition("go", (0, 1), (2,), rates, ({}, {}), 1, poly(numbers, pool, 2, 1))
            definitions += [d, replace(d, tangents=((0, 0, 1),))]
        then = [outcome(then_key, atoms, d) for d in definitions]
        now = [outcome(_key, atoms, d) for d in definitions]
        same_pairs(then, now)
        for t, n, d in zip(then, now, definitions, strict=True):
            if isinstance(n, tuple) and isinstance(t, tuple):
                assert n[-1] == t[-1] == tuple(sorted(d.tangents))
                there = Definition(
                    d.name,
                    tuple(where[x] for x in d.unknowns),
                    tuple(where[x] for x in d.arguments),
                    tuple(moved(where, rate) for rate in d.rates),
                    tuple(moved(where, at) for at in d.start),
                    where[d.clock],
                    moved(where, d.until),
                    d.timed,
                    tuple((where[x], i, where[w]) for x, i, w in d.tangents),
                )
                assert _key(other, there) == n


# --- Walks that make formulas: `_carried` and `_instance`. ---


@pytest.mark.parametrize("seed", range(4))
def test_carried_makes_each_formula_and_each_refusal_as_before(seed: int) -> None:
    """A formula of one list made again in another, the same list in another order, with formulas
    for some unknowns: the same polynomial, term for term in the same order, or the same words."""
    numbers = random.Random(seed)
    for _ in range(60):
        there = random_written(numbers, 12)
        here, where = renumbered(numbers, there)
        here += [Atom("sin", of={((where[0], 1),): Fraction(1)})]
        put = {n: _atom(where[n]) for n in (0, 1, 2) if numbers.random() < 0.8}
        if numbers.random() < 0.3:
            put[0] = {((where[1], 1),): Fraction(2), (): Fraction(1, 2)}
        for _ in range(4):
            a = poly(numbers, range(len(there)), 3)
            assert outcome(_carried, there, here, a, put) == outcome(
                then_carried, there, here, a, put
            )


JETS = {"F": Jet(((0, ()),), (), 0, (0,), ()), "G": Jet(((0, ()),), (), 1, (1,), ())}


def random_jets(numbers: random.Random, size: int) -> list[Atom]:
    """Jets of two fields at formulas of the unknowns and of other jets, some the same jet again."""
    atoms = [Atom("unknown", name=n) for n in "xyz"]
    while len(atoms) < size:
        jets = [n for n, one in enumerate(atoms) if one.jet is not None]
        if jets and numbers.random() < 0.15:
            atoms.append(atoms[numbers.choice(jets)])
            continue
        name = numbers.choice("FG")
        argument = poly(numbers, near(numbers, len(atoms)), 2, 2)
        atoms.append(Atom("jet", name, members=(argument,), jet=JETS[name]))
    return atoms


def closed(atoms: Sequence[Atom], put: dict[int, Polynomial]) -> list[Atom]:
    """The atoms, with each jet that a jet of them is at the formulas put in, if it is not there."""
    table = list(atoms)
    image = dict(put)
    for n, one in enumerate(atoms):
        if one.jet is None:
            continue
        at = tuple(
            _put_atoms(m, {k: image.get(k, _atom(k)) for k in _atoms_in(m)}, keep=True)
            for m in one.members
        )
        found = next(
            (
                k
                for k, b in enumerate(table)
                if b.name == one.name and b.jet == one.jet and b.members == at
            ),
            None,
        )
        if found is None:
            table.append(replace(one, members=at))
            found = len(table) - 1
        image[n] = _atom(found)
    return table


def recorded(
    asked: list[tuple[Polynomial, Polynomial]],
) -> Callable[[Polynomial, Polynomial], bool]:
    """Whether two formulas are the same, with each question kept in `asked`."""

    def same(a: Polynomial, b: Polynomial) -> bool:
        asked.append((a, b))
        return not _add(a, b, -1)

    return same


@pytest.mark.parametrize("seed", range(4))
def test_an_instance_finds_each_jet_as_before_and_asks_in_the_same_order(seed: int) -> None:
    """A formula of jets in jets with formulas put in for the points: the same formula, or the same
    words, and each question of whether two formulas are the same asked in the same order."""
    numbers = random.Random(seed)
    for _ in range(80):
        atoms = random_jets(numbers, 10)
        put = {0: _atom(1), 1: _atom(0)} if numbers.random() < 0.5 else {0: _atom(2)}
        if numbers.random() < 0.6:
            atoms = closed(atoms, put)
        a = poly(numbers, range(len(atoms)), 3)
        asked: tuple[list[tuple[Polynomial, Polynomial]], ...] = ([], [])
        then = outcome(then_instance, atoms, a, put, recorded(asked[0]))
        assert outcome(_instance, atoms, a, put, recorded(asked[1])) == then
        assert asked[1] == asked[0]


# --- Atoms that get a value, in the order of the calls of old. ---


def random_valued(numbers: random.Random, size: int) -> list[Atom]:
    """Atoms of every kind whose parts get a value with them: windows, integrals between their
    ends, integrals, leasts, jets, numbers a motion defines, Gamma, roots, waves, some again."""
    atoms = [Atom("unknown", name=n) for n in "xy"]
    while len(atoms) < size:
        n = len(atoms)
        parts = near(numbers, n)
        roll = numbers.random()
        if roll < 0.1:
            atoms.append(atoms[numbers.randrange(n)])
        elif roll < 0.25:
            atoms.append(
                Atom(
                    "integral",
                    of=poly(numbers, parts),
                    value=poly(numbers, parts),
                    by=0,
                    at_from={0: poly(numbers, parts)},
                    at_to={0: poly(numbers, parts)},
                    factor=poly(numbers, parts),
                    opaque=numbers.random() < 0.4,
                    between=numbers.random() < 0.3,
                )
            )
        elif roll < 0.4:
            kind = numbers.choice(("least", "jet", "follow", *_COMPLEX_GAMMA))
            jet = JETS["F"] if kind == "jet" else None
            atoms.append(Atom(kind, "f", members=(poly(numbers, parts),), jet=jet))
        else:
            kind = numbers.choice(("root", "inverse", "sin", "cos", "log"))
            atoms.append(Atom(kind, of=poly(numbers, parts)))
    return atoms


@pytest.mark.parametrize("seed", range(4))
def test_atoms_get_a_value_in_the_same_order_as_before(seed: int) -> None:
    """Letting some atoms have a value gives each the same value as the calls of old did, in the
    same order, and the waves that follow from a window follow as they did."""
    numbers = random.Random(seed)
    for _ in range(120):
        atoms = random_valued(numbers, 16)
        then, now = ThenRun(atoms, []), Run(atoms, [])
        for _ in range(3):
            given = set(numbers.sample(range(len(atoms)), numbers.randint(1, 4)))
            then._let_exist(given)
            now._let_exist(given)
            assert list(now.exist) == list(then.exist)


def test_what_one_proof_gives_a_value_has_none_in_another() -> None:
    """Each run begins with its own record of what has a value: a root that one proof takes for
    true has no value in the next, as before."""
    atoms = [Atom("unknown", name="x"), Atom("root", of={((0, 1),): Fraction(1)})]
    first, second = Run(atoms, []), Run(atoms, [])
    first._given(">=", [["1", [[1, 1]]]], True)
    assert 1 in first.exist and 1 not in second.exist
    with pytest.raises(Refused, match="it uses what may have no value"):
        second.read([["1", [[1, 1]]]])


# --- Shapes themselves. ---


def test_a_shape_is_one_exactly_when_its_content_is() -> None:
    """One content, one shape, for as long as it is alive; when nothing holds it, it goes, and the
    same content gets a new number; a copy of a shape is the shape; it cannot be written down."""
    one, again, other = _interned(("t", 1)), _interned(("t", 1)), _interned(("t", 2))
    assert one is again and one != other
    serial, held = one.serial, len(shapes._TABLE)
    del one, again
    assert len(shapes._TABLE) == held - 1
    assert _interned(("t", 1)).serial > serial
    assert _interned(("t", 2)) is other
    assert copy.copy(other) is other and copy.deepcopy([other]) == [other]
    with pytest.raises(TypeError):
        pickle.dumps(other)


def test_two_threads_make_one_shape_of_each_content() -> None:
    made: list[list[Shape]] = [[], [], [], []]

    def work(found: list[Shape]) -> None:
        for n in range(3000):
            found.append(_interned(("threads", n % 300)))

    threads = [threading.Thread(target=work, args=(found,)) for found in made]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    assert all(a is b for found in made[1:] for a, b in zip(made[0], found, strict=True))


def test_shapes_are_made_in_the_same_order_under_any_hash_seed() -> None:
    """Contents hold names, whose hashes change with the seed of each process: the order in which
    shapes are made, and so how the terms of a formula are sorted, does not."""
    program = """
import random, sys
sys.path.insert(0, sys.argv[1])
from test_keys_and_walks import random_keyed, random_written
from totum.certificates import follows
from totum.certificates.core import Refused
from totum.certificates.shapes import _Keys
numbers = random.Random(7)
atoms, written = random_keyed(numbers, 60), random_written(numbers, 30)
keys = _Keys(atoms)
found = [keys.atom(n).serial for n in range(len(atoms))]
shaped = follows._written(written, {0: ("u", 0), 1: ("u", 1), 2: ("a", 0)})
for n in range(len(written)):
    try:
        found.append(shaped.formula({((n, 1),): 1}).serial)
    except Refused as error:
        found.append(str(error))
print(found)
"""
    found = []
    for seed in ("0", "1"):
        run = [sys.executable, "-c", program, str(Path(__file__).parent)]
        environment = {"PYTHONHASHSEED": seed, "PATH": "/usr/bin:/bin"}
        done = subprocess.run(run, capture_output=True, text=True, check=True, env=environment)
        found.append(done.stdout)
    assert found[0] == found[1] and found[0].startswith("[")


# --- Hostile files: what took minutes. ---


def chain_of_sines(depth: int) -> list[Atom]:
    """sin(a + a^2) of the one before, `depth` times: each names the last in two terms."""
    atoms = [Atom("unknown", name="x")]
    for _ in range(depth):
        last = len(atoms) - 1
        atoms.append(Atom("sin", of={((last, 1),): Fraction(1), ((last, 2),): Fraction(1)}))
    return atoms


def test_the_shape_of_a_chain_that_doubles_its_paths_is_worked_out_at_once() -> None:
    """With nothing kept and each part sorted by its text, 20 such atoms took 122 s, twice as long
    for each more; 2,000 now take a moment."""
    with within_seconds(2):
        for depth in (20, 2000):
            atoms, top = chain_of_sines(depth), one_atom(depth)
            first, second = (follows._shape(atoms, top, {0: ("u", k)}) for k in (0, 1))
            assert first == follows._shape(chain_of_sines(depth), top, {0: ("u", 0)}) != second


DEFINED: Data = {
    "rule": "numbers",
    "proofs": [[]],
    "given": [[">=", [["-1", []], ["1", [[0, 1]]]]]],
    "always": [["==", [["-1", [[0, 2]]], ["1", [[5, 2]]], ["-2", [[6, 1]]]]]],
    "witness": [[0, "10"]],
    "follows": [
        {
            "name": "rise",
            "unknowns": [1, 2],
            "of": [3],
            "rates": [[["1", [[4, 1]]]], [["1", []]]],
            "start": [[["1", [[3, 1]]]], []],
            "clock": 2,
            "until": [["1", [[2, 1]]], ["-1", [[3, 1]]]],
            "timed": True,
        }
    ],
    "atoms": [
        {"name": "a"},
        {"name": "x"},
        {"name": "s"},
        {"name": "x1"},
        {"inverse": [["1", [[1, 1]]]]},
        {"follow": [0, 0, [[["1", [[0, 1]]]]], None]},
        {"follow": [0, 1, [[["1", [[0, 1]]]]], None]},
    ],
}
"""A number that the motion `rise` defines, with x' = 1/x, read and then refused for its empty
proof: the statement that `defined_by_a_chain` makes hostile files of."""


def defined_by_a_chain(depth: int, where: str = "rates", padding: int = 0) -> Data:
    """`DEFINED` with the rate of x, or its start, c_depth: c_0 is x, or the argument x1 in the
    start, and c_j is 1 / (1 + c + c^2) of the one before, so each names the last in two terms.
    `padding` unknowns that nothing uses, with names of 990 letters, add 1 KB each."""
    statement = copy.deepcopy(DEFINED)
    atoms = statement["atoms"]
    last = 1 if where == "rates" else 3
    for _ in range(depth):
        atoms.append({"inverse": [["1", []], ["1", [[last, 1]]], ["1", [[last, 2]]]]})
        last = len(atoms) - 1
    statement["follows"][0][where][0] = [["1", [[last, 1]]]]
    atoms += [{"name": f"p{n}" + "q" * 990} for n in range(padding)]
    theorem = {"name": "t", "file": "", "shows": [0]}
    data = {"format": 2, "theorems": [theorem], "statements": [statement]}
    return add_normalized_construction(json.loads(json.dumps(data)))


def read_definition(data: Data) -> tuple[list[Atom], Definition]:
    statement = data["statements"][0]
    atoms = _read_atoms(statement["atoms"])
    return atoms, _read_definitions(statement["follows"], atoms)[0]


def test_the_key_of_a_definition_made_of_a_chain_is_worked_out_at_once() -> None:
    """A rate c_17 took 25 s and 603 MB to read, most of it its key; padded with 30 unused names of
    1 KB, a budget sized by the statement would allow it 47 s. Its key, padded or not, and one of a
    chain of 400, now take a moment. (The rest of that file's time is the derivatives of its rates,
    which a budget bounds, and not the key.)"""
    with within_seconds(2):
        for depth, padding in ((17, 0), (17, 30), (400, 0)):
            atoms, d = read_definition(defined_by_a_chain(depth, padding=padding))
            assert _key(atoms, d) == _key(read_definition(defined_by_a_chain(depth))[0], d)


def test_the_work_of_the_key_of_a_chain_grows_by_the_same_for_each_level(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each level of the chain adds the same shapes to the key, two: the atom and what it is of,
    at 17 levels as at 400, padded or not. The nested tuples doubled with each level."""
    made: list[tuple[object, ...]] = []
    interned = shapes._interned

    def counted(content: tuple[object, ...]) -> Shape:
        made.append(content)
        return interned(content)

    monkeypatch.setattr(shapes, "_interned", counted)
    work = {}
    for depth in (17, 18, 34, 35, 400, 401):
        for padding in (0, 30):
            atoms, d = read_definition(defined_by_a_chain(depth, padding=padding))
            made.clear()
            _key(atoms, d)
            work[depth, padding] = len(made)
    assert all(work[depth, 0] == work[depth, 30] for depth, _ in work)
    assert {work[depth + 1, 0] - work[depth, 0] for depth in (17, 34, 400)} == {2}


def test_a_definition_whose_start_is_a_chain_is_read_and_checked_at_once() -> None:
    """The same chain in the start, which no derivative goes through: the whole file, padded, is
    read and refused for its empty proof at once. It took 3.8 s with 14 levels."""
    with within_seconds(2):
        checked = certificates.check(defined_by_a_chain(60, "start", padding=30))
    assert checked.problems == ["t: a proof has no steps"]


def test_each_definition_has_its_key_worked_out_once(monkeypatch: pytest.MonkeyPatch) -> None:
    """60 numbers of one definition, each at other arguments: one key."""
    data = defined_by_a_chain(3)
    atoms = data["statements"][0]["atoms"]
    atoms += [{"follow": [0, n % 2, [[[str(n + 2), [[0, 1]]]]], None]} for n in range(60)]
    made = []
    key = follows._key

    def counted(atoms: Sequence[Atom], d: Definition) -> tuple[object, ...]:
        made.append(d)
        return key(atoms, d)

    monkeypatch.setattr(follows, "_key", counted)
    assert certificates.check(data).problems == ["t: a proof has no steps"]
    assert len(made) == 1


def waves_that_share(depth: int) -> list[Data]:
    """sin of the sum of the two before, `depth` times over x: a DAG whose paths grow as Fibonacci's
    numbers. As JSON atoms."""
    atoms: list[Data] = [{"name": "x"}, {"sin": [["1", [[0, 1]]]]}]
    for _ in range(depth - 1):
        n = len(atoms)
        atoms.append({"sin": [["1", [[n - 2, 1]]], ["1", [[n - 1, 1]]]]})
    return atoms


def test_waves_that_share_their_angles_stand_for_themselves_at_once() -> None:
    """A wave may stand only for itself in what another statement shows (`Placed`): with 40 levels,
    comparing the nested tuples of two such keys took days. Now the file is checked at once."""
    atoms = waves_that_share(40)
    entries = [[["1", [[n, 1]]]] for n in range(len(atoms))]
    shown = {"rule": "numbers", "atoms": atoms, "always": [[">=", []]]}
    statements = [
        {**shown, "proofs": [[["sum", ">=", [], []]]]},
        {**shown, "proofs": [[["use", 0, 0, entries, [], []]]]},
    ]
    theorems = [
        {"name": name, "file": "", "shows": [n]} for n, name in enumerate(("shown", "used"))
    ]
    data = add_normalized_construction(
        {"format": 2, "theorems": theorems, "statements": statements}
    )
    with within_seconds(2):
        checked = certificates.check(copy.deepcopy(data))
    assert not checked.problems
    entries[5] = [["1", [[6, 1]]]]
    assert certificates.check(data).problems == ["used: a sine may stand only for itself"]


# --- Atoms nested deeper than Python nests calls. ---

_DEEP = _DEEPEST_ATOMS - 1
"""How many atoms a chain has over x, the first of its atoms, when it nests as deep as a file may
(ADR 127): x is 1 deep, and the last of them `_DEEPEST_ATOMS`."""


@contextmanager
def few_calls(more: int = 300) -> Iterator[None]:
    """At most `more` calls deeper than this one, while the work is done."""
    frame, depth = sys._getframe(), 0
    while frame.f_back is not None:
        frame, depth = frame.f_back, depth + 1
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(depth + more)
    try:
        yield
    finally:
        sys.setrecursionlimit(limit)


def chain(kind: str, depth: int = _DEEP) -> list[Atom]:
    """Each atom of the kind, of the one before, `depth` times over x."""
    atoms = [Atom("unknown", name="x")]
    for n in range(depth):
        atoms.append(Atom(kind, of={((n, 1),): Fraction(1)}))
    return atoms


def test_keys_and_shapes_of_atoms_nested_deep_need_no_call_in_a_call() -> None:
    atoms, again = chain("sin"), chain("sin")
    top: Polynomial = {((_DEEP, 1),): Fraction(1)}
    d = Definition("deep", (0,), (), (top,), ({},), 0, one_atom(0))
    with few_calls():
        assert _atom_key(atoms, _DEEP) != _atom_key(atoms, _DEEP - 1)
        assert _formula_key(atoms, top) == _formula_key(again, top)
        assert follows._shape(atoms, top, {0: ("u", 0)}) != follows._shape(atoms, top, {0: 1})
        assert _key(atoms, d) == _key(again, d)


def test_a_file_whose_atoms_nest_as_deep_as_a_file_may_is_checked_through_use() -> None:
    """4,095 sines, each of the one before, over x: a chain of 4,096 atoms, as deep as a file may
    nest. A statement says that the square of the last is not below zero, and another uses it with
    each atom standing for itself: each key is worked out with no call in a call. With a call for
    each part of a key, the use was refused at Python's limit on nested calls."""
    atoms: list[Data] = [{"name": "x"}, *({"sin": [["1", [[n, 1]]]]} for n in range(_DEEP))]
    square = [["1", [[_DEEP, 2]]]]
    shown = {"rule": "numbers", "atoms": atoms, "always": [[">=", square]]}
    proof = ["sum", ">=", square, [["1", [], [[["1", [[_DEEP, 1]]]]]]]]
    entries = [[["1", [[n, 1]]]] for n in range(len(atoms))]
    statements = [
        {**shown, "proofs": [[proof]]},
        {**shown, "proofs": [[["use", 0, 0, entries, [], []]]]},
    ]
    theorems = [
        {"name": name, "file": "", "shows": [n]} for n, name in enumerate(("shown", "used"))
    ]
    data = add_normalized_construction(
        {"format": 2, "theorems": theorems, "statements": statements}
    )
    with few_calls():
        checked = certificates.check(data)
    assert not checked.problems and [name for name, _ in checked.theorems] == ["shown", "used"]


def test_a_formula_nested_deep_is_carried_with_no_call_in_a_call() -> None:
    atoms = chain("sin")
    top: Polynomial = {((_DEEP, 1),): Fraction(1)}
    with few_calls():
        assert _carried(atoms, atoms, top, {0: _atom(0)}) == top


def test_a_jet_nested_deep_in_jets_is_found_with_no_call_in_a_call() -> None:
    """F_n(...F_1(F_0(x))) with x := y: each jet is found at the other point, once. Each is looked
    for in the list from its start, as before, so the chain is half as deep as the others."""
    depth = _DEEP // 2
    atoms = [Atom("unknown", name="x"), Atom("unknown", name="y")]
    for point in (1, 0):
        for n in range(depth):
            inside = one_atom(len(atoms) - 1 if n else point)
            atoms.append(Atom("jet", f"F{n}", members=(inside,), jet=JETS["F"]))
    top: Polynomial = {((len(atoms) - 1, 1),): Fraction(1)}

    def same(a: Polynomial, b: Polynomial) -> bool:
        return a == b

    with few_calls():
        assert _instance(atoms, top, {0: _atom(1)}, same) == one_atom(depth + 1)


def test_atoms_nested_deep_get_a_value_with_no_call_in_a_call() -> None:
    run = Run(chain("root"), [])
    with few_calls():
        run._let_exist({_DEEP})
    assert run.exist == set(range(_DEEP + 1))
