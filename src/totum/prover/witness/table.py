"""Turning the prover's formulas into the polynomials of the checker.

The prover has formulas of one polynomial over a product of others, and `certificates/` has
polynomials in numbered atoms. `_Table` is the translation for one statement: it gives each name an
atom (the same atom each time, whatever order the proof is written in), and writes down how each
root, power, log, wave, integral, and jet was made, so that the checker can replay it with code of
its own. `NotWritten` is what is raised for a proof that cannot be written down. It may still be
right.
"""

import json
from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from typing import Any

from totum.certificates import Atom, Jet
from totum.certificates.atom_reader import (
    _ATOMS_TOO_DEEP,
    _DEEPEST_ATOMS,
    _TOO_HIGH_ORDER,
    _declarable,
    _depths,
)
from totum.certificates.atoms import _COMPLEX_GAMMA, _GAMMA_INTEGRALS, Bound, _atoms_in
from totum.certificates.atoms import Follow as FollowAtom
from totum.certificates.core import _TOO_MANY_DIGITS, _WHAT_A_NUMBER_IS, Refused
from totum.certificates.folds import _lone_atom
from totum.certificates.follow_keys import _OWN, _again, _carried
from totum.certificates.follow_keys import _key as _definition_key
from totum.certificates.follows import _extreme_keys
from totum.certificates.formulas import _reachable, _vanishes, _window_parts
from totum.certificates.names import _LONGEST_NAME, _TOO_LONG
from totum.certificates.polynomials import (
    _HIGHEST_POWER,
    _TOO_HIGH_POWER,
    _add,
    _polynomial,
    _power,
    _times,
)
from totum.certificates.statements import Definition, Extreme
from totum.errors import ChemError
from totum.prover.core.arithmetic import _Below
from totum.prover.core.bounds import _Bounded
from totum.prover.core.claims import Claim
from totum.prover.core.fields import Field
from totum.prover.core.state import _PLAIN, _Name, _names
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _is_unknown,
    _key,
    _names_in,
)
from totum.prover.core.unknowns import _alone as _alone_in
from totum.prover.core.waves import (
    _analytic_slope,
    _exact_wave,
    _term_unknown,
    _wave_atoms,
    _wave_base,
)

Polynomial = dict[tuple[tuple[int, int], ...], Fraction]


Step = list[Any]


_Place = tuple[Any, ...]
"""What a name is sorted by, so that its number does not depend on when it was made."""


_ONE: Polynomial = {(): Fraction(1)}


class NotWritten(ChemError):
    """A proof that could not be written down. It may still be right."""


def _names_in_waves(*formulas: Mapping[Any, Fraction]) -> list[_Name]:
    """Every sine and cosine in some polynomials of names."""
    found = {x for a in formulas for m in a for x, _ in m if _names[x].trig is not None}
    return [_names[x] for x in sorted(found)]


def _data(a: Polynomial) -> list[Any]:
    """A polynomial as `json` can write it.

    A power above the highest that the second checker reads, or a number with more digits, is
    refused here with the checker's words (ADR 127), rather than written. A name's formula
    (`let`) is held to them too, as the checker holds it (ADR 129).
    """
    for monomial, number in a.items():
        if any(power > _HIGHEST_POWER for _, power in monomial):
            raise NotWritten(_TOO_HIGH_POWER)
        _ask_digits(number)
    return [[str(number), [list(pair) for pair in m]] for m, number in sorted(a.items())]


def _ask_digits(number: Fraction) -> None:
    """Refuse a number with more digits in a part than the second checker reads (ADR 127)."""
    top, bottom = abs(number.numerator), number.denominator
    if top >= _TOO_MANY_DIGITS or bottom >= _TOO_MANY_DIGITS:
        raise NotWritten(_WHAT_A_NUMBER_IS)


def _digits_of(number: Fraction) -> str:
    """A number as the file writes it, once it is asked its digits (`_ask_digits`)."""
    _ask_digits(number)
    return str(number)


def _alone(atom: int) -> Polynomial:
    return {((atom, 1),): Fraction(1)}


def _given_when(one: Unknown) -> tuple[int, str]:
    """When `let` gave a formula its name, and the name: the order of the lines of the names."""
    assert one.named is not None
    return one.named


class _Needs(Exception):
    """Raised by `_Table.name`, while a definition is written, for a number of one that is not
    written yet: the walk stops, and `_Table.definition` writes that one first (ADR 145)."""

    def __init__(self, definition: Any) -> None:
        """Ask for this definition to be written first."""
        super().__init__(definition)
        self.definition = definition


class _Table:
    """The atoms of one statement, and how the formulas of the prover are written in them.

    The checker prints the terms of a formula in the order of the atoms. So that order may depend on
    what is written alone, and not on how it was found or on who wrote it first. The atoms of a
    formula that are not here yet get their numbers as `_place` sorts them, and `Book.number` writes
    what a statement says before why it is so.
    """

    def __init__(self) -> None:
        self.atoms: list[Atom] = []
        self.made_of: list[Any] = []
        """What the prover has for each: a name, or the polynomial that it is one over."""
        self._names: dict[object, int] = {}
        self._inverses: dict[Any, int] = {}
        self._places: dict[int, _Place] = {}
        self._fields: dict[Field, str] = {}
        self._here: set[int] = set()
        self.premises: tuple[object, ...] = ()
        """What the statement takes for true at every point, which `at_point` names by number."""
        self.definitions: list[Any] = []
        """The motions that define the numbers of the statement, as `follow` made them."""
        self._follows: list[dict[str, Any]] = []
        self._writing = False
        """Whether a definition is being written (`definition`), whose walk stops at one that is
        not written yet, rather than writing it in a call of its own."""
        self.saying = False
        """Whether what is written now is what the statement says, before any proof (`_say`)."""
        self._named: dict[int, Unknown] = {}
        self._walked: dict[int, Unknown] = {}
        self.lets: list[tuple[str, Polynomial]] = []
        """The names that `let` gave to formulas that the statement says, each with its formula,
        in the order in which they were given (ADR 124). `Book.number` writes them down."""

    def _place(self, name: _Name) -> _Place:
        """Where a name goes among others: unknowns as they were made, then what is made of them.

        A root, say, is kept as the first formula that had it wrote it, perhaps in another theorem,
        and numbered as it was made. So its place comes from what it is of, and from neither.
        """
        if name.number not in self._places:
            self._places[name.number] = self._made(name)
        return self._places[name.number]

    def _made(self, name: _Name) -> _Place:
        if name.box_root is not None or _is_unknown(name):
            return (0, name.number)
        if name.jet is not None:
            return (1, "jet", name.number)
        if name.follow is not None:
            return (1, "follow", name.number)
        if name.bound is not None:
            return (1, "partials", name.number)
        if name.complex_rule is not None:
            rule = name.complex_rule
            return (
                1,
                rule.kind,
                rule.side,
                rule.abel,
                tuple(self._polynomial_place(arg) for arg in rule.arguments),
            )
        if name.analytic is not None:
            return (1, name.analytic, self._polynomial_place(name.analytic_of or {}))
        if name.trig is not None:
            assert name.wave_angle is not None
            return (1, name.trig, self._formula_place(name.wave_angle))
        one = name.integral or name.opened
        if one is not None:
            ends = [
                tuple((n, self._formula_place(at)) for n, at in sorted(end.items()))
                for end in (one.at_from, one.at_to)
            ]
            return (1, "integral", self._place(one.by), self._polynomial_place(one.of), *ends)
        if name.least is not None:
            return (1, "least", *(self._polynomial_place(one) for one in name.least))
        kinds = {
            "exp": name.exp,
            "inverse": name.inverse,
            "log": name.log,
            "root": name.square,
            "whole turn": name.whole_turn_of,
        }
        for kind, of in kinds.items():
            if of is not None:
                return (1, kind, self._polynomial_place(of))
        return (1, "pi")

    def _polynomial_place(self, a: Mapping[Any, Fraction]) -> _Place:
        return tuple(
            sorted(
                (tuple(sorted((self._place(_names[x]), n) for x, n in monomial)), number)
                for monomial, number in a.items()
            )
        )

    def _formula_place(self, one: Unknown) -> _Place:
        below = sorted(
            (self._polynomial_place(key.base), power) for key, power in one.below.items()
        )
        return (self._polynomial_place(one.top), tuple(below))

    def _names_first(self, *polynomials: Mapping[Any, Fraction]) -> None:
        """Give each name in these that is not here yet its number, in the order of `_place`."""
        new = {x for a in polynomials for monomial in a for x, _ in monomial} - self._here
        for name in sorted((_names[x] for x in new), key=self._place):
            self.name(name)
        self._here |= new

    def _bases(self, keys: Iterable[_Below]) -> None:
        """Number one over each of these, if it has no number, in the order of what it is over."""
        new = (key.base for key in keys if _key(key.base) not in self._inverses)
        for base in sorted(new, key=self._polynomial_place):
            self.inverse(base)

    def _new(self, atom: Atom, made_of: Any) -> int:
        self.atoms.append(atom)
        self.made_of.append(made_of)
        return len(self.atoms) - 1

    def _unique_name(self, text: str) -> str:
        taken = {atom.name for atom in self.atoms}
        label, index = text, 1
        while label in taken:
            index += 1
            label = f"{text} #{index}"
        return label

    def definition(self, definition: Any) -> int:
        """The place of a motion that defines numbers, which is written down if it was not.

        A definition's rates, start and `until` may hold numbers of earlier ones, to any depth
        (ADR 145). Each is written in the order in which a walk that wrote each definition it
        reaches, where it reaches it, would write them, with a list rather than a call for each
        level: the walk of one stops where it reaches a number of a definition that is not written
        (`_Needs`), that one is written, and the walk starts again. What it made before it stopped
        is in the table, and is found again, not made again, so every atom is made where that walk
        would make it, and the file is the same whatever the depth."""
        waiting = [definition]
        while waiting:
            one = waiting[-1]
            if self._written(one) is not None:
                waiting.pop()
                continue
            outer, self._writing = self._writing, True
            try:
                self._write_definition(one)
            except _Needs as needed:
                waiting.append(needed.definition)
            finally:
                self._writing = outer
        found = self._written(definition)
        assert found is not None
        return found

    def _written(self, definition: Any) -> int | None:
        """The place of a definition that is written, if it is."""
        return next((n for n, one in enumerate(self.definitions) if one is definition), None)

    def _write_definition(self, definition: Any) -> int:
        """Write down one motion that defines numbers, which is not yet written."""
        unknowns = [self.name(one) for one in definition.unknowns]
        arguments = [self.name(one) for one in definition.arguments]
        # The checker differentiates the rates of the motion itself and `until`, the time too,
        # along each unknown and each argument (`_check_motion`), and with tangents each start
        # along its argument (`_check_tangents`, ADR 126). Each atom that such a change asks for
        # is put in, whether or not the definition has tangents.
        changed = [definition.rates[one.number] for one in definition.base()]
        changed.append(definition.until)
        if definition.tangents:
            changed += list(definition.start.values())
        for one in changed:
            self.for_its_change(self.formula(one))
        # Imported here: `witness.motions` imports this module.
        from totum.prover.witness.motions import _next_jets

        # The next derivative of each field in them, along each unknown and argument, which the
        # checker's walk and the derivatives in `along` ask for (ADR 146).
        moving: dict[int, Polynomial] = {
            self.name(one): {} for one in (*definition.unknowns, *definition.arguments)
        }
        for one in changed:
            for atom in sorted(_reachable(self.atoms, self.formula(one))):
                if self.atoms[atom].jet is not None:
                    _next_jets(self, atom, moving)
        record = {
            "name": definition.name,
            "unknowns": unknowns,
            "of": arguments,
            "rates": [_data(self.formula(definition.rates[n])) for n in definition.rates],
            "start": [_data(self.formula(definition.start[n])) for n in definition.rates],
            "clock": self.name(definition.clock),
            "until": _data(self.formula(definition.until)),
        }
        if definition.timed:
            record["timed"] = True
        if definition.order != 1:
            # Order 1 is left out, so that a file of a motion of order 1 is as it was (ADR 149).
            record["order"] = definition.order
        if definition.tangents:
            record["tangents"] = [
                [self.name(_names[x]), i, self.name(_names[w])] for x, i, w in definition.tangents
            ]
        if definition.extremes:
            # Each least and greatest over the window (ADR 148), whose atoms are written first.
            record["extremes"] = [
                [name, "least" if least else "greatest", _data(self.formula(formula))]
                for name, least, formula in definition.extremes
            ]
        self.definitions.append(definition)
        self._follows.append(record)
        if self.saying:
            # The names that `follow` was given for the words (ADR 136), as those that its rates
            # were built of: taken only where what a statement says is written.
            for one in definition.names:
                self._note_names(one)
        return len(self.definitions) - 1

    def ready_for_change(self, atom: int) -> None:
        """Put in the atoms that the checker's change of one atom asks for (`_change`), which may
        be in no other formula of the statement: the other wave of its angle, the derivative of
        atan, erf and Gamma, and one over a root, or over what a log is of."""
        one, made = self.atoms[atom], self.made_of[atom]
        if one.kind in ("sin", "cos"):
            assert isinstance(made, _Name) and made.partner is not None
            self.name(_names[made.partner])
        elif one.kind in ("atan", "erf_integral", "gamma"):
            self.formula(_analytic_slope(made))
        elif one.kind == "root":
            self.inverse({((made.number, 1),): Fraction(1)})
        elif one.kind == "log":
            self.inverse(made.log)

    def for_its_change(self, formula: Polynomial) -> None:
        """Ready each atom of a formula, at any depth, for the checker's change of it."""
        waiting, seen = list(_atoms_in(formula)), set()
        while waiting:
            atom = waiting.pop()
            if atom in seen:
                continue
            seen.add(atom)
            one = self.atoms[atom]
            if one.kind == "integral":
                waiting += [*_atoms_in(one.value), *(_window_parts(one) if one.opaque else [])]
            elif one.kind in (*_COMPLEX_GAMMA, "jet", "follow"):
                waiting += [part for arg in one.members for part in _atoms_in(arg)]
            else:
                waiting += _atoms_in(one.of)
            self.ready_for_change(atom)

    def follows(self) -> list[dict[str, Any]]:
        """The motions that define numbers, as `json` can write them."""
        return self._follows

    def name(self, name: _Name) -> int:
        """The atom for a name: an unknown, a root, one over something, or an integral."""
        if name.follow is not None:
            if name.number not in self._names:
                applied = name.follow
                if self._writing and self._written(applied.definition) is None:
                    raise _Needs(applied.definition)
                index = self.definition(applied.definition)
                args = tuple(self.formula(arg) for arg in applied.arguments)
                # The key that the second checker gives it when it reads the statement
                # (`follow_keys._key`), so that `_change` here reads the same definition there.
                written = _definition_of(self._follows[index], len(self.atoms))
                extreme: tuple[object, ...] = ()
                try:
                    whole: tuple[object, ...] = _definition_key(self.atoms, written)
                    if applied.extreme is not None:
                        extreme = _extreme_keys(self.atoms, written)[applied.extreme]
                except Refused:
                    # A kind that a definition does not take: the file is written, and the second
                    # checker refuses the definition when it reads it, with its own words.
                    whole = ()
                if applied.extreme is not None:
                    # A least or greatest over a window (ADR 148), keyed as the checker keys it.
                    place = FollowAtom(
                        index, None, None, key=whole, extreme=applied.extreme, extreme_key=extreme
                    )
                    named = applied.definition.extremes[applied.extreme][0]
                    label = f"{applied.definition.name}.{named}"
                else:
                    assert applied.unknown is not None
                    x = applied.definition.unknowns[applied.unknown]
                    place = FollowAtom(
                        index, applied.unknown, applied.by, key=whole, order=written.order
                    )
                    label = f"{applied.definition.name}.{x.text}"
                self._names[name.number] = self._new(
                    Atom("follow", label, members=args, follow=place), name
                )
            return self._names[name.number]
        if name.bound is not None:
            return self.bounded(name)
        if name.jet is not None:
            if name.number not in self._names:
                jet = name.jet
                field = jet.field
                coordinates = tuple(
                    (self.name(coord), coord.dimension) for coord in field._coordinates
                )
                args = tuple(self.formula(arg) for arg in jet.arguments)
                if field not in self._fields:
                    self._fields[field] = self._unique_name(field._name)
                record = Jet(coordinates, field._dimension, field._order, jet.index, name.dimension)
                self._names[name.number] = self._new(
                    Atom("jet", self._fields[field], members=args, jet=record), name
                )
            return self._names[name.number]
        if name.box_root is not None:
            if name.number not in self._names:
                first = name.box_root.numbers[0]
                if first != name.number:
                    self.name(_names[first])
                index = name.box_root.numbers.index(name.number)
                label = self._unique_name(name.text)
                self._names[name.number] = self._new(
                    Atom("box_root", label, coordinate=index), name
                )
            return self._names[name.number]
        if name.integral is not None:
            return self.integral(name)
        if name.opened is not None:
            return self.opened(name)
        if name.least is not None:
            return self.least(name)
        if name.inverse is not None:
            return self.inverse(name.inverse, name.squared)
        if name.exp is not None or name.log is not None:
            if name.number not in self._names:
                # What it is made of comes first, as the checker reads the atoms in order.
                inside = self.polynomial(name.exp if name.exp is not None else name.log or {})
                kind = "exp" if name.exp is not None else "log"
                self._names[name.number] = self._new(Atom(kind, of=inside), name)
            return self._names[name.number]
        if name.complex_rule is not None:
            if name.number not in self._names:
                rule = name.complex_rule
                args = tuple(self.polynomial(argument) for argument in rule.arguments)
                self._names[name.number] = self._new(
                    Atom(rule.kind, members=args, side=rule.side, abel=rule.abel), name
                )
            return self._names[name.number]
        if name.analytic is not None:
            if name.number not in self._names:
                inside = self.polynomial(name.analytic_of or {})
                self._names[name.number] = self._new(Atom(name.analytic, of=inside), name)
            return self._names[name.number]
        if name.trig is not None:
            key: object = name.number
            if key not in self._names:
                wave_angle = name.wave_angle
                assert wave_angle is not None
                angle = self.formula(wave_angle)
                atom = self._new(Atom(name.trig, of=angle), name)
                self._names[key] = atom
            return self._names[key]
        if name.pi_symbol:
            if "pi" not in self._names:
                self._names["pi"] = self._new(Atom("pi"), name)
            return self._names["pi"]
        if name.whole:
            key = ("whole", name.number)
            if key not in self._names:
                text = self._unique_name(name.text)
                atom = self._new(Atom("whole", name=text), name)
                self._names[key] = atom
            return self._names[key]
        if name.whole_turn:
            key = ("whole_turn", name.number)
            if key not in self._names:
                of = self.polynomial(name.whole_turn_of or {})
                atom = self._new(Atom("whole_turn", of=of), name)
                self._names[key] = atom
            return self._names[key]
        if name.number not in self._names:
            if name.square is not None:
                atom = self._new(Atom("root", of=self.polynomial(name.square)), name)
            else:
                # The first free name: the display name itself, or one with a number no other has.
                text = self._unique_name(name.text)
                atom = self._new(
                    Atom("unknown", text, above=name.above, below=name.below, range=name.between),
                    name,
                )
            self._names[name.number] = atom
        return self._names[name.number]

    def bounded(self, name: _Name) -> int:
        """The atom for a bound on partial derivatives (ADR 147): its slots and the atoms of its
        template first, then its members, then it."""
        if name.number not in self._names:
            bounded = name.bound
            assert isinstance(bounded, _Bounded)
            slots = tuple(self.name(slot) for slot in bounded.slots)
            formulas = tuple(self.formula(one) for one in bounded.formulas)
            members = tuple(self.polynomial(top) for top in bounded.members)
            own = set(slots)
            total = all(
                atom in own
                or (
                    self.atoms[atom].jet is not None
                    and all(_atoms_in(member) <= own for member in self.atoms[atom].members)
                )
                for formula in formulas
                for atom in _atoms_in(formula)
            )
            record = Bound(slots, bounded.of, bounded.least, bounded.most, formulas, total)
            self._names[name.number] = self._new(
                Atom("partials", members=members, bound=record), name
            )
        return self._names[name.number]

    def least(self, name: _Name) -> int:
        """The atom for the least of some polynomials, with the unknowns in them before it."""
        if name.number not in self._names:
            assert name.least is not None
            members = tuple(self.polynomial(member) for member in name.least)
            self._names[name.number] = self._new(Atom("least", members=members), name)
        return self._names[name.number]

    def integral(self, name: _Name) -> int:
        """The atom for a definite integral, with every atom that it is made of before it."""
        if name.number in self._names:
            return self._names[name.number]
        one = name.integral
        assert one is not None
        # Each atom that the integral is made of comes first, as the checker reads them in order.
        by = self.name(one.by)
        against = None if one.against is None else self.name(one.against)
        of = self.polynomial(one.of)
        antiderivative = self.polynomial(one.antiderivative)
        rates = {
            self.name(_names[number]): self.polynomial(rate.top)
            for number, rate in sorted(one.rates.items())
        }
        at_from = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_from.items())
        }
        at_to = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_to.items())
        }
        # The checker rebuilds each wave of the antiderivative at both ends from atoms that are
        # there already. They are written even where they cancel in the value, as at `start == end`.
        # So it does each e to a power, which may be inside another.
        with_e = any(name.exp is not None for name in _all_names_in(one.antiderivative))
        if with_e or any(name.trig is not None for name in _names_in(one.antiderivative)):
            wide = Unknown(one.antiderivative, {}, _PLAIN)
            for ends in (one.at_from, one.at_to):
                if ends:
                    self.polynomial(_replaced(wide, ends, with_e).top)
        for at_end in one.at_ends:
            # Each log, root, and division at an end, also where they cancel in the value.
            self.polynomial(at_end)
        if one.between:
            # The second checker's rate of a log is over what it is the log of, and its rate of a
            # root is over the root. It looks for those atoms, however the integrand was written.
            for part in _all_names_in(one.antiderivative, one.of):
                if part.log is not None:
                    self.inverse(part.log)
                elif part.square is not None:
                    self.inverse({((part.number, 1),): Fraction(1)})
        value = self.polynomial(one.value)
        for wave in _names_in_waves(one.antiderivative, one.of):
            # The rate of a wave needs the other wave of its angle, and it has to come before.
            if wave.partner is not None:
                self.name(_names[wave.partner])
        factor = self.polynomial(one.factor or {})
        atom = self._new(
            Atom(
                "integral",
                of=of,
                value=value,
                by=by,
                antiderivative=antiderivative,
                rates=rates,
                at_from=at_from,
                at_to=at_to,
                against=against,
                wave=one.wave,
                factor=factor,
                opaque=one.opaque,
                between=one.between,
            ),
            name,
        )
        self._names[name.number] = atom
        return atom

    def opened(self, name: _Name) -> int:
        """The atom for an open integral, with every atom that it is made of before it."""
        if name.number in self._names:
            return self._names[name.number]
        one = name.opened
        assert one is not None
        by = self.name(one.by)
        of = self.polynomial(one.of)
        rates = {
            self.name(_names[number]): self.polynomial(rate.top)
            for number, rate in sorted(one.rates.items())
        }
        at_from = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_from.items())
        }
        at_to = {
            self.name(_names[number]): self.polynomial(at.top)
            for number, at in sorted(one.at_to.items())
        }
        atom = self._new(
            Atom("open", of=of, by=by, rates=rates, at_from=at_from, at_to=at_to), name
        )
        self._names[name.number] = atom
        return atom

    def inverse(self, base: Mapping[Any, Fraction], squared: Any = None) -> int:
        """The atom for one over a polynomial of the prover."""
        key = _key(base)
        if key not in self._inverses:
            of = self.polynomial(base)
            self._inverses[key] = self._new(Atom("inverse", of=of), (dict(base), squared))
        return self._inverses[key]

    def polynomial(self, a: Mapping[Any, Fraction]) -> Polynomial:
        """A polynomial in names, as one in atoms."""
        self._names_first(a)
        total: Polynomial = {}
        for monomial, number in a.items():
            pairs = sorted((self.name(_names[x]), n) for x, n in monomial)
            total[tuple(pairs)] = total.get(tuple(pairs), Fraction(0)) + number
        return total

    def formula(self, one: Unknown) -> Polynomial:
        """A formula as a polynomial: what it is divided by becomes a product of atoms."""
        if self.saying:
            self._note_names(one)
        total = self.polynomial(one.top)
        self._bases(one.below)
        for key, power in one.below.items():
            total = _times(total, _power(_alone(self.inverse(key.base)), power))
        return total

    def carried(
        self, there: Sequence[Atom], formula: Polynomial, put: Mapping[int, Polynomial]
    ) -> Polynomial:
        """A formula there with `put` in, as the checker makes it, its atoms put in the table.

        The checker makes each atom again of exactly what it is of there with all of that put in
        (`follow_keys._carried`), and looks for it in the list. The prover writes a formula in a
        form of its own: at x1 = 1/b, one over x + x1 is b over b x + 1. So an atom of the checker's
        form may be in no formula of the prover's, and is put in here (ADR 134).
        """
        try:
            for n in sorted(_reachable(there, formula)):
                one = there[n]
                if n in put or one.kind in ("unknown", "pi"):
                    continue
                of = _carried(there, self.atoms, one.of, put)
                if self._found(one.kind, of):
                    continue
                # The checker makes cos(2 k) of cos(k) and sin(k), so both have to be in the list.
                # A new atom for cos(2 k) would be another than the one that the prover writes.
                wave = one.kind in ("sin", "cos")
                if wave and self._wave_partners(of) and self._found(one.kind, of):
                    continue
                if not of or one.kind not in _OWN:
                    _again(self.atoms, one.kind, of)  # It has no value, or is not taken: it raises.
                self._new(Atom(one.kind, of=of), None)
            return _carried(there, self.atoms, formula, put)
        except Refused as refused:
            raise NotWritten(str(refused)) from None

    def _found(self, kind: str, of: Polynomial) -> bool:
        """Whether the checker makes an atom of a kind, of a formula, from those of the table."""
        try:
            _again(self.atoms, kind, of)
        except Refused:
            return False
        return True

    def _wave_partners(self, angle: Polynomial) -> bool:
        """Put in the other wave of each wave here whose angle is of a term of this one. Gives
        whether there is such a wave."""
        waves = [
            n
            for n, one in enumerate(self.atoms)
            if one.kind in ("sin", "cos")
            and self.made_of[n] is not None
            and not one.of.keys().isdisjoint(angle)
        ]
        for n in waves:
            self.ready_for_change(n)
        return bool(waves)

    def _note_names(self, one: Unknown) -> None:
        """Note each formula with a name that `one` was built of, as the program wrote it.

        These are the names of the statement as it was built, which `said_names` takes. Each
        object that is walked is kept until the statement is written, so that no other object can
        take its id while it is.
        """
        waiting: list[object] = [one]
        while waiting:
            item = waiting.pop()
            if isinstance(item, tuple | list):
                waiting.extend(item)
            elif isinstance(item, Unknown) and id(item) not in self._walked:
                self._walked[id(item)] = item
                if item.named is not None:
                    self._named[id(item)] = item
                waiting += [item.shape, item._construction, item.made_of]

    def _known(self, one: Unknown) -> bool:
        """Whether a formula is made of atoms that the table has already, so it adds none."""
        numbered = {name.number for name in self.made_of if isinstance(name, _Name)}
        return all(name.number in numbered for name in _names_in(one.top)) and all(
            _key(key.base) in self._inverses for key in one.below
        )

    def said_names(self, made: Iterable[Unknown]) -> None:
        """Write down each name of the statement, once all that it says is written (ADR 124).

        A name of any formula comes from how the statement was built: the formulas that what it
        says was made of (`_note_names`). A name of one atom may also come from the code of its
        claim before it (`made`), as for a root that a law of the library writes, which the program
        cannot build with its own name: it is taken only for an atom of the statement that no
        other name has, and under a name that no other has. So a name of a sum or a product never
        comes from a hint, a helper of a proof, or another part. Only names of formulas made of the
        statement's atoms are taken: any other would print nowhere, and would only add atoms.
        Where the statement was built with two names of one formula, the one given first is kept.
        Two formulas of the statement with one name are refused: the program named two things
        alike.
        """
        formulas: dict[str, Polynomial] = {}
        given: dict[str, tuple[int, str]] = {}
        named: set[frozenset[tuple[Any, Fraction]]] = set()

        def take(one: Unknown, atom_alone: bool) -> None:
            assert one.named is not None
            name = one.named[1]
            formula = self.formula(one)
            if atom_alone and (name in formulas or _lone_atom(formula) is None):
                return
            if formulas.get(name, formula) != formula:
                raise ChemError(
                    f"two formulas of one statement are named {name!r}; give each a name of its own"
                )
            key = frozenset(formula.items())
            if name not in formulas and key not in named:
                formulas[name], given[name] = formula, one.named
                named.add(key)

        for one in sorted(self._named.values(), key=_given_when):
            if self._known(one):
                take(one, False)
        for one in sorted((one for one in made if one.named is not None), key=_given_when):
            if self._known(one):
                take(one, True)
        self.lets = sorted(formulas.items(), key=lambda pair: given[pair[0]])

    def sum(self, one: Unknown) -> Polynomial:
        """A formula as the sum that it was written as, which has smaller terms than one fraction.

        It falls back on the fraction if the two are not seen to be the same.
        """
        self._names_first(*one.pieces.values())
        self._bases(key for below in one.pieces for key, _ in below)
        total: Polynomial = {}
        for below, top in one.pieces.items():
            part = self.polynomial(top)
            for key, power in below:
                part = _times(part, _power(_alone(self.inverse(key.base)), power))
            total = _add(total, part)
        whole = self.formula(one)
        return total if _vanishes(self.atoms, _add(total, whole, -1)) else whole

    def claim(self, claim: Claim) -> list[Any]:
        """A claim as `json` can write it."""
        return [claim.kind, _data(self.formula(claim.of))]

    def construction(
        self, formula: Unknown, *, new_atoms: bool, variable_inverses: bool
    ) -> list[list[Any]]:
        """Write the arithmetic operations retained from the construction of a polynomial."""
        nodes: list[list[Any]] = []
        known: dict[int, tuple[Unknown, int]] = {}
        covers: dict[int, set[int]] = {}

        def partial_atom(one: Unknown, kind: str) -> _Name | None:
            names = _names_in(one.top)
            if (
                len(names) == 1
                and one.top == {((names[0].number, 1),): Fraction(1)}
                and not one.below
                and (names[0].square is not None if kind == "sqrt" else names[0].log is not None)
            ):
                return names[0]
            return None

        def positive_unknown(one: Unknown) -> _Name | None:
            name = _alone_in(one)
            return name if name is not None and name.above is not None and name.above >= 0 else None

        def visit(one: Unknown) -> int:
            if id(one) in known:
                return known[id(one)][1]
            if one.below and not variable_inverses:
                raise NotWritten("this construction has no positive bound for a divisor")
            step: list[Any]
            included: set[int] = set()

            def child(value: Unknown) -> int:
                index = visit(value)
                included.update(covers[id(value)])
                return index

            def entries(values: tuple[object, ...]) -> list[int]:
                written = []
                for value in values:
                    if not isinstance(value, Unknown):
                        raise NotWritten("a construction entry must have an exact formula")
                    written.append(child(value))
                return written

            match one._construction or one.shape:
                case (("+" | "*") as op, Unknown() as a, Unknown() as b):
                    step = [op, child(a), child(b)]
                case ("neg", Unknown() as a):
                    step = ["neg", child(a)]
                case ("^", Unknown() as a, int() as power) if 0 <= power <= _HIGHEST_POWER:
                    # A higher power is no step that the checker reads (ADR 127): the claim is
                    # then written normalized, as for any formula with no construction.
                    step = ["^", child(a), power]
                case ("inv", Unknown() as a) if not a.below and set(a.top) <= {()}:
                    step = ["inv", child(a)]
                case ("inv", Unknown() as a) if (
                    variable_inverses and positive_unknown(a) is not None
                ):
                    step = ["inv", child(a), self.inverse(a.top)]
                case (("sqrt" | "log") as op, Unknown() as a):
                    atom = partial_atom(one, op)
                    step = [op, child(a), atom]
                    if atom is not None:
                        included.add(atom.number)
                    elif op == "sqrt":
                        step.append(_digits_of(one.top.get((), Fraction(0))))
                case ("exp", Unknown() as a):
                    step = ["exp", child(a), _alone_in(one)]
                case ("wave", str() as kind, Unknown() as angle, tuple() as terms, bool() as apart):
                    argument = child(angle)
                    parts: list[list[Any]] = []
                    for key, share in terms:
                        if _exact_wave(kind, key, share) is not None:
                            parts.append([child(_term_unknown(key, share))])
                        else:
                            base, multiple = _wave_base(share, apart, key == ("const",))
                            sine, cosine = _wave_atoms(key, base)
                            sine_name, cosine_name = _alone_in(sine), _alone_in(cosine)
                            assert sine_name is not None and cosine_name is not None
                            parts.append([multiple, sine_name, cosine_name])
                    step = ["wave", kind, argument, parts]
                case ("cross", axis, tuple() as left, tuple() as right):
                    step = ["cross", axis, entries(left), entries(right)]
                case ("det", tuple() as rows):
                    step = ["det", [entries(row) for row in rows]]
                case None if not one.below and (not one.top or set(one.top) == {()}):
                    step = ["number", _digits_of(one.top.get((), Fraction(0)))]
                case None if (name := _alone_in(one)) is not None and (
                    _is_unknown(name) or name.pi_symbol or name.whole_turn
                ):
                    step = ["atom", name]
                case _:
                    raise NotWritten("this formula has no recorded polynomial construction")
            if not one.needs <= included:
                raise NotWritten(
                    "this construction does not record every root or logarithm it uses"
                )
            index = len(nodes)
            nodes.append(step)
            known[id(one)] = (one, index)
            covers[id(one)] = included
            return index

        try:
            visit(formula)
        except NotWritten:
            return []
        references = [(step, 1) for step in nodes if step[0] == "atom"]
        references.extend(
            (step, 2) for step in nodes if step[0] in ("exp", "sqrt", "log") and step[2] is not None
        )
        references.extend(
            (part, index)
            for step in nodes
            if step[0] == "wave"
            for part in step[3]
            if len(part) == 3
            for index in (1, 2)
        )
        if not new_atoms:
            known_names = {name.number for name in self.made_of if isinstance(name, _Name)}
            if any(step[index].number not in known_names for step, index in references):
                return []
        for step, index in references:
            step[index] = self.name(step[index])
        return nodes

    def data(self) -> list[Any]:
        """All atoms as `json` can write them.

        What the second checker refuses as it reads atoms (ADR 127) is refused here with its
        words, rather than written: a name of more than 1,000 characters, a field of an order
        above 32, a bound with more digits than a number may have, and atoms that nest deeper
        than 4,096.
        """
        if max(_depths(self.atoms), default=0) > _DEEPEST_ATOMS:
            raise NotWritten(_ATOMS_TOO_DEEP)
        for atom in self.atoms:
            # The names that the file writes: a number that a motion defines is named by the
            # checker from its motion's name, which `follow` holds to the same length.
            named = atom.kind in ("unknown", "whole", "box_root", "jet")
            if named and len(atom.name) > _LONGEST_NAME:
                raise NotWritten(_TOO_LONG)
            if atom.jet is not None and not _declarable(atom.jet.order):
                raise NotWritten(_TOO_HIGH_ORDER)
            for bound in (atom.above, atom.below, *(atom.range or ())):
                if bound is not None:
                    _ask_digits(bound)
        found: list[Any] = []
        for atom in self.atoms:
            if atom.kind == "unknown":
                fields: dict[str, Any] = {"name": atom.name}
                if atom.above is not None:
                    fields["above"] = str(atom.above)
                if atom.below is not None:
                    fields["below"] = str(atom.below)
                if atom.range is not None:
                    fields["between"] = [str(bound) for bound in atom.range]
                found.append(fields)
            elif atom.jet is not None:
                jet = atom.jet
                found.append(
                    {
                        "jet": {
                            "name": atom.name,
                            "coordinates": [[axis, list(unit)] for axis, unit in jet.coordinates],
                            "dimension": list(jet.dimension),
                            "order": jet.order,
                            "arguments": [
                                [list(unit), _data(arg)]
                                for (_, unit), arg in zip(
                                    jet.coordinates, atom.members, strict=True
                                )
                            ],
                            "index": list(jet.index),
                            "result_dimension": list(jet.result_dimension),
                        }
                    }
                )
            elif atom.follow is not None:
                follow = atom.follow
                parts: list[object] = [
                    follow.definition,
                    follow.unknown,
                    [_data(arg) for arg in atom.members],
                    follow.by,
                ]
                # A least or greatest over a window has a fifth part, its place (ADR 148).
                if follow.extreme is not None:
                    parts.append(follow.extreme)
                found.append({"follow": parts})
            elif atom.kind == "box_root":
                name = self.made_of[len(found)]
                root = name.box_root
                assert root is not None
                source = (
                    self._names[root.numbers[0]]
                    if atom.coordinate
                    else json.loads(root.certificate)
                )
                found.append({"box_root": [atom.name, source, atom.coordinate]})
            elif atom.kind == "least":
                found.append({"least": [_data(member) for member in atom.members]})
            elif atom.bound is not None:
                bound = atom.bound
                found.append(
                    {
                        "partials": {
                            "slots": list(bound.slots),
                            "of": list(bound.of),
                            "orders": [bound.least, bound.most],
                            "formulas": [_data(formula) for formula in bound.formulas],
                            "at": [_data(member) for member in atom.members],
                        }
                    }
                )
            elif atom.kind == "integral":
                written: dict[str, Any] = {
                    "of": _data(atom.of),
                    "by": atom.by,
                    "antiderivative": _data(atom.antiderivative),
                    "rates": [[n, _data(of)] for n, of in sorted(atom.rates.items())],
                    "at_from": [[n, _data(of)] for n, of in sorted(atom.at_from.items())],
                    "at_to": (
                        [[n, _data(of)] for n, of in sorted(atom.at_to.items())]
                        if atom.at_to
                        else None
                    ),
                }
                if atom.against is not None:
                    written["against"] = atom.against
                if atom.wave:
                    written |= {
                        "wave": atom.wave,
                        "factor": _data(atom.factor),
                        "opaque": atom.opaque,
                    }
                found.append({"integral": written})
            elif atom.kind == "open":
                found.append(
                    {
                        "open_integral": {
                            "of": _data(atom.of),
                            "by": atom.by,
                            "rates": [[n, _data(of)] for n, of in sorted(atom.rates.items())],
                            "at_from": [[n, _data(of)] for n, of in sorted(atom.at_from.items())],
                            "at_to": [[n, _data(of)] for n, of in sorted(atom.at_to.items())],
                        }
                    }
                )
            elif atom.kind in _COMPLEX_GAMMA:
                args = [_data(arg) for arg in atom.members]
                payload = [args, atom.side, atom.abel] if atom.kind in _GAMMA_INTEGRALS else args
                found.append({atom.kind: payload})
            elif atom.kind in ("pi", "whole", "whole_turn", "sin", "cos"):
                if atom.kind == "whole":
                    found.append({"whole": atom.name})
                else:
                    found.append({atom.kind: _data(atom.of)})
            else:
                found.append({atom.kind: _data(atom.of)})
        return found


def _definition_of(record: Mapping[str, Any], n: int) -> Definition:
    """A definition as the file writes it, read as the second checker reads it."""
    return Definition(
        record["name"],
        tuple(record["unknowns"]),
        tuple(record["of"]),
        tuple(_polynomial(rate, n) for rate in record["rates"]),
        tuple(_polynomial(at, n) for at in record["start"]),
        record["clock"],
        _polynomial(record["until"], n),
        record.get("timed", False),
        tuple((x, i, w) for x, i, w in record.get("tangents", [])),
        extremes=tuple(
            Extreme(name, kind == "least", _polynomial(formula, n))
            for name, kind, formula in record.get("extremes", [])
        ),
        order=record.get("order", 1),
    )
