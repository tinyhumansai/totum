"""How the formulas of a statement are made from its atoms: the construction, read and rebuilt.

Each claim of a statement has a construction in the file, a list of exact operations on atoms and
on earlier results, and `_read_construction` rebuilds the claim from it, and refuses one that does
not make the polynomial written. A construction is checked by exact arithmetic before any proof is
read; what it makes of one claim is kept by its weight while that claim is rebuilt, and its numbers
are worked out by `work`'s charged operations (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Container, Sequence
from fractions import Fraction
from functools import partial
from itertools import permutations

from .atom_reader import _has_waves
from .atoms import Atom, _atoms_in
from .core import Claim, Json, Polynomial, Refused, _ask, _read_number
from .formulas import (
    _exact_angle_wave,
    _is_opaque,
    _reachable,
    _settle_waves,
    _vanishes,
    _waves_added,
)
from .polynomials import (
    _HIGHEST_POWER,
    _TOO_HIGH_POWER,
    _add,
    _atom,
    _number,
    _polynomial,
    _power,
    _put_atoms,
    _times,
    _weight,
)
from .work import _divide_numbers, _Kept, _multiply_numbers


def _positive_simple_unknown(atoms: Sequence[Atom], divisor: Polynomial) -> int | None:
    """Whether a divisor is one declared unknown whose bound proves it is positive."""
    if len(divisor) != 1:
        return None
    ((monomial, coefficient),) = divisor.items()
    if coefficient != 1 or len(monomial) != 1:
        return None
    atom, power = monomial[0]
    if power != 1 or not 0 <= atom < len(atoms) or atoms[atom].kind != "unknown":
        return None
    above = atoms[atom].above
    return atom if above is not None and above >= 0 else None


def _construction_zero(
    atoms: Sequence[Atom], difference: Polynomial, bounds: Container[int], *, roots: bool = False
) -> bool:
    """Compare constructions using the circle and the explicitly allowed rewrites."""
    if _has_waves(atoms, difference):
        difference = _settle_waves(atoms, difference)
    if not difference:
        return True
    return all(
        _is_opaque(atoms[n])
        or (roots and atoms[n].kind == "root")
        or (atoms[n].kind == "inverse" and _positive_simple_unknown(atoms, atoms[n].of) in bounds)
        for n in _reachable(atoms, difference)
    ) and _vanishes(atoms, difference)


def _construction_wave(
    atoms: Sequence[Atom],
    kind: str,
    argument: Polynomial,
    parts: Json,
    earlier: Callable[[Json], Polynomial],
    bounds: Container[int],
) -> Polynomial:
    """Replay the addition, opposite-angle, and exact-angle laws on the recorded parts."""
    _ask(isinstance(parts, list), "a wave construction has a list of angle parts")
    angle: Polynomial = {}
    waves = (_number(0), _number(1))
    budget = 10
    for part in parts:
        match part:
            case [index]:
                term = earlier(index)
                sine = _exact_angle_wave(atoms, "sin", term)
                cosine = _exact_angle_wave(atoms, "cos", term)
                _ask(sine is not None and cosine is not None, "a wave part needs an exact angle")
                assert sine is not None and cosine is not None
                pair = (_number(sine), _number(cosine))
            case [multiple, sine_atom, cosine_atom]:
                _ask(
                    type(multiple) is int and 0 < abs(multiple) <= budget,
                    "a wave construction expands at most ten nonexact angles",
                )
                budget -= abs(multiple)
                _ask(
                    type(sine_atom) is int
                    and type(cosine_atom) is int
                    and 0 <= sine_atom < len(atoms)
                    and 0 <= cosine_atom < len(atoms)
                    and atoms[sine_atom].kind == "sin"
                    and atoms[cosine_atom].kind == "cos"
                    and atoms[sine_atom].of == atoms[cosine_atom].of,
                    "a wave part needs the sine and cosine of one angle",
                )
                term = _add({}, atoms[sine_atom].of, multiple)
                base = (_atom(sine_atom), _atom(cosine_atom))
                pair = base
                for _ in range(abs(multiple) - 1):
                    pair = _waves_added(pair, base)
                if multiple < 0:
                    pair = (_add({}, pair[0], -1), pair[1])
            case _:
                raise Refused("a wave part needs an exact angle or two wave atoms")
        angle = _add(angle, term)
        waves = _waves_added(waves, pair)

    difference = _add(angle, argument, -1)
    pi = next((n for n, atom in enumerate(atoms) if atom.kind == "pi"), None)
    if pi is not None and difference:
        turns = {
            n: _times(_add({}, atoms[n].of, 2), _atom(pi))
            for n in _atoms_in(difference)
            if atoms[n].kind == "whole_turn"
        }
        if turns:
            difference = _put_atoms(difference, turns, keep=True)
    _ask(
        _construction_zero(atoms, difference, bounds),
        "the construction does not match the wave argument",
    )
    return waves[0 if kind == "sin" else 1]


def _read_construction(
    atoms: Sequence[Atom], records: Json, claims: dict[str, list[Claim]], *, variable_inverses: bool
) -> set[int]:
    """Rebuild recorded polynomials from exact arithmetic operations in dependency order."""
    bounds: set[int] = set()
    _ask(isinstance(records, list), "construction records must be a list")
    seen: set[tuple[str, int]] = set()

    def earlier(known: list[Polynomial], index: Json) -> Polynomial:
        _ask(
            type(index) is int and 0 <= index < len(known),
            "a construction reads an earlier operation",
        )
        return known[index]

    def matches(left: Polynomial, right: Polynomial) -> bool:
        return _construction_zero(atoms, _add(left, right, -1), bounds, roots=True)

    def entries(known: list[Polynomial], row: Json, size: int) -> list[Polynomial]:
        _ask(isinstance(row, list) and len(row) == size, "a construction row has the wrong size")
        return [earlier(known, entry) for entry in row]

    for record in records:
        _ask(isinstance(record, list) and len(record) == 3, "a construction names one claim")
        field, index, operations = record
        _ask(type(field) is str and field in claims, "a construction names a given or result")
        _ask(type(index) is int and 0 <= index < len(claims[field]), "there is no such claim")
        _ask((field, index) not in seen, "a claim has two constructions")
        seen.add((field, index))
        _ask(isinstance(operations, list) and bool(operations), "a construction has operations")
        if len(operations) == 1:
            match operations[0]:
                case ["normalized", of]:
                    _ask(
                        _polynomial(of, len(atoms)) == claims[field][index][1],
                        "the construction does not match the written polynomial",
                    )
                    continue
        known: list[Polynomial] = []
        # What the operations make is kept by its weight while the claim is rebuilt.
        kept = _Kept()
        for operation in operations:
            match operation:
                case ["number", value]:
                    result = _number(_read_number(value, "a construction number has to be exact"))
                case ["atom", atom]:
                    _ask(
                        type(atom) is int
                        and 0 <= atom < len(atoms)
                        and atoms[atom].kind in ("unknown", "whole", "pi", "whole_turn"),
                        "a construction atom is an unknown or an exact angle",
                    )
                    result = _atom(atom)
                case ["+", left, right]:
                    result = _add(earlier(known, left), earlier(known, right))
                case ["*", left, right]:
                    result = _times(earlier(known, left), earlier(known, right))
                case ["neg", part]:
                    result = _add({}, earlier(known, part), -1)
                case ["^", part, power]:
                    _ask(
                        type(power) is int and power >= 0,
                        "a construction power is nonnegative and whole",
                    )
                    _ask(power <= _HIGHEST_POWER, _TOO_HIGH_POWER)
                    result = _power(earlier(known, part), power)
                case ["inv", part]:
                    divisor = earlier(known, part)
                    _ask(set(divisor) == {()}, "a construction divisor must be a nonzero number")
                    result = _number(_divide_numbers(1, divisor[()]))
                case ["inv", part, atom]:
                    divisor = earlier(known, part)
                    _ask(
                        type(atom) is int
                        and 0 <= atom < len(atoms)
                        and atoms[atom].kind == "inverse"
                        and atoms[atom].of == divisor,
                        "the construction does not match the reciprocal argument",
                    )
                    _ask(variable_inverses, "a variable reciprocal construction is for numbers")
                    positive = _positive_simple_unknown(atoms, divisor)
                    _ask(
                        positive is not None,
                        "a variable reciprocal needs a declared positive unknown",
                    )
                    assert positive is not None
                    bounds.add(positive)
                    result = _atom(atom)
                case ["sqrt", part, None, number]:
                    root = _read_number(
                        number, "a construction square root must be an exact number"
                    )
                    _ask(
                        root >= 0
                        and matches(earlier(known, part), _number(_multiply_numbers(root, root))),
                        "the construction does not match the written polynomial",
                    )
                    result = _number(root)
                case ["sqrt", part, atom]:
                    argument = earlier(known, part)
                    _ask(
                        type(atom) is int
                        and 0 <= atom < len(atoms)
                        and atoms[atom].kind == "root"
                        and matches(argument, atoms[atom].of),
                        "the construction does not match the square root argument",
                    )
                    result = _atom(atom)
                case ["log", part, atom]:
                    argument = earlier(known, part)
                    if atom is None:
                        _ask(
                            matches(argument, _number(1)),
                            "a construction log without an atom is log(1)",
                        )
                        result = {}
                    else:
                        _ask(
                            type(atom) is int
                            and 0 <= atom < len(atoms)
                            and atoms[atom].kind == "log"
                            and matches(argument, atoms[atom].of),
                            "the construction does not match the logarithm argument",
                        )
                        result = _atom(atom)
                case ["exp", part, atom]:
                    argument = earlier(known, part)
                    _ask(
                        (atom is None and matches(argument, {}))
                        or (
                            type(atom) is int
                            and 0 <= atom < len(atoms)
                            and atoms[atom].kind == "exp"
                            and matches(argument, atoms[atom].of)
                        ),
                        "the construction does not match the exponential argument",
                    )
                    result = _number(Fraction(1)) if atom is None else _atom(atom)
                case ["wave", ("sin" | "cos") as kind, part, parts]:
                    result = _construction_wave(
                        atoms,
                        kind,
                        earlier(known, part),
                        parts,
                        partial(earlier, known),
                        bounds,
                    )
                case ["cross", axis, left, right]:
                    _ask(type(axis) is int and 0 <= axis < 3, "a cross product has three axes")
                    u, v = entries(known, left, 3), entries(known, right, 3)
                    j, k = (axis + 1) % 3, (axis + 2) % 3
                    result = _add(_times(u[j], v[k]), _times(u[k], v[j]), -1)
                case ["det", rows]:
                    _ask(
                        isinstance(rows, list) and 1 <= len(rows) <= 6,
                        "a construction determinant has one to six rows",
                    )
                    size = len(rows)
                    matrix = [entries(known, row, size) for row in rows]
                    result = _determinant_construction(matrix)
                case _:
                    raise Refused("there is no such polynomial construction operation")
            made = _settle_waves(atoms, result) if _has_waves(atoms, result) else result
            kept.add(_weight(made))
            known.append(made)
        _ask(
            _construction_zero(atoms, _add(known[-1], claims[field][index][1], -1), bounds),
            "the construction does not match the written polynomial",
        )
        kept.drop(kept.weight)
    _ask(
        len(seen) == sum(map(len, claims.values())),
        "a claim is missing its construction",
    )
    return bounds


def _determinant_construction(matrix: list[list[Polynomial]]) -> Polynomial:
    """Multiply along each permutation of the columns and add with its parity."""
    size = len(matrix)
    total: Polynomial = {}
    for columns in permutations(range(size)):
        inversions = sum(columns[i] > columns[j] for i in range(size) for j in range(i + 1, size))
        term = _number(Fraction(1))
        for row, column in zip(matrix, columns, strict=True):
            term = _times(term, row[column])
        total = _add(total, term, -1 if inversions % 2 else 1)
    return total
