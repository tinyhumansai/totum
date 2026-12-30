"""The formulas of the second checker: flat walks, their work spent, and the old answers.

`formulas._change`, `_vanishes` and `_at` keep what they have still to work out on a list of their
own, not in calls, and every walk and every pass over atoms spends its work from the current budget
first (ADR 129). Each is held here to the code before it, copied below as `then_...`, on random
lists of atoms; then to what each spends and keeps; then to chains of atoms as deep as a file may
nest them, with few calls left; then to files that held the checker for long, each in a process of
its own, within 2 s of CPU and 100 MB.
"""

import copy
import json
import random
import sys
import tempfile
from collections.abc import Callable, Iterator, Sequence
from contextlib import AbstractContextManager, contextmanager, nullcontext
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
from typing import Any

import pytest
from checker_alone import check_alone
from conftest import add_normalized_construction
from reference_time import within_seconds

from totum import certificates
from totum.certificates import formulas, tangents
from totum.certificates.atoms import (
    _ANALYTIC,
    _COMPLEX_GAMMA,
    Atom,
    Follow,
    Jet,
    _at_least,
    _atoms_in,
)
from totum.certificates.core import Polynomial, Refused, _ask
from totum.certificates.formulas import (
    _AT_AN_END,
    _CLEARING_A_ROOT,
    _TOO_MANY_TIMES,
    _add_within,
    _at,
    _between_parts,
    _Budget,
    _change,
    _exact_angle_wave,
    _exact_wave,
    _first_atom,
    _has_a_value,
    _is_opaque,
    _is_smooth,
    _open_free,
    _open_free_all,
    _power_within,
    _reachable,
    _settle_waves,
    _take_down_sines,
    _times_within,
    _unknowns,
    _vanishes,
    _wave_by_laws,
    _waves_added,
    _window_parts,
)
from totum.certificates.polynomials import (
    _add,
    _atom,
    _by_power,
    _number,
    _power,
    _put_atoms,
    _times,
)
from totum.certificates.statement_reader import _read_statement
from totum.certificates.tangents import _IN_START, _check_in_start
from totum.certificates.work import (
    _KEPT_TOO_LARGE,
    _MOST_HELD,
    _TOO_LARGE,
    _TOO_MUCH,
    _opened,
    _TooMuchWork,
)

Data = dict[str, Any]


def x_(number: int, power: int = 1) -> Polynomial:
    """An atom to a power, as a formula."""
    return {((number, power),): Fraction(1)}


# --- The code before, as it was: a call in a call for each part, and a pass for each look-up. ---


def then_first_atom(
    atoms: Sequence[Atom], kind: str, of: Polynomial, budget: _Budget | None
) -> int | None:
    if budget is not None and budget.atoms is not None and atoms is budget.atoms:
        return budget.first.get((kind, frozenset(of.items())))
    return next((n for n, b in enumerate(atoms) if b.kind == kind and b.of == of), None)


def then_reachable(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    found: set[int] = set()
    waiting = [atom for one in formulas for atom in _atoms_in(one)]
    while waiting:
        atom = waiting.pop()
        if atom not in found:
            found.add(atom)
            if atoms[atom].kind == "open" or (
                atoms[atom].kind == "integral" and atoms[atom].against is not None
            ):
                waiting += _open_free_all(atoms, atoms[atom])
            elif atoms[atom].kind == "integral" and atoms[atom].between:
                waiting += _between_parts(atoms[atom])
            elif atoms[atom].kind == "integral":
                waiting += _atoms_in(atoms[atom].value)
                if atoms[atom].opaque:
                    waiting += _window_parts(atoms[atom])
            elif atoms[atom].kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
                waiting += [a for one in atoms[atom].members for a in _atoms_in(one)]
            else:
                waiting += _atoms_in(atoms[atom].of)
    return found


def then_unknowns(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    return {atom for atom in then_reachable(atoms, *formulas) if atoms[atom].kind == "unknown"}


def then_vanishes(atoms: Sequence[Atom], a: Polynomial, budget: _Budget | None = None) -> bool:
    a = then_settle_waves(atoms, a, budget)
    while a:
        if budget is not None:
            budget.spend(len(a))
        last = max(_atoms_in(a), default=None)
        if last is None or _is_opaque(atoms[last]):
            others = [atom for atom in _atoms_in(a) if not _is_opaque(atoms[atom])]
            if not others:
                return False
            last = max(others)
        parts, of = _by_power(a, last), atoms[last].of
        if atoms[last].kind == "integral":
            a = {}
            for power, part in parts.items():
                a = _add_within(
                    a,
                    _times_within(part, _power_within(atoms[last].value, power, budget), budget),
                    budget,
                )
            continue
        if atoms[last].kind == "inverse":
            highest, a = max(parts), {}
            for power, part in parts.items():
                a = _add_within(
                    a,
                    _times_within(part, _power_within(of, highest - power, budget), budget),
                    budget,
                )
        else:
            _ask(atoms[last].kind == "root", "an atom of an unknown kind")
            even: Polynomial = {}
            odd: Polynomial = {}
            for power, part in parts.items():
                whole = _times_within(part, _power_within(of, power // 2, budget), budget)
                even, odd = (
                    (even, _add_within(odd, whole, budget))
                    if power % 2
                    else (_add_within(even, whole, budget), odd)
                )
            if odd and not then_vanishes(atoms, odd, budget):
                return False
            a = even
    return True


def then_settle_waves(
    atoms: Sequence[Atom], a: Polynomial, budget: _Budget | None = None
) -> Polynomial:
    pairs: dict[object, dict[str, int]] = {}
    for atom, one in enumerate(atoms):
        if one.kind in ("sin", "cos"):
            pairs.setdefault(frozenset(one.of.items()), {})[one.kind] = atom
    while True:
        if budget is not None:
            budget.spend(len(a))
        present = _atoms_in(a)
        for atom in sorted(present):
            if atoms[atom].kind not in ("sin", "cos"):
                continue
            value = _exact_wave(atoms, atom)
            if value is not None:
                a = _put_atoms(a, {atom: _number(value)}, keep=True)
                break
        else:
            highest: dict[int, int] = {}
            for monomial in a:
                for atom, power in monomial:
                    highest[atom] = max(highest.get(atom, 0), power)
            for pair in pairs.values():
                sine, cosine = pair.get("sin"), pair.get("cos")
                if sine is None or cosine is None or sine not in present:
                    continue
                if highest[sine] < 2:
                    continue
                if budget is not None:
                    budget.spend(sum(dict(m).get(sine, 0) // 2 + 1 for m in a))
                a = then_take_down_sines(a, sine, cosine)
                break
            else:
                return a


def then_take_down_sines(a: Polynomial, sine: int, cosine: int) -> Polynomial:
    total: Polynomial = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        power = powers.pop(sine, 0)
        if power < 2:
            total[monomial] = total.get(monomial, Fraction(0)) + number
            continue
        for taken in range(power // 2 + 1):
            made = dict(powers)
            if power % 2:
                made[sine] = 1
            if taken:
                made[cosine] = made.get(cosine, 0) + 2 * taken
            key = tuple(sorted(made.items()))
            size = number * comb(power // 2, taken) * (-1) ** taken
            total[key] = total.get(key, Fraction(0)) + size
    return {monomial: number for monomial, number in total.items() if number}


def then_jet_change(
    atoms: Sequence[Atom],
    one: Atom,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
    changes: dict[int, Polynomial] | None = None,
) -> Polynomial:
    jet = one.jet
    assert jet is not None
    total: Polynomial = {}
    for slot, argument in enumerate(one.members):
        slope = then_change(atoms, argument, rates, needed, budget, changes=changes)
        if not slope or then_vanishes(atoms, slope, budget):
            continue
        index = tuple(count + (i == slot) for i, count in enumerate(jet.index))
        # Asked by the one comparison of a field's order since ADR 160, which takes every order.
        _ask(
            _at_least(jet.order, sum(index)),
            "a partial derivative exceeds the field's declared order",
        )
        higher = next(
            (
                n
                for n, part in enumerate(atoms)
                if part.jet is not None
                and part.name == one.name
                and part.jet.index == index
                and part.members == one.members
            ),
            None,
        )
        _ask(higher is not None, "a field derivative needs the next jet at the same arguments")
        assert higher is not None
        needed.add(higher)
        total = _add_within(total, _times_within(_atom(higher), slope, budget), budget)
    return total


def then_follow_change(
    atoms: Sequence[Atom],
    one: Atom,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
    changes: dict[int, Polynomial] | None = None,
) -> Polynomial:
    follow = one.follow
    assert follow is not None
    total: Polynomial = {}
    for slot, argument in enumerate(one.members):
        slope = then_change(atoms, argument, rates, needed, budget, changes=changes)
        if not slope or then_vanishes(atoms, slope, budget):
            continue
        _ask(
            follow.by is None,
            "the change of a derivative of a number that a motion defines is a second "
            "derivative, and a definition has order 1, so far",
        )
        _ask(bool(follow.key), "a number that a motion defines has no definition yet")
        tangents: tuple[tuple[int, int, int], ...] = follow.key[-1]  # type: ignore[assignment]
        jet = next(
            (
                n
                for n, part in enumerate(atoms)
                if part.follow is not None
                and part.follow.definition == follow.definition
                and part.follow.key == follow.key
                and (part.follow.unknown, part.follow.by) == (follow.unknown, slot)
                and part.members == one.members
            ),
            None,
        )
        if jet is None:
            _ask(
                all(w != follow.unknown for _, _, w in tangents),
                "a number of a derivative of a motion that defines numbers changes by a second "
                "derivative, and a definition has order 1, so far",
            )
            _ask(
                any(i == slot for _, i, _ in tangents),
                "the change of a number that a motion defines needs its derivative in each "
                "argument that moves: give the definition its derivatives along it",
            )
            _ask(
                False,
                "the change of a number that a motion defines needs its derivative in each "
                "argument that moves, at the same arguments, among the atoms",
            )
        assert jet is not None
        needed.add(jet)
        total = _add_within(total, _times_within(_atom(jet), slope, budget), budget)
    return total


def then_change(
    atoms: Sequence[Atom],
    a: Polynomial,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
    *,
    changes: dict[int, Polynomial] | None = None,
) -> Polynomial:
    changes = {} if changes is None else changes
    total: Polynomial = {}
    for atom in _atoms_in(a):
        if atom in changes:
            rate = changes[atom]
        else:
            one = atoms[atom]
            _ask(one.kind != "floor", "a floor does not move")
            if one.kind in ("pi", "whole", "whole_turn"):
                changes[atom] = {}
                continue
            if one.kind in ("sin", "cos"):
                rate = then_change(atoms, one.of, rates, needed, budget, changes=changes)
                if rate:
                    kind = "cos" if one.kind == "sin" else "sin"
                    partner = then_first_atom(atoms, kind, one.of, budget)
                    _ask(partner is not None, "the change of a wave needs the other one")
                    assert partner is not None
                    rate = _times_within(_atom(partner), rate, budget)
                    if one.kind == "cos":
                        rate = _times(_number(-1), rate)
                    needed.add(partner)
            elif one.kind == "unknown":
                rate = rates.get(atom, {})
            elif one.kind == "jet":
                rate = then_jet_change(atoms, one, rates, needed, budget, changes)
            elif one.kind == "follow":
                rate = then_follow_change(atoms, one, rates, needed, budget, changes)
            elif one.kind == "integral" and one.opaque:
                for end in (*one.at_from.values(), *one.at_to.values(), one.factor):
                    _ask(
                        not then_change(atoms, end, rates, needed, changes=changes),
                        "a window cannot move with its ends or its factor",
                    )
                rate = {}
            elif one.kind in _COMPLEX_GAMMA:
                _ask(
                    all(
                        not then_change(atoms, arg, rates, needed, changes=changes)
                        for arg in one.members
                    ),
                    "rates of complex Gamma and its integrals are not supported",
                )
                rate = {}
            elif one.kind == "least":
                raise Refused("the least of some numbers has no rate")
            elif one.kind == "integral" and one.between:
                assert one.by is not None
                parts = _between_parts(one)
                free = then_unknowns(atoms, *(_atom(part) for part in parts)) - {one.by}
                _ask(
                    all(not rates.get(part) for part in free),
                    "an integral with a log, a root, or one over something depends on a name that "
                    "changes in this motion",
                )
                rate = {}
            elif one.kind == "integral" and one.against is None:
                rate = then_change(atoms, one.value, rates, needed, budget, changes=changes)
            elif one.kind in ("open", "integral"):
                _ask(
                    all(not rates.get(free) for free in _open_free(atoms, one)),
                    "an open integral depends on a name that changes in this motion",
                )
                rate = {}
            else:
                rate = then_change(atoms, one.of, rates, needed, budget, changes=changes)
                if rate and one.kind == "inverse":
                    rate = _times(_number(-1), _times_within(_power(_atom(atom), 2), rate, budget))
                elif rate and one.kind == "exp":
                    rate = _times_within(_atom(atom), rate, budget)
                elif rate and one.kind in _ANALYTIC:
                    if one.kind == "atan":
                        kind = "inverse"
                        of = _add(_number(1), _power_within(one.of, 2, budget))
                    elif one.kind == "erf_integral":
                        kind = "exp"
                        of = _times(_number(-1), _power_within(one.of, 2, budget))
                        if not of:
                            kind = ""
                    else:
                        _ask(one.kind == "gamma", "higher derivatives of gamma are not supported")
                        kind, of = "gamma_prime", one.of
                    if kind:
                        sibling = then_first_atom(atoms, kind, of, budget)
                        _ask(
                            sibling is not None,
                            "the derivative needs an atom which was not written",
                        )
                        assert sibling is not None
                        rate = _times_within(_atom(sibling), rate, budget)
                        needed.add(sibling)
                elif rate and one.kind == "log":
                    over = then_first_atom(atoms, "inverse", one.of, budget)
                    _ask(
                        over is not None, "the change of a log needs one over what it is the log of"
                    )
                    assert over is not None
                    rate = _times_within(_atom(over), rate, budget)
                    needed.add(over)
                elif rate:
                    _ask(one.kind == "root", "an atom of an unknown kind")
                    over = then_first_atom(atoms, "inverse", _atom(atom), budget)
                    _ask(over is not None, "the change of a root needs one over that root")
                    assert over is not None
                    rate = _times_within(_times(_number(Fraction(1, 2)), _atom(over)), rate, budget)
                    needed.add(over)
            changes[atom] = rate
        if rate:
            if budget is not None:
                budget.spend(len(a))
            slope: Polynomial = {}
            for power, part in _by_power(a, atom).items():
                if power:
                    rest = _times_within(part, _power(_atom(atom), power - 1), budget)
                    slope = _add_within(slope, rest, budget, power)
            total = _add_within(total, _times_within(slope, rate, budget), budget)
    needed |= _atoms_in(a) | _atoms_in(total)
    return total


def then_exact_square_root(a: Polynomial) -> Fraction | None:
    if set(a) != {()} or a[()] < 0:
        return None
    number = a[()]
    top, bottom = isqrt(number.numerator), isqrt(number.denominator)
    return (
        Fraction(top, bottom)
        if top * top == number.numerator and bottom**2 == number.denominator
        else None
    )


def then_at(atoms: Sequence[Atom], a: Polynomial, by: int, end: Polynomial) -> Polynomial:
    put: dict[int, Polynomial] = {by: end}

    def rebuilt(atom: int) -> Polynomial:
        if atom in put:
            return put[atom]
        if by not in then_unknowns(atoms, _atom(atom)):
            return _atom(atom)
        one = atoms[atom]
        _ask(one.kind in _AT_AN_END, "an atom of this kind has no end")
        of = _put_atoms(one.of, {x: rebuilt(x) for x in _atoms_in(one.of)}, keep=True)
        found: Polynomial
        exact = _exact_angle_wave(atoms, one.kind, of) if one.kind in ("sin", "cos") else None
        if exact is not None:
            found = _number(exact)
        elif one.kind == "inverse" and set(of) == {()}:
            _ask(of[()] != 0, "one over zero has no value at an end")
            found = _number(1 / of[()])
        elif one.kind == "root" and (_square := then_exact_square_root(of)) is not None:
            found = _number(_square)
        elif one.kind == "root" and not of:
            found = _number(0)
        elif one.kind in ("atan", "erf_integral") and not of:
            found = {}
        elif (one.kind == "gamma" and of in (_number(1), _number(2))) or (
            one.kind == "exp" and not of
        ):
            found = _number(1)
        elif one.kind == "log" and of == _number(1):
            found = _number(0)
        else:
            same = next((n for n, b in enumerate(atoms) if b.kind == one.kind and b.of == of), None)
            if same is None and one.kind in ("sin", "cos"):
                found = then_settle_waves(atoms, then_wave_by_laws(atoms, one.kind, of))
            else:
                _ask(same is not None, "an atom at an end is not in the list of atoms")
                assert same is not None
                found = _atom(same)
        put[atom] = found
        return found

    for atom in _atoms_in(a):
        rebuilt(atom)
    return _put_atoms(a, put, keep=True)


def then_wave_by_laws(
    atoms: Sequence[Atom], kind: str, angle: Polynomial, *, budget: int | None = None
) -> Polynomial:
    missing = "an atom at an end is not in the list of atoms"
    angle = {monomial: share for monomial, share in angle.items() if share}
    _ask(budget is None or len(angle) <= budget, "too many terms in a wave expansion")
    terms = [
        then_waves_of_term(atoms, monomial, share, max_multiple=budget)
        for monomial, share in sorted(angle.items())
    ]
    if len(terms) == 1:
        alone = terms[0][0 if kind == "sin" else 1]
        _ask(alone is not None, missing)
        assert alone is not None
        return alone
    sine, cosine = _number(0), _number(1)
    for term in terms:
        _ask(term[0] is not None and term[1] is not None, missing)
        assert term[0] is not None and term[1] is not None
        sine, cosine = _waves_added((sine, cosine), (term[0], term[1]))
    return sine if kind == "sin" else cosine


def then_waves_of_term(
    atoms: Sequence[Atom],
    monomial: tuple[tuple[int, int], ...],
    share: Fraction,
    *,
    max_multiple: int | None = None,
) -> tuple[Polynomial | None, Polynomial | None]:
    term = {monomial: share}
    exact = _exact_angle_wave(atoms, "sin", term), _exact_angle_wave(atoms, "cos", term)
    if exact[0] is not None and exact[1] is not None:
        return _number(exact[0]), _number(exact[1])
    parts: dict[Fraction, dict[str, int]] = {}
    for number, one in enumerate(atoms):
        if one.kind in ("sin", "cos") and set(one.of) == {monomial} and one.of[monomial]:
            times = share / one.of[monomial]
            if (
                times.denominator == 1
                and times
                and (max_multiple is None or abs(times) <= max_multiple)
            ):
                parts.setdefault(times, {}).setdefault(one.kind, number)
    if not parts:
        return None, None
    times = min(parts, key=lambda times: (abs(times), times < 0))
    found = parts[times]
    sine = _atom(found["sin"]) if "sin" in found else None
    cosine = _atom(found["cos"]) if "cos" in found else None
    if abs(times) > 1:
        if sine is None or cosine is None:
            return None, None
        part = (sine, cosine)
        whole = part
        for _ in range(abs(int(times)) - 1):
            whole = _waves_added(whole, part)
        sine, cosine = whole
    if times < 0 and sine is not None:
        sine = _add({}, sine, -1)
    return sine, cosine


# --- Random lists of atoms, and the new code against the old. ---


def random_formula(
    choose: random.Random, atoms: Sequence[int], terms: int = 4, power: int = 3, zero: bool = True
) -> Polynomial:
    """A polynomial in some of these atoms, with small numbers, maybe with no terms."""
    found: Polynomial = {}
    for _ in range(choose.randint(0 if zero else 1, terms)):
        powers: dict[int, int] = {}
        for _ in range(choose.randint(0, 2)):
            if atoms:
                one = choose.choice(atoms)
                powers[one] = powers.get(one, 0) + choose.randint(1, power)
        monomial = tuple(sorted(powers.items()))
        number = Fraction(choose.randint(-3, 3), choose.choice([1, 1, 2]))
        found[monomial] = found.get(monomial, Fraction(0)) + number
    return {monomial: number for monomial, number in found.items() if number}


_KEY = ("a definition", ((0, 0, 3),))
"""What a number that a motion defines is a number of, here: one definition, with its tangents."""


_JET = Jet(coordinates=((0, (0,) * 7),), dimension=(0,) * 7, order=2, index=(0,),
           result_dimension=(0,) * 7)  # fmt: skip


def random_atoms(choose: random.Random) -> tuple[list[Atom], list[int]]:
    """Atoms as a statement may hold them: unknowns, pi, whole turns and whole numbers, waves with
    and without their partners, exact angles, roots and one over them, logs, e, atan, erf and Gamma
    with and without what their rates need, floors, leasts, jets and numbers that a motion defines
    with and without the next one, integrals with a value, windows, integrals between their ends,
    open integrals, complex Gamma, and an atom written twice."""
    atoms = [Atom("unknown", f"x{n}") for n in range(choose.randint(1, 4))]
    unknowns = list(range(len(atoms)))
    atoms += [Atom("pi"), Atom("whole_turn"), Atom("whole", "k")]
    pi, turn = len(atoms) - 3, len(atoms) - 2
    for _ in range(choose.randint(2, 14)):
        known = list(range(len(atoms)))
        kind = choose.choice(
            [
                *("sin", "cos", "waves", "waves", "exact", "root", "inverse", "over_root"),
                *("exp", "log", "atan", "erf", "gamma", "twice", "floor", "least", "jet"),
                *("follow", "integral", "window", "between", "open", "complex"),
            ]
        )
        if kind == "waves":
            angle = random_formula(choose, [*unknowns, pi], zero=False)
            atoms += [Atom("sin", of=angle), Atom("cos", of=dict(angle))]
        elif kind == "exact":
            base = choose.choice([pi, turn])
            share = Fraction(choose.randint(-4, 4), choose.choice([1, 2]))
            angle = {((base, 1),): share} if share else {}
            atoms.append(Atom(choose.choice(["sin", "cos"]), of=angle))
        elif kind in ("sin", "cos", "root", "exp", "log", "inverse"):
            atoms.append(Atom(kind, of=random_formula(choose, known, zero=False)))
        elif kind == "over_root":
            roots = [n for n, one in enumerate(atoms) if one.kind in ("root", "log")]
            if roots:
                n = choose.choice(roots)
                atoms.append(
                    Atom("inverse", of=x_(n) if atoms[n].kind == "root" else dict(atoms[n].of))
                )
        elif kind in ("atan", "erf"):
            of = random_formula(choose, unknowns, zero=False)
            atoms.append(Atom("atan" if kind == "atan" else "erf_integral", of=of))
            if choose.random() < 0.7:
                square = _times(of, of)
                sibling = (
                    Atom("inverse", of=_add(_number(1), square))
                    if kind == "atan"
                    else Atom("exp", of=_times(_number(-1), square))
                )
                atoms.append(sibling)
        elif kind == "gamma":
            of = random_formula(choose, unknowns, zero=False)
            atoms.append(Atom("gamma", of=of))
            if choose.random() < 0.6:
                atoms.append(Atom("gamma_prime", of=dict(of)))
        elif kind == "twice" and len(atoms) > pi + 3:
            one = choose.choice(atoms[pi + 3 :])
            atoms.append(one)
        elif kind == "floor":
            atoms.append(Atom("floor", of=random_formula(choose, known, zero=False)))
        elif kind == "least":
            members = tuple(random_formula(choose, unknowns, zero=False) for _ in range(2))
            atoms.append(Atom("least", members=members))
        elif kind == "jet":
            argument = random_formula(choose, unknowns, terms=2, zero=False)
            atoms.append(Atom("jet", "F", members=(argument,), jet=_JET))
            if choose.random() < 0.6:
                higher = Jet(_JET.coordinates, _JET.dimension, 2, (1,), _JET.result_dimension)
                atoms.append(Atom("jet", "F", members=(argument,), jet=higher))
        elif kind == "follow":
            argument = random_formula(choose, unknowns, terms=2, zero=False)
            atoms.append(Atom("follow", "G", members=(argument,), follow=Follow(0, 0, key=_KEY)))
            if choose.random() < 0.6:
                derivative = Follow(0, 0, 0, key=_KEY)
                atoms.append(Atom("follow", "G", members=(argument,), follow=derivative))
        elif kind in ("integral", "window", "between", "open"):
            atoms.append(random_integral(choose, kind, unknowns, known))
        elif kind == "complex":
            argument = random_formula(choose, unknowns, terms=2, zero=False)
            atoms.append(Atom(choose.choice(_COMPLEX_GAMMA), members=(argument,)))
    return atoms, unknowns


def random_integral(
    choose: random.Random, kind: str, unknowns: Sequence[int], known: Sequence[int]
) -> Atom:
    """An integral over an unknown, with random ends: with a value, a window with no value, one
    with a proof between its ends, or an open one, with a rate for its parameter or none."""
    by = choose.choice(unknowns)
    start = {by: random_formula(choose, unknowns, terms=2)}
    end = {by: random_formula(choose, unknowns, terms=2)}
    of = random_formula(choose, known, zero=False)
    anti = random_formula(choose, known)
    if kind == "integral":
        return Atom("integral", of=of, value=anti, by=by, at_from=start, at_to=end)
    if kind == "window":
        factor = random_formula(choose, unknowns, terms=2)
        return Atom("integral", by=by, factor=factor, opaque=True, at_from=start, at_to=end)
    if kind == "between":
        return Atom(
            "integral", of=of, antiderivative=anti, by=by, between=True, at_from=start, at_to=end
        )
    rates = {by: _number(1)} if choose.random() < 0.5 else {}
    return Atom("open", of=of, antiderivative=anti, by=by, rates=rates, at_from=start, at_to=end)


def outcome(call: Callable[..., Any], *arguments: Any, **keywords: Any) -> tuple[Any, ...]:
    """What a call gives, or the kind and words of its refusal."""
    try:
        return ("gave", call(*arguments, **keywords))
    except (Refused, ZeroDivisionError, AssertionError) as refusal:
        return ("refused", isinstance(refusal, Refused), str(refusal))


def budget_of(atoms: Sequence[Atom] | None = None) -> _Budget:
    """A budget too large to run out, and with an index if it is given atoms (ADR 125)."""
    return _Budget(10**12, "too much", atoms)


@pytest.mark.parametrize("seed", range(5))
def test_the_formulas_give_what_the_code_before_gave(seed: int) -> None:
    """2,000 random lists of atoms for each of five seeds, and a random formula over each: each
    function gives what the code before gave, value for value and refusal for refusal, with and
    without ADR 125's budget and its index, and with a budget of the statement open, whose work
    they spend and whose answers that changes nothing of."""
    choose = random.Random(1290 + seed)
    for _ in range(2000):
        atoms, unknowns = random_atoms(choose)
        known = list(range(len(atoms)))
        a = random_formula(choose, known, terms=6, power=4)
        rates = {u: random_formula(choose, known, terms=2, power=2) for u in unknowns}
        rates = {u: rate for u, rate in rates.items() if choose.random() < 0.8}
        by, end = choose.choice(unknowns), random_formula(choose, unknowns, terms=2)
        statement = _Budget(10**15, _TOO_MUCH)
        then = {
            "settle": outcome(then_settle_waves, atoms, a),
            "vanish": outcome(then_vanishes, atoms, a),
            "at": outcome(then_at, atoms, a, by, end),
            "reach": outcome(then_reachable, atoms, a),
        }
        then_needed: set[int] = set()
        then["change"] = (*outcome(then_change, atoms, a, rates, then_needed), then_needed)
        for opened in (False, True):
            around: AbstractContextManager[object] = _opened(statement) if opened else nullcontext()
            with around:
                now = {
                    "settle": outcome(_settle_waves, atoms, a),
                    "vanish": outcome(_vanishes, atoms, a),
                    "at": outcome(_at, atoms, a, by, end),
                    "reach": outcome(_reachable, atoms, a),
                }
                needed: set[int] = set()
                now["change"] = (*outcome(_change, atoms, a, rates, needed), needed)
            assert now == then, (atoms, a, rates, by, end)
        # With ADR 125's budget, which the index of its own tuple of atoms goes with.
        indexed = budget_of(atoms)
        assert indexed.atoms is not None
        own = indexed.atoms
        then_with = budget_of(own)
        assert outcome(_vanishes, own, a, indexed) == outcome(then_vanishes, own, a, then_with)
        needed, then_needed = set(), set()
        assert (*outcome(_change, own, a, rates, needed, budget_of(own)), needed) == (
            *outcome(then_change, own, a, rates, then_needed, budget_of(own)),
            then_needed,
        )
        # Sines taken down with any sine and cosine of the list, and the formula left as it was.
        sines = [n for n, one in enumerate(atoms) if one.kind == "sin"]
        cosines = [n for n, one in enumerate(atoms) if one.kind == "cos"]
        if sines and cosines:
            sine, cosine = choose.choice(sines), choose.choice(cosines)
            b = {**a, ((sine, choose.randint(2, 9)),): Fraction(choose.randint(1, 5))}
            before = dict(b)
            assert _take_down_sines(b, sine, cosine) == then_take_down_sines(b, sine, cosine)
            assert b == before
        assert _unknowns(atoms, a) == then_unknowns(atoms, a)


def test_the_random_lists_reach_every_kind_of_answer() -> None:
    """The lists above give values and refusals of each kind, so that the comparison is of more
    than refusals: how often each function gives a value, and each refusal of `_change`."""
    choose = random.Random(1290)
    gave: dict[str, int] = {}
    refused: set[str] = set()
    for _ in range(2000):
        atoms, unknowns = random_atoms(choose)
        known = list(range(len(atoms)))
        a = random_formula(choose, known, terms=6, power=4)
        rates = {u: random_formula(choose, known, terms=2, power=2) for u in unknowns}
        for name, found in (
            ("settle changed", outcome(_settle_waves, atoms, a)),
            ("vanishes", outcome(_vanishes, atoms, a)),
            ("at", outcome(_at, atoms, a, unknowns[0], _number(1))),
            ("change", outcome(_change, atoms, a, rates, set())),
        ):
            if found[0] == "gave" and found[1] not in (a, False, {}):
                gave[name] = gave.get(name, 0) + 1
            elif found[0] == "refused" and name == "change":
                refused.add(found[2])
    assert all(count > 100 for count in gave.values()) and len(gave) == 4, gave
    assert {
        "the change of a wave needs the other one",
        "the change of a root needs one over that root",
        "the change of a log needs one over what it is the log of",
        "the derivative needs an atom which was not written",
        "a field derivative needs the next jet at the same arguments",
        "a floor does not move",
        "the least of some numbers has no rate",
        "a window cannot move with its ends or its factor",
        "rates of complex Gamma and its integrals are not supported",
    } <= refused, refused


# --- The index of a statement is read only for its own atoms. ---


def test_a_run_over_another_statements_atoms_never_reads_this_statements_index() -> None:
    """A statement's budget holds the index of its own atoms. A run over the atoms of a statement
    that it cites, numbered otherwise, while that index is there, finds each wave's partner and
    each one over a root by a pass over those atoms, as with no index: had it read the index, it
    would pair the sine with an atom that is not its cosine."""
    x = x_(0)
    mine = [Atom("unknown", "x"), Atom("sin", of=x), Atom("cos", of=x), Atom("root", of=x)]
    mine.append(Atom("inverse", of=x_(3)))
    budget = _Budget(10**9, "too much", mine)
    assert budget.atoms is not None
    own = budget.atoms
    # The cited statement has the same waves, at other places, and a root without one over it.
    cited = [Atom("unknown", "x"), Atom("root", of=x), Atom("cos", of=x), Atom("sin", of=x)]
    assert budget.first[("cos", frozenset(x.items()))] == 2
    assert _first_atom(cited, "cos", x, budget) == 2 and _first_atom(own, "cos", x, budget) == 2
    assert _first_atom(cited, "sin", x, budget) == 3 != _first_atom(own, "sin", x, budget)
    rates = {0: _number(1)}
    for formula in (x_(3), x_(2), _add(x_(3, 2), x_(2, 2))):
        needed: set[int] = set()
        with_index = outcome(_change, cited, formula, rates, needed, budget)
        alone: set[int] = set()
        assert with_index == outcome(_change, cited, formula, rates, alone) and needed == alone
    assert _change(cited, x_(3), rates, set(), budget) == {((2, 1),): Fraction(1)}
    assert outcome(_change, cited, x_(1), rates, set(), budget) == (
        "refused",
        True,
        "the change of a root needs one over that root",
    )
    # The circle of the cited atoms is settled by its own waves.
    assert _vanishes(cited, _add(_add(x_(3, 2), x_(2, 2)), _number(1), -1), budget)
    assert not _vanishes(cited, _add(_add(x_(1, 2), x_(2, 2)), _number(1), -1), budget)
    # And the statement's own tuple reads the index, with the same answers as a pass.
    assert _change(own, x_(1), rates, set(), budget) == _change(mine, x_(1), rates, set())


# --- What the walks spend and keep. ---


def spent(call: Callable[..., Any], *arguments: Any) -> int:
    """How many units a call spends from a statement's budget that is open around it."""
    budget = _Budget(10**12, _TOO_MUCH)
    with _opened(budget):
        call(*arguments)
    return budget.spent()


def atoms_in_for_nothing(a: Polynomial) -> set[int]:
    """`atoms._atoms_in`, spending nothing: so what is left of a walk's work is its own."""
    return {atom for monomial in a for atom, _ in monomial}


def test_a_pass_over_the_atoms_spends_ten_for_each(monkeypatch: pytest.MonkeyPatch) -> None:
    """A look-up with no index of its own passes over the list, 10 for each atom, and 10 and the
    terms of the formula for each atom of the kind and size that it compares; the index of a
    budget's own tuple is read for the terms of the formula alone."""
    monkeypatch.setattr(formulas, "_atoms_in", atoms_in_for_nothing)
    x = x_(0)
    atoms = [Atom("unknown", "x")] + [Atom("unknown", f"y{n}") for n in range(20)]
    atoms += [Atom("sin", of=x_(1)), Atom("cos", of=x)]
    assert spent(_first_atom, atoms, "cos", x, None) == 10 * 23 + (10 + 1)
    assert spent(_first_atom, atoms, "sin", x, None) == 10 * 23 + (10 + 1)
    indexed = _Budget(10**9, "too much", atoms)
    assert spent(_first_atom, indexed.atoms, "cos", x, indexed) == 10 + (10 + 1)


def test_a_walk_spends_ten_for_each_atom_that_it_visits(monkeypatch: pytest.MonkeyPatch) -> None:
    """`_reachable`, `_is_smooth` and `_has_a_value` spend 10 for each atom that they visit: each
    time that it is put on the list, so a part that two atoms share counts twice."""
    monkeypatch.setattr(formulas, "_atoms_in", atoms_in_for_nothing)
    x = x_(0)
    # x, sin(x), cos(x), and e to sin(x) cos(x) + 1, whose parts are the two waves.
    atoms = [Atom("unknown", "x"), Atom("sin", of=x), Atom("cos", of=x)]
    atoms.append(Atom("exp", of=_add(_times(x_(1), x_(2)), _number(1))))
    # e, then its two waves, then x below each: the second time it is not looked into again.
    assert spent(_reachable, atoms, x_(3)) == 10 * (1 + 2 + 1 + 1)
    assert spent(_is_smooth, atoms, x_(3)) == 10 * (1 + 2 + 1 + 1)
    # e and its two parts, each wave and its one part, and x once, known after that.
    assert spent(_has_a_value, atoms, 3) == 10 * (1 + 2) + 2 * 10 * (1 + 1) + 10


def test_a_change_spends_ten_for_each_atom_of_each_formula_that_it_visits(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With nothing that moves, `_change` multiplies nothing: what it spends is its visits, each
    atom of each formula once, and each atom's rate worked out once."""
    monkeypatch.setattr(formulas, "_atoms_in", atoms_in_for_nothing)
    x = x_(0)
    atoms = [Atom("unknown", "x"), Atom("exp", of=x), Atom("exp", of=_add(x_(1), x))]
    # The formula's two atoms, then e(x)'s x, then e(e(x) + x)'s e(x) and x, known by then.
    formula = _add(x_(1), x_(2))
    assert spent(_change, atoms, formula, {}, set()) == 10 * (2 + 1 + 2)


def test_a_take_down_of_sin_to_the_40000_makes_each_binomial_from_the_one_before() -> None:
    """sin(x)^40000 is (1 - cos(x)^2)^20000: 20,001 terms whose binomials have up to 6,000 digits.
    Each was worked out from the start, `comb` for each term, for 96 s; each is made from the one
    before it now, within a second, and its work is spent first."""
    atoms = [Atom("unknown", "x"), Atom("sin", of=x_(0)), Atom("cos", of=x_(0))]
    with within_seconds(2):
        budget = _Budget(10**10, _TOO_MUCH)
        with _opened(budget):
            found = _settle_waves(atoms, x_(1, 40000))
    assert len(found) == 20001
    assert found[((2, 2),)] == -20000 and found[((2, 40000),)] == 1
    assert found[((2, 20000),)] == comb(20000, 10000)
    # The products and sums of its binomials, which have up to 313 words, are spent: much more
    # than one unit for each term, and within the 25,000,000 that a file of 2 KB may spend.
    assert 2_000_000 < budget.spent() < 25_000_000
    # A take-down of a power that a check could run is the old one, term for term.
    for power in (2, 3, 97, 400, 401):
        a = {((1, power),): Fraction(3, 7), ((0, 2), (1, 2)): Fraction(-1)}
        assert _take_down_sines(a, 1, 2) == then_take_down_sines(a, 1, 2)


def test_the_change_of_a_high_power_of_one_atom_is_made_at_once() -> None:
    """The change of x^3,000,000 made x^2,999,999 one product at a time, for seconds, until a power
    of one term was made at once: the change, now with no call in a call, makes it at once still,
    and spends little."""
    atoms = [Atom("unknown", "x")]
    with within_seconds(1):
        units = spent(_change, atoms, x_(0, 3_000_000), {0: _number(1)}, set())
        assert _change(atoms, x_(0, 3_000_000), {0: _number(1)}, set()) == {
            ((0, 2_999_999),): Fraction(3_000_000)
        }
    assert units < 1_000


def keeping_all_but(room: int) -> _Budget:
    """A statement's budget that already keeps all but `room` of what a statement may keep."""
    budget = _Budget(10**12, _TOO_MUCH)
    budget.keep(_MOST_HELD - room)
    return budget


def refused_within(budget: _Budget, call: Callable[..., Any], *arguments: Any) -> str:
    """The words of the refusal of a call with this budget open."""
    with _opened(budget), pytest.raises(_TooMuchWork) as refusal:
        call(*arguments)
    return str(refusal.value)


def test_what_a_change_works_out_counts_as_kept_until_it_is_done() -> None:
    """The rate of each atom is kept until the change is done: with room for less than they weigh,
    the statement is refused for what it keeps, and with room enough nothing is kept after."""
    x = x_(0)
    atoms = [Atom("unknown", "x"), Atom("exp", of=x), Atom("exp", of=x_(1))]
    # The rate of e(e(x)) is e(e(x)) e(x): 1 term of 2 factors; that of e(x) weighs 2, of x 1.
    rates = {0: _number(1)}
    assert refused_within(keeping_all_but(4), _change, atoms, x_(2), rates, set()) == (
        _KEPT_TOO_LARGE
    )
    budget = keeping_all_but(100)
    with _opened(budget):
        assert _change(atoms, x_(2), rates, set()) == {((1, 1), (2, 1)): Fraction(1)}
    assert budget.kept == _MOST_HELD - 100


def test_what_an_end_rebuilds_and_the_even_parts_that_wait_count_as_kept() -> None:
    """`_at` keeps each atom that it has rebuilt until the formula is, and `_vanishes` each even
    part that waits for its odd part: with too little room, each is refused for what it keeps."""
    x = x_(0)
    atoms = [Atom("unknown", "x"), Atom("unknown", "y"), Atom("sin", of=x), Atom("sin", of=x_(1))]
    atoms.append(Atom("exp", of=x_(2)))
    # At x = y: sin(x) is sin(y), and e^sin(x) is e^sin(y), if both are in the list.
    atoms.append(Atom("exp", of=x_(3)))
    assert _at(atoms, x_(4), 0, x_(1)) == x_(5)
    assert refused_within(keeping_all_but(2), _at, atoms, x_(4), 0, x_(1)) == _KEPT_TOO_LARGE
    # r = sqrt(x) and s = sqrt(z0 + z1 + z2): of a r^2 + s^2 r, the even part a x, of weight 3,
    # waits while the odd part s^2 is asked, which makes z0 + z1 + z2, of weight 6. With room for 8
    # that would be made, but not with what waits; with room for 9 it is.
    roots = [Atom("unknown", "x"), Atom("unknown", "a")]
    roots += [Atom("unknown", f"z{n}") for n in range(3)]
    roots += [Atom("root", of=_add(_add(x_(2), x_(3)), x_(4))), Atom("root", of=x_(0))]
    formula = _add(_times(x_(1), x_(6, 2)), _times(x_(5, 2), x_(6)))
    budget = keeping_all_but(9)
    with _opened(budget):
        assert not _vanishes(roots, formula)
    assert budget.kept == _MOST_HELD - 9
    assert refused_within(keeping_all_but(8), _vanishes, roots, formula) == (
        f"{_CLEARING_A_ROOT}; {_KEPT_TOO_LARGE}"
    )


def test_a_wave_at_an_end_of_more_than_1000_times_an_angle_is_refused_in_words_of_its_own() -> None:
    """sin(u) at u = 2000 a, with sin(a) and cos(a) in the list and no atom of sin(2000 a): it
    would be made by 1,999 uses of the addition law, each larger. It is refused at once, with what
    to write instead. At 50 times it is made as before, and a step that allows ten still refuses
    it as before."""
    a = x_(0)
    atoms = [Atom("unknown", "a"), Atom("unknown", "u"), Atom("sin", of=a), Atom("cos", of=a)]
    atoms.append(Atom("sin", of=x_(1)))
    with within_seconds(0.5):
        for times in (1001, 2000, 10**9):
            assert outcome(_at, atoms, x_(4), 1, _times(_number(times), a)) == (
                "refused",
                True,
                _TOO_MANY_TIMES,
            )
    assert _TOO_MANY_TIMES == (
        "a wave at an end is more than 1,000 times an angle of the list of atoms: give the wave an "
        "atom of its own"
    )
    fifty = _times(_number(50), a)
    assert _at(atoms, x_(4), 1, fifty) == then_at(atoms, x_(4), 1, fifty)
    assert outcome(_wave_by_laws, atoms, "sin", fifty, budget=10) == outcome(
        then_wave_by_laws, atoms, "sin", fifty, budget=10
    )


def springs_derivative() -> Data:
    """A spring, x' = v and v' = -x, with dx and dv its derivative along the direction (1, 0), as
    a `joined` with no links that shows 0 >= 0, written by hand."""
    start: list[list[Any]] = [["==", [["1", [[2, 1]]], ["-1", []]]], ["==", [["1", [[3, 1]]]]]]
    return {
        "rule": "joined",
        "atoms": [{"name": n} for n in ("x", "v", "dx", "dv")],
        "rates": [
            [0, [["1", [[1, 1]]]]],
            [1, [["-1", [[0, 1]]]]],
            [2, [["1", [[3, 1]]]]],
            [3, [["-1", [[2, 1]]]]],
        ],
        "fixed": [],
        "at_once": False,
        "links": [],
        "proofs": [[["sum", ">=", [], []]]],
        "given": [],
        "always": [[">=", []]],
        "goal": [],
        "throughout": [],
        "start": start,
        "construction": [
            ["always", 0, [["number", "0"]]],
            *(["start", n, [["normalized", claim[1]]]] for n, claim in enumerate(start)),
        ],
        "witness": [],
        "in_start": {
            "moves": [{"along": [[0, [["1", []]]], [1, []]]}],
            "blocks": [[[1], [[0, 2], [1, 3]]]],
        },
    }


def test_a_statement_that_runs_out_in_its_derivatives_in_the_start_says_both() -> None:
    """The check of derivatives in the start spends from the statement's budget too. When that
    runs out inside the check, the refusal names the cap of the check first, and then its own
    words; ADR 125's cap itself still refuses in its own words alone."""
    s = _read_statement(springs_derivative())
    budget = _Budget(10**12, _TOO_MUCH)
    with _opened(budget):
        assert _check_in_start(s) == s.in_start
    assert budget.spent() > 0 and budget.inner == []
    assert refused_within(_Budget(budget.spent() - 1, _TOO_MUCH), _check_in_start, s) == (
        f"{_IN_START}; {_TOO_MUCH}"
    )
    assert _IN_START == "derivatives in the start too large to check"
    assert tangents._TOO_LARGE.startswith(f"{_IN_START}: ")


def test_the_derivatives_that_the_check_in_the_start_keeps_count_as_kept() -> None:
    """The derivative of each block that the check works out is kept until it is done, with the
    rates that `_change` works out on the way: with no room left, it is refused for what it keeps,
    with the words of the check first."""
    s = _read_statement(springs_derivative())
    assert refused_within(keeping_all_but(0), _check_in_start, s) == (
        f"{_IN_START}; {_KEPT_TOO_LARGE}"
    )
    budget = keeping_all_but(1_000)
    with _opened(budget):
        _check_in_start(s)
    assert budget.kept == _MOST_HELD - 1_000


# --- Atoms nested as deep as a file may nest them. ---

_DEEP = 4096
"""As deep as atoms of a file may nest: an atom made of none counts 1."""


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
    """x, and `depth - 1` atoms of the kind, each of the one before."""
    atoms = [Atom("unknown", name="x")]
    for n in range(depth - 1):
        atoms.append(Atom(kind, of=x_(n)))
    return atoms


def test_a_change_goes_down_a_chain_as_deep_as_a_file_may_nest_with_no_call_in_a_call() -> None:
    """e of e of ... of x, 4,096 deep, along a motion in which nothing moves: every atom is
    visited. Roots of roots along x' = 1: the change of the root of x, at the bottom, is refused,
    as it was when each was a call, for want of one over it."""
    top = x_(_DEEP - 1)
    with few_calls():
        assert _change(chain("exp"), top, {0: {}}, set()) == {}
        assert outcome(_change, chain("root"), top, {0: _number(1)}, set()) == (
            "refused",
            True,
            "the change of a root needs one over that root",
        )
    shallow = chain("root", 50)
    assert outcome(_change, shallow, x_(49), {0: _number(1)}, set()) == outcome(
        then_change, shallow, x_(49), {0: _number(1)}, set()
    )


def test_a_formula_at_an_end_is_rebuilt_down_a_chain_as_deep_as_a_file_may_nest() -> None:
    """sin of sin of ... of x, 4,096 deep, at x = 0 is 0: each sine is rebuilt on a list of its own,
    and each atom is asked once whether it is about x. At x = 1/2 the sine at the bottom is not in
    the list, and that is refused, as it was when each was a call. Two chains, of x and of y: at
    x = y the one is the other, each found in the list."""
    atoms = chain("sin")
    top = x_(_DEEP - 1)
    with few_calls():
        assert _at(atoms, top, 0, {}) == {}
        assert outcome(_at, atoms, top, 0, _number(Fraction(1, 2))) == (
            "refused",
            True,
            "an atom at an end is not in the list of atoms",
        )
    shallow = chain("sin", 50)
    half = _number(Fraction(1, 2))
    assert outcome(_at, shallow, x_(49), 0, half) == outcome(then_at, shallow, x_(49), 0, half)
    both = [Atom("unknown", "x"), Atom("unknown", "y")]
    for n in range(2, 1002):
        both.append(Atom("sin", of=x_(n - 2)))
    with few_calls():
        assert _at(both, x_(1000), 0, x_(1)) == x_(1001)
    assert _at(both[:60], x_(58), 0, x_(1)) == then_at(both[:60], x_(58), 0, x_(1))


def test_the_walks_go_down_a_chain_as_deep_as_a_file_may_nest() -> None:
    atoms = chain("sin")
    top = x_(_DEEP - 1)
    with few_calls():
        assert _reachable(atoms, top) == set(range(_DEEP))
        assert _unknowns(atoms, top) == {0}
        assert _is_smooth(atoms, top)
        assert _has_a_value(atoms, _DEEP - 1)
        assert _settle_waves(atoms, top) == top
        assert not _vanishes(atoms, top)


def cubed_roots(depth: int) -> list[Atom]:
    """x, and `depth - 1` roots, each of the cube of the one before: the root of x^3 first."""
    atoms = [Atom("unknown", name="x")]
    for n in range(depth - 1):
        atoms.append(Atom("root", of=x_(n, 3)))
    return atoms


def test_roots_inside_roots_as_deep_as_a_file_may_nest_need_no_call_in_a_call() -> None:
    """r^3 + r^2, with r the root of the cube of a root of ... of x^3, 4,096 deep: the odd part of
    each root, r'^3, holds the next root, and its even part, r'^3 too, waits on a list while it is
    asked, 4,095 of them at the bottom, where x^3 is no zero."""
    atoms = cubed_roots(_DEEP)
    top = _add(x_(_DEEP - 1, 3), x_(_DEEP - 1, 2))
    with few_calls():
        assert not _vanishes(atoms, top)
    shallow = cubed_roots(60)
    for formula in (_add(x_(59, 3), x_(59, 2)), _add(x_(59, 3), _times(x_(59), x_(58, 3)), -1)):
        assert _vanishes(shallow, formula) == then_vanishes(shallow, formula)
    assert _vanishes(shallow, _add(x_(59, 3), _times(x_(59), x_(58, 3)), -1))


# --- Files that held the checker for long, each in a process of its own. ---


def checked_alone(alone: Path, data: Data, seconds: float = 2, megabytes: int = 100) -> list[str]:
    """What the checker alone refuses of a file, in a process of its own, which it refuses within
    2 s of CPU and 100 MB, or what is given."""
    found = check_alone(alone, data, seconds=seconds, megabytes=megabytes)
    problems: list[str] = found["problems"]
    return problems


def file_of(*statements: Data) -> Data:
    """A file whose last statement a theorem `t` shows."""
    return {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": [len(statements) - 1]}],
        "statements": list(statements),
    }


def normalized(field: str, index: int, polynomial: list[Any]) -> list[Any]:
    return [field, index, [["normalized", polynomial]]]


def lasts(claim: list[Any], more: Sequence[Data] = ()) -> Data:
    """`lasts` of a claim, with x' = 1 / x, a clock s and x1 fixed, and no proof, by hand."""
    return {
        "rule": "lasts",
        "rates": [[0, [["1", [[1, 1]]]]], [2, [["1", []]]]],
        "fixed": [3],
        "proofs": [[]],
        "events": [],
        "given": [],
        "always": [[">=", claim]],
        "start": [[">=", claim]],
        "throughout": [],
        "goal": [],
        "construction": [normalized("always", 0, claim), normalized("start", 0, claim)],
        "witness": [],
        "atoms": [
            {"name": "x"},
            {"inverse": [["1", [[0, 1]]]]},
            {"name": "s"},
            {"name": "x1"},
            *more,
        ],
    }


def test_a_claim_about_a_dag_of_e_atoms_that_nothing_moves_is_differentiated_at_once(
    alone: Path,
) -> None:
    """e^(e_k + e_(k - 1)) 40 times over e^x1 and e^(2 x1), with x1 fixed: the change of the claim
    goes down each of 2^40 ways to the bottom unless each atom is worked out once."""
    more: list[Data] = [{"exp": [["1", [[3, 1]]]]}, {"exp": [["2", [[3, 1]]]]}]
    for _ in range(40):
        n = 4 + len(more)
        more.append({"exp": [["1", [[n - 1, 1]]], ["1", [[n - 2, 1]]]]})
    claim = [["1", [[0, 1]]], ["1", [[3 + len(more), 1]]]]
    assert checked_alone(alone, file_of(lasts(claim, more))) == ["t: a proof has no steps"]


def test_the_change_of_the_highest_power_that_a_file_may_write_is_made_at_once(
    alone: Path,
) -> None:
    """`lasts` of x^1,000 >= 0: its change is made at once, as x^999 times 1,000 x'."""
    assert checked_alone(alone, file_of(lasts([["1", [[0, 1000]]]]))) == ["t: a proof has no steps"]


def test_a_square_of_a_square_of_a_sine_to_the_1000_is_taken_down_quickly(alone: Path) -> None:
    """Given sin(x)^1000 != 0, squared four times: sin(x)^16000 > 0, which a sum sets against 1 > 0.
    `same` takes the sine down into 8,001 terms, whose binomials were each worked out from the
    start, for 7.7 s; and squared five times, for 51 s."""
    claim = [["1", [[1, 1000]]]]
    statement = {
        "rule": "numbers",
        "proofs": [
            [
                ["given", "!=", claim, True],
                *(["square", n] for n in range(4)),
                ["sum", ">", [["1", []]], [["1", [4], []]]],
            ]
        ],
        "given": [["!=", claim]],
        "always": [[">", [["1", []]]]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [normalized("given", 0, claim), normalized("always", 0, [["1", []]])],
        "witness": [[0, "1"]],
        "atoms": [{"name": "x"}, {"sin": [["1", [[0, 1]]]]}, {"cos": [["1", [[0, 1]]]]}],
    }
    assert checked_alone(alone, file_of(statement)) == ["t: the parts do not add up to the goal"]


def test_a_claim_over_e_atoms_nested_as_deep_as_a_file_may_is_differentiated(alone: Path) -> None:
    """e of e of ... of x1, 4,096 atoms deep, with x1 fixed: the change of a claim on the top went
    down with a call for each, and the file could not be read for Python's limit on nested calls.
    Its change is worked out now, at a depth of a few calls, and the proof is asked for."""
    more: list[Data] = [{"exp": [["1", [[3, 1]]]]}]
    while 4 + len(more) < _DEEP:
        more.append({"exp": [["1", [[3 + len(more), 1]]]]})
    claim = [["1", [[0, 1]]], ["1", [[3 + len(more), 1]]]]
    assert checked_alone(alone, file_of(lasts(claim, more))) == ["t: a proof has no steps"]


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
proof."""


def defined_by_a_chain(depth: int, padding: int) -> Data:
    """`DEFINED` with the rate of x c_depth: c_0 is x, and c_j is 1 / (1 + c + c^2) of the one
    before. `padding` unknowns that nothing uses, with names of 990 letters, add 1 KB each."""
    statement = json.loads(json.dumps(DEFINED))
    atoms = statement["atoms"]
    last = 1
    for _ in range(depth):
        atoms.append({"inverse": [["1", []], ["1", [[last, 1]]], ["1", [[last, 2]]]]})
        last = len(atoms) - 1
    statement["follows"][0]["rates"][0] = [["1", [[last, 1]]]]
    atoms += [{"name": f"p{n}" + "q" * 990} for n in range(padding)]
    theorem = {"name": "t", "file": "", "shows": [0]}
    data = {"format": 2, "theorems": [theorem], "statements": [statement]}
    return add_normalized_construction(data)


def test_a_definition_whose_rate_is_a_long_chain_is_refused_within_what_a_statement_holds(
    alone: Path,
) -> None:
    """A rate c_17, in a file padded to 31.8 KB: its change has 2^16 terms, and the rate of each
    atom of the chain, which the change keeps, with the rate that it makes, would hold more than a
    statement may. It ran on for 7.5 s and 722 MB, and its allowance would have let it run for a
    minute; it is refused as the last rate grows past what the rates kept leave room for."""
    data = defined_by_a_chain(17, 30)
    assert len(json.dumps(data, separators=(",", ":"))) > 31_000
    assert checked_alone(alone, data, seconds=10, megabytes=650) == [f"t: {_TOO_LARGE}"]


def test_a_statement_that_uses_another_reads_its_atoms_by_a_pass_not_by_its_own_index() -> None:
    """A statement with derivatives in the start holds an index of its own atoms while they are
    checked, and uses a statement whose waves of the same angle come in the other order: its
    cosine where this one has its sine. Each statement's waves are found among its own atoms, so
    both are taken by `check` and by `check_file`, with the same words; the use that would put
    the sine for the cosine is refused, as before."""
    circle = [["-1", []], ["1", [[1, 2]]], ["1", [[2, 2]]]]
    shown: Data = {
        "rule": "numbers",
        "proofs": [[["sum", "==", circle, []]]],
        "given": [],
        "always": [["==", circle]],
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "atoms": [{"name": "y"}, {"cos": [["1", [[0, 1]]]]}, {"sin": [["1", [[0, 1]]]]}],
    }
    used = springs_derivative()
    used["atoms"] += [{"name": "y"}, {"sin": [["1", [[4, 1]]]]}, {"cos": [["1", [[4, 1]]]]}]
    entries = [[["1", [[4, 1]]]], [["1", [[6, 1]]]], [["1", [[5, 1]]]]]
    used["proofs"] = [[["use", 0, 0, entries, [], []], ["sum", ">=", [], []]]]
    theorems = [
        {"name": "circle", "file": "", "shows": [0]},
        {"name": "spring", "file": "", "shows": [1]},
    ]
    data = add_normalized_construction(
        {"format": 2, "theorems": theorems, "statements": [shown, used]}
    )
    checked = certificates.check(copy.deepcopy(data))
    assert not checked.problems and [name for name, _ in checked.theorems] == ["circle", "spring"]
    assert checked.theorems[0][1] == [["so: cos(y)**2 + sin(y)**2 - 1 == 0"]]
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "proofs.json"
        path.write_text(json.dumps(data), encoding="utf-8")
        assert certificates.check_file(path).theorems == checked.theorems
    swapped = copy.deepcopy(data)
    swapped["statements"][1]["proofs"][0][0][3] = [entries[0], entries[2], entries[1]]
    assert certificates.check(swapped).problems == ["spring: a cosine may stand only for itself"]
