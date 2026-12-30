"""When two formulas are the same, how one changes, and what it is at an end.

`_vanishes` decides whether a polynomial in atoms is zero, wherever it has a value, by breaking up
waves and by reducing atoms that can be reduced. `_change` is the rate of a formula along a motion,
`_at` is a formula at a time or an end, and `_reachable` is what must have a value for a claim to
mean anything. These are the checker's decision procedures, so every rule leans on them.

**The work they do is bounded (ADR 129).** Each spends from the current budget (`work`) before it
works: the primitives of `polynomials` spend for their products, sums, powers and passes, and these
functions for what they do themselves. A walk spends 10 for each atom that it visits (`_change`,
`_reachable`, `_has_a_value`, `_at`), a pass over a list of atoms 10 for each atom (the other wave
of an angle, the next jet, the atom at an end), and an operation on two numbers the words of the
one times the words of the other, as each binomial of a take-down of sines does. A walk keeps no
call waiting on another: `_change` and `_at` keep what is still to be worked out on a list of their
own, and `_vanishes` the even parts still to be asked, so atoms nested to any depth are worked out
a few calls deep, in the order in which calls would take them. What they keep while they go on, the
rate of each atom, each atom at an end, and each even part, counts against what a statement may
keep (`work._keeping`).

An index of atoms (`work._Budget`, ADR 125) is read only for the tuple of atoms that it was made of.
Every other lookup is a pass, spent first, or a lookup that belongs to one call and ends with it.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Generator, Iterator, Sequence
from fractions import Fraction
from math import isqrt

from .atoms import (
    _ANALYTIC,
    _BY_MEMBERS,
    _COMPLEX_GAMMA,
    _KINDS_READ,
    _UNKNOWN_KIND,
    Atom,
    _at_least,
    _atoms_in,
    _jet_dependencies,
)
from .core import Monomial, Polynomial, Refused, _ask
from .polynomials import (
    _add,
    _atom,
    _by_power,
    _by_power_unspent,
    _number,
    _power,
    _put_atoms,
    _square_root,
    _times,
    _weight,
)
from .work import (
    _TERM,
    _add_numbers,
    _current,
    _divide_numbers,
    _field_key,
    _keeping,
    _Kept,
    _multiply_numbers,
    _number_work,
    _pass_work,
    _spend,
    _within,
)

# ADR 125's budget of work, which `work` now holds: named here too for those that took it from here.
from .work import _Budget as _Budget


def _first_atom(
    atoms: Sequence[Atom], kind: str, of: Polynomial, budget: _Budget | None
) -> int | None:
    """The first atom of this kind made of exactly this, as a pass over the list finds it: from the
    index of a budget when `atoms` is the budget's own tuple of them, and else by that pass."""
    if budget is not None and budget.atoms is not None and atoms is budget.atoms:
        _spend(_pass_work(of))
        return budget.first.get((kind, frozenset(of.items())))
    return _first_of(atoms, kind, of)


def _first_of(atoms: Sequence[Atom], kind: str, of: Polynomial) -> int | None:
    """The first atom of this kind made of exactly this, by a pass over the list. The pass is spent
    first, 10 for each atom, and so is each formula that is compared with `of`: one of the same
    kind and as many terms."""
    _spend(_TERM * len(atoms))
    size = len(of)
    for number, one in enumerate(atoms):
        if one.kind == kind and len(one.of) == size:
            _spend(_TERM + size)
            if one.of == of:
                return number
    return None


def _times_within(a: Polynomial, b: Polynomial, budget: _Budget | None) -> Polynomial:
    """`_times`, after spending the products of its terms from a budget, if there is one."""
    if budget is not None:
        budget.spend(len(a) * len(b))
    return _times(a, b)


def _add_within(
    a: Polynomial, b: Polynomial, budget: _Budget | None, scale: Fraction | int = 1
) -> Polynomial:
    """`_add`, after spending the terms that it copies from a budget, if there is one."""
    if budget is not None:
        budget.spend(len(a) + len(b))
    return _add(a, b, scale)


def _power_within(a: Polynomial, power: int, budget: _Budget | None) -> Polynomial:
    """`_power`, one product at a time, each spent from a budget, if there is one."""
    if budget is None:
        return _power(a, power)
    total = _number(1)
    for _ in range(power):
        total = _times_within(total, a, budget)
    return total


def _window_parts(one: Atom) -> list[int]:
    """What a window is made of: its ends and its fixed coefficients, as it has no value."""
    found = [
        atom for end in (*one.at_from.values(), *one.at_to.values()) for atom in _atoms_in(end)
    ]
    return found + [atom for atom in _atoms_in(one.factor) if atom != one.by]


def _unknowns(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every unknown in some formulas, also in a root, below a line, or in an integral's value."""
    return {atom for atom in _reachable(atoms, *formulas) if atoms[atom].kind == "unknown"}


def _unknowns_and_wholes(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every unknown and every whole number in some formulas, found as `_unknowns` finds them.

    A step that puts formulas in for what a statement speaks of, as an event or a method does, has
    to leave a whole number that never changes where it is, as it does a plain one.
    """
    return {
        atom for atom in _reachable(atoms, *formulas) if atoms[atom].kind in ("unknown", "whole")
    }


def _parts_reached(atoms: Sequence[Atom], atom: int) -> list[int]:
    """What an atom depends on, as `_reachable` goes down from it, in the order it takes them."""
    one = atoms[atom]
    if one.kind == "open" or (one.kind == "integral" and one.against is not None):
        # Its value is not known, so it depends on all it is made of: the integrand, the
        # antiderivative and the ends, except what it binds. A moving end moves it.
        return list(_open_free_all(atoms, one))
    if one.kind == "integral" and one.between:
        # Its value may not hold, so it depends on all that it is made of. Its parameter is
        # counted too, which only refuses more.
        return _between_parts(one)
    if one.kind == "integral":
        # Only the value is a formula in the state; the rest is how it was checked.
        parts = list(_atoms_in(one.value))
        return parts + _window_parts(one) if one.opaque else parts
    if one.kind in _BY_MEMBERS:
        return [a for member in one.members for a in _atoms_in(member)]
    _ask(one.kind in _KINDS_READ, _UNKNOWN_KIND)
    return list(_atoms_in(one.of))


def _reachable(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every atom in some formulas, and in what each of them is made of, all the way down.

    Each atom that the walk visits is spent first, 10 for each, as it is put on the list.
    """
    found: set[int] = set()
    waiting = [atom for one in formulas for atom in _atoms_in(one)]
    _spend(_TERM * len(waiting))
    while waiting:
        atom = waiting.pop()
        if atom not in found:
            found.add(atom)
            parts = _parts_reached(atoms, atom)
            if parts:
                _spend(_TERM * len(parts))
                waiting += parts
    return found


_CLEARING_A_ROOT = (
    "a root is cleared by powers of what it is the root of: write a square of the root as what the "
    "root is of"
)
"""What a refusal of the statement's budget says first while `_vanishes` clears a root
(`work._within`): each even power of the root is a power of what it is the root of, which may be
much work, and a proof that writes the square of the root as that does less."""


def _vanishes(atoms: Sequence[Atom], a: Polynomial, budget: _Budget | None = None) -> bool:
    """Whether a formula is zero wherever all its atoms have a value. A "no" can be wrong.

    Atoms are taken out from the last one on, so that what each is made of is still to come.

    - Let i be one over D. Times a power of D, which is not zero, each power of i is one of D.
    - Let r be the root of p. Then r^2 is p, so what is left is A + B r. It is zero if A and B are.
    - A sine squared and its cosine squared are one, and a wave of a whole turn is known.
    - What is left is a polynomial in unknowns, and in e's and logs, which are only names here.
      It is zero if it has no terms. That e^x e^y and e^(x + y) are one is not seen: a "no" is safe.
      A least is taken for an unknown here: a formula that is zero for any number in its place is
      zero for it.

    B is asked first and then A, as a call for B would. While B is asked, A waits on a list and not
    in a call, so roots inside roots need no call in a call, and A counts as kept while it waits.
    A refusal for work while a root is cleared says `_CLEARING_A_ROOT` first.
    """
    waves = _WavePairs(atoms)
    with _keeping() as kept:
        waiting: list[Polynomial] = []
        a = _settled(atoms, a, budget, waves)
        while True:
            if not a:
                if not waiting:
                    return True
                a = waiting.pop()
                kept.drop(_weight(a))
                continue
            if budget is not None:
                budget.spend(len(a))
            last = max(_atoms_in(a), default=None)
            if last is None or _is_opaque(atoms[last]):
                # All that are left are unknowns, e, and logs, which are only themselves. Another
                # atom may be below them in the order, as each is after what it is made of.
                others = [atom for atom in _atoms_in(a) if not _is_opaque(atoms[atom])]
                if not others:
                    return False
                last = max(others)
            parts, of = _by_power(a, last), atoms[last].of
            if atoms[last].kind == "integral":
                # The fundamental theorem makes the atom its value at the ends.
                a = {}
                for power, part in parts.items():
                    value = _power_within(atoms[last].value, power, budget)
                    a = _add_within(a, _times_within(part, value, budget), budget)
                continue
            if atoms[last].kind == "inverse":
                highest, a = max(parts), {}
                for power, part in parts.items():
                    lifted = _power_within(of, highest - power, budget)
                    a = _add_within(a, _times_within(part, lifted, budget), budget)
                continue
            _ask(atoms[last].kind == "root", "an atom of an unknown kind")
            even: Polynomial = {}
            odd: Polynomial = {}
            with _within(_CLEARING_A_ROOT):
                for power, part in parts.items():
                    whole = _times_within(part, _power_within(of, power // 2, budget), budget)
                    even, odd = (
                        (even, _add_within(odd, whole, budget))
                        if power % 2
                        else (_add_within(even, whole, budget), odd)
                    )
            if odd:
                waiting.append(even)
                kept.add(_weight(even))
                a = _settled(atoms, odd, budget, waves)
            else:
                a = even


_OPAQUE = frozenset(
    (
        "unknown",
        "jet",
        "follow",
        "least",
        "partials",
        "exp",
        "log",
        "pi",
        "whole",
        "whole_turn",
        "sin",
        "cos",
        "floor",
        "open",
        *_ANALYTIC,
    )
)
"""Atoms that `_vanishes` leaves alone: what they are made of does not make two formulas equal."""


def _is_opaque(one: Atom) -> bool:
    """Whether an atom is left as it is, and not rewritten as what it is made of.

    An integral by parts is, as its value holds only once its ends are shown to differ. That is a
    fact that a step adds, and not a rewrite that every formula may use. A window is too, as it has
    no value to rewrite it as. So is an integral with a log, a root, or one over something: its
    value holds only once all of it is shown to have a value between its ends.
    """
    return one.kind in _OPAQUE or (
        one.kind == "integral" and (one.against is not None or one.opaque or one.between)
    )


def _between_parts(one: Atom) -> list[int]:
    """The atoms that an integral with a proof between its ends is written with."""
    found = _atoms_in(one.of) | _atoms_in(one.antiderivative)
    for ends in (one.at_from, one.at_to):
        found |= {atom for end in ends.values() for atom in _atoms_in(end)}
    return sorted(found)


def _exact_angle_wave(atoms: Sequence[Atom], kind: str, angle: Polynomial) -> Fraction | None:
    """The exact value of a sine or cosine at an angle, when it is a known one."""
    if not angle:
        return Fraction(0 if kind == "sin" else 1)
    if len(angle) != 1:
        return None
    [(monomial, number)] = angle.items()
    powers = dict(monomial)
    if len(powers) != 1:
        return None
    ((base, power),) = powers.items()
    if power != 1:
        return None
    if atoms[base].kind == "whole_turn" and number.denominator == 1:
        return Fraction(0 if kind == "sin" else 1)
    if atoms[base].kind != "pi" or number.denominator not in (1, 2):
        return None
    _spend(_number_work(number, 2))
    quarter = number % 2
    if quarter == 0:
        return Fraction(0 if kind == "sin" else 1)
    if quarter == 1:
        return Fraction(0 if kind == "sin" else -1)
    if quarter == Fraction(1, 2):
        return Fraction(1 if kind == "sin" else 0)
    if quarter == Fraction(3, 2):
        return Fraction(-1 if kind == "sin" else 0)
    return None


def _exact_wave(atoms: Sequence[Atom], atom: int) -> Fraction | None:
    """The exact value of a sine or cosine, when its angle is a known one, or `None`."""
    one = atoms[atom]
    return _exact_angle_wave(atoms, one.kind, one.of)


class _WavePairs:
    """The sine and the cosine of each angle among a list of atoms, as `_settle_waves` pairs them:
    for each angle, in the order in which the angles first come, its last sine and its last cosine.

    It belongs to one call, and is worked out at most once in it, and only once a sine is to be
    taken down, by a pass over the atoms that is spent first. Nothing changes it after.
    """

    __slots__ = ("atoms", "found")

    def __init__(self, atoms: Sequence[Atom]) -> None:
        """Pair nothing yet."""
        self.atoms = atoms
        self.found: list[tuple[int | None, int | None]] | None = None

    def pairs(self) -> list[tuple[int | None, int | None]]:
        """The sine and the cosine of each angle, either `None` if the list has none."""
        if self.found is None:
            _spend(_TERM * len(self.atoms))
            by_angle: dict[object, dict[str, int]] = {}
            for atom, one in enumerate(self.atoms):
                if one.kind in ("sin", "cos"):
                    _spend(_pass_work(one.of))
                    by_angle.setdefault(frozenset(one.of.items()), {})[one.kind] = atom
            self.found = [(pair.get("sin"), pair.get("cos")) for pair in by_angle.values()]
        return self.found


def _settle_waves(
    atoms: Sequence[Atom], a: Polynomial, budget: _Budget | None = None
) -> Polynomial:
    """Find what the circle and the whole turns make of a formula, and take every sine down.

    A sine squared is one less the cosine squared, so a sine that is left has power zero or one.
    A wave of a whole turn is 0 or 1, and a wave of a whole or half number of pi is known too.
    """
    return _settled(atoms, a, budget, _WavePairs(atoms))


def _settled(
    atoms: Sequence[Atom], a: Polynomial, budget: _Budget | None, waves: _WavePairs
) -> Polynomial:
    """`_settle_waves`, with the pairs of waves of one call."""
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
            # The highest power of each atom, in one pass, for each sine to be asked of.
            current = _current()
            if current is not None:
                current.spend(_pass_work(a))
            highest: dict[int, int] = {}
            for monomial in a:
                for atom, power in monomial:
                    highest[atom] = max(highest.get(atom, 0), power)
            if not any(atoms[atom].kind == "sin" and highest[atom] >= 2 for atom in present):
                return a
            for sine, cosine in waves.pairs():
                if sine is None or cosine is None or sine not in present:
                    continue
                if highest[sine] < 2:
                    continue
                if budget is not None:
                    budget.spend(sum(dict(m).get(sine, 0) // 2 + 1 for m in a))
                a = _take_down_sines(a, sine, cosine)
                break
            else:
                return a


def _take_down_sines(a: Polynomial, sine: int, cosine: int) -> Polynomial:
    """Replace `sin^2` by `1 - cos^2` wherever it appears.

    A term with the sine to the power 2 m or 2 m + 1 becomes the m + 1 terms of (1 - cos^2)^m, with
    the odd sine left. Each binomial is made from the one before it, as
    C(m, t) = C(m, t - 1) (m - t + 1) / t, and not each from the start: the binomials of sin^40000
    took over a minute so. The terms that it makes, and each product and sum of two numbers, are
    spent first.
    """
    total: Polynomial = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        power = powers.pop(sine, 0)
        if power < 2:
            _spend(_TERM + len(monomial))
            _merge(total, monomial, number)
            continue
        half = power // 2
        _spend((half + 1) * (_TERM + len(monomial) + 1))
        binomial = 1
        for taken in range(half + 1):
            made = dict(powers)
            if power % 2:
                made[sine] = 1
            if taken:
                made[cosine] = made.get(cosine, 0) + 2 * taken
                binomial = _divide_numbers(
                    _multiply_numbers(binomial, half - taken + 1), taken
                ).numerator
            key = tuple(sorted(made.items()))
            _merge(total, key, _multiply_numbers(number, -binomial if taken % 2 else binomial))
    return {monomial: number for monomial, number in total.items() if number}


def _merge(total: Polynomial, monomial: Monomial, number: Fraction | int) -> None:
    """Add a number to the term of a monomial in a sum that is being made, as
    `total.get(monomial, Fraction(0)) + number` does: the sum of two numbers is spent first."""
    have = total.get(monomial)
    if have is None:
        total[monomial] = number if type(number) is Fraction else Fraction(number)
    else:
        total[monomial] = _add_numbers(have, number)


def _wave_partner(atoms: Sequence[Atom], atom: int, budget: _Budget | None = None) -> int | None:
    """The cosine of the same angle as a sine, or the sine of the same angle as a cosine."""
    one = atoms[atom]
    return _first_atom(atoms, "cos" if one.kind == "sin" else "sin", one.of, budget)


def _open_free_all(atoms: Sequence[Atom], one: Atom) -> set[int]:
    """What an integral by parts is made of, waves and all, but not the names it runs over.

    A name that drives a rate stays in: it may be a free name that moves.
    """
    assert one.by is not None
    bound = {one.by, *one.rates}
    found = _atoms_in(one.of) | _atoms_in(one.antiderivative)
    for ends in (one.at_from, one.at_to):
        found |= {atom for end in ends.values() for atom in _atoms_in(end)}
    return found - bound


def _open_free(atoms: Sequence[Atom], one: Atom) -> set[int]:
    """The atoms that an integral by parts depends on: all but those that it binds."""
    assert one.by is not None
    bound = {one.by, *one.rates, *(atom for rate in one.rates.values() for atom in _atoms_in(rate))}
    found = _atoms_in(one.of) | _atoms_in(one.antiderivative)
    for ends in (one.at_from, one.at_to):
        found |= {atom for end in ends.values() for atom in _atoms_in(end)}
    return {atom for atom in found - bound if atoms[atom].kind not in ("sin", "cos")}


_Asked = tuple[Polynomial, _Budget | None]
"""What a step of `_change` asks for: the change of a formula, spent from this budget, if one."""


_Steps = Generator[_Asked, Polynomial, Polynomial]
"""A step of `_change` (`_run_change`): it asks for the change of each formula that it needs, is
given it, and gives what it works out at the end."""


class _Changes:
    """What one change works out as it goes on: its atoms and the rates of its unknowns, the atoms
    that have to have a value for it to hold, which it adds to, the rate of each atom once it is
    known, and the atoms whose rates are being worked out. Each rate that it works out, and not
    the rates that it is given, counts as kept."""

    __slots__ = ("atoms", "busy", "kept", "known", "needed", "rates")

    def __init__(
        self,
        atoms: Sequence[Atom],
        rates: dict[int, Polynomial],
        needed: set[int],
        kept: _Kept,
    ) -> None:
        """Know no rate yet."""
        self.atoms, self.rates, self.needed, self.kept = atoms, rates, needed, kept
        self.known: dict[int, Polynomial] = {}
        self.busy: set[int] = set()


def _run_change(
    atoms: Sequence[Atom],
    rates: dict[int, Polynomial],
    needed: set[int],
    first: Callable[[_Changes], _Steps],
) -> Polynomial:
    """What a step of `_change` gives, with each change that it asks for worked out first.

    A formula asks for the rate of each atom in it, and an atom for the change of each formula that
    it is made of. Each ask waits on a list here, and not as a call in a call, so atoms nested to
    any depth are differentiated a few calls deep. The steps are taken in the order in which calls
    would take them, so the rates, the atoms needed and the first refusal are those of calls. The
    rate of each atom is worked out once in it, as atoms may share parts: a wave of a wave of two
    waves, or a root of the square of two roots, is reached by many ways.
    """
    with _keeping() as kept:
        run = _Changes(atoms, rates, needed, kept)
        waiting: list[_Steps] = []
        step = first(run)
        given: Polynomial | None = None
        while True:
            try:
                asked = next(step) if given is None else step.send(given)
            except StopIteration as done:
                found: Polynomial = done.value
                if not waiting:
                    return found
                step, given = waiting.pop(), found
                continue
            waiting.append(step)
            formula, budget = asked
            step = _formula_change(run, formula, budget)
            given = None


def _formula_change(run: _Changes, a: Polynomial, budget: _Budget | None) -> _Steps:
    """The change of a formula, as a step of `_change`: each atom in it is visited, and spent first,
    10 for each, and the rate of each that is not known yet is worked out."""
    total: Polynomial = {}
    present = _atoms_in(a)
    _spend(_TERM * len(present))
    # Each atom that moves spends a pass over the formula, as `_by_power` does; its work is the same
    # for each, so it is worked out once.
    pass_work: int | None = None
    for atom in present:
        rate = run.known.get(atom)
        if rate is None:
            kind = run.atoms[atom].kind
            if kind == "unknown":
                rate = run.rates.get(atom, {})
            elif kind in ("pi", "whole", "whole_turn"):
                rate = {}
            else:
                _ask(atom not in run.busy, "an atom is made of itself")
                run.busy.add(atom)
                rate = yield from _atom_rate(run, atom, budget)
                run.busy.discard(atom)
                run.kept.add(_weight(rate))
            run.known[atom] = rate
        if rate:
            if budget is not None:
                budget.spend(len(a))
            if pass_work is None:
                pass_work = _pass_work(a)
            _spend(pass_work)
            slope: Polynomial = {}
            for power, part in _by_power_unspent(a, atom).items():
                if power:
                    rest = _times_within(part, _power(_atom(atom), power - 1), budget)
                    slope = _add_within(slope, rest, budget, power)
            total = _add_within(total, _times_within(slope, rate, budget), budget)
    run.needed |= _atoms_in(a) | _atoms_in(total)
    return total


def _atom_rate(run: _Changes, atom: int, budget: _Budget | None) -> _Steps:
    """The rate of one atom, as a step of `_change`, by the chain rule: from the change of what it
    is made of, which it asks for. See `_change` for each kind."""
    atoms, rates, needed = run.atoms, run.rates, run.needed
    one = atoms[atom]
    _ask(one.kind != "floor", "a floor does not move")
    if one.kind in ("pi", "whole", "whole_turn"):
        return {}
    if one.kind in ("sin", "cos"):
        rate = yield one.of, budget
        if rate:
            partner = _wave_partner(atoms, atom, budget)
            _ask(partner is not None, "the change of a wave needs the other one")
            assert partner is not None
            rate = _times_within(_atom(partner), rate, budget)
            if one.kind == "cos":
                rate = _times(_number(-1), rate)
            needed.add(partner)
        return rate
    if one.kind == "unknown":
        return rates.get(atom, {})
    if one.kind == "jet":
        return (yield from _jet_steps(run, one, budget))
    if one.kind == "follow":
        return (yield from _follow_steps(run, one, budget))
    if one.kind == "integral" and one.opaque:
        # A window has no value to differentiate, so none of its ends may move.
        for end in (*one.at_from.values(), *one.at_to.values(), one.factor):
            moves = yield end, None
            _ask(not moves, "a window cannot move with its ends or its factor")
        return {}
    if one.kind in _COMPLEX_GAMMA:
        moving = False
        for argument in one.members:
            if (yield argument, None):
                moving = True
                break
        _ask(not moving, "rates of complex Gamma and its integrals are not supported")
        return {}
    if one.kind == "least":
        raise Refused("the least of some numbers has no rate")
    if one.kind == "partials":
        raise Refused("a bound on partial derivatives has no rate")
    if one.kind == "integral" and one.between:
        # Its value was shown for the ends as they are, so nothing that it is made of may move.
        assert one.by is not None
        free = _unknowns(atoms, *(_atom(part) for part in _between_parts(one))) - {one.by}
        _ask(
            all(not rates.get(part) for part in free),
            "an integral with a log, a root, or one over something depends on a name that "
            "changes in this motion",
        )
        return {}
    if one.kind == "integral" and one.against is None:
        # Its value may still depend on names that move in this motion.
        return (yield one.value, budget)
    if one.kind in ("open", "integral"):
        # Nothing is known of how it changes, so it may only be in a motion that leaves it be.
        _ask(
            all(not rates.get(free) for free in _open_free(atoms, one)),
            "an open integral depends on a name that changes in this motion",
        )
        return {}
    # The kinds that are differentiated by what they are of, below: any other is refused, and not
    # given the rate 0 of an empty `of` (ADR 147). A certified root has none, and is a constant.
    _ask(one.kind in ("inverse", "exp", "log", "root", "box_root", *_ANALYTIC), _UNKNOWN_KIND)
    rate = yield one.of, budget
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
            sibling = _first_atom(atoms, kind, of, budget)
            _ask(sibling is not None, "the derivative needs an atom which was not written")
            assert sibling is not None
            rate = _times_within(_atom(sibling), rate, budget)
            needed.add(sibling)
    elif rate and one.kind == "log":
        over = _first_atom(atoms, "inverse", one.of, budget)
        _ask(over is not None, "the change of a log needs one over what it is the log of")
        assert over is not None
        rate = _times_within(_atom(over), rate, budget)
        needed.add(over)
    elif rate:
        _ask(one.kind == "root", "an atom of an unknown kind")
        over = _first_atom(atoms, "inverse", _atom(atom), budget)
        _ask(over is not None, "the change of a root needs one over that root")
        assert over is not None
        rate = _times_within(_times(_number(Fraction(1, 2)), _atom(over)), rate, budget)
        needed.add(over)
    return rate


def _members_work(one: Atom) -> int:
    """The work of comparing the arguments of an atom with another's: 10, and their terms."""
    return _TERM + sum(map(len, one.members))


def _next_jet(
    atoms: Sequence[Atom], one: Atom, index: tuple[int, ...], budget: _Budget | None = None
) -> int | None:
    """The first jet of the same field at the same arguments with this index: from the index of a
    budget when `atoms` is the budget's own tuple of them (ADR 138), with a pass over its arguments
    spent first, as `_first_atom` spends a pass over what it looks up, and else by a pass over the
    atoms that is spent first, as is each comparison of arguments."""
    if budget is not None and budget.atoms is not None and atoms is budget.atoms:
        _spend(sum(map(_pass_work, one.members)))
        return budget.fields.get(_field_key(one.name, index, one.members))
    _spend(_TERM * len(atoms))
    for number, part in enumerate(atoms):
        if part.jet is not None and part.name == one.name and part.jet.index == index:
            _spend(_members_work(one))
            if part.members == one.members:
                return number
    return None


def _jet_steps(run: _Changes, one: Atom, budget: _Budget | None) -> _Steps:
    """`_jet_change`, as a step of `_change`."""
    atoms, needed = run.atoms, run.needed
    jet = one.jet
    assert jet is not None
    total: Polynomial = {}
    for slot, argument in enumerate(one.members):
        slope = yield argument, budget
        if not slope or _vanishes(atoms, slope, budget):
            continue
        index = tuple(count + (i == slot) for i, count in enumerate(jet.index))
        _ask(
            _at_least(jet.order, sum(index)),
            "a partial derivative exceeds the field's declared order",
        )
        higher = _next_jet(atoms, one, index, budget)
        _ask(higher is not None, "a field derivative needs the next jet at the same arguments")
        assert higher is not None
        needed.add(higher)
        total = _add_within(total, _times_within(_atom(higher), slope, budget), budget)
    return total


def _jet_change(
    atoms: Sequence[Atom],
    one: Atom,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
) -> Polynomial:
    """Replay the multi-index chain rule at exactly the recorded argument formulas."""
    return _run_change(atoms, rates, needed, lambda run: _jet_steps(run, one, budget))


def _derivative_of(atoms: Sequence[Atom], one: Atom, slot: int) -> int | None:
    """The first atom that is the derivative in argument `slot` of the same number of the same
    definition at the same arguments, by a pass over the atoms that is spent first, as is each
    comparison of a definition and of arguments."""
    follow = one.follow
    assert follow is not None
    _spend(_TERM * len(atoms))
    for number, part in enumerate(atoms):
        if (
            part.follow is not None
            and part.follow.definition == follow.definition
            and (part.follow.unknown, part.follow.by) == (follow.unknown, slot)
        ):
            _spend(_members_work(one) + len(follow.key))
            if part.follow.key == follow.key and part.members == one.members:
                return number
    return None


_EXTREME_NO_RATE = (
    "a least or greatest over a window has no rate as its arguments move: it need not be "
    "differentiable, nor continuous"
)
"""Why a least or greatest over a window (ADR 148) gets no chain rule. The moment at which it is
reached, if it is, may jump as the arguments move, so the number may have a corner or a jump."""


_ONE_ORDER_MORE = (
    "the change of a derivative of a number that a motion defines is a derivative of one order "
    "more, which no step gives a value yet, so far"
)
"""Why a derivative of a number of a motion of order 2 or more has no rate as its arguments move
(ADR 149): the chain rule would read derivatives of one order more, of which no step gives one a
value, and so the rule is not given, so far. A motion of order 1 keeps its words."""

_OF_A_TANGENT_ONE_ORDER_MORE = (
    "a number of a derivative of a motion that defines numbers changes by a derivative of one "
    "order more, which no step gives a value yet, so far"
)
"""As `_ONE_ORDER_MORE`, of a tangent's number of a motion of order 2 or more (ADR 149)."""


def _follow_steps(run: _Changes, one: Atom, budget: _Budget | None) -> _Steps:
    """`_follow_change`, as a step of `_change`."""
    atoms, needed = run.atoms, run.needed
    follow = one.follow
    assert follow is not None
    total: Polynomial = {}
    for slot, argument in enumerate(one.members):
        slope = yield argument, budget
        if not slope or _vanishes(atoms, slope, budget):
            continue
        # With its arguments still it is a constant, of rate 0. Else it has none (ADR 148).
        _ask(follow.extreme is None, _EXTREME_NO_RATE)
        _ask(
            follow.by is None,
            "the change of a derivative of a number that a motion defines is a second "
            "derivative, and a definition has order 1, so far"
            if follow.order == 1
            else _ONE_ORDER_MORE,
        )
        # Its key is the whole definition (`follow_keys._key`): the reader gives it one before any
        # claim is differentiated, and the prover's writer gives it the same one.
        _ask(bool(follow.key), "a number that a motion defines has no definition yet")
        tangents: tuple[tuple[int, int, int], ...] = follow.key[-1]  # type: ignore[assignment]
        jet = _derivative_of(atoms, one, slot)
        if jet is None:
            # The reader asks that a jet is of the motion itself, and has its tangents
            # (`follows._check_definitions`), so a jet that is there is the derivative. Without
            # one, this says why.
            _ask(
                all(w != follow.unknown for _, _, w in tangents),
                "a number of a derivative of a motion that defines numbers changes by a second "
                "derivative, and a definition has order 1, so far"
                if follow.order == 1
                else _OF_A_TANGENT_ONE_ORDER_MORE,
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


def _follow_change(
    atoms: Sequence[Atom],
    one: Atom,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
) -> Polynomial:
    """The chain rule for a number that a motion defines, as its arguments move (ADR 126, 2b).

    F is a function of its arguments alone (ADR 119), C^1 where it has a value. So its rate is the
    sum, over each argument slot i whose formula moves, of J_i times the change of that formula,
    where J_i is the derivative of the same number of the same definition in argument i, with the
    moment at which it ends moving too (`follow_steps._jet`), at the same argument formulas as
    polynomials. Each J_i used is added to `needed`, so a proof that uses the rate shows that it
    has a value. A derivative J has no rate here: its change is a second derivative, and a
    definition has order 1. Nor has a number of a derivative of the motion (a tangent), whose
    derivative in an argument is not given.
    """
    return _run_change(atoms, rates, needed, lambda run: _follow_steps(run, one, budget))


def _change(
    atoms: Sequence[Atom],
    a: Polynomial,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
) -> Polynomial:
    """How fast a formula changes, if each unknown changes at its rate, and others not at all.

    This is only so where every atom in `needed` has a value, which this adds to. Some of them may
    cancel, and are then not in the result.

    Below, r' is p' / (2 r) for the root r of p, i' is -i^2 D' for i = 1 / D, (e^p)' is e^p p', and
    (log p)' is p' / p, where p is above zero and one over p is an atom. An integral changes as the
    formula of its value does.

    The rate of each atom is worked out once in a call, as atoms may share parts: a wave of a wave
    of two waves, or a root of the square of two roots, is reached by many ways, and each would
    else be worked out again for each, with nothing spent when the rate is 0. What is still to be
    worked out waits on a list, not in a call (`_run_change`), so atoms nested to any depth are
    differentiated.
    """
    return _run_change(atoms, rates, needed, lambda run: _formula_change(run, a, budget))


def _ask_held_still(
    atoms: Sequence[Atom], rates: dict[int, Polynomial], *formulas: Polynomial
) -> None:
    """No integral whose value is not known, in these formulas or in what they are made of, moves.

    Such an integral is a number for each state, but nothing says that it changes without a jump
    as the state does: an open integral over a path from 0 to z may be any number for each z. So
    it may be in what has to change without a jump only if the motion leaves it be. That is what
    `_change` asks of it, and so this asks it there. An integral whose value is known moves as its
    value does, and is not asked. So is a least or greatest over a window (ADR 148), which may jump
    as its arguments move: `_change` refuses one that moves. It is the one guard on a strict claim
    of what lasts, which `_check_lasts` does not differentiate (review B1); no motion rule takes
    one so far, so this is the guard behind that refusal.
    """
    for atom in sorted(_reachable(atoms, *formulas)):
        one = atoms[atom]
        if (
            one.kind in ("open", *_COMPLEX_GAMMA)
            or (one.kind == "integral" and (one.opaque or one.between or one.against is not None))
            or (one.follow is not None and one.follow.extreme is not None)
        ):
            _change(atoms, _atom(atom), rates, set())


_VALUED = ("unknown", "pi", "whole", "whole_turn", "open", "box_root")
"""The kinds of atom that have a value with nothing known: an open integral is any number."""


def _has_a_value(
    atoms: Sequence[Atom],
    atom: int,
    known: dict[int, bool] | None = None,
    budget: _Budget | None = None,
) -> bool:
    """Whether an atom has a value whatever is true: one of `_VALUED`, or a wave or e of those.

    So has the root of what is written as the square of a polynomial q, |q| as `abs` writes it,
    wherever the atoms of q have one (`_square_root`, ADR 126). That is all that this says of an
    atom: each caller that needs its derivative asks for what the derivative needs apart, such as
    one over the root, which has no value where q is 0.

    Each atom is worked out once, from the answers for the atoms that it is made of, which come
    before it in the list, and with no call in a call: atoms that share parts, as waves of waves
    or roots of roots may, are not asked again for each way down to them. `known` keeps the
    answers of one list of atoms. A statement keeps one for all that ask of its atoms
    (`Statement.values`); without it, one call keeps its own. With a budget, the work of
    `_square_root` is spent from it. Each atom that is asked of, and each of its parts, is spent
    from the current budget first, 10 for each.
    """
    known = {} if known is None else known
    parts: dict[int, list[int]] = {}
    waiting = [atom]
    while waiting:
        one = waiting[-1]
        if one in known:
            waiting.pop()
            continue
        if one not in parts:
            _spend(_TERM)
            found = _parts_for_a_value(atoms, one, budget)
            if isinstance(found, bool):
                known[one] = found
                waiting.pop()
                continue
            _spend(_TERM * len(found))
            # The first part last, to be taken off first.
            parts[one] = sorted(found, reverse=True)
        left = parts[one]
        # As `all` asks them: in turn, and the first part with no value decides.
        while left and known.get(left[-1]) is True:
            left.pop()
        if not left or left[-1] in known:
            known[one] = not left
            waiting.pop()
        else:
            _ask(left[-1] not in parts, "an atom is made of itself")
            waiting.append(left[-1])
    return known[atom]


def _parts_for_a_value(atoms: Sequence[Atom], atom: int, budget: _Budget | None) -> set[int] | bool:
    """Of what an atom has a value whatever is true (`_has_a_value`): the atoms that each have to
    have one for it to have one, or whether it has one by its kind alone."""
    one = atoms[atom]
    if one.kind in ("sin", "cos", "exp", "atan", "erf_integral"):
        return _atoms_in(one.of)
    if one.kind == "root":
        spend = None if budget is None else budget.spend
        return _atoms_in(one.of) if _square_root(one.of, spend) is not None else False
    if one.kind == "jet":
        return _jet_dependencies(one)
    if one.bound is not None:
        # A bound of polynomials in jets has a value wherever its members have one (ADR 147).
        return _jet_dependencies(one) if one.bound.total else False
    return one.kind in _VALUED


_SMOOTH = ("unknown", "pi", "sin", "cos", "root", "inverse", "exp", "log", *_ANALYTIC)


def _is_smooth(atoms: Sequence[Atom], a: Polynomial) -> bool:
    """Whether every atom in a formula, and in what it is made of, is of a kind with a rate.

    An unknown, the exact angle pi, a sine, a cosine, a root, one over something, e to a power,
    and a log are. Where each has a value, and where the root and one over something are not zero,
    they are differentiable, and `_change` gives the derivative by the chain rule. A log has a
    value only where what it is the log of is above zero, and it is differentiable there. A floor,
    a whole number, a whole turn, a least, and an integral are not taken here. Each atom that the
    walk visits is spent first, 10 for each.
    """
    seen: set[int] = set()
    waiting = list(_atoms_in(a))
    _spend(_TERM * len(waiting))
    while waiting:
        atom = waiting.pop()
        if atom not in seen:
            seen.add(atom)
            if atoms[atom].kind not in _SMOOTH:
                return False
            parts = _atoms_in(atoms[atom].of)
            _spend(_TERM * len(parts))
            waiting += parts
    return True


def _exact_square_root(a: Polynomial) -> Fraction | None:
    """The root that is not below zero of a number that is the square of a fraction, or `None`.

    The roots of its top and its bottom, and their squares, are spent first, as the products of
    two numbers of its size."""
    if len(a) != 1 or () not in a or a[()] < 0:
        return None
    number = a[()]
    _spend(_number_work(number, number))
    top, bottom = isqrt(number.numerator), isqrt(number.denominator)
    if (
        _multiply_numbers(top, top) != number.numerator
        or _multiply_numbers(bottom, bottom) != number.denominator
    ):
        return None
    _spend(_number_work(top, bottom))
    return Fraction(top, bottom)


_AT_AN_END = ("sin", "cos", "root", "inverse", "exp", "log", *_ANALYTIC)
"""The kinds of atom that `_at` makes again where the unknown that runs is at an end."""


def _at(atoms: Sequence[Atom], a: Polynomial, by: int, end: Polynomial) -> Polynomial:
    """A formula where the unknown `by` is the formula `end`, and each atom is rebuilt with it.

    An atom that is about `by` is another atom there: the sine of its angle there, one over what is
    under the line there, the root of what is under the root there, e to its power there, the log
    of what it is the log of there. It has to be an atom that is already in the list, of the same
    kind and of the same formula, so that nothing is taken on trust: for a wave at a known angle
    there is the exact value, and one over a number is that number's inverse. e to the power 0 is
    1, and the log of 1 is 0. No other e to a number or log of a number is worked out: it is the
    atom of that number, if the list has one. A wave of an angle that has no atom of its own is
    made from the waves that are in the list, by the laws of `_wave_by_laws`. A formula that is not
    about `by` is as it was.

    Which atoms are about `by` is found in one walk for them all (`_holding`), and each is rebuilt
    after what it is made of, on a list of its own and not in a call in a call, in the order in
    which calls would take them, so atoms nested to any depth are rebuilt. Each atom rebuilt is
    kept until the formula is.
    """
    holding = _holding(atoms, by, a)
    put: dict[int, Polynomial] = {by: end}
    with _keeping() as kept:
        for atom in _atoms_in(a):
            _rebuild(atoms, atom, put, holding, kept)
        return _put_atoms(a, put, keep=True)


def _holding(atoms: Sequence[Atom], unknown: int, *formulas: Polynomial) -> set[int]:
    """The atoms in some formulas, or in what they are made of all the way down, whose unknowns
    hold this one, as `unknown in _unknowns(atoms, _atom(atom))` says of each: in one walk down
    from them all (`_reachable`), and one walk back up from the unknown. Each atom that either walk
    visits is spent first, 10 for each."""
    found: set[int] = set()
    above: dict[int, list[int]] = {}
    waiting = [atom for one in formulas for atom in _atoms_in(one)]
    _spend(_TERM * len(waiting))
    while waiting:
        atom = waiting.pop()
        if atom not in found:
            found.add(atom)
            parts = _parts_reached(atoms, atom)
            _spend(_TERM * len(parts))
            for part in parts:
                above.setdefault(part, []).append(atom)
            waiting += parts
    if unknown not in found or atoms[unknown].kind != "unknown":
        return set()
    holding, waiting = {unknown}, [unknown]
    while waiting:
        ups = above.get(waiting.pop(), [])
        _spend(_TERM * len(ups))
        for up in ups:
            if up not in holding:
                holding.add(up)
                waiting.append(up)
    return holding


_Rebuilding = tuple[int, Iterator[int], dict[int, Polynomial]]
"""An atom of `_at` that is being rebuilt: the parts of its formula still to come, and what each
part before them is at the end."""


def _rebuild(
    atoms: Sequence[Atom],
    top: int,
    put: dict[int, Polynomial],
    holding: set[int],
    kept: _Kept,
) -> None:
    """Rebuild an atom where the unknown is at the end, and first each part that it is made of that
    is about the unknown, unless it is in `put`, to which each is added once it is made."""
    if top in put or top not in holding:
        return
    _ask(atoms[top].kind in _AT_AN_END, "an atom of this kind has no end")
    rebuilding: list[_Rebuilding] = [(top, iter(_atoms_in(atoms[top].of)), {})]
    while rebuilding:
        atom, parts, given = rebuilding[-1]
        part = next(parts, None)
        if part is not None:
            _spend(_TERM)
            if part in put:
                given[part] = put[part]
            elif part not in holding:
                given[part] = _atom(part)
            else:
                _ask(atoms[part].kind in _AT_AN_END, "an atom of this kind has no end")
                rebuilding.append((part, iter(_atoms_in(atoms[part].of)), {}))
            continue
        rebuilding.pop()
        found = _at_an_end(atoms, atoms[atom], _put_atoms(atoms[atom].of, given, keep=True))
        put[atom] = found
        kept.add(_weight(found))
        if rebuilding:
            rebuilding[-1][2][atom] = found


def _at_an_end(atoms: Sequence[Atom], one: Atom, of: Polynomial) -> Polynomial:
    """An atom of a kind of `_AT_AN_END` made of `of`, the formula that it is made of at the end:
    its exact value, or the atom of the list of that kind made of that, or a wave by its laws."""
    exact = _exact_angle_wave(atoms, one.kind, of) if one.kind in ("sin", "cos") else None
    if exact is not None:
        return _number(exact)
    if one.kind == "inverse" and len(of) == 1 and () in of:
        _ask(of[()] != 0, "one over zero has no value at an end")
        return _number(_divide_numbers(1, of[()]))
    if one.kind == "root" and (square := _exact_square_root(of)) is not None:
        return _number(square)
    if one.kind == "root" and not of:
        return _number(0)
    if one.kind in ("atan", "erf_integral") and not of:
        return {}
    if (one.kind == "gamma" and of in (_number(1), _number(2))) or (one.kind == "exp" and not of):
        return _number(1)
    if one.kind == "log" and of == _number(1):
        return _number(0)
    same = _first_of(atoms, one.kind, of)
    if same is None and one.kind in ("sin", "cos"):
        return _settle_waves(atoms, _wave_by_laws(atoms, one.kind, of, most=_MOST_TIMES))
    _ask(same is not None, "an atom at an end is not in the list of atoms")
    assert same is not None
    return _atom(same)


_Waves = tuple[Polynomial | None, Polynomial | None]
"""The sine and the cosine of one angle. One that is `None` is not in the list of atoms."""


_MOST_TIMES = 1_000
"""The most times an angle of the list that `_at` makes the wave of an angle at an end from. Each
time is one more use of the addition law, and the waves grow with each: a sine at 10^9 times an
angle would take 10^9 of them. The proofs of the library and the examples make no wave at an end
by these laws (ADR 129), and the prover gives a wave of more than ten times an angle an atom of
its own."""


_TOO_MANY_TIMES = (
    f"a wave at an end is more than {_MOST_TIMES:,} times an angle of the list of atoms: give "
    "the wave an atom of its own"
)


def _wave_by_laws(
    atoms: Sequence[Atom],
    kind: str,
    angle: Polynomial,
    *,
    budget: int | None = None,
    most: int | None = None,
) -> Polynomial:
    """The sine or cosine of an angle that has no atom of its own, from waves that are in the list.

    The angle is a sum of terms, each a number times a product of atoms, and three laws are used.
    The opposite angle turns the sine and keeps the cosine. The sum of two angles has the sine
    `sin a cos b + cos a sin b` and the cosine `cos a cos b - sin a sin b`. A whole multiple of an
    angle is that angle added up. Each holds for every angle, so the wave that is made is the wave
    of this angle, whichever way the prover wrote it. If the prover wrote it another way, the two
    differ as formulas only by the circle, which `same` settles.

    Every wave that a law needs has to be an atom in the list, or to have an exact value. With
    `budget`, an angle has at most that many terms, and only waves of at most that many times an
    angle of the list are made; with `most`, a wave of more than that many times one is refused.
    """
    missing = "an atom at an end is not in the list of atoms"
    # A term with zero in front adds nothing, and is no multiple of any angle.
    angle = {monomial: share for monomial, share in angle.items() if share}
    _ask(budget is None or len(angle) <= budget, "too many terms in a wave expansion")
    terms = [
        _waves_of_term(atoms, monomial, share, max_multiple=budget, most=most)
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


def _waves_added(
    one: tuple[Polynomial, Polynomial], other: tuple[Polynomial, Polynomial]
) -> tuple[Polynomial, Polynomial]:
    """The sine and cosine of the sum of two angles, from those of each: the addition law."""
    return (
        _add(_times(one[0], other[1]), _times(one[1], other[0])),
        _add(_times(one[1], other[1]), _times(one[0], other[0]), -1),
    )


def _waves_of_term(
    atoms: Sequence[Atom],
    monomial: Monomial,
    share: Fraction,
    *,
    max_multiple: int | None = None,
    most: int | None = None,
) -> _Waves:
    """The sine and cosine of one term of an angle: `share` times a product of atoms.

    It is exact where the term is a known angle. Otherwise it is made from the two waves of a part
    of the term: an angle in the list that the term is a whole number of times, with either sign.
    Of several such parts, the one that takes the fewest steps is used, and the term itself first.
    The pass over the atoms for those parts is spent first, 10 for each atom, and so is each
    quotient of two numbers, as each addition of the laws is spent by its products and sums.
    """
    term = {monomial: share}
    exact = _exact_angle_wave(atoms, "sin", term), _exact_angle_wave(atoms, "cos", term)
    if exact[0] is not None and exact[1] is not None:
        return _number(exact[0]), _number(exact[1])
    parts: dict[Fraction, dict[str, int]] = {}
    _spend(_TERM * len(atoms))
    for number, one in enumerate(atoms):
        if (
            one.kind in ("sin", "cos")
            and len(one.of) == 1
            and monomial in one.of
            and one.of[monomial]
        ):
            times = _divide_numbers(share, one.of[monomial])
            if (
                times.denominator == 1
                and times
                and (max_multiple is None or abs(times) <= max_multiple)
            ):
                parts.setdefault(times, {}).setdefault(one.kind, number)
    if not parts:
        return None, None
    times = min(parts, key=lambda times: (abs(times), times < 0))
    _ask(most is None or abs(times) <= most, _TOO_MANY_TIMES)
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


def _has_derivative_jet(atoms: Sequence[Atom], *formulas: Polynomial) -> bool:
    return any(
        jet is not None and any(jet.index)
        for jet in (atoms[n].jet for n in _reachable(atoms, *formulas))
    )
