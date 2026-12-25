"""What every rule shares: a proof run, the bounds that unknowns may take, and what a witness shows.

`_run` starts a proof of a statement, `_allow` and `_shows` take what it may use and ask what it
must show. `_check_witness` and its helpers ask that the given values and witnesses of a statement
sit inside its declared bounds, with exact enclosures of pi, waves, and roots, each made of at most
`intervals._MOST_BITS` bits a part (ADR 128). Each operation on two exact numbers, and each claim
that `_allow` compares with another, is charged to the current budget before it is done (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Container, Iterable, Sequence
from fractions import Fraction
from math import factorial, isqrt

from .atoms import Atom, _atoms_in
from .core import Claim, Interval, Json, Polynomial, _ask
from .formulas import _exact_square_root, _exact_wave, _reachable
from .intervals import (
    _exp_point,
    _interval_of,
    _rational_log_bounds,
    _times_interval,
    _witness_pi,
)
from .placed import _total_integral
from .statements import Statement
from .steps import Run
from .work import _TERM, _current, _number_work, _one_term_power_work, _spend


def _in_declared_bounds(atom: Atom, value: Fraction) -> bool:
    return (
        (atom.above is None or atom.above < value)
        and (atom.below is None or value < atom.below)
        and (atom.range is None or atom.range[0] <= value <= atom.range[1])
    )


def _check_witness(
    atoms: Sequence[Atom],
    claims: Sequence[Claim],
    witness: dict[int, Fraction],
    moving: Container[int] = (),
) -> None:
    """Check an exact rational assignment against every given claim.

    Each claim, and each atom that it reaches, is worked out at the witness with exact intervals.
    A power has no cap of its own here, as a claim may say `x^100 >= 0`. It is asked by its size
    before it is made, and every other number once it is made, so that `x^100000000` at 3 is
    refused at once, and twenty atoms, each one over 1 plus the square of the one before, in a
    fraction of a second (ADR 128).
    """
    reachable = _reachable(atoms, *(of for _, of in claims))
    _ask(
        set(witness)
        == {atom for atom in reachable if atoms[atom].kind in ("unknown", "whole", "jet")},
        "the witness gives a value for every unknown in the givens, and no others",
    )
    for atom, value in witness.items():
        name = atoms[atom]
        _ask(
            atom in moving or name.above is None or value > name.above,
            "the witness is at or below the declared bound",
        )
        _ask(
            atom in moving or _in_declared_bounds(name, value),
            "the witness is outside a declared bound",
        )
        _ask(name.kind != "whole" or value.denominator == 1, "the witness must give a whole number")
    values = {atom: (value, value) for atom, value in witness.items()}

    def evaluate(formula: Polynomial) -> Interval:
        return _interval_of(formula, values, most_power=None)

    jets: dict[tuple[str, tuple[Fraction, ...], tuple[int, ...]], Fraction] = {}
    for atom in sorted(reachable):
        one = atoms[atom]
        if one.jet is not None:
            point = tuple(evaluate(argument) for argument in one.members)
            _ask(all(low == high for low, high in point), "a witness needs an exact jet point")
            key = (one.name, tuple(low for low, _ in point), one.jet.index)
            value = witness[atom]
            _ask(jets.setdefault(key, value) == value, "a witness disagrees at the same jet point")
        if atom in values:
            continue
        if one.kind == "integral" and _total_integral(one):
            values[atom] = evaluate(one.value)
            continue
        if one.kind == "pi":
            values[atom] = _witness_pi()
            continue
        if one.kind == "whole_turn":
            # A unit circle lies between the inscribed hexagon and circumscribed square.
            # Their perimeters give 6 < 2 pi < 8.
            values[atom] = _times_interval((Fraction(6), Fraction(8)), evaluate(one.of))
            continue
        if one.kind == "least":
            members = [evaluate(member) for member in one.members]
            # Two comparisons for each member after the first.
            _spend(sum(2 * _number_work(low, high) for low, high in members))
            values[atom] = (min(low for low, _ in members), min(high for _, high in members))
            continue
        _ask(
            one.kind in ("inverse", "root", "floor", "sin", "cos", "exp", "log"),
            "the checker cannot evaluate an atom in this witness exactly",
        )
        low, high = evaluate(one.of)
        # An exact point, one number twice, as `intervals` keeps it: each end is worked out once.
        exact = low is high
        if one.kind == "inverse":
            _ask(high < 0 or low > 0, "an inverse may divide by zero in a witness")
            if exact:
                _spend(_number_work(1, low))
                inverse = 1 / low
                values[atom] = (inverse, inverse)
            else:
                _spend(_number_work(1, high) + _number_work(1, low))
                values[atom] = (1 / high, 1 / low)
        elif one.kind == "root":
            _ask(low >= 0, "a root may be below zero in a witness")
            below = _witness_root(low)
            values[atom] = below if exact else (below[0], _witness_root(high)[1])
        elif one.kind == "floor":
            # The whole part of each end: its top over its bottom.
            if exact:
                _spend(_number_work(low, 1))
                whole = Fraction(low.__floor__())
                values[atom] = (whole, whole)
            else:
                _spend(_number_work(low, 1) + _number_work(high, 1))
                values[atom] = (Fraction(low.__floor__()), Fraction(high.__floor__()))
        elif one.kind == "log":
            _ask(low > 0, "a log argument may be nonpositive in a witness")
            below = _rational_log_bounds(low)
            values[atom] = below if exact else (below[0], _rational_log_bounds(high)[1])
        elif one.kind in ("sin", "cos"):
            wave = _exact_wave(atoms, atom)
            values[atom] = (wave, wave) if wave is not None else _witness_wave(one.kind, low, high)
        elif low == high == 0:
            exp_zero = Fraction(1)
            values[atom] = (exp_zero, exp_zero)
        else:
            # exp is increasing, so its ends enclose it; `_exp_point` rounds each outward.
            grid = 2**96
            below = _exp_point(low, grid)
            values[atom] = below if exact else (below[0], _exp_point(high, grid)[1])

    for kind, formula in claims:
        low, high = evaluate(formula)
        holds = {">": low > 0, ">=": low >= 0, "==": low == high == 0, "!=": low > 0 or high < 0}
        _ask(holds[kind], "the witness does not meet every given")


def _witness_wave(kind: str, low: Fraction, high: Fraction) -> Interval:
    """Enclose an interval of a wave using periodicity, Taylor's theorem and |f'| <= 1."""
    if low == high == 0:
        exact = Fraction(kind == "cos")
        return exact, exact
    _spend(4 * _number_work(low, high))
    middle = (low + high) / 2
    radius = (high - low) / 2
    if abs(middle) > 4:
        pi_low, pi_high = _witness_pi()
        # The turns of pi, and the middle and the radius less them.
        _spend(8 * _number_work(middle, pi_high) + 2 * _number_work(radius, pi_high))
        turns = round(middle / (pi_low + pi_high))
        middle -= turns * (pi_low + pi_high)
        radius += abs(turns) * (pi_high - pi_low)
    if radius >= 2:
        return Fraction(-1), Fraction(1)
    scale = 2**96
    # The middle on a grid of 2^96, and how far that moves it.
    _spend(4 * _number_work(middle, scale) + 2 * _number_work(radius, middle))
    at = Fraction(round(middle * scale), scale)
    radius += abs(at - middle)
    exponent = int(kind == "sin")
    term = at**exponent
    value = term
    for power in range(exponent + 2, exponent + 32, 2):
        # The square of `at`, a quotient, a product and a sum.
        _spend(4 * _number_work(term, at))
        term *= -(at**2) / (power * (power - 1))
        value += term
    # The Taylor remainder uses the next order, whose derivative is bounded by 1.
    order = exponent + 31
    _spend(_one_term_power_work(at, 0, order) + 6 * _number_work(value, radius))
    radius += abs(at) ** order / factorial(order)
    return max(Fraction(-1), value - radius), min(Fraction(1), value + radius)


def _witness_root(value: Fraction) -> Interval:
    """Enclose a nonnegative rational's square root with integer arithmetic."""
    exact = _exact_square_root({(): value})
    if exact is not None:
        return exact, exact
    # Scale small inputs too, so a positive root always has a positive lower endpoint.
    size = max(0, value.denominator.bit_length() - value.numerator.bit_length())
    scale = 1 << (96 + (size + 1) // 2)
    # The square of the scale, a product, a quotient, and the root of what they make, each of
    # numbers with at most twice the words of these.
    _spend(8 * _number_work(value, scale))
    low = isqrt(value.numerator * scale**2 // value.denominator)
    return Fraction(low, scale), Fraction(low + 1, scale)


def _check_open(s: Statement) -> None:
    """What an open statement says is checked as for one that is shown. Only its proof is not there.

    Its rule's checks that are not about a proof are made here: a claim about numbers is not about
    a motion, and it says something. `_read_statement` has checked the words of a method. A proof
    may take an unknown to be above its bound, and whoever builds on it then has to show the bound.
    So an open statement takes each bound that a proof of it could take (for a method, those of the
    exact numbers of the start), and whoever builds on it shows each.
    """
    if s.rule == "numbers":
        motion = (s.rates, s.fixed, s.start, s.throughout, s.goal)
        _ask(not any(motion), "what is said of numbers is not about a motion")
    _ask(bool(s.always or s.endings), "it says nothing")
    s.bounds = {
        n
        for n, atom in enumerate(s.atoms)
        if atom.kind == "unknown"
        and (atom.above is not None or atom.below is not None or atom.range is not None)
    }
    if s.rule in ("tells", "goes"):
        # A proof of a method takes only bounds of the exact numbers of the start (`_check_tells`),
        # and one of "goes" only of what is fixed: what moves, or what an ending speaks of, is not
        # above its bound for being declared so.
        s.bounds &= s.fixed


def _run(s: Statement, steps: Json, before: Sequence[Statement], phase: str = "") -> Run:
    moves = {atom for rate in s.rates.values() for atom in _atoms_in(rate)}
    run = Run(s.atoms, before, moves)
    run.induction, run.phase = (s if phase else None), phase
    run.premises = s.everywhere
    run.definitions = s.follows
    run.go(steps)
    s.bounds |= run.bounds
    return run


def _allow(run: Run, whole: Iterable[Claim], taken: Iterable[Claim] = ()) -> None:
    """Only these may have been taken for true. Those in `taken` need not have a value by then.

    Each claim that the proof took is looked for among those it may take, one by one: so each
    comparison is charged, `_TERM` and a unit for each term of the claim looked for, as two
    formulas are compared term by term.
    """
    whole, taken = list(whole), list(taken)
    # The lists, as the caller made them, and each claim of the proof looked for in them.
    if (current := _current()) is not None:
        current.spend(_TERM + 2 * (len(whole) + len(taken)) + _looked_for(run.whole, len(whole)))
    _ask(all(claim in whole for claim in run.whole), "a proof assumes what it may not")
    both = [*whole, *taken]
    if (current := _current()) is not None:
        current.spend(_looked_for(run.taken, len(both)))
    _ask(all(claim in both for claim in run.taken), "a proof assumes what it may not")


def _looked_for(claims: Sequence[Claim], among: int) -> int:
    """The work of looking for each of some claims in a list of `among`: `_TERM` and a unit for
    each term of the claim, for each one that it is compared with."""
    return sum(among * (_TERM + len(of)) for _, of in claims)


def _shows(run: Run, kind: str, goal: Polynomial, needed: Iterable[int] = ()) -> None:
    """The last fact is this claim, and these atoms have a value too."""
    found, shown = run.last()
    _ask(found == kind and run.same(shown, goal), "a proof shows something else")
    _ask({*_atoms_in(goal), *needed} <= run.exist, "a formula may have no value")
