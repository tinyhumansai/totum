"""Folding a formula into the names of its statement's words (ADR 124), for `printing._Names`.

A name stands for a formula. `_fold` writes a formula with the names that divide it, largest
first, by dividing each name's formula into it (`_divided`) and putting the names that it uses
back (`_put_names`), within a work of its own (`_Work`) as well as the statement's budget: each
operation on two numbers is spent by `work`'s charged arithmetic (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction
from heapq import heapify, heappop, heappush

from .core import Monomial, Polynomial
from .lets import (
    _PRINT_TOO_MUCH,
)
from .polynomials import _add, _atom, _product_work, _times, _weight
from .work import (
    _TERM,
    _add_numbers,
    _divide_numbers,
    _multiply_numbers,
    _pass_work,
    _spend,
    _subtract_numbers,
    _TooMuchWork,
)

_FOLD_STEPS = 16
"""How many steps more than a formula has terms a division by a name may take (`_divided`)."""


_FOLD_ROUNDS = 4
"""How many times `_fold` goes through the names at most."""


_FOLD_DEPTH = 8
"""How many times over `_fold` writes what a name is multiplied by with the names in turn."""


_WORK = 2_000_000
"""The most work that the names of one statement may take to print, counted in terms and their
factors (`_weight`): each formula that a division by a name looks through, in its terms and their
factors; each step of a division, in the terms and factors of the name and of what it takes out;
and each product in the check that a form is its formula, in pairs of terms with the factors of
both (`_product_work`). That bounds the folds and the checks of the names, and not the printing
of the formulas themselves, which is as it is without names. A file that asks for more is
refused, so that no file of names can make its words slow to print: a million and a half took
under a second where it was measured, and the statements measured for ADR 124 take at most
50,000. The same work is spent from the statement's budget too, in its own units (ADR 129), and a
statement that runs out of that here is told both, the words of this cap first (`_within`)."""


class _Work:
    """What is left of the work that the names of one statement may take to print (`_WORK`)."""

    __slots__ = ("left",)

    def __init__(self, most: int) -> None:
        """Begin with `most` products of terms."""
        self.left = most

    def spend(self, amount: int) -> None:
        """Take `amount` products of terms, or refuse the file if there is not as much left: a
        refusal for work, as any cap on the work of printing is (`work._TooMuchWork`)."""
        self.left -= amount
        if self.left < 0:
            raise _TooMuchWork(_PRINT_TOO_MUCH)


def _graded(monomial: Monomial) -> tuple[int, tuple[tuple[int, int], ...]]:
    """The place of a monomial in the order that divides: by degree, then by the first atom.

    It is an order of monomials that a product keeps (graded lexicographic, atom 0 first), so a
    division by one polynomial ends, and each of its steps lowers what is left.
    """
    return sum(power for _, power in monomial), tuple((-atom, power) for atom, power in monomial)


class _Greatest:
    """A monomial in a heap that gives the greatest first, in the order of `_graded`."""

    __slots__ = ("key", "monomial")

    def __init__(self, monomial: Monomial) -> None:
        self.key = _graded(monomial)
        self.monomial = monomial

    def __lt__(self, other: _Greatest) -> bool:
        return self.key > other.key


_Named = tuple[int, Polynomial, Monomial]
"""A name as `_fold` takes it: its number past the atoms, its formula in atoms, and the greatest
term of that formula in the order of `_graded`, which `_divided` divides by."""


def _named(number: int, formula: Polynomial) -> _Named:
    """A name as `_fold` takes it, with the greatest term of its formula found once."""
    return number, formula, max(formula, key=_graded)


def _divides(lead: Monomial, term: Monomial) -> bool:
    """Whether one monomial divides another: each atom of `lead` is in `term`, to a power as high.

    Both are sorted by atom, so one pass over `term` does.
    """
    at = 0
    for atom, power in lead:
        while at < len(term) and term[at][0] < atom:
            at += 1
        if at == len(term) or term[at][0] != atom or term[at][1] < power:
            return False
    return True


def _divided(
    a: Polynomial, by: Polynomial, lead: Monomial, work: _Work
) -> tuple[Polynomial, Polynomial] | None:
    """A quotient q and a rest r with a = q * by + r, by the division of one polynomial by another.

    `lead` is the greatest term of `by`. The greatest term of what is left is taken out with it if
    it divides it, and is kept in the rest if not. Each step takes the greatest term away and adds
    only smaller ones, so it ends. If it takes more than `_FOLD_STEPS` steps beyond the terms of
    `a`, or what is left grows past four times them, it gives `None`: a fold is then not tried.
    Looking through `a` spends its weight from `work` (`_weight`), and each step the weight of
    `by` and the factors of what it takes out, once for each term of `by`. The same is spent from
    the statement's budget, with each operation on two numbers before it is made.
    """
    work.spend(_weight(a))
    _spend(_pass_work(a))
    if not any(_divides(lead, term) for term in a):
        return {}, a  # The name's greatest term divides no term: nothing to take out.
    lead_number = by[lead]
    left = dict(a)
    heap = [_Greatest(monomial) for monomial in left]
    heapify(heap)
    quotient: Polynomial = {}
    rest: Polynomial = {}
    steps, most = 0, len(a) + _FOLD_STEPS
    while heap:
        top = heappop(heap).monomial
        number = left.pop(top, None)
        if number is None:
            continue  # A monomial that cancelled after it went into the heap.
        if not _divides(lead, top):
            rest[top] = number
            continue
        powers = dict(top)
        steps += 1
        if steps > most or len(left) > 4 * most:
            return None
        for atom, power in lead:
            powers[atom] -= power
        over = tuple(sorted((atom, power) for atom, power in powers.items() if power))
        work.spend(_weight(by) + len(by) * len(over))
        _spend(_TERM * len(by))
        share = _divide_numbers(number, lead_number)
        quotient[over] = _add_numbers(quotient.get(over, Fraction(0)), share)
        for monomial, of in by.items():
            if monomial == lead:
                continue
            product = dict(over)
            for atom, power in monomial:
                product[atom] = product.get(atom, 0) + power
            key = tuple(sorted(product.items()))
            value = _subtract_numbers(left.get(key, Fraction(0)), _multiply_numbers(share, of))
            if key not in left:
                heappush(heap, _Greatest(key))
            if value:
                left[key] = value
            else:
                del left[key]
    return {m: n for m, n in quotient.items() if n}, rest


def _size(a: Polynomial) -> int:
    """How long a formula prints, roughly: a word for each number and each factor of each term."""
    return sum(1 + len(monomial) for monomial in a)


def _fold(
    a: Polynomial,
    names: Sequence[_Named],
    work: _Work,
    known: dict[frozenset[tuple[Monomial, Fraction]], Polynomial] | None = None,
    depth: int = 0,
) -> Polynomial:
    """A formula written with names: each a number past the atoms, with its formula in atoms.

    The names are tried in their order (`_Names` gives them from the one of the most terms to the
    one of the fewest, and of those with as many, from the last to the first). For each, the
    formula as it is so far is divided by the name's formula (`_divided`), what the name is
    multiplied by is written with the names in turn, at most `_FOLD_DEPTH` times over, and the
    name is put in if that makes the formula print shorter (`_size`). That is done again, at most
    `_FOLD_ROUNDS` times, while it shortens. So `(x**2 + 1)**2 - 1` with `q` for `x**2 + 1` is
    `q**2 - 1`. The result is the same polynomial when each name is put back for its formula:
    `_Names.shown` asks that. So it says what `a` says, and depends on nothing but `a` and the
    names: not on the proof, nor on how the program wrote it.
    """
    _spend(_pass_work(a))
    known = {} if known is None else known
    key = frozenset(a.items())
    if key in known:
        return known[key]
    shown = a
    for _ in range(_FOLD_ROUNDS):
        before = shown
        for number, formula, lead in names:
            found = _divided(shown, formula, lead, work)
            if found is None or not found[0]:
                continue
            quotient, rest = found
            if depth < _FOLD_DEPTH:
                quotient = _fold(quotient, names, work, known, depth + 1)
            folded = _add(rest, _times(quotient, _atom(number)))
            if _size(folded) < _size(shown):
                shown = folded
        if shown == before:
            break
    known[key] = shown
    return shown


def _put_names(a: Polynomial, back: dict[int, Polynomial], work: _Work) -> Polynomial:
    """A formula with each name put back for its formula, in `back`, and each atom as it is.

    Only the names are multiplied out, each product spending its work from `work`, in pairs of
    terms with their factors (`_product_work`), so an atom to a large power costs nothing more
    here than it does in the formula. Each sum of two numbers is spent before it is made.
    """
    total: Polynomial = {}
    for monomial, number in a.items():
        part: Polynomial = {tuple(pair for pair in monomial if pair[0] not in back): number}
        for index, power in monomial:
            for _ in range(power if index in back else 0):
                work.spend(_product_work(part, back[index]))
                part = _times(part, back[index])
        for term, of in part.items():
            total[term] = _add_numbers(total.get(term, Fraction(0)), of)
    return {term: of for term, of in total.items() if of}


def _lone_atom(a: Polynomial) -> int | None:
    """The atom that a formula is, if it is one atom alone, to the power 1, times 1."""
    if len(a) == 1:
        [(monomial, number)] = a.items()
        if number == 1 and len(monomial) == 1 and monomial[0][1] == 1:
            return monomial[0][0]
    return None
