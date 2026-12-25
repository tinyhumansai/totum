"""How much work a check may do, counted before it is done, and how much it may keep (ADR 129).

A *unit* of work is about 0.1 µs of CPython. The primitives that do the work charge it, before they
do it: a product of two polynomials, a sum, a power, a pass over one, an operation on two exact
numbers. So every caller of a primitive is bounded, whatever rule it serves, and so is a rule that
is added later. The charges of polynomials are worked out here (`_times_work`, `_add_work`,
`_pass_work`, `_one_term_power_work`), and so are those of an operation on two numbers
(`_number_work`, with `_add_numbers` and the others for a module that works out numbers itself).

**One budget for each statement.** A statement may spend `_BASE` units, and `_PER_BYTE` more for
each byte that it writes (`_allowance` of `_statement_bytes`). Honest proofs do little work for
each byte that they write, so a budget sized by the statement bounds a hostile file by its size,
and leaves the densest honest statement ten times what it spends. `check` opens one for each
statement and keeps it for the statement's words. With `most_work` it opens one for the whole file
too, of which each statement's budget is a part (`parent`), so that one spend takes from both.

**The budget that is spent** is the current one, in `_CURRENT`, a `ContextVar`: each thread and
each task has its own, and there is no default budget that they would share. With no budget
current, a private function of the checker spends nothing, as before, and a public one (`bounded`)
takes a fresh allowance of its own for the call. A budget opened while another is current is a part
of it, so a check inside a check adds no allowance. The prover calls functions of the checker as it
searches, and marks those calls `unbounded()`: there nothing is spent and no public call takes an
allowance of its own, but a budget opened inside, as `check` opens one for each statement, is real.

**What a statement keeps.** No polynomial may weigh more than `_MOST_HELD` (`polynomials._weight`:
one for each term and one for each of its factors) while it is made, and what a statement keeps
(the facts of its runs, the polynomials of its memos: `_keeping`) may not weigh more than that
together with the polynomial being made. So memory is bounded for each statement, as time is. A
refused statement keeps none of it: the session keeps why it was refused without the frames of its
check (`driver._without_frames`), so statements refused one after another do not hold it together.

A refusal for work or for size is a `_TooMuchWork`, which is a `Refused`: nothing turns it into a
value, a skip, or a fallback. A cap that counts in its own units, such as ADR 125's products of
derivatives in the start, is a `_Budget` of its own, and `_within` names it first when the
statement's budget runs out inside it.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import json
import re
from collections.abc import Callable, Iterator, Sequence
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from fractions import Fraction
from functools import wraps
from typing import TYPE_CHECKING, Any, Concatenate, NoReturn, overload

from .core import Json, Monomial, Polynomial, Refused

if TYPE_CHECKING:
    # Only for what a budget's index is of: `atoms` imports this module, to charge its walks.
    from .atoms import Atom

_BASE = 5_000_000
"""A: the units that any statement may spend, whatever its size, and any public call that is made
with no budget current. Honest statements spend from a few hundred units to 36 million, the most in
40,766 bytes (ADR 129)."""


_PER_BYTE = 10_000
"""k: the units that a statement may spend for each byte that it writes (`_statement_bytes`). The
densest honest statement spends about 1,000 for each of its bytes (ADR 129)."""


_TERM = 10
"""The units of each term of a polynomial in a charge, and of each call and each operation: the
work around the arithmetic, which takes about a microsecond whatever the numbers are."""


_MOST_HELD = 4_500_000
"""The most weight, one for each term and one for each factor of it (`polynomials._weight`), that a
polynomial may reach while it is made, and that what a statement keeps may have with it. The most
that an honest product holds is 414,324, before its zeros are dropped, and the most that an honest
proof keeps is 976 in facts and 1,022 in memos (ADR 129)."""


_CITATION_BYTES = 6
"""How many bytes a number that names another statement counts for in `_statement_bytes`, whatever
its digits: so the size of a statement does not change when the statements of its file are numbered
again, as `totum` numbers them to check one theorem alone."""


_TOO_MUCH = (
    f"the statement asks for more work than its size allows: {_BASE:,} and {_PER_BYTE:,} for "
    "each byte of it; write its proof in more, smaller steps"
)


_LAW_TOO_MUCH = (
    f"the law asks for more work than its size allows: {_BASE:,} and {_PER_BYTE:,} for each byte "
    "of it; write its proof in more, smaller steps"
)


_CALL_TOO_MUCH = f"the call asks for more work than one call of the checker allows: {_BASE:,}"


_DATA_TOO_MUCH = (
    f"the certificate asks for more work than its size allows: {_BASE:,} and {_PER_BYTE:,} for "
    "each byte of it"
)


_TOO_LARGE = f"a formula would have more than {_MOST_HELD:,} terms and factors"


_KEPT_TOO_LARGE = f"a proof keeps more than {_MOST_HELD:,} terms and factors"


def _file_too_much(most: int) -> str:
    """The words of a refusal of a file that asks for more than `most` units in all."""
    return f"the file asks for more work than this check allows ({most:,})"


class _TooMuchWork(Refused):
    """A refusal for work or for size: a budget that runs out, or a cap on what a check makes or
    keeps. It is a `Refused`, and is caught only where any refusal is, so it never becomes a value.
    The prover refuses to write what the checker refuses for it (`driver._Session`)."""


class _Budget:
    """An allowance of work: what is left of it, what to say past it, and what it is a part of.

    `spend` takes work from it and from each budget that it is a part of (`parent`), and refuses,
    with the words of the innermost that runs out, once any of them has less than nothing left. The
    units are those of whoever spends: a statement's budget counts the units of this module, and a
    cap of its own, as ADR 125's products of derivatives in the start, counts in its own.

    It may also hold an index of a statement's atoms, by kind and what each is made of (ADR 125), so
    that `formulas._change` finds the other wave of an angle, and one over a root, a log, or what
    atan, erf and Gamma need, without a pass over the whole list for each of them. The index is of
    the tuple of atoms that it is given, which nothing can change in place, and it is read only for
    that tuple (`formulas._first_atom`): for any other list, even the one the tuple was made from, a
    pass finds the atom, so the index is never read for atoms that are not the ones it was made of.

    `kept` is the weight that is kept against it (`_keeping`), and `inner` the words of the caps
    that are open inside it (`_within`), the innermost last.

    A budget for a statement or a law (`_budget_for`) begins with `_BASE` and adds `_PER_BYTE` for
    each byte of it the first time that more is asked of it, or what is left of it, its allowance
    or its room is read: most statements spend far less than `_BASE`, and measuring each one cost
    the checker as much as a twentieth of its time. The data that it measures is that of the file,
    which nothing changes as it is checked, so the size is the one that it had at the start.
    """

    __slots__ = (
        "_allowance",
        "_left",
        "_sized",
        "atoms",
        "first",
        "inner",
        "kept",
        "parent",
        "why",
    )

    def __init__(
        self,
        left: int,
        why: str,
        atoms: Sequence[Atom] | None = None,
        *,
        parent: _Budget | None = None,
    ) -> None:
        """Begin with `left` units, to refuse with `why` past them, as a part of `parent`."""
        self._allowance = self._left = left
        self._sized: tuple[Json] | None = None
        """The data whose bytes are still to be added to this budget, `_PER_BYTE` each, or
        `None` once they have been, or if there are none (`_budget_for`)."""
        self.why = why
        self.parent = parent
        self.atoms: tuple[Atom, ...] | None = None if atoms is None else tuple(atoms)
        self.first: dict[tuple[str, frozenset[tuple[Monomial, Fraction]]], int] = {}
        for number, one in enumerate(self.atoms or ()):
            self.first.setdefault((one.kind, frozenset(one.of.items())), number)
        self.kept = 0
        self.inner: list[str] = []

    @property
    def left(self) -> int:
        """What is left to spend here."""
        self._size()
        return self._left

    @left.setter
    def left(self, left: int) -> None:
        self._size()
        self._left = left

    @property
    def allowance(self) -> int:
        """What this budget may spend in all."""
        self._size()
        return self._allowance

    @allowance.setter
    def allowance(self, allowance: int) -> None:
        self._size()
        self._allowance = allowance

    def _size(self) -> None:
        """Add `_PER_BYTE` for each byte of the data that this budget is for, if that is still to
        be done."""
        if self._sized is not None:
            (data,) = self._sized
            self._sized = None
            more = _PER_BYTE * _statement_bytes(data)
            self._allowance += more
            self._left += more

    def spend(self, work: int) -> None:
        """Take this much work from what is left here and in every budget that this is a part of,
        and refuse if any of them then has less than nothing: with the words of the innermost."""
        if self.parent is None:
            self._left -= work
            if self._left < 0:
                self._size()
                if self._left < 0:
                    raise _TooMuchWork(self._said(self.why))
            return
        out: _Budget | None = None
        budget: _Budget | None = self
        while budget is not None:
            budget._left -= work
            if out is None and budget._left < 0:
                budget._size()
                if budget._left < 0:
                    out = budget
            budget = budget.parent
        if out is not None:
            raise _TooMuchWork(self._said(out.why))

    def room(self) -> int:
        """The most that may still be spent here before some budget refuses."""
        most = self.left
        budget = self.parent
        while budget is not None:
            most = min(most, budget.left)
            budget = budget.parent
        return most

    def _surely(self) -> int:
        """At most `room`, without measuring a statement whose size has not been needed yet: what
        may be spent before some budget must be measured or refuses. Who spends against it spends
        what they have gathered once they pass it, and asks it again (`polynomials._times`)."""
        most = self._left
        budget = self.parent
        while budget is not None:
            most = min(most, budget._left)
            budget = budget.parent
        return most

    def spent(self) -> int:
        """How much has been spent here."""
        return self._allowance - self._left

    def measured(self) -> None:
        """Add the bytes of what this budget is for now, so that it no longer holds that data, as
        the prover does with the copy that it checks of each statement (`Book`)."""
        self._size()

    def held(self) -> int:
        """The weight that is kept against this budget and every budget that it is a part of."""
        total = 0
        budget: _Budget | None = self
        while budget is not None:
            total += budget.kept
            budget = budget.parent
        return total

    def keep(self, weight: int) -> None:
        """Keep this much more weight against this budget, or refuse if too much is then kept."""
        self.kept += weight
        if self.held() > _MOST_HELD:
            raise _TooMuchWork(self._said(_KEPT_TOO_LARGE))

    def making(self) -> int:
        """The most that a polynomial being made may weigh now, with what is kept."""
        if self.parent is None:
            return _MOST_HELD - self.kept
        return _MOST_HELD - self.held()

    def too_large(self, made: int) -> NoReturn:
        """Refuse a polynomial that would weigh `made`, past what `making` allows: in the words of a
        formula if it is too large by itself or weighs at least what is kept, and else in those of
        what is kept. As it is refused once it passes what `making` allows, it is below the cap
        whenever anything is kept, so the cap alone would always blame what is kept."""
        held = self.held()
        raise _TooMuchWork(
            self._said(_TOO_LARGE if made > _MOST_HELD or made >= held else _KEPT_TOO_LARGE)
        )

    def _said(self, why: str) -> str:
        """The words of a refusal here: those of the cap that is open inside first, if one is."""
        return f"{self.inner[-1]}; {why}" if self.inner else why


class _Unbounded:
    """What `unbounded()` makes current: no budget, and no allowance for a public call."""

    __slots__ = ()


_UNBOUNDED = _Unbounded()


_CURRENT: ContextVar[_Budget | _Unbounded | None] = ContextVar("_CURRENT", default=None)
"""The budget that work is spent from: none (`None`), a `_Budget`, or `_UNBOUNDED`. Its default is
no budget, so no thread or task spends from one that it did not open."""


def _current() -> _Budget | None:
    """The budget that work is spent from now, if there is one."""
    budget = _CURRENT.get()
    return budget if isinstance(budget, _Budget) else None


def _spend(work: int) -> None:
    """Spend this much work from the current budget, if there is one, or refuse."""
    budget = _CURRENT.get()
    if isinstance(budget, _Budget):
        budget.spend(work)


class _opened:
    """Spend from `budget` while this lasts. A class, not a generator, as it is opened for each
    statement twice: to check it and to print it."""

    __slots__ = ("budget", "token")

    def __init__(self, budget: _Budget) -> None:
        """Ready to make `budget` the current one."""
        self.budget = budget

    def __enter__(self) -> _Budget:
        """Make the budget current, and give it."""
        self.token = _CURRENT.set(self.budget)
        return self.budget

    def __exit__(self, *_: object) -> None:
        """Make current again what was before."""
        _CURRENT.reset(self.token)


def _allowance(size: int) -> int:
    """What a statement, a law, or the data of a certificate of `size` bytes may spend."""
    return _BASE + _PER_BYTE * size


def _budget_for(data: Json, why: str = _TOO_MUCH) -> _Budget:
    """A budget for one statement or one law, sized by its bytes, as a part of the current one:
    measured once more than `_BASE` is asked of it, or what is left of it is read (`_Budget`)."""
    budget = _Budget(_BASE, why, parent=_current())
    budget._sized = (data,)
    return budget


@contextmanager
def unbounded() -> Iterator[None]:
    """Spend nothing, and give no public call an allowance of its own, while this lasts.

    The prover marks its own calls of the checker so (`checking.checker.check`, `Book`, the
    playground's driver): it catches refusals as it searches, and a budget would make its proofs
    weaker as a session goes on. A budget opened inside, as `check` opens one for each statement,
    is real. It is also a decorator: `@unbounded()`.
    """
    token = _CURRENT.set(_UNBOUNDED)
    try:
        yield
    finally:
        _CURRENT.reset(token)


def bounded[**P, R](function: Callable[P, R]) -> Callable[P, R]:
    """A public function or method of the checker: called with no budget current, each call takes a
    fresh allowance of `_BASE` of its own, so that a caller who opens none is bounded all the same.
    Called with a budget current, it spends from that one, and inside `unbounded()` from none."""

    @wraps(function)
    def call(*args: P.args, **kwargs: P.kwargs) -> R:
        if _CURRENT.get() is not None:
            return function(*args, **kwargs)
        with _opened(_Budget(_BASE, _CALL_TOO_MUCH)):
            return function(*args, **kwargs)

    return call


def bounded_by_size[**P, R](
    function: Callable[Concatenate[Json, P], R],
) -> Callable[Concatenate[Json, P], R]:
    """`bounded`, with an allowance sized by the data that the call is given first, as a statement's
    is sized: `_BASE`, and `_PER_BYTE` for each byte of it as JSON (`_bytes`). The public functions
    that check a certificate are so, as a large honest certificate takes more work."""

    @wraps(function)
    def call(data: Json, /, *args: P.args, **kwargs: P.kwargs) -> R:
        if _CURRENT.get() is not None:
            return function(data, *args, **kwargs)
        with _opened(_Budget(_allowance(_bytes(data)), _DATA_TOO_MUCH)):
            return function(data, *args, **kwargs)

    return call


@contextmanager
def _within(words: str) -> Iterator[None]:
    """Name a cap of its own while this lasts: a refusal of the current budget, for work or for
    size, says `words` first and then its own, as "derivatives in the start too large to check;
    the statement asks for more work than its size allows". The cap itself refuses with its own
    words."""
    budget = _current()
    if budget is None:
        yield
        return
    budget.inner.append(words)
    try:
        yield
    finally:
        budget.inner.pop()


class _Kept:
    """Polynomials that a check keeps for a while, as the facts of a run or the entries of a memo,
    by their weight, which counts against the budget that was current when this began."""

    __slots__ = ("budget", "weight")

    def __init__(self) -> None:
        """Keep nothing yet."""
        self.budget = _current()
        self.weight = 0

    def add(self, weight: int) -> None:
        """Keep this much more weight, or refuse if the statement then keeps too much."""
        self.weight += weight
        if self.budget is not None:
            self.budget.keep(weight)

    def drop(self, weight: int) -> None:
        """Keep this much less weight."""
        self.weight -= weight
        if self.budget is not None:
            self.budget.kept -= weight


@contextmanager
def _keeping() -> Iterator[_Kept]:
    """Count what is kept while this lasts, and none of it after."""
    kept = _Kept()
    try:
        yield kept
    finally:
        kept.drop(kept.weight)


@dataclass(frozen=True)
class Spent:
    """The work that one statement or law of a file spent, and what it was allowed."""

    kind: str
    """"statement" or "law"."""
    number: int
    """Its place among the statements or the laws of its file, from 0."""
    units: int
    """What it spent. If it was refused for work, this is past `allowance` by the refused charge."""
    allowance: int
    """What it was allowed: `_BASE`, and `_PER_BYTE` for each of its bytes."""


_RECORDED: ContextVar[list[Spent] | None] = ContextVar("_RECORDED", default=None)


@contextmanager
def recording() -> Iterator[list[Spent]]:
    """The list of what each statement and law that is checked while this lasts spent, in the order
    in which each was done with. Nothing is checked again for it. A recording inside another, as
    `totum --proofs` opens one for its check, gives the other its rows too, in their place, when it
    ends."""
    found: list[Spent] = []
    outer = _RECORDED.get()
    token = _RECORDED.set(found)
    try:
        yield found
    finally:
        _RECORDED.reset(token)
        if outer is not None:
            outer.extend(found)


def _record(kind: str, number: int, budget: _Budget) -> None:
    """Note what a statement or a law spent, if what is spent is being recorded."""
    found = _RECORDED.get()
    if found is not None:
        found.append(Spent(kind, number, budget.spent(), budget.allowance))


# --- The units of the primitives. ----------------------------------------------------------------


def _words(number: Fraction | int) -> int:
    """How many words of 64 bits a number takes: its top and its bottom together, and one more."""
    if type(number) is int:
        return 1 + (number.bit_length() + 1) // 64
    return 1 + (number.numerator.bit_length() + number.denominator.bit_length()) // 64


def _terms_work(a: Polynomial) -> int:
    """w: the work of the terms of a polynomial: `_TERM` for each, and one for each factor."""
    return _TERM * len(a) + sum(map(len, a))


def _numbers_words(a: Polynomial) -> int:
    """L: the words of all the numbers of a polynomial."""
    total = 0
    for number in a.values():
        total += 1 + (number.numerator.bit_length() + number.denominator.bit_length()) // 64
    return total


def _pass_work(a: Polynomial) -> int:
    """The work of one pass over a polynomial, as `polynomials._by_power` makes: `_TERM` and w."""
    return _TERM + _terms_work(a)


def _times_work(a: Polynomial, b: Polynomial) -> int:
    """The work of a product but for its merges: `_TERM`, each term of each with all the terms of
    the other and their factors, and each number of each times each of the other, in words."""
    return (
        _TERM
        + len(a) * _terms_work(b)
        + len(b) * _terms_work(a)
        + _numbers_words(a) * _numbers_words(b)
    )


def _add_work(a: Polynomial, b: Polynomial, scale: Fraction | int = 1) -> int:
    """The work of a + scale * b: `_TERM`, the terms of both, each number of b put in or merged
    with the one of a that it meets (words times words), and, past one word, `scale` times each."""
    merges = sum(
        _words(number) * (_words(a[monomial]) if monomial in a else 1)
        for monomial, number in b.items()
    )
    scaled = _words(scale)
    times = scaled * _numbers_words(b) if scaled > 1 else 0
    return _TERM + _terms_work(a) + _terms_work(b) + merges + times


def _merge_work(x: Fraction | int, y: Fraction | int) -> int:
    """The work of merging two numbers in a sum: the words of one times the words of the other."""
    return _words(x) * _words(y)


def _power_bits(part: int, power: int) -> int:
    """How many bits a whole number to a power has at least, by ADR 98: a part of k bits is at
    least 2^(k - 1), so its power p has at least p (k - 1) + 1 bits."""
    bits = abs(part).bit_length()
    return power * (bits - 1) + 1 if bits else 1


def _one_term_power_work(number: Fraction, size: int, power: int) -> int:
    """The work of a polynomial of one term of `size` factors to a power, made at once: `_TERM`, its
    term, and the square of the words of its number to the power, by ADR 98's estimate before the
    power is made."""
    top = _power_bits(number.numerator, power)
    words = 1 + (top + _power_bits(number.denominator, power)) // 64
    return 2 * _TERM + size + words * words


def _number_work(x: Fraction | int, y: Fraction | int) -> int:
    """The work of an operation on two exact numbers: `_TERM`, and the words of one times those of
    the other, as `Fraction`'s gcd makes a sum of two numbers as much work as their product."""
    return _TERM + _words(x) * _words(y)


@overload
def _add_numbers(x: int, y: int) -> int: ...
@overload
def _add_numbers(x: Fraction, y: Fraction | int) -> Fraction: ...
@overload
def _add_numbers(x: int, y: Fraction) -> Fraction: ...
def _add_numbers(x: Fraction | int, y: Fraction | int) -> Fraction | int:
    """x + y, once its work is spent: whole numbers give a whole number, and any fraction a
    fraction."""
    _spend(_number_work(x, y))
    return x + y


@overload
def _subtract_numbers(x: int, y: int) -> int: ...
@overload
def _subtract_numbers(x: Fraction, y: Fraction | int) -> Fraction: ...
@overload
def _subtract_numbers(x: int, y: Fraction) -> Fraction: ...
def _subtract_numbers(x: Fraction | int, y: Fraction | int) -> Fraction | int:
    """x - y, once its work is spent: whole numbers give a whole number, and any fraction a
    fraction."""
    _spend(_number_work(x, y))
    return x - y


@overload
def _multiply_numbers(x: int, y: int) -> int: ...
@overload
def _multiply_numbers(x: Fraction, y: Fraction | int) -> Fraction: ...
@overload
def _multiply_numbers(x: int, y: Fraction) -> Fraction: ...
def _multiply_numbers(x: Fraction | int, y: Fraction | int) -> Fraction | int:
    """x * y, once its work is spent: whole numbers give a whole number, and any fraction a
    fraction."""
    _spend(_number_work(x, y))
    return x * y


def _divide_numbers(x: Fraction | int, y: Fraction | int) -> Fraction:
    """x / y, once its work is spent."""
    _spend(_number_work(x, y))
    return Fraction(x) / y


# --- The size of what is checked. ----------------------------------------------------------------


class _Spooled:
    """A part of a statement kept outside memory, as the steps of a motion spooled to disk, which
    knows how many bytes its JSON takes (`size`), counted as `_part_bytes` counts them: so a
    statement has one size whether its steps are spooled or not."""

    size: int


_STEPS_THAT_CITE = {"use": (1,), "kept": (1,), "ends": (3, 6), "at_end": (3,)}
"""Steps that name another statement by its number, and where: `["use", n, ...]`, `["kept", n,
...]`, `["ends", d, at, first, names, given, goes, ...]` and `["at_end", d, at, first, ...]`."""


_FIELDS_THAT_CITE = frozenset(("statement", "theorem"))
"""Fields that name another statement by its number, wherever they are: a link of `joined`, of
`handover` and of a method, a step of a method that goes by an earlier `tells`, and the side in the
answer of `whether`; and, in a law, the theorem of a premise, by its number among the theorems."""


_LISTS_THAT_CITE = frozenset(("sides",))
"""Fields that list numbers of statements, wherever they are: the two sides of a split of `goes`."""


_OUTER_FIELDS_THAT_CITE = ("of", "back")
"""Fields of a statement itself that name another: what `refutes` refutes, and what `comes_back`
comes back by."""


_OUTER_LISTS_THAT_CITE = ("uses",)
"""Fields of a law itself whose lists each begin with the number of an earlier law."""


_CITING_TEXT = (
    ('"sides":[', ""),
    ('["use",', "]"),
    ('["kept",', "]"),
    ('"statement":', "}"),
    ('"theorem":', "}"),
    ('["ends",', ""),
    ('["at_end",', ""),
)
"""Where the compact JSON of a statement may name other statements, by the table above: a step
that cites, with the number just after its word; a field, with the number as its value; and a step
of `ends` or `at_end`, and `sides`, whose lists are read. In that text a quote just after `[`, `{`
or `,` is never part of a text, where a quote is written `\\"`, so each place that one of these is
found, as a field after `{` or `,`, is the structure that it looks like."""


_WHOLE = re.compile(r"-?[0-9]+")


_DECODER = json.JSONDecoder()


_PLAIN, _CITED, _EACH_CITED, _FIRSTS_CITED, _FIRST_CITED, _OUTER, _LEAVE = range(7)
"""How the numbers in a part of what is measured count: as written; as `_CITATION_BYTES` if it is
the number of a statement (`_CITED`), if each whole number in it is one (`_EACH_CITED`), if each
list in it begins with one (`_FIRSTS_CITED`) or if it begins with one itself (`_FIRST_CITED`).
`_OUTER` is a statement or a law itself, and `_LEAVE` marks the end of a list or an object."""


_SHORT = 10**600
"""Whole numbers below this are written with `str`, whatever the interpreter allows, as it allows
at least 640 digits."""


def _int_bytes(number: int) -> int:
    """The length of a whole number as JSON writes it, worked out without `str` for a long one,
    which the interpreter may refuse to write."""
    if -_SHORT < number < _SHORT:
        return len(str(number))
    size = abs(number)
    # This is the number of digits less one or two, or the digits themselves: the two tests decide.
    low = size.bit_length() * 1233 >> 12
    ten: int = 10**low
    return low + (size >= ten) + (size >= 10 * ten) + (number < 0)


def _text_bytes(text: str) -> int:
    """The bytes of a text as JSON writes it in UTF-8, with its quotes and escapes."""
    if text.isascii() and text.isprintable() and '"' not in text and "\\" not in text:
        return len(text) + 2
    return len(json.dumps(text, ensure_ascii=False).encode("utf-8", "surrogatepass"))


def _scalar_bytes(value: Any, cited: bool) -> int:
    """The bytes of a value that holds no other, as JSON writes it, or `_CITATION_BYTES` for the
    number of a statement. What JSON does not hold counts as `null`: it is refused where it is
    read."""
    if isinstance(value, bool):
        return 4 if value else 5
    if isinstance(value, int):
        return _CITATION_BYTES if cited else _int_bytes(int(value))
    if isinstance(value, str):
        return _text_bytes(value)
    if isinstance(value, float):
        return len(json.dumps(value))
    if isinstance(value, _Spooled):
        return value.size
    return 4


def _field_how(key: Any, how: int) -> int:
    """How the numbers of a field count, in an object whose own numbers count by `how`."""
    if key in _FIELDS_THAT_CITE:
        return _CITED
    if key in _LISTS_THAT_CITE:
        return _EACH_CITED
    if how == _OUTER and key in _OUTER_FIELDS_THAT_CITE:
        return _CITED
    if how == _OUTER and key in _OUTER_LISTS_THAT_CITE:
        return _FIRSTS_CITED
    return _PLAIN


def _walked(data: Json, how: int, cites: bool) -> int:
    """The bytes of the compact JSON of `data` in UTF-8, worked out a part at a time, with a list
    of its own rather than a call for each level, and with the numbers of statements counted as
    `_CITATION_BYTES` if `cites`. It is what `_measured` gives when `json` cannot write the data:
    for a long whole number, a value that JSON does not hold, or a list that holds itself, which
    counts as `null` where it comes again."""
    total = 0
    inside: set[int] = set()
    waiting: list[tuple[Any, int]] = [(data, how)]
    while waiting:
        value, how = waiting.pop()
        if how == _LEAVE:
            inside.discard(value)
            continue
        if not isinstance(value, dict | list | tuple):
            total += _scalar_bytes(value, how == _CITED)
            continue
        if id(value) in inside:
            total += 4
            continue
        inside.add(id(value))
        waiting.append((id(value), _LEAVE))
        total += len(value) + 1 if value else 2
        if isinstance(value, dict):
            for key, item in value.items():
                name = _text_bytes(key) if isinstance(key, str) else _scalar_bytes(key, False) + 2
                total += name + 1
                waiting.append((item, _field_how(key, how) if cites else _PLAIN))
            continue
        first = value[0] if value else None
        cited = _STEPS_THAT_CITE.get(first, ()) if cites and type(first) is str else ()
        for index, item in enumerate(value):
            if how == _FIRSTS_CITED and isinstance(item, list | tuple):
                waiting.append((item, _FIRST_CITED))
            elif how == _EACH_CITED or index in cited or (how == _FIRST_CITED and index == 0):
                waiting.append((item, _CITED))
            else:
                waiting.append((item, _PLAIN))
    return total


def _cited_in(text: str) -> int:
    """How many bytes more the numbers of statements in a compact JSON text count for, each as
    `_CITATION_BYTES`, but for the fields of a statement or a law itself. A list of `sides` that
    begins as a step does counts each of its numbers once, as `sides`."""
    more = 0
    sides: set[int] = set()
    for pattern, close in _CITING_TEXT:
        place = text.find(pattern)
        while place >= 0:
            end = place + len(pattern)
            if pattern[0] == '"' and text[place - 1 : place] not in ("{", ","):
                place = text.find(pattern, end)
                continue
            if pattern.endswith("["):
                sides.add(end - 1)
                listed, _ = _DECODER.raw_decode(text, end - 1)
                more += sum(_CITATION_BYTES - _int_bytes(n) for n in listed if type(n) is int)
            elif pattern[0] == "[" and place in sides:
                pass
            elif close:
                found = _WHOLE.match(text, end)
                if found is not None and text[found.end() : found.end() + 1] in (",", close):
                    more += _CITATION_BYTES - len(found.group())
            else:
                step, _ = _DECODER.raw_decode(text, place)
                cited = [step[n] for n in _STEPS_THAT_CITE[step[0]] if n < len(step)]
                more += sum(_CITATION_BYTES - _int_bytes(n) for n in cited if type(n) is int)
            place = text.find(pattern, end)
    return more


def _outer_cited_in(data: Json) -> int:
    """How many bytes more the numbers that the fields of a statement or a law itself name count
    for, each as `_CITATION_BYTES`."""
    if not isinstance(data, dict):
        return 0
    cited = [data.get(key) for key in _OUTER_FIELDS_THAT_CITE]
    for key in _OUTER_LISTS_THAT_CITE:
        entries = data.get(key)
        if isinstance(entries, list | tuple):
            cited += [one[0] for one in entries if isinstance(one, list | tuple) and one]
    return sum(
        _CITATION_BYTES - _int_bytes(int(number))
        for number in cited
        if isinstance(number, int) and not isinstance(number, bool)
    )


def _measured(data: Json, outer: bool, cites: bool) -> int:
    """The bytes of the compact JSON of `data` in UTF-8, with the numbers of statements counted as
    `_CITATION_BYTES` if `cites`, and the fields of a statement itself if `outer`: from the text
    that `json` writes, or from `_walked` where it cannot write it."""
    spooled: list[int] = []

    def kept_aside(value: object) -> None:
        if not isinstance(value, _Spooled):
            raise TypeError(value)
        spooled.append(value.size)

    try:
        text = json.dumps(data, separators=(",", ":"), ensure_ascii=False, default=kept_aside)
    except TypeError, ValueError, RecursionError:
        return _walked(data, _OUTER if outer else _PLAIN, cites)
    size = len(text) if text.isascii() else len(text.encode("utf-8", "surrogatepass"))
    total = size + sum(spooled) - 4 * len(spooled)
    if cites:
        total += _cited_in(text) + (_outer_cited_in(data) if outer else 0)
    return total


def _bytes(data: Json) -> int:
    """How many bytes the JSON of some data takes, written compactly (`separators=(",", ":")`) in
    UTF-8 (`ensure_ascii=False`)."""
    return _measured(data, False, False)


def _statement_bytes(data: Json) -> int:
    """b: the bytes of a statement or a law, as `_bytes` counts them, but with each number that
    names another statement or law counted as `_CITATION_BYTES`, whatever its digits, and steps
    that are spooled as the list that they stand for. It is measured once the statement is known to
    nest no deeper than a statement may (`core._ask_shallow`)."""
    return _measured(data, True, True)


def _part_bytes(data: Json) -> int:
    """The bytes of a part of a statement, such as one of its spooled steps, as `_statement_bytes`
    counts them inside the statement."""
    return _measured(data, False, True)
