"""Numbers that a motion defines: `follow`, and the steps `ends` and `at_end` (ADR 119).

`follow("flight", rates, of=[u1, h1], start=[...], clock=s, until=-y >= 0)` is a motion that
defines numbers: `flight.end(s)(u, h)` is the clock at the first moment at which `-y >= 0`, on the
motion from the start at the arguments (u, h), and `flight.end(y, by=u1)(u, h)` its derivative in
the argument u1, with that moment moving too. Such a number has a value only where the motion gets
there, crossing the level. `ends(flight, at=[u, h], first=..., goes=...)` in `using` of `show`
gives the numbers at (u, h) a value from two theorems about the motion, and the facts that the
first says there. `certificates/follows.py` checks all of it again.
"""

import threading
from collections.abc import Container, Iterator, Sequence
from contextlib import contextmanager, suppress
from dataclasses import dataclass
from fractions import Fraction
from types import CodeType

from totum.certificates.core import Refused
from totum.certificates.follows import (
    _EXTREME_KINDS,
    _EXTREME_OF,
    _EXTREME_TIMED,
    _OF_ITSELF,
    _ORDER_OF_A_MOTION,
    _an_order,
    _ask_jet_order,
    _index_name,
)
from totum.certificates.names import _LONGEST_NAME, _TOO_LONG
from totum.checking.evidence import use_theorem
from totum.errors import ChemError
from totum.prover.core.arithmetic import _Below, _Key, _multiply
from totum.prover.core.claims import Claim
from totum.prover.core.domains import _is_defined, _parts_with_a_value
from totum.prover.core.given import _listed
from totum.prover.core.placement import Help, Usable, _need
from totum.prover.core.search import _shown as _found_above
from totum.prover.core.state import _PLAIN, _Name, _names, _now
from totum.prover.core.substitution import _Formal, _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_ordinary_name,
    _key,
    _named,
    _one_over,
    _parts_of,
)
from totum.prover.motion import Shown
from totum.prover.motions.system import Motion, _rates, motion
from totum.prover.motions.tangents import _smooth
from totum.prover.polynomials import constant
from totum.prover.proofs import Ended, PolynomialProof, Proof


@dataclass(frozen=True)
class _Applied:
    """What a name of a number that a motion defines is: whose, at which arguments, which one."""

    definition: Follow
    unknown: int | None
    """None for a least or greatest over a window (`extreme`, ADR 148)."""
    arguments: tuple[Unknown, ...]
    by: int | tuple[int, ...] | None
    extreme: int | None = None
    """The place of a least or greatest among the definition's `extremes`."""


def _number_of(one: object, what: str) -> _Name:
    name = _alone(one) if isinstance(one, Unknown) else None
    if name is None or not _is_ordinary_name(name):
        raise ChemError(f"{what} is one plain unknown, not {one!r}")
    return name


def _one(value: Unknown) -> Unknown:
    return Unknown({((_number_of(value, "it").number, 1),): Fraction(1)}, {}, value.dimension)


def _same(a: Unknown, b: Unknown) -> bool:
    """Whether two formulas are the same as written: the same names, in the same polynomial."""
    return dict(a.top) == dict(b.top) and dict(a.below) == dict(b.below)


class Follow:
    """A motion that defines numbers: what its unknowns are at the moment at which it ends.

    Made by `follow`. `end(x)` is the number of an unknown, and `end(x, by=a)` its derivative in
    one argument. `motion` has the rates of the motion itself, `moving` those with the derivatives
    in the arguments, and `starts()` the claims of where it starts, to write the theorems that
    `ends` and `at_end` cite.
    """

    def __init__(
        self,
        name: str,
        rates: dict[int, Unknown],
        arguments: tuple[_Name, ...],
        start: dict[int, Unknown],
        clock: _Name,
        until: Unknown,
        timed: bool,
        tangents: tuple[tuple[int, int, int], ...],
        where: tuple[Claim, ...] = (),
        crossing: Unknown | None = None,
        names: tuple[Unknown, ...] = (),
        extremes: tuple[tuple[str, bool, Unknown], ...] = (),
        order: int = 1,
    ) -> None:
        """Keep a definition that `follow` has checked."""
        self.name, self.rates, self.arguments, self.start = name, rates, arguments, start
        self.clock, self.until, self.timed, self.tangents = clock, until, timed, tangents
        self.where = where
        """What its rates, end, start and time were built under, to differentiate them."""
        self.names = names
        """Formulas named with `let` for the words of the statements that write it (ADR 136). No
        rule reads them, and they are not part of what makes two definitions one."""
        self._crossing = crossing
        self.extremes = extremes
        """Each least and greatest over its window, as its name, whether it is a least, and its
        formula (ADR 148)."""
        self.order = order
        """The highest order of a derivative of its numbers that a claim may speak of (ADR 149)."""
        self.unknowns = tuple(_names[number] for number in rates)
        self._entries: dict[tuple[object, ...], _Name] = {}
        self._extreme_entries: dict[tuple[object, ...], _Name] = {}
        self._lock = threading.Lock()

    def base(self) -> tuple[_Name, ...]:
        """The unknowns of the motion itself: all but the derivatives in the arguments."""
        tangents = {w for _, _, w in self.tangents}
        return tuple(one for one in self.unknowns if one.number not in tangents)

    @property
    def motion(self) -> Motion:
        """The rates of the motion itself."""
        return motion([(_itself(one), self.rates[one.number]) for one in self.base()])

    @property
    def moving(self) -> Motion:
        """The rates of the motion with its derivatives in the arguments."""
        return motion([(_itself(one), self.rates[one.number]) for one in self.unknowns])

    def starts(self, *, tangents: bool = False) -> list[Claim]:
        """Where each unknown starts, as claims: of the motion, or of it with its derivatives.

        Each is the unknown less its start as the definition writes it, as the second checker
        reads the start of what `ends` cites word for word: one over what the start is over is one
        atom, and is not multiplied out with the unknown, as z - 1/(1 + k2^2) == 0 would be.
        """
        ones = self.unknowns if tangents else self.base()
        return [_itself(one) == _as_written(self.start[one.number]) for one in ones]

    def crossing(self) -> Unknown:
        """The rate of the formula at which it ends, along the motion itself.

        `follow` works it out under `where`, once, so that `rises`, `ends` and a derivative have
        one formula: one over a divisor is written in two ways, as it is above zero or only not
        zero there.
        """
        if self._crossing is not None:
            return self._crossing
        with _built_where(self.where):
            return self.until.change({one.number: self.rates[one.number] for one in self.base()})

    def rises(self) -> Claim:
        """That the formula at which the motion ends rises, `rate > 0`: what `once` of the theorem
        that `ends` cites as `first` has to say, so that the motion crosses there."""
        if self.timed:
            raise ChemError(
                f"{self.name} ends when its clock is `at_time`, and a clock always rises: `once` "
                "has to say nothing of it"
            )
        return Claim(self.crossing(), ">")

    def end(self, unknown: object, by: object = None) -> Number:
        """The number of one unknown at the end, or with `by` its derivative in an argument.

        With `by` a list of arguments, one for each time it is differentiated, as `by=[a1, a1]`,
        it is a derivative of order 2 or more, of a motion of that order at least (ADR 149). The
        list is held as a count for each argument, so `[a1, h1]` and `[h1, a1]` are one number.

        A first derivative is taken with or without the motion's derivatives in that argument,
        `along`: an open statement may say it with none (ADR 155), and a proof that gives it a
        value asks for them (`Claim._proof_here`), as only they let `jet` give it one.
        """
        name = _number_of(unknown, "the number of a motion is of one of its unknowns, and it")
        if name.number not in self.rates:
            raise ChemError(f"{name.text} is not an unknown of the motion {self.name}")
        place = list(self.rates).index(name.number)
        if by is None:
            return Number(self, place, None)
        if isinstance(by, (list, tuple)):
            return Number(self, place, self._counts(name, by))
        axis = _number_of(by, "a derivative is in one argument of the motion, and it")
        if axis not in self.arguments:
            raise ChemError(f"{axis.text} is not an argument of the motion {self.name}")
        index = self.arguments.index(axis)
        if name not in self.base():
            raise ChemError(_OF_ITSELF)
        return Number(self, place, index)

    def _counts(self, name: _Name, by: Sequence[object]) -> tuple[int, ...]:
        """The index of a derivative of order 2 or more, as the second checker reads it: the
        count of each argument, in their order (ADR 149). Its order is asked in the checker's
        words, and then that it is of a number of the motion itself."""
        counts = [0] * len(self.arguments)
        for one in by:
            axis = _number_of(one, "a derivative is in arguments of the motion, and each")
            if axis not in self.arguments:
                raise ChemError(f"{axis.text} is not an argument of the motion {self.name}")
            counts[self.arguments.index(axis)] += 1
        if not counts or sum(counts) == 0:
            raise ChemError(
                "a derivative is in at least one argument: write by=a, or a list of two or more"
            )
        if sum(counts) < 2:
            raise ChemError(
                "a derivative of order 1 is in one argument: write it by=a, and not as a list"
            )
        try:
            _ask_jet_order(sum(counts), self.order)
        except Refused as refused:
            raise ChemError(str(refused)) from None
        if name not in self.base():
            raise ChemError(_OF_ITSELF)
        return tuple(counts)

    def _entry(
        self, unknown: int, by: int | tuple[int, ...] | None, arguments: tuple[Unknown, ...]
    ) -> Unknown:
        """The name of one number at these arguments, the same each time."""
        key = (unknown, by, *((_key(one.top), frozenset(one.below.items())) for one in arguments))
        x = self.unknowns[unknown]
        with self._lock:
            name = self._entries.get(key)
            if name is None:
                dimension = x.dimension
                label = f"{self.name}.{x.text}({', '.join(map(str, arguments))})"
                if isinstance(by, int):
                    axis = self.arguments[by]
                    dimension = tuple(
                        a - b for a, b in zip(x.dimension, axis.dimension, strict=True)
                    )
                    label += f" [jet {axis.text}=1]"
                elif by is not None:
                    for axis, count in zip(self.arguments, by, strict=True):
                        dimension = tuple(
                            a - count * b for a, b in zip(dimension, axis.dimension, strict=True)
                        )
                    names = [axis.text for axis in self.arguments]
                    label += f" [jet {_index_name(by, names)}]"
                name = _named(label, dimension)
                name.follow = _Applied(self, unknown, arguments, by)
                self._entries[key] = name
        needs = frozenset({name.number}).union(*(one.needs for one in arguments))
        return Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension, needs=needs)

    def bound(self, name: object) -> Extreme:
        """The least or greatest of the motion that `least=` or `greatest=` of `follow` named, as
        a function of its arguments: `low.bound("m")(u, t)`."""
        found = [k for k, (one, _, _) in enumerate(self.extremes) if one == name]
        if not found:
            raise ChemError(
                f"the motion {self.name} has no least or greatest named {name!r}: name it in "
                "least= or greatest= of follow"
            )
        return Extreme(self, found[0])

    def _extreme_entry(self, place: int, arguments: tuple[Unknown, ...]) -> Unknown:
        """The name of one least or greatest at these arguments, the same each time."""
        key = (place, *((_key(one.top), frozenset(one.below.items())) for one in arguments))
        named, _, formula = self.extremes[place]
        with self._lock:
            name = self._extreme_entries.get(key)
            if name is None:
                label = f"{self.name}.{named}({', '.join(map(str, arguments))})"
                name = _named(label, formula.dimension)
                name.follow = _Applied(self, None, arguments, None, place)
                self._extreme_entries[key] = name
        needs = frozenset({name.number}).union(*(one.needs for one in arguments))
        return Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension, needs=needs)

    def entries(self, arguments: tuple[Unknown, ...]) -> list[_Name]:
        """The names of numbers of this motion at these arguments, made so far."""
        key = tuple((_key(one.top), frozenset(one.below.items())) for one in arguments)
        return [name for k, name in self._entries.items() if k[2:] == key]


class Number:
    """One number that a motion defines, as a function of its arguments: `flight.end(s)`."""

    def __init__(self, definition: Follow, unknown: int, by: int | tuple[int, ...] | None) -> None:
        """Keep which number of which definition it is."""
        self.definition, self.unknown, self.by = definition, unknown, by

    def __call__(self, *arguments: object) -> Unknown:
        """The number at these formulas, one for each argument of the motion, in their order."""
        own = self.definition.arguments
        if len(arguments) != len(own):
            raise ChemError(f"{self.definition.name} takes {len(own)} arguments")
        values = []
        for argument, axis in zip(arguments, own, strict=True):
            value = _formula(argument)
            if value is None or (value.dimension != axis.dimension and value.top):
                raise ChemError(f"give {axis.text} an exact formula with its unit")
            values.append(value)
        return self.definition._entry(self.unknown, self.by, tuple(values))


class Extreme:
    """A least or greatest of a motion over its window, as a function of its arguments (ADR 148):
    `low.bound("m")`."""

    def __init__(self, definition: Follow, place: int) -> None:
        """Keep which one of which definition it is."""
        self.definition, self.place = definition, place

    def __call__(self, *arguments: object) -> Unknown:
        """The number at these formulas, one for each argument of the motion, in their order."""
        own = self.definition.arguments
        if len(arguments) != len(own):
            raise ChemError(f"{self.definition.name} takes {len(own)} arguments")
        values = []
        for argument, axis in zip(arguments, own, strict=True):
            value = _formula(argument)
            if value is None or (value.dimension != axis.dimension and value.top):
                raise ChemError(f"give {axis.text} an exact formula with its unit")
            values.append(value)
        return self.definition._extreme_entry(self.place, tuple(values))


def _itself(name: _Name) -> Unknown:
    return Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension)


def _as_written(value: Unknown) -> Unknown:
    """A start as the definition writes it: what it is over above zero, as `1 + k2^2`, with a name
    for one over it, the atom that the writer gives it, times what is over it. What is only not
    zero has no such name, which says it is above zero, so it is left as it is."""
    if not value.below or not all(key.signed for key in value.below):
        return value
    top = value.top
    for key, power in value.below.items():
        top = _multiply(top, {((_one_over(key.base, None), power),): Fraction(1)})
    return Unknown(top, {}, value.dimension, needs=value.needs)


_ABOUT_ITS_OWN = "`where` holds claims about the unknowns and arguments of the motion alone"


def _where_claims(where: object) -> tuple[Claim, ...]:
    """What `where` of `follow` holds, each a claim. What they are about is asked for once the
    rates are built (`_ask_where`), as those say what the unknowns are."""
    found = []
    for one in _listed(where, "where", "claims"):
        if not isinstance(one, Claim):
            raise ChemError(_ABOUT_ITS_OWN)
        found.append(one)
    return tuple(found)


def _ask_where(claims: Sequence[Claim], own: Container[int]) -> None:
    """Each claim of `where` is about the unknowns and arguments of the motion alone."""
    for claim in claims:
        if any(
            _is_ordinary_name(one) and one.number not in own
            for one in _all_names_in(*_parts_of(claim.of))
        ):
            raise ChemError(_ABOUT_ITS_OWN)


@contextmanager
def _built_where(claims: Sequence[Claim]) -> Iterator[None]:
    """While a part of a definition is built: `where` is taken for true, so that a root or one over
    something can be made. Nothing is assumed of a theorem by it (ADRs 126, 134).

    What each search for a sign answers there is kept while the part is built (`_now.signs`,
    `core/signs.py`): its formulas divide by the same roots again and again, and each search took
    seconds. Only the answers are kept, never a proof."""
    before, signs = _now.given[:], _now.signs
    _now.given.extend(claims)
    _now.signs = {}
    try:
        yield
    finally:
        _now.given[:] = before
        _now.signs = signs


def _own(name: _Name) -> bool:
    """Whether a name is of a kind that a definition is made of, as the second checker takes it
    (`follow_keys._OWN`): an unknown, pi, a wave, a root, one over something, e, a log, atan or erf.
    Gamma has poles. A number of another definition may be in the rates and `until` alone
    (ADR 145), as `follow` asks."""
    return (
        _smooth(name)
        and name.follow is None
        and (name.analytic is None or name.analytic in ("atan", "erf_integral"))
    )


def _of_the_arguments(value: Unknown, arguments: Sequence[_Name]) -> bool:
    """Whether a start or a time is made of the arguments alone, by the kinds that the second
    checker takes there (`_OWN`): roots, one over, waves, e, logs, atan and erf (ADR 126)."""
    own = {one.number for one in arguments}
    for one in _all_names_in(*_parts_of(value)):
        # A field's derivative is asked of by the second checker (ADR 146).
        if not _own(one) and one.jet is None:
            return False
        if _is_ordinary_name(one) and one.number not in own:
            return False
    return True


def _value_claims(d: Follow, at: dict[int, Unknown]) -> list[Claim]:
    """What has to be so at the arguments for the start and the time to have a value (ADR 126).

    Each root of what is above zero, each log of what is above zero, and each one over something
    of what is not zero, in the start of each unknown and in the time, and in their derivatives in
    each argument with derivatives. With derivatives, also that each root is above zero, for the
    one over it that its derivative has. The second checker asks for one fact of each atom of its
    own list (`_values_needed`); the writer picks those from these.

    They are read from the formulas as written, as the checker reads its list, and the arguments
    are put in each after: at k1 = 4, sqrt(k1) is 2, but its fact 4 > 0 is still asked. Two that
    print alike are two facts when they are of other unknowns of the same name.
    """
    formulas = list(d.start.values())
    if d.timed:
        formulas.append(_itself(d.clock) - d.until)
    for i in {i for _, i, _ in d.tangents}:
        axis = d.arguments[i].number
        moved = {axis: Unknown(constant(1), {}, _PLAIN)}
        with _built_where(d.where):
            for one in d.base():
                formulas.append(d.start[one.number].change(moved))
            if d.timed:
                formulas.append((_itself(d.clock) - d.until).change(moved))
    found: list[Claim] = []
    for formula in formulas:
        for key in formula.below:
            found.append(Claim(Unknown(key.base, {}, _PLAIN), "!="))
        for one in _all_names_in(*_parts_of(formula)):
            if one.square is not None:
                twice = tuple(2 * n for n in one.dimension)
                found.append(Claim(Unknown(one.square, {}, twice), ">"))
                if d.tangents:
                    found.append(Claim(_itself(one), ">"))
            elif one.log is not None and one.arg is not None:
                found.append(Claim(one.arg, ">"))
            elif one.inverse is not None:
                found.append(Claim(Unknown(one.inverse, {}, _PLAIN), "!="))
    unique: dict[tuple[object, ...], Claim] = {}
    for claim in found:
        here = Claim(_replaced(claim.of, at, True), claim.kind)
        unique.setdefault((here.kind, _key(here.of.top), frozenset(here.of.below.items())), here)
    return list(unique.values())


def follow(
    name: str,
    rates: object,
    *,
    of: Sequence[object],
    start: Sequence[object],
    clock: object,
    until: object = None,
    at_time: object = None,
    along: Sequence[object] = (),
    where: Sequence[object] = (),
    names: Sequence[object] = (),
    least: object = None,
    greatest: object = None,
    order: object = 1,
) -> Follow:
    """A motion that defines numbers: what its unknowns are at the moment that it ends.

        y, v, s, u1, h1 = (unknown(n) for n in ("y", "v", "s", "u1", "h1"))
        flight = follow("flight", [(y, v), (v, -1), (s, 1)], of=[u1, h1],
                        start=[(y, h1), (v, u1), (s, 0)], clock=s, until=-y >= 0)
        T = flight.end(s)(u, h)

    `of` are its arguments, and `start` says where each unknown starts, as a sum of products of
    them. `clock` has the rate 1, starts at 0, and is in no other rate. It ends at the first moment
    at which `until` is so, a claim `g >= 0`, or with `at_time=tau` when the clock is tau. A
    number has a value only where g is below 0 at the start, the motion gets to that moment, and
    g rises there. `along=[(a, [(x, dx), ...])]` adds, for an argument a, how each unknown x but
    the clock changes with a; then `end(x, by=a)` is a derivative. The unknowns and arguments are
    the motion's own: a claim speaks of its numbers at other formulas. With `order=K`, 2 to 12,
    `end(x, by=[a, a])` is a derivative of order 2 through K (ADR 149): it needs no `along`, and
    no step gives it a value yet, so a claim of one is stated. Such a motion may hold a field, and
    numbers of another motion, under the order rules of ADR 151: a derivative F^(i) of a field of
    order r has |i| + K <= r (|i| + K - 1 <= r if it is only in a tangent), and a number of
    another motion is of one of order K or more.

    The start and the time may have roots, one over something, waves, e, logs, atan and erf of the
    arguments (ADR 126), such as the speed `sqrt(2 * e1)` at the bottom of a swing of energy e1.
    Such a formula is built where it has a value: give `start` (or `at_time`) as a function of no
    arguments, and `where` the claims about the arguments under which it is built, as in
    `start=lambda: [(v, sqrt(2 * e1)), ...], where=[e1 > 0]`. Nothing rests on `where`: each
    `ends` shows, at its own arguments, that each root and log there is of what is above zero,
    and each one over something of what is not zero, and a number has a value only there.

    The rates and `until` may divide by the unknowns, or take a root or a log of them, too
    (ADR 134): give each as a function of no arguments, and in `where` what is so where they have
    a value, as in `lambda: [(x, 1 / x), (s, 1)], where=[x > 0]`. The motion ends where one of them
    has no value. Nothing rests on `where` here either, but a formula is written as it is under it:
    under `x > 0`, `max(x, -x)` is x, and that is then the rate, also where x is below 0. The words
    about motions refuse such a choice, so write x. `ends` cannot use an `until` that divides yet:
    write it multiplied through. `follow` refuses rates that may have no derivative where they have
    a value, as the second checker does, also if no number of the motion is used.

    A part of the rates, the start or the time may be named with `let` where it is built, as
    `(v, -1 + let("big", y**3 + v**3))`: the words of each statement that speaks of the motion print
    the name inside the motion's lines (ADR 136). A name of the motion's own unknowns and arguments
    alone is taken, and one over the argument of `along` is refused when the statement is written.
    The rates of the derivatives in `along` are worked out here, so no program builds them: name
    their parts with `names=[let("tX1", tY1 + mu * tQ1), ...]`, formulas of the unknowns, their
    derivatives and the arguments alone, and the words print each where it divides a formula of
    the motion, as a name that the rates were built of. They are not part of the motion: two
    definitions alike but for `names` are one.

    With `at_time`, `least={"m": f}` names the least of a formula f of the unknowns of the motion
    itself and the arguments over its window, every moment from the start to the moment at which
    the clock is the time, while the motion goes on, and `greatest=` the greatest (ADR 148):
    `low.bound("m")(u, t)` is the greatest number that f is not below there. It need not be
    reached, so it has no rate as its arguments move, and it is only in what `show` claims.
    `over_window(...)` and `in_window(...)` in `using` of `show` give it a value and its facts.
    """
    # The second checker reads the length of a name first, and asks the rest of it of the
    # definition: `_ask_definition` does that below, in its words.
    if isinstance(name, str) and len(name) > _LONGEST_NAME:
        raise ChemError(_TOO_LONG)
    # Order 1 is written by leaving it out of the file; any other is read as the checker reads it.
    if not (type(order) is int and (order == 1 or _an_order(order))):
        raise ChemError(_ORDER_OF_A_MOTION)
    assert isinstance(order, int)
    claims = _where_claims(where)
    if callable(rates):
        with _built_where(claims):
            rates = rates()
    if callable(until):
        with _built_where(claims):
            until = until()
    base = _rates(rates if isinstance(rates, Motion) else motion(rates))
    arguments = tuple(
        _number_of(one, "an argument of a motion that defines numbers")
        for one in _listed(of, "of", "unknowns")
    )
    tick = _number_of(clock, "the clock")
    own = [*base, *(one.number for one in arguments)]
    if len(set(own)) != len(own):
        raise ChemError("a motion that defines numbers names an unknown twice")
    if tick.number not in base:
        raise ChemError("the clock is one of the unknowns that move")
    rate = base[tick.number]
    if rate.below or dict(rate.top) != dict(constant(1)):
        raise ChemError(f"{tick.text} is the clock, so give it the rate 1")
    _ask_where(claims, own)
    if callable(start):
        with _built_where(claims):
            start = start()
    if callable(at_time):
        with _built_where(claims):
            at_time = at_time()
    begins: dict[int, Unknown] = {}
    for pair in _listed(start, "start", "pairs"):
        if not (isinstance(pair, tuple) and len(pair) == 2):
            raise ChemError("say where each unknown starts as pairs, as start=[(x, a), ...]")
        x = _number_of(pair[0], "what starts")
        value = _formula(pair[1])
        if x.number not in base or x.number in begins or value is None:
            raise ChemError("say where each unknown that moves starts, once")
        if not _of_the_arguments(value, arguments):
            raise ChemError(
                f"the start of {x.text} is made of sums, products, roots, one over, waves, e, "
                "logs, atan and erf of the arguments"
            )
        begins[x.number] = value
    if begins.keys() != base.keys():
        raise ChemError("say where each unknown that moves starts")
    if begins[tick.number].top:
        raise ChemError("the clock starts at 0")
    if (until is None) == (at_time is None):
        raise ChemError("say where it ends: until=g >= 0, or at_time=tau")
    if until is not None:
        if not isinstance(until, Claim) or until.kind != ">=":
            raise ChemError("it ends at the first moment at which a claim g >= 0 is so")
        level, timed = until.of, False
    else:
        tau = _formula(at_time)
        if tau is None or not _of_the_arguments(tau, arguments):
            raise ChemError(
                "at_time is made of sums, products, roots, one over, waves, e, logs, atan and erf "
                "of the arguments"
            )
        level, timed = _itself(tick) - tau, True
    allowed = set(own)
    for formula in (*base.values(), level):
        for one in _all_names_in(*_parts_of(formula)):
            # A number of another definition is asked of by the second checker's rules, in
            # its words, when the definition is written (ADR 145).
            if not _own(one) and one.follow is None and one.jet is None:
                raise ChemError(
                    "a motion that defines numbers has rates made of sums, products, roots, one "
                    "over, waves, e, logs, atan and erf"
                )
            if _is_ordinary_name(one) and one.number not in allowed:
                raise ChemError(
                    f"{one.text} is not of the motion: its rates and where it ends are made of "
                    "its unknowns and arguments alone"
                )
    for number, formula in base.items():
        if number != tick.number and tick.number in {
            one.number for one in _all_names_in(*_parts_of(formula))
        }:
            raise ChemError(f"{tick.text} is the clock, so it is in no other rate")
    if timed and tick.number not in {one.number for one in _all_names_in(level.top)}:
        raise ChemError("at_time is made of the arguments")
    rates_of = dict(base)
    tangents: list[tuple[int, int, int]] = []
    for pair in _listed(along, "along", "pairs"):
        if not (isinstance(pair, tuple) and len(pair) == 2):
            raise ChemError("give along as pairs of an argument and its derivatives")
        axis = _number_of(pair[0], "a derivative is in one argument of the motion, and it")
        if axis not in arguments:
            raise ChemError(f"{axis.text} is not an argument of the motion")
        index = arguments.index(axis)
        chain: dict[int, Unknown] = {}
        named: list[tuple[_Name, _Name]] = []
        for twin in _listed(pair[1], "along", "pairs"):
            if not (isinstance(twin, tuple) and len(twin) == 2):
                raise ChemError("pair each unknown with its derivative, as (x, dx)")
            x, w = (_number_of(part, "a derivative pairs") for part in twin)
            if x.number not in base or x is tick or w.number in rates_of or w.number in own:
                raise ChemError(
                    f"pair each unknown but the clock with a new unknown, not {x.text} and {w.text}"
                )
            named.append((x, w))
            chain[x.number] = _itself(w)
        if {x.number for x, _ in named} != set(base) - {tick.number}:
            raise ChemError(f"give a derivative in {axis.text} of each unknown but the clock")
        chain[axis.number] = Unknown(constant(1), {}, _PLAIN)
        for x, w in named:
            with _built_where(claims):
                rates_of[w.number] = base[x.number].change(chain, _field_partial=True)
                begins[w.number] = begins[x.number].change(
                    {axis.number: chain[axis.number]}, _field_partial=True
                )
            tangents.append((x.number, index, w.number))
    for_words = _names_of(names, {*rates_of, *(one.number for one in arguments)})
    extremes = _extremes_of(least, greatest, timed, set(base), arguments, claims)
    crossing = None
    if not timed:
        # A definition whose `until` has no derivative is refused below, with the checker's words.
        with _built_where(claims), suppress(ChemError):
            crossing = level.change(base)
    made = Follow(
        name,
        rates_of,
        arguments,
        begins,
        tick,
        level,
        timed,
        tuple(tangents),
        claims,
        crossing,
        for_words,
        extremes,
        order,
    )
    # Imported here: the writers import the words about motion, which import this module.
    from totum.prover.witness.definitions import _ask_definition

    _ask_definition(made)
    return made


def _extremes_of(
    least: object,
    greatest: object,
    timed: bool,
    base: set[int],
    arguments: tuple[_Name, ...],
    where: tuple[Claim, ...],
) -> tuple[tuple[str, bool, Unknown], ...]:
    """The least and greatest of `follow` (ADR 148): each a name and a formula of the unknowns of
    the motion itself and of the arguments, of the kinds that its rates are made of. The second
    checker asks the rest of them, in its words (`follows._check_extremes`)."""
    found: list[tuple[str, bool, Unknown]] = []
    for given, is_least in ((least, True), (greatest, False)):
        if given is None:
            continue
        if not isinstance(given, dict) or not given:
            word = "least" if is_least else "greatest"
            raise ChemError(f"give {word} as names and formulas, as {word}={{'m': y}}")
        for name, value in given.items():
            if not isinstance(name, str):
                raise ChemError("a least or greatest of a motion is named by a string")
            if callable(value):
                with _built_where(where):
                    value = value()
            formula = _formula(value)
            if formula is None:
                raise ChemError(_EXTREME_OF)
            own = base | {one.number for one in arguments}
            for one in _all_names_in(*_parts_of(formula)):
                if _is_ordinary_name(one) and one.number not in own:
                    raise ChemError(_EXTREME_OF)
                if not _own(one):
                    raise ChemError(_EXTREME_KINDS)
            found.append((name, is_least, formula))
    if found and not timed:
        raise ChemError(_EXTREME_TIMED)
    return tuple(found)


def _names_of(names: object, own: Container[int]) -> tuple[Unknown, ...]:
    """The formulas of `follow(..., names=[...])` (ADR 136): each named with `let`, and made of the
    motion's own unknowns, the derivatives in its arguments, and its arguments alone, of the kinds
    that its rates are made of, as the same walk asks of the rates. Each is of at least one of them:
    a name of constants alone, such as `pi**2 + 1`, would be a name of each statement that writes
    the motion, printed at its top and put into its claims.

    Only that is asked here, as there is no statement yet. Whether the words can print a name, and
    where, the second checker works out from the statement that writes the motion, and the prover
    asks it in the checker's words before it writes one (`Book._printed`): a name of the argument
    in which the motion is differentiated is refused there.
    """
    found: list[Unknown] = []
    for one in _listed(names, "names", "formulas named with let"):
        if not isinstance(one, Unknown) or one.named is None:
            raise ChemError(
                f"names takes formulas named with let, as let('tX1', tY1 + mu * tQ1), not {one!r}"
            )
        mine = False
        for part in _all_names_in(*_parts_of(one)):
            if not _own(part):
                raise ChemError(
                    f"the name {one.named[1]!r} of a motion is made of sums, products, roots, one "
                    "over, waves, e, logs, atan and erf"
                )
            if _is_ordinary_name(part) and part.number not in own:
                raise ChemError(
                    f"the name {one.named[1]!r} is of {part.text}, which is not of the motion: a "
                    "name of a motion is made of its unknowns, their derivatives in its arguments, "
                    "and its arguments alone"
                )
            mine = mine or _is_ordinary_name(part)
        if not mine:
            raise ChemError(
                f"the name {one.named[1]!r} is of no unknown of the motion: a name of a motion is "
                "made of its unknowns, their derivatives in its arguments, and its arguments alone"
            )
        found.append(one)
    return tuple(found)


# --- The steps. ---


def _shown(theorem: object, rule: str, word: str) -> tuple[Usable, Shown]:
    if not isinstance(theorem, Usable):
        raise ChemError(f"`{word}` takes a theorem")
    found = [
        one
        for one in theorem.shown
        if isinstance(one, Shown)
        and one.rule == rule
        and (rule != "joined" or one.first is not None)
    ]
    if not found:
        kind = "a joined with first=g >= 0" if rule == "joined" else "a lasts_for"
        raise ChemError(f"`{word}` cites {kind}, and theorem '{theorem.name}' shows none")
    return theorem, found[0]


def _ask_about(definition: Follow, shown: Shown, word: str) -> None:
    """The prover's side of `_cited` in `certificates/follows.py`: the motion as written."""
    rates = shown.rates or {}
    base = {one.number for one in definition.base()}
    if set(rates) not in (base, set(definition.rates)):
        raise ChemError(
            f"what `{word}` cites is about another motion: it has other unknowns that move"
        )
    for number in rates:
        if not _same(rates[number], definition.rates[number]):
            raise ChemError(
                f"what `{word}` cites is about another motion, as written: the rate of "
                f"{_names[number].text} is another"
            )
    if shown.throughout or shown.everywhere or shown.limits or shown.at_once:
        raise ChemError(f"what `{word}` cites takes something for true at every moment")
    _ask_held_fixed(definition, shown, word)


def _ask_held_fixed(definition: Follow, shown: Shown, word: str) -> None:
    """As the checker asks of what a step cites (`follow_steps._cited`): its fixed numbers are the
    arguments of the motion that are in it, no other and no fewer. One that it speaks of and does
    not hold fixed may be any number at each moment."""
    args = {one.number for one in definition.arguments}
    said = [*(shown.rates or {}).values(), *(one.of for one in _claims_of(shown))]
    there = {
        one.number
        for formula in said
        for one in _all_names_in(formula.top, *(key.base for key in formula.below))
    }
    if not shown.fixed <= args or not (there & args) <= shown.fixed:
        raise ChemError(
            f"what `{word}` cites holds other numbers fixed than the arguments of the motion"
        )


def _claims_of(shown: Shown) -> list[Claim]:
    """What a cited theorem about a motion says, as the checker reads its unknowns: what it is
    given, its claims at every moment, at its start, throughout and at its end, what the first
    moment of a `joined` is of, and the time of a `lasts_for` as a claim of it. These are written
    for the checker (`Book`), which names the unknowns that it asks of in them."""
    found = [*shown.given, *shown.always, *shown.start, *shown.throughout, *shown.goal]
    if shown.first is not None:
        found.append(shown.first[0])
    if shown.stretch is not None:
        found.append(Claim(shown.stretch.until, ">="))
    return found


def _ask_first(definition: Follow, shown: Shown, crossing: bool) -> None:
    assert shown.first is not None
    if shown.first[0].kind != ">=" or not _same(shown.first[0].of, definition.until):
        raise ChemError("what `ends` cites is about the first moment of another formula")
    moving = set(shown.rates or {})
    # As the checker reads them: each start as the definition writes it.
    starts = [
        _itself(one) - _as_written(definition.start[one.number])
        for one in definition.unknowns
        if one.number in moving
    ]
    if len(shown.start) != len(starts) or not all(
        claim.kind == "==" and any(_same(claim.of, one) or _same(-claim.of, one) for one in starts)
        for claim in shown.start
    ):
        raise ChemError("what `ends` cites starts somewhere else than the motion")
    # With `at_time`, the formula rises at the rate 1 wherever the time has a value, as the
    # second checker takes it (`follows._clock_part`), so no claim says so.
    if crossing and not definition.timed:
        rate = definition.crossing()
        constant = not rate.below and set(rate.top) == {()} and rate.top[()] > 0
        if not constant and not any(
            claim.kind == ">" and _same(claim.of, rate) for claim in shown.goal
        ):
            raise ChemError(
                "the first moment has to be a crossing: say in `once` that the rate of the "
                f"formula is above zero then, as {rate} > 0"
            )


@dataclass(frozen=True, eq=False)
class EndsStep:
    """What `ends` was given and gives, for the writer: see `certificates/follows.py`."""

    definition: Follow
    at: tuple[Unknown, ...]
    first: Shown
    first_given: tuple[Proof, ...]
    goes: Shown
    goes_given: tuple[Proof, ...]
    begins: tuple[Proof, ...]
    below: Proof
    facts: tuple[Claim, ...]
    """The clock above 0, not past the time of `goes`, and the claims of `first`."""
    values: tuple[tuple[Claim, Proof], ...] = ()
    """What makes the start and the time have a value at `at`, for `values` (ADR 126)."""
    starts: tuple[Unknown, ...] = ()
    """The start of each unknown at `at`, which the checker works out whole, so that each of its
    atoms is one of the statement, also where no fact has it."""


@dataclass(frozen=True, eq=False)
class AtEndStep:
    """What `at_end` was given and gives, for the writer."""

    definition: Follow
    at: tuple[Unknown, ...]
    first: Shown
    first_given: tuple[Proof, ...]
    facts: tuple[Claim, ...]


@dataclass(frozen=True, eq=False)
class JetStep:
    """The derivative of a number in an argument, for the writer. `after` comes first."""

    name: _Name
    after: tuple[Claim, ...]
    facts: tuple[Claim, ...]


def _arguments(definition: Follow, at: Sequence[object]) -> tuple[Unknown, ...]:
    values = tuple(_formula(one) for one in _listed(at, "at", "formulas"))
    if len(values) != len(definition.arguments):
        raise ChemError(f"{definition.name} takes {len(definition.arguments)} arguments in `at`")
    found = []
    for value, axis in zip(values, definition.arguments, strict=True):
        if value is None or (value.dimension != axis.dimension and value.top):
            raise ChemError(f"give {axis.text} an exact formula with its unit in `at`")
        if not _is_defined(value):
            raise ChemError(f"'{value}' may have no value here")
        found.append(value)
    return tuple(found)


def _put(claim: Claim, by: dict[int, Unknown]) -> Claim:
    return Claim(_replaced(claim.of, by, True), claim.kind)


def _put_at_the_end(claim: Claim, by: dict[int, Unknown], formal: _Formal) -> Claim:
    """A claim that is so at the moment at which the motion ends, of the numbers that it defines:
    each part of it had a value then, so nothing is asked (`substitution._Formal`)."""
    return Claim(_replaced(claim.of, by, True, formal=formal), claim.kind)


def _ended_facts(
    step: object, facts: Sequence[Claim], valued: frozenset[int], formal: _Formal
) -> list[Claim]:
    """The facts of a step, as `show` takes them, once each divisor that they write as above zero
    is shown to be so, from them and from what is given (ADR 134).

    The second checker gives each part of these facts a value, and not a sign. A definition built
    under a `where` that is not so at its end would else have the prover lean on a sign that
    nothing shows. A fact that divides by such a divisor is not used to show its own sign, as what
    it says is read with that sign: so they are shown in turn, first from what was given before the
    step, and then each from the facts whose divisors were shown before.

    A fact that the second checker does not read as it is here is marked so, and is not used
    (`_used`).
    """
    # Imported here: the writers import the words about motion, which import this module.
    from totum.prover.witness.at_the_end import _read_alike

    signs: dict[_Key, PolynomialProof] = {}
    found = [
        claim.once_shown(Ended(step, n, valued, _parts_with_a_value(claim.of), signs, alike))
        for n, (claim, alike) in enumerate(zip(facts, _read_alike(step), strict=True))
    ]
    waiting = dict(formal.signed)
    before = _now.given[:]
    # Most follow from what was given before, and a search with every fact of the end is long.
    for key, base in formal.signed.items():
        proof = _found_above(base, True)
        if proof is not None:
            signs[key] = proof
            del waiting[key]
    try:
        while waiting:
            _now.given[:] = [
                *before,
                *(
                    claim
                    for claim in _used(found)
                    if isinstance(claim.shown_by, Ended)
                    and not any(
                        isinstance(part, _Below) and part.signed and part.terms in waiting
                        for part in claim.shown_by.defined
                    )
                ),
            ]
            shown = {key: _found_above(base, True) for key, base in waiting.items()}
            if not any(shown.values()):
                [first, *_] = waiting.values()
                # A fact that divides by it may say so, as 1 / x > 0 does, but only where it has
                # a value: so the words say what is missing, and not that nothing says it.
                raise ChemError(
                    f"the rates of the motion, or what is said of its end, divide by "
                    f"{Unknown(first, {}, _PLAIN)} as what is above zero, and what is so at the "
                    "end does not show that without leaning on it: say it in `once` of what is "
                    "cited"
                )
            for key, proof in shown.items():
                if proof is not None:
                    signs[key] = proof
                    del waiting[key]
    finally:
        _now.given[:] = before
    return found


def _used(found: Sequence[Claim]) -> list[Claim]:
    """The facts of a step that the second checker reads as they are here: no other may be used."""
    return [one for one in found if isinstance(one.shown_by, Ended) and one.shown_by.alike]


def _why_not_used(found: Sequence[Claim]) -> str:
    """Of the first fact that may not be used: why, for the message of a claim not shown."""
    from totum.prover.witness.at_the_end import _not_alike

    used = {id(one) for one in _used(found)}
    return "".join([f"; {_not_alike(one)}" for one in found if id(one) not in used][:1])


def _given_here(shown: Shown, put: dict[int, Unknown], word: str) -> tuple[Proof, ...]:
    return tuple(
        _need(_put(claim, put), f"what `{word}` cites was given it") for claim in shown.given
    )


def _valued(name: _Name) -> bool:
    return any(
        isinstance(claim.shown_by, Ended) and name.number in claim.shown_by.valued
        for claim in _now.given
    )


class Ends(Help):
    """`ends(definition, at=[...], first=..., goes=...)`: the numbers at `at` have a value."""

    def __init__(self, definition: Follow, at: Sequence[object], first: object, goes: object):
        """Keep what it cites; it is checked where `show` uses it."""
        self.definition, self.at, self.first, self.goes = definition, at, first, goes

    def facts(self, caller: CodeType) -> list[Claim]:
        """The facts at the end, and of each derivative there, as `show` takes them."""
        d = self.definition
        at = _arguments(d, self.at)
        first_theorem, first = _shown(self.first, "joined", "ends")
        goes_theorem, goes = _shown(self.goes, "lasts_for", "goes")
        _ask_about(d, first, "ends")
        _ask_first(d, first, True)
        _ask_about(d, goes, "goes")
        assert goes.stretch is not None
        if goes.stretch.clock != d.clock.number:
            raise ChemError("the clock of what `goes` cites is the clock")
        if not any(claim.kind == ">=" and _same(claim.of, d.until) for claim in goes.goal):
            raise ChemError(
                "what `goes` cites says that the formula at which the motion ends is not below "
                f"zero when the clock is its time: give it {d.until} >= 0 in `at_end`"
            )
        args = {one.number: value for one, value in zip(d.arguments, at, strict=True)}
        starts = {x: _replaced(value, args, True) for x, value in d.start.items()}
        use_theorem(first_theorem.name, first_theorem.evidence, caller, assumed=False)
        use_theorem(goes_theorem.name, goes_theorem.evidence, caller, assumed=False)
        first_given = _given_here(first, args, "ends")
        goes_given = _given_here(goes, args, "goes")
        begins = tuple(
            _need(_put(claim, {**args, **starts}), "it holds at the start of what `goes` cites")
            for claim in goes.start[1:]
        )
        values = tuple(
            (claim, _need(claim, "the start, or the time, has a value at these arguments"))
            for claim in _value_claims(d, args)
        )
        level = _replaced(d.until, {**args, **starts}, True)
        below = _need(Claim(-level, ">"), "the formula at which it ends is below 0 at the start")
        end = {one.number: d._entry(k, None, at) for k, one in enumerate(d.unknowns)}
        clock = end[d.clock.number]
        deadline = _replaced(goes.stretch.until, args, True)
        formal = _Formal()
        facts = (
            Claim(clock, ">"),
            Claim(deadline - clock, ">="),
            *(_put_at_the_end(claim, {**args, **end}, formal) for claim in first.goal),
        )
        step = EndsStep(
            d,
            at,
            first,
            first_given,
            goes,
            goes_given,
            begins,
            below,
            facts,
            values,
            tuple(starts.values()),
        )
        valued = frozenset(_alone(value).number for value in end.values())  # type: ignore[union-attr]
        found = _ended_facts(step, facts, valued, formal)
        found += _jets(d, at, {**args, **end}, found)
        self.unused = _why_not_used(found)
        return _used(found)


def _jets(
    d: Follow, at: tuple[Unknown, ...], end: dict[int, Unknown], shown_there: list[Claim]
) -> list[Claim]:
    """The fact of each derivative at `at` that is named so far: the clock's first. `shown_there` is
    what `ends` gives before them."""
    ended = shown_there[0]
    found: list[Claim] = []
    # First derivatives alone: one of a higher order has no fact, so far (ADR 149). And only in an
    # argument with tangents: one said with none (ADR 155) has no fact from them, and a proof that
    # needs its value is refused (`Claim._proof_here`).
    with_tangents = {i for _, i, _ in d.tangents}
    for i in {name.follow.by for name in d.entries(at) if name.follow is not None}:
        if isinstance(i, int) and i in with_tangents:
            _moment(d, at, i)  # The derivative of the moment comes first, and the others use it.
    names = [
        name
        for name in d.entries(at)
        if name.follow is not None
        and isinstance(name.follow.by, int)
        and name.follow.by in with_tangents
    ]
    clock = list(d.rates).index(d.clock.number)
    names.sort(key=lambda name: name.follow.unknown != clock)  # type: ignore[union-attr]
    moments: dict[int, Claim] = {}
    for name in names:
        applied = name.follow
        assert applied is not None and isinstance(applied.by, int)
        i = applied.by
        tangents = {x: w for x, j, w in d.tangents if j == i}
        along: dict[int, Unknown] = {x: _itself(_names[w]) for x, w in tangents.items()}
        along[d.arguments[i].number] = Unknown(constant(1), {}, _PLAIN)
        jet, formal = _itself(name), _Formal()
        # A derivative is of a number at the end: a least or greatest has no `by` (ADR 148).
        assert applied.unknown is not None
        x = d.unknowns[applied.unknown]
        if x is d.clock:
            crossing = d.crossing()
            with _built_where(d.where):
                moves = d.until.change(along)
            fact = jet * _replaced(crossing, end, True, formal=formal)
            fact = fact + _replaced(moves, end, True, formal=formal)
            after: tuple[Claim, ...] = (ended,)
        else:
            moment = _moment(d, at, i)
            rate = _replaced(d.rates[x.number], end, True, formal=formal)
            fact = jet - end[tangents[x.number]] - rate * moment
            after = (ended, moments[i])
        claim = Claim(fact, "==")
        step = JetStep(name, after, (claim,))
        before = len(_now.given)
        _now.given.extend(_used([*shown_there, *found]))
        try:
            [shown] = _ended_facts(step, (claim,), frozenset({name.number}), formal)
        finally:
            del _now.given[before:]
        if x is d.clock:
            moments[i] = shown
        found.append(shown)
    return found


def _moment(d: Follow, at: tuple[Unknown, ...], i: int) -> Unknown:
    return d._entry(list(d.rates).index(d.clock.number), i, at)


class AtEnd(Help):
    """`at_end(definition, at=[...], first=...)`: what more is so at the end, once it is there."""

    def __init__(self, definition: Follow, at: Sequence[object], first: object):
        """Keep what it cites; it is checked where `show` uses it."""
        self.definition, self.at, self.first = definition, at, first

    def facts(self, caller: CodeType) -> list[Claim]:
        """The claims of `first` at the end, with the numbers put in."""
        d = self.definition
        at = _arguments(d, self.at)
        moment = _alone(_moment_value(d, at))
        assert moment is not None
        if not _valued(moment):
            raise ChemError(
                f"the numbers of {d.name} at these arguments have no value yet: put ends(...) "
                "before at_end(...) in `using`"
            )
        theorem, first = _shown(self.first, "joined", "at_end")
        _ask_about(d, first, "at_end")
        _ask_first(d, first, False)
        args = {one.number: value for one, value in zip(d.arguments, at, strict=True)}
        use_theorem(theorem.name, theorem.evidence, caller, assumed=False)
        given = _given_here(first, args, "at_end")
        end = {one.number: d._entry(k, None, at) for k, one in enumerate(d.unknowns)}
        formal = _Formal()
        facts = tuple(_put_at_the_end(claim, {**args, **end}, formal) for claim in first.goal)
        step = AtEndStep(d, at, first, given, facts)
        found = _ended_facts(step, facts, frozenset(), formal)
        self.unused = _why_not_used(found)
        return _used(found)


def _moment_value(d: Follow, at: tuple[Unknown, ...]) -> Unknown:
    return d._entry(list(d.rates).index(d.clock.number), None, at)


@contextmanager
def meeting(meets: Sequence[object], caller: CodeType | None) -> Iterator[None]:
    """While a motion word asks for a start: what the theorems of `meets` show (ADR 126).

    Each is a theorem that shows a claim about numbers, with no given: its claims are at exact
    arguments, so they say that an example's start meets a claim with a number that a motion
    defines, which no case can work out. `_case_for_example` compares them with each such claim
    with the example's numbers put in, as written. Inside a theorem (`caller`), it is used by it;
    the example of `@theorem` is checked once the theorem has run, and so is a stated theorem's,
    which rests on nothing for it.
    """
    found: list[Claim] = []
    for theorem in _listed(meets, "meets", "theorems"):
        if not isinstance(theorem, Usable):
            raise ChemError("`meets` takes theorems that show claims about numbers, by name")
        shown = [one for one in theorem.shown if isinstance(one, Shown) and one.rule == "numbers"]
        if not shown or any(one.given for one in shown):
            raise ChemError(
                f"theorem '{theorem.name}' in `meets` shows no claim about numbers with nothing "
                "given, at the example's numbers"
            )
        if caller is not None:
            use_theorem(theorem.name, theorem.evidence, caller, assumed=False)
        found += [claim for one in shown for claim in one.always]
    before = _now.meets
    _now.meets = [*before, *found]
    try:
        yield
    finally:
        _now.meets = before


def ends(definition: object, *, at: Sequence[object], first: object, goes: object) -> Ends:
    """In `using` of `show`: the numbers of a motion at `at` have a value, with what is so then.

    `first` is a theorem `joined(..., start=definition.starts(), first=g >= 0)` about the motion,
    with no `throughout`, that says what is so at the moment, one claim of which is that the rate
    of g is above 0. `goes` is a theorem `lasts_for(h, definition.motion, clock=...)` that says
    `g >= 0` when the clock is h. What each is given has to follow here, with `at` put in for the
    arguments, and so does where `goes` starts and that g is below 0 at the start. Then each
    number at `at` has a value, the clock is above 0 and at most h there, and each claim of
    `first` is so of the numbers. Each derivative at `at` named so far is given too.
    """
    if not isinstance(definition, Follow):
        raise ChemError("`ends` takes a motion that defines numbers, made with `follow`")
    return Ends(definition, at, first, goes)


def at_end(definition: object, *, at: Sequence[object], first: object) -> AtEnd:
    """In `using` of `show`, after `ends`: what another `joined` with `first` says at the end.

    It may be about the motion with its derivatives, from `definition.starts(tangents=True)`.
    """
    if not isinstance(definition, Follow):
        raise ChemError("`at_end` takes a motion that defines numbers, made with `follow`")
    return AtEnd(definition, at, first)
