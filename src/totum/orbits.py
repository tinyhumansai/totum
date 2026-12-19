"""Following every motion that starts in a box, with a bound on all that is rounded or left out.

Most motions have no formula. `reaches` shows what they come to all the same: it follows them in
steps of time, and each number on the way has a bound on its error.

**How.** Each number that changes, including roots, reciprocals, exponentials, and logs, gets
a polynomial in the time within a step and in the places of the start within its box. A tube
around it holds the number itself. The polynomials come from the rates, one power of time after
the other, as
Taylor did it. As they keep where in the box a motion began, a box that is stretched and turned does
not have to grow for that, and only what is bent too much for the polynomials is an error.

Errors are stretched and turned too. If each number had its own bound, the box around them would
have to grow with each turn. So there is a second box for the errors, which turns with them. After
each step `_turn` lays it along the directions in which they grew most, as Lohner did it.

**Nothing here is trusted.** It guesses polynomials, steps, and widths. `_check_reaches` in
`certificates.py` then goes through every step with whole numbers, and says why a step is right.
`reaches` is only true once that has passed. So an error here can lose a proof, but not make one.
"""

import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import isqrt

from totum.certificates import Polynomial, Refused, Tube, _elementary_tube, _value, check
from totum.errors import ChemError
from totum.evidence import assume, keep_shown
from totum.gaps import write_with_gaps
from totum.prover import (
    Claim,
    Shown,
    Unknown,
    _about_motion,
    _above,
    _as_claims,
    _ask_for_a_start,
    _choices_hold,
    _formula,
    _is_met,
    _is_plain_zero,
    _itself,
    _listed,
    _mentions,
    _Name,
    _names,
    _now,
    _rates,
    _said_of_fixed,
    _unknowns_in,
)
from totum.prover import (
    _value as _value_of,
)
from totum.units import Quantity
from totum.witness import Book, Path, Stride, atoms_to_follow, motion_unknowns

_Coefficient = dict[tuple[int, ...], int]
"""What stands before one power of time: a polynomial in the places within the box."""
_MOST_STEPS = 100_000
"""The most that `steps` can be. Each step is kept until the last, and is in the certificate, so
this bounds the memory and the file. See `docs/specs/orbits.md` for what that many steps took."""
_MUCH_SHORTER = 65536
"""A step this many times shorter than the longest one before it is taken for one of a row that
gets shorter without an end, as towards a moment at which something has no value."""


def reaches(
    rates: object,
    start: Sequence[object],
    goal: object,
    within: object,
    digits: int = 12,
    bends: int = 3,
    steps: int = 10_000,
) -> bool:
    """Show that every motion that starts in a box comes to a goal, by following all of them.

        reaches([(x, v), (v, -x)], start=[x == 1, v == 0], goal=[x == 0, v < -exact("0.99")],
                within=2)

    `rates` is as for `lasts`, with sums, products, division, roots, exp, and log. A log
    argument must stay positive along the path. `start` says where each unknown with a rate
    begins: between two numbers, as in `x >= 1, x <= 2`, or at a formula in unknowns that
    do not change, as in `x == x0`. Those need two numbers as well, in a `with given(...):`
    block around this.

    `goal` is one claim or several, which are all true at one moment. One of them can be an
    equality, and then that is the moment at which it comes true. To say when, add a clock:
    `(t, 1)` to the rates, `t == 0` to the start, and `t == 5` to the goal. `within` is how long
    to look.

    This also shows that no such motion ends before the goal, as at a collision. It does not say
    that it is the first time that the goal is met, nor what comes after.

    `digits` is about how exact each step is. `bends` is the highest power of the place within the
    box that is kept. More of either takes longer, and can follow for longer or from a wider box.

    `steps` is the most steps to take. A step is as long as `digits` allows, so this does not make
    one shorter, as `steps` of `encloses` does. It is there so that a motion with no end in sight
    is given up, and it says so when it is: a long motion needs more of them.
    """
    motion = _read("reaches", rates, start, within, digits, bends, steps)
    claims = _as_claims(goal if isinstance(goal, list | tuple) else [goal], "goal")
    _check_goal(claims)
    still = motion.still(claims)
    assume(
        [*(f"at the start: '{claim}'" for claim in motion.start), *_said_of_fixed(still)],
        sys._getframe(1).f_code,
    )
    shown = motion.shown(claims, still)
    path, _ = _follow(motion, shown, claims, [])
    shown = replace(shown, path=path)
    book = Book()
    number = book.number(shown)
    book.theorems.append({"name": "it", "file": "", "shows": [number]})
    problems = check(book.data()).problems
    if problems:
        raise ChemError(
            f"this was followed to the goal, but not closely enough to show it ({problems[0]}); "
            "ask for more digits or bends, or begin in a smaller box"
        )
    keep_shown(shown)
    return True


def arrival(
    rates: object,
    start: Sequence[object],
    goal: object,
    within: object,
    of: Sequence[object] = (),
    digits: int = 12,
    bends: int = 3,
    steps: int = 10_000,
) -> list[Claim]:
    """What `reaches` can show about the moment at which a goal is met, as a list of claims.

        arrival([(x, v), (v, -x)], start=[x == 1, v == 0], goal=x == 0, within=2)

    It bounds each formula in `of` from both sides, or else each unknown that has a rate. It shows
    nothing by itself: give the claims to `reaches`, or rounder ones that you can read.

    `digits`, `bends`, and `steps` are as for `reaches`.
    """
    motion = _read("arrival", rates, start, within, digits, bends, steps)
    claims = _as_claims(goal if isinstance(goal, list | tuple) else [goal], "goal")
    _check_goal(claims)
    asked = [_formula(one) for one in _listed(of, "of", "formulas")]
    if any(one is None for one in asked):
        raise ChemError("`of` takes formulas")
    formulas = [one for one in asked if one is not None] or motion.moving()
    shown = motion.shown(claims, motion.still([*claims, *(Claim(one, ">=") for one in formulas)]))
    _, bounds = _follow(motion, shown, claims, formulas)
    found = []
    for one, (low, high) in zip(formulas, bounds, strict=True):
        found.append(Claim(one - Quantity(low, one.dimension), ">="))
        found.append(Claim(-(one - Quantity(high, one.dimension)), ">="))
    return found


# --- What was asked. ---


@dataclass(frozen=True)
class _Motion:
    rates: dict[int, Unknown]
    start: list[Claim]
    given: list[Claim]
    within: Fraction
    digits: int
    bends: int
    steps: int

    def moving(self) -> list[Unknown]:
        """Each unknown that has a rate."""
        return [_itself(_names[number]) for number in self.rates]

    def still(self, claims: Sequence[Claim]) -> list[_Name]:
        """The unknowns without a rate. All of them are followed, so none of them may change."""
        formulas = [*self.rates.values(), *(c.of for c in (*self.start, *self.given, *claims))]
        return [one for one in motion_unknowns(formulas) if one.number not in self.rates]

    def shown(self, goal: Sequence[Claim], still: Sequence[_Name]) -> Shown:
        """What this is about to show, so far without its steps."""
        return _about_motion("reaches", self.rates, still, self.given, start=self.start, goal=goal)


def _read(
    word: str, rates: object, start: object, within: object, digits: int, bends: int, steps: int
) -> _Motion:
    changing = _rates(rates)
    _choices_hold(word, changing)
    if not changing:
        raise ChemError("nothing moves; say how each unknown changes, such as [(place, speed)]")
    if type(digits) is not int or not 1 <= digits <= 100:
        raise ChemError("`digits` is a whole number from 1 to 100")
    if type(bends) is not int or not 1 <= bends <= 10:
        raise ChemError("`bends` is a whole number from 1 to 10")
    if type(steps) is not int or not 1 <= steps <= _MOST_STEPS:
        raise ChemError(f"`steps` is a whole number from 1 to {_MOST_STEPS}")
    begins = _as_claims(_listed(start, "start", "claims"), "start")
    # What is given about something that moves may be true only at the start, so it goes there.
    fixed = [claim for claim in _now.given if not _mentions(claim.of, changing)]
    if not _has_a_state([*fixed, *begins], changing):
        raise ChemError(
            "no state was found that meets all claims of `start`. Say for each unknown that "
            "moves between which numbers it starts, as in x >= 1, x <= 2, or where, as in x == x0"
        )
    _refuse_what_cannot_start(begins, changing)
    return _Motion(changing, begins, fixed, _how_long(within, changing), digits, bends, steps)


def _refuse_what_cannot_start(begins: Sequence[Claim], changing: Mapping[int, Unknown]) -> None:
    """Refuse a start that cannot meet all that is given, and what each unknown is `above`.

    What is given about what moves is not used later, but the theorem rests on it, so it has to be
    true at the start. The middle of the box is tried first, and then any state at all.
    """
    formulas = [*changing.values(), *map(_itself, map(_names.__getitem__, changing))]
    formulas += [claim.of for claim in [*begins, *_now.given]]
    bounds = [_above(name) for name in _unknowns_in(formulas) if name.above is not None]
    if not _has_a_state([*_now.given, *begins, *bounds], changing):
        what = "all claims of `start`"
        _ask_for_a_start(begins, [], changing, what, takes_example=False, checked_later=False)


def _has_a_state(claims: Sequence[Claim], changing: Mapping[int, Unknown]) -> bool:
    """Whether a motion can begin like this at all, as anything could be said of none.

    The first equality for an unknown that has no numbers of its own says what it is, and can be met
    whatever the others are. All other claims have to be true in the middle of the box.
    """
    claims, case = list(claims), {}
    rough: set[int] = set()
    waiting = [name for name in _unknowns_in([claim.of for claim in claims])]
    for name in [*waiting]:
        alone, low, high, ruled_out = ((name.number, 1),), [], [], []
        if name.above is not None and name.number not in changing:
            low.append(name.above)
        for claim in claims:
            top = claim.of.top
            if alone in top and not claim.of.below and set(top) <= {alone, ()}:
                number = -top.get((), Fraction(0)) / top[alone]
                if claim.kind == "!=":  # Not a bound: only a number that it may not be.
                    ruled_out.append(number)
                    continue
                low += [number] if claim.kind == "==" or top[alone] > 0 else []
                high += [number] if claim.kind == "==" or top[alone] < 0 else []
        if low and high:
            point = _avoiding(max(low), min(high), ruled_out)
            if point is None:
                return False
            case[name.number] = point
            waiting.remove(name)
    while waiting:
        for name in waiting:
            says = next((claim for claim in claims if _says_what(claim, name, case)), None)
            if says is not None:
                break
        else:
            return False
        value = _value_of(says.of, {**case, name.number: Fraction(0)})
        if value.ball is not None or rough & {one.number for one in _unknowns_in([says.of])}:
            rough.add(name.number)
        case[name.number] = -value.value / says.of.top[((name.number, 1),)]
        waiting.remove(name)
        claims = [claim for claim in claims if claim is not says]
    if any(_mentions(claim.of, rough) for claim in claims):
        return False  # It is only nearly that number, so nothing can be told from it.
    return _is_met(claims, case)


def _avoiding(low: Fraction, high: Fraction, ruled_out: Sequence[Fraction]) -> Fraction | None:
    """A number from `low` to `high` that is none of `ruled_out`, the middle one if it can be.

    Of the `len(ruled_out) + 2` equal parts of the box, the points between them are more than
    the numbers ruled out, so one of them is not ruled out.
    """
    parts = len(ruled_out) + 2
    points = [(low + high) / 2, *(low + (high - low) * n / parts for n in range(1, parts))]
    return next((point for point in points if point not in ruled_out), None)


def _says_what(claim: Claim, name: _Name, case: Mapping[int, Fraction]) -> bool:
    """Whether an equality gives an unknown as a formula in others that are known."""
    alone = ((name.number, 1),)
    if claim.kind != "==" or claim.of.below or alone not in claim.of.top:
        return False
    rest = Unknown({m: n for m, n in claim.of.top.items() if m != alone}, {}, claim.of.dimension)
    return all(one.number in case for one in _unknowns_in([rest]))


def _how_long(within: object, changing: Mapping[int, Unknown]) -> Fraction:
    time = _formula(within)
    if time is None or set(time.top) != {()} or time.below or time.top[()] <= 0:
        raise ChemError("`within` is how long to look for the goal: an exact time above zero")
    for number, rate in changing.items():
        pairs = zip(_names[number].dimension, rate.dimension, strict=True)
        if not _is_plain_zero(rate) and tuple(a - b for a, b in pairs) != time.dimension:
            raise ChemError("`within` has another unit than the time in `rates`")
    return time.top[()]


def _check_goal(claims: Sequence[Claim]) -> None:
    if not claims:
        raise ChemError("say what is reached, as in goal=[x == 0, v < 0]")
    if any(claim.kind == "!=" for claim in claims):
        raise ChemError("a goal takes claims with <, <=, ==, >=, or >")
    if sum(claim.kind == "==" for claim in claims) > 1:
        raise ChemError(
            "only one claim of a goal can be an equality, as that says which moment is meant; "
            "bound the others from both sides"
        )


# --- Guessing the steps. ---


@dataclass
class _Guess:
    """One motion in the atoms of the checker, with the size of its smallest unit."""

    motion: _Motion
    kinds: list[tuple[str, Polynomial]]
    gaps: list[Polynomial]
    """Sums of unknowns, such as x - y, each of which is numbered after all atoms."""
    changes: list[Polynomial]
    """How fast each atom changes, written with gaps."""
    of: list[Polynomial]
    """What each root is of, and what each one over something is over, written with gaps."""
    known: list[tuple[str, Polynomial]]
    """What is known of the start."""
    many: int = 0
    """How many unknowns start anywhere between two numbers."""
    bits: int = 0
    order: int = 0
    moving: frozenset[int] = frozenset()
    """Which atoms are unknowns that have a rate."""
    products: list[tuple[int, ...]] = field(default_factory=list)
    """All products of atoms that the rates need, each after the one that is shorter by one."""

    @property
    def one(self) -> int:
        """1, in the smallest unit."""
        return int(2**self.bits)

    @property
    def most(self) -> tuple[int, int, int]:
        """What is kept of a product, as `Tube.times` takes it."""
        return self.order, self.motion.bends, self.many

    @property
    def nothing(self) -> tuple[int, ...]:
        """No power of time, of any place, or of any error."""
        return (0,) * (1 + self.many + len(self.motion.rates))

    def beside(self, tubes: Sequence[Tube]) -> list[Tube]:
        """The tubes of all atoms, and after them that of each gap."""
        return [*tubes, *(_value(gap, tubes, self.most) for gap in self.gaps)]

    def degree(self, powers: tuple[int, ...]) -> int:
        """The degree of a term without time. Errors count so much that they stay alone."""
        return sum(powers[: self.many]) + self.motion.bends * sum(powers[self.many :])


def _follow(
    motion: _Motion, shown: Shown, goal: Sequence[Claim], of: Sequence[Unknown]
) -> tuple[Path, list[tuple[Fraction, Fraction]]]:
    """Steps that lead to the goal, and what the formulas in `of` are between there."""
    table, changes = atoms_to_follow(shown, of)
    count = len(table.atoms)
    unknowns = [n for n, atom in enumerate(table.atoms) if atom.kind == "unknown"]
    gaps, formulas = write_with_gaps(count, unknowns, [*changes, *(a.of for a in table.atoms)])
    changes, made = formulas[:count], formulas[count:]
    guess = _Guess(
        motion,
        [(atom.kind, atom.of) for atom in table.atoms],
        gaps,
        changes,
        made,
        [(claim.kind, table.formula(claim.of)) for claim in [*motion.given, *motion.start]],
    )
    wanted = [(claim.kind, table.formula(claim.of)) for claim in goal]
    formulas = [table.formula(one) for one in of]
    prefixes = {
        tuple(atoms[: n + 1])
        for change in changes
        for atoms in map(_spread, change)
        for n in range(len(atoms))
    }
    guess.products = sorted(prefixes, key=lambda atoms: (len(atoms), atoms))
    guess.order = motion.digits + 4
    guess.moving = frozenset(table.name(_names[number]) for number in motion.rates)
    texts = [atom.name for atom in table.atoms]
    tubes = _begin(guess, texts)
    path = Path(
        len(guess.nothing) - 1, guess.most, guess.bits, [], gaps=gaps, changes=changes, of=made
    )
    back: list[list[int]] | None = None
    scale: list[int] = []
    crossed = next((formula for kind, formula in wanted if kind == "=="), None)
    others = [one for one in wanted if one[0] != "=="]
    time, long, longest = Fraction(0), motion.within / 16, Fraction(0)
    missed = ""
    apart, unsure, outgrown = False, "", ""
    while time < motion.within:
        if len(path.steps) == motion.steps:
            raise _out_of_steps(motion, time, missed + outgrown)
        rest = motion.within - time
        long = min(_short(long), rest)
        step = _step(guess, tubes, long)
        # Towards a moment at which something has no value, the steps get shorter without an end.
        # How short is too short is told from the motion, and not from how long one looks. A step
        # that ends with the time is as short as what was left, which says nothing of the motion.
        if step is None:
            raise _lost(time, missed)
        if step.time < rest and step.time * _MUCH_SHORTER < longest:
            raise _too_short(time, missed)
        step = replace(step, turned=back)
        scale = scale or [max(1, tube.size()) for tube in step.start]
        sooner = None
        if crossed is None:
            ready = [tube.at(1) for tube in step.tubes()]
            if all(_is_shown(kind, _value(of, ready, guess.most)) for kind, of in others):
                path.steps.append(step)
                return path, _bounds(guess, formulas, ready)
        else:
            when, sooner, near = _crossing(guess, tubes, step, crossed)
            if when:
                there = [tube.when(when, guess.most) for tube in step.tubes()]
                if all(_is_shown(kind, _value(of, there, guess.most)) for kind, of in others):
                    path.steps.append(step)
                    return replace(path, when=when), _bounds(guess, formulas, there)
                before = _about(time + step.time)
                missed = f" The equality came true before {before}, but the rest was not shown."
            elif near and apart and not unsure:
                unsure = _about(time)
            # A motion may begin where the equality holds. It has to leave before it can come there.
            apart = apart or not near
        long = step.time if sooner else step.time * 5 / 4
        step = replace(sooner, turned=back) if sooner else step
        path.steps.append(step)
        time += step.time
        longest = max(longest, step.time)
        turned = _turn(guess, [tube.at(1) for tube in step.tubes()], scale)
        if turned is None:
            raise _lost(time, missed)
        tubes, back, out = turned
        if out and not outgrown:
            # If track is lost, that says so already. Else the steps get short, or the goal is
            # missed, and neither says why.
            outgrown = (
                f" From {_about(time)} on, an error was too wide for the box of the errors, and "
                "grew faster than the motions do. More digits keep it in for longer, and so does a "
                "start in a smaller box."
            )
    if missed or crossed is None:
        told = (
            f"the goal was not met by all of the motions at one moment within the time.{missed} "
            "Look at `arrival(...)` for what can be shown, begin in a smaller box, or raise "
            "`within`"
        )
    elif unsure:
        told = (
            f"the equality in the goal may have come true after {unsure} of the time in `rates`, "
            "but the tube of the motions was too wide to show when for all of them; ask for more "
            "digits, begin in a smaller box, or raise `within`"
        )
    else:
        told = (
            "the equality in the goal did not surely come true within the time; raise `within`, "
            "begin in a smaller box, or check the goal"
        )
    raise ChemError(told + outgrown)


def _lost(time: Fraction, missed: str) -> ChemError:
    return ChemError(
        f"lost track of the motions after {_about(time)} of the time in `rates`: their tube grew "
        "too wide, or they came close to where something has no value. Begin in a smaller box, or "
        f"ask for more digits or bends.{missed}"
    )


def _too_short(time: Fraction, missed: str) -> ChemError:
    """A wide tube asks for short steps, and so does a collision. This cannot tell which it was."""
    return ChemError(
        f"lost track of the motions after {_about(time)} of the time in `rates`: the steps had to "
        f"be more than {_MUCH_SHORTER} times shorter than the longest one before. That is so near "
        "a moment at which something has no value, such as a collision, and once the tube of the "
        "motions has grown wide. More digits, more bends, or a smaller box keep the tube narrow, "
        f"but do not help at a collision.{missed}"
    )


def _out_of_steps(motion: _Motion, time: Fraction, missed: str) -> ChemError:
    """Nothing went wrong with the motion: it is only longer than the steps that were allowed.

    So this does not advise what `_lost` does. More digits would make each step cost more, and get
    no further.
    """
    needed = _rounded_up(motion.steps * motion.within / time)
    more = (
        f": ask for more with `steps={needed}`, or lower `within` if the goal comes sooner"
        if needed <= _MOST_STEPS
        else f", which is more than the {_MOST_STEPS} that `steps` can be: lower `within`"
    )
    return ChemError(
        f"ran out of steps after {_about(time)} of the time in `rates`: {motion.steps} steps were "
        "taken, and the motions were still followed. With steps as long as these, all of `within` "
        f"takes about {needed} steps{more}.{missed}"
    )


def _rounded_up(number: Fraction) -> int:
    """The next whole number that has two digits and then zeros."""
    whole, unit = number.__ceil__(), 1
    while whole > 99 * unit:
        unit *= 10
    return -(-whole // unit) * unit


def _short(time: Fraction) -> Fraction:
    """A little less time, as a number that is short to write down."""
    unit = Fraction(1, 4096)
    while unit * 4096 > time:
        unit /= 2
    while unit * 8192 < time:
        unit *= 2
    return (time / unit).__floor__() * unit


def _about(number: Fraction) -> str:
    return str(Quantity(Fraction(round(number * 1000), 1000)))


def _spread(monomial: tuple[tuple[int, int], ...]) -> list[int]:
    return [atom for atom, power in monomial for _ in range(power)]


def _is_shown(kind: str, value: Tube) -> bool:
    least = value.least()
    return least > 0 or (kind == ">=" and least == 0)


def _bounds(
    guess: _Guess, formulas: Sequence[Polynomial], tubes: Sequence[Tube]
) -> list[tuple[Fraction, Fraction]]:
    """Two numbers for each formula, rounded away from it to about what is known."""
    found = []
    for of in formulas:
        value = _value(of, tubes, guess.most)
        low = Fraction(value.least(), guess.one)
        high = Fraction(-Tube({}, 0, guess.one).plus(value, -1).least(), guess.one)
        unit = Fraction(1)
        while unit * 20 > high - low and unit > Fraction(1, guess.one):
            unit /= 10
        while unit * 200 < high - low:
            unit *= 10
        found.append(((low / unit).__floor__() * unit, (high / unit).__ceil__() * unit))
    return found


# --- The start. ---


def _begin(guess: _Guess, names: Sequence[str]) -> list[Tube]:
    """A tube for each atom that holds all that the start allows."""
    boxes: dict[int, tuple[Fraction, Fraction]] = {}
    equal: dict[int, list[Polynomial]] = {}
    for atom, (kind, _) in enumerate(guess.kinds):
        if kind == "unknown":
            low, high, equal[atom] = _between(atom, guess.known)
            if low is not None and high is not None:
                boxes[atom] = (low, high)
            elif not equal[atom]:
                raise ChemError(
                    f"nothing says between which numbers {names[atom]} starts; add both to "
                    "`start`, or to `with given(...):` if it never changes"
                )
    wide = [atom for atom, (low, high) in boxes.items() if low < high]
    guess.many = len(wide)
    sizes = [max(abs(low), abs(high)) for low, high in boxes.values()]
    least = min((size for size in sizes if size), default=Fraction(1))
    # What is small needs a small unit, and so does one over what is large.
    far = max(1 / min(least, Fraction(1)), *sizes, Fraction(1))
    guess.bits = 4 * guess.motion.digits + 24 + far.__ceil__().bit_length()
    tubes: dict[int, Tube] = {}
    waiting = list(range(len(guess.kinds)))
    while waiting:
        left = []
        for atom in waiting:
            kind, of = guess.kinds[atom]
            if atom in boxes:
                low, high = boxes[atom]
                terms = {guess.nothing: round((low + high) / 2 * guess.one)}
                if low < high:
                    place = wide.index(atom) + 1
                    powers = tuple(int(n == place) for n in range(len(guess.nothing)))
                    terms[powers] = ((high - low) / 2 * guess.one).__ceil__()
                exact = ((low + high) / 2 * guess.one).denominator == 1
                tubes[atom] = Tube(terms, 0 if exact else 1, guess.one)
                continue
            options = equal.get(atom, [of])
            ready = next((o for o in options if _all_atoms(o) <= tubes.keys()), None)
            if ready is None:
                left.append(atom)
                continue
            everything = _in_order(tubes, len(guess.kinds), guess)
            if kind != "unknown":
                ready, everything = guess.of[atom], guess.beside(everything)
            value = _value(ready, everything, guess.most)
            found = value if kind == "unknown" else _solve(guess, kind, value)
            if found is None:
                raise ChemError(
                    "a formula in `rates` or in the goal may have no value at the start; begin in "
                    "a smaller box"
                )
            tubes[atom] = found
        if len(left) == len(waiting):
            raise ChemError(f"nothing says where {names[left[0]] or 'a formula'} starts")
        waiting = left
    return _in_order(tubes, len(guess.kinds), guess)


def _in_order(tubes: Mapping[int, Tube], many: int, guess: _Guess) -> list[Tube]:
    nothing = Tube({guess.nothing: 0}, 0, guess.one)
    return [tubes.get(atom, nothing) for atom in range(many)]


def _all_atoms(a: Polynomial) -> set[int]:
    return {atom for monomial in a for atom, _ in monomial}


def _between(
    atom: int, known: Sequence[tuple[str, Polynomial]]
) -> tuple[Fraction | None, Fraction | None, list[Polynomial]]:
    """The two numbers that an unknown starts between, and the formulas that it is equal to."""
    low: list[Fraction] = []
    high: list[Fraction] = []
    equal: list[Polynomial] = []
    alone = ((atom, 1),)
    for kind, of in known:
        times = of.get(alone)
        if not times or kind == "!=":
            continue
        rest = {monomial: -number / times for monomial, number in of.items() if monomial != alone}
        if set(rest) <= {()}:
            number = rest.get((), Fraction(0))
            low += [number] if kind == "==" or times > 0 else []
            high += [number] if kind == "==" or times < 0 else []
        elif kind == "==" and atom not in _all_atoms(rest):
            equal.append(rest)
    return max(low, default=None), min(high, default=None), equal


def _solve(guess: _Guess, kind: str, of: Tube) -> Tube | None:
    """A tube for a derived atom over the argument tube.

    It gives nothing if there may be no such number.
    """
    one, most = guess.one, guess.most
    if kind in ("exp", "log"):
        try:
            return _elementary_tube(kind, of, most)
        except Refused:
            return None
    nothing = guess.nothing
    middle = of.terms.get(nothing, 0)
    unit, plain = Tube({nothing: one}, 0, one), Tube(of.terms, 0, one)
    if not middle or (kind == "root" and middle < 0):
        return None
    over = Tube(
        {nothing: one * one // (middle if kind == "inverse" else isqrt(middle * one))}, 0, one
    )
    for _ in range(guess.motion.bends.bit_length() + 1):
        if kind == "inverse":  # i + i (1 - i D)
            gap = unit.plus(over.times(plain, most), -1)
            over = over.plus(over.times(gap, most))
        else:  # For one over the root: i + i (1 - i^2 p) / 2
            gap = unit.plus(over.times(over, most).times(plain, most), -1)
            more = over.times(gap, most)
            over = over.plus(Tube({p: n // 2 for p, n in more.terms.items()}, 0, one))
        over = Tube(over.terms, 0, one)
    found = over if kind == "inverse" else Tube(over.times(plain, most).terms, 0, one)
    # How wide the tube has to be, as `_check_start` asks for it.
    if kind == "inverse":
        below = max(of.least(), Tube({}, 0, one).plus(of, -1).least())
        gap = found.times(of, most).plus(unit, -1)
    else:
        below = found.least()
        gap = found.times(found, most).plus(of, -1)
    if below <= 0 or (kind == "root" and of.least() < 0):
        return None
    return Tube(found.terms, (gap.size() + gap.off) * one // below + 1, one)


# --- One step. ---


def _step(guess: _Guess, tubes: Sequence[Tube], long: Fraction) -> Stride | None:
    """A step of at most some time, or nothing if none was found."""
    series = _series(guess, tubes, long)
    for _ in range(60):
        while not _is_short_enough(guess, series):
            long *= Fraction(3, 4)
            series = _shortened(series, Fraction(3, 4))
        step = _tried(guess, tubes, series, long)
        if step:
            return step
        long /= 2
        series = _shortened(series, Fraction(1, 2))
    return None


def _series(guess: _Guess, tubes: Sequence[Tube], long: Fraction) -> list[list[_Coefficient]]:
    """What stands before each power of time, for each atom, from the law of motion."""
    one = guess.one
    series = [[{powers[1:]: n for powers, n in tube.terms.items()}] for tube in tubes]
    products: dict[tuple[int, ...], list[_Coefficient]] = {
        (atom,): found for atom, found in enumerate(series)
    }
    apart: list[list[_Coefficient]] = [[_of_gap(gap, series, 0, one)] for gap in guess.gaps]
    products |= {(len(series) + at,): found for at, found in enumerate(apart)}
    for product in guess.products:
        products.setdefault(product, [])
    bends = guess.motion.bends

    def lowest_first(one: _Coefficient) -> list[tuple[int, tuple[int, ...], int]]:
        return sorted((guess.degree(powers), powers, number) for powers, number in one.items())

    sorted_by = [[lowest_first(one) for one in found] for found in [*series, *apart]]
    for power in range(guess.order):
        for product in guess.products:
            if len(product) > 1:
                some = products[product[:-1]]
                total: _Coefficient = {}
                for n in range(power + 1):
                    others = sorted_by[product[-1]][power - n]
                    for p, a in some[n].items():
                        left = bends - guess.degree(p)
                        for degree, q, b in others:
                            if degree > left:
                                break
                            powers = tuple(map(int.__add__, p, q, strict=True))
                            total[powers] = total.get(powers, 0) + a * b
                products[product].append({powers: n // one for powers, n in total.items()})
        for atom, change in enumerate(guess.changes):
            sums: dict[tuple[int, ...], Fraction] = {}
            for monomial, number in change.items():
                scale = number * long / (power + 1)
                if monomial:
                    for powers, n in products[tuple(_spread(monomial))][power].items():
                        sums[powers] = sums.get(powers, Fraction(0)) + scale * n
                elif not power:
                    nothing = guess.nothing[1:]
                    sums[nothing] = sums.get(nothing, Fraction(0)) + scale * one
            series[atom].append({powers: round(n) for powers, n in sums.items() if round(n)})
            sorted_by[atom].append(lowest_first(series[atom][-1]))
        for at, gap in enumerate(guess.gaps):
            apart[at].append(_of_gap(gap, series, power + 1, one))
            sorted_by[len(series) + at].append(lowest_first(apart[at][-1]))
    return series


def _of_gap(
    gap: Polynomial, series: list[list[_Coefficient]], power: int, one: int
) -> _Coefficient:
    """What stands before one power of time in a gap, which is a sum of unknowns."""
    total: dict[tuple[int, ...], Fraction] = {}
    for monomial, number in gap.items():
        if monomial:
            [(atom, _)] = monomial
            for powers, n in series[atom][power].items():
                total[powers] = total.get(powers, Fraction(0)) + number * n
        elif not power:
            nothing = (0,) * len(next(iter(series[0][0])))
            total[nothing] = total.get(nothing, Fraction(0)) + number * one
    return {powers: round(n) for powers, n in total.items()}


def _shortened(series: list[list[_Coefficient]], by: Fraction) -> list[list[_Coefficient]]:
    return [
        [{p: round(n * by**power) for p, n in one.items()} for power, one in enumerate(found)]
        for found in series
    ]


def _size(one: _Coefficient) -> int:
    return sum(map(abs, one.values()))


def _is_short_enough(guess: _Guess, series: list[list[_Coefficient]]) -> bool:
    """Whether what comes after the last power is likely to be small enough."""
    for found in series:
        whole = max(map(_size, found))
        last = max(_size(found[-1]), _size(found[-2]))
        if last * 10**guess.motion.digits > whole and last > 1:
            return False
    return True


def _tried(
    guess: _Guess, tubes: Sequence[Tube], series: list[list[_Coefficient]], long: Fraction
) -> Stride | None:
    """The step with these polynomials, if a width is found that no motion can leave.

    What the rate of each is off by depends on how wide all tubes are. So begin with no width, see
    how far off the rates are, take that as the next width, and go on until it no longer grows.
    """
    one = guess.one
    start = [
        Tube(
            {
                (power, *p): n
                for power, c in enumerate(found)
                for p, n in c.items()
                if n or not power
            }
            or {guess.nothing: 0},
            tube.off,
            one,
        )
        for found, tube in zip(series, tubes, strict=True)
    ]
    exact = guess.beside([Tube(tube.terms, 0, one) for tube in start])
    made: dict[tuple[int, ...], Tube] = {}
    off: dict[tuple[int, ...], int]
    rates = [{m: n * long for m, n in change.items()} for change in guess.changes]
    gaps = [
        _value(rate, exact, guess.most, made).plus(tube.slope(), -1)
        for rate, tube in zip(rates, start, strict=True)
    ]
    rests = [gap.size() + gap.off for gap in gaps]
    sizes = {product: tube.size() for product, tube in made.items()}
    sizes |= {(atom,): tube.size() for atom, tube in enumerate(exact)}
    grow = [2 * rest + 2 if rate else 0 for rest, rate in zip(rests, rates, strict=True)]
    for _ in range(40):
        off = {
            (atom,): tube.off + more
            for atom, (tube, more) in enumerate(zip(start, grow, strict=True))
        }
        for at, gap in enumerate(guess.gaps, start=len(start)):
            wide = sum((abs(n) * off[(m[0][0],)]).__ceil__() + 1 for m, n in gap.items() if m)
            off[(at,)] = exact[at].off + wide
        for product in guess.products:
            if len(product) > 1:
                rest, last = product[:-1], product[-1:]
                cross = off[rest] * sizes[last] + off[last] * (sizes[rest] + off[rest])
                off[product] = made[product].off + cross // one + 2
        needed = [
            rest
            + sum((abs(n) * off[tuple(_spread(m))]).__ceil__() + 1 for m, n in rate.items() if m)
            for rest, rate in zip(rests, rates, strict=True)
        ]
        fits = all(
            not rate or need < more for rate, need, more in zip(rates, needed, grow, strict=True)
        )
        if fits:
            stride = Stride(long, start, grow)
            logs = [guess.of[n] for n, (kind, _) in enumerate(guess.kinds) if kind == "log"]
            if logs:
                around = guess.beside(stride.tubes())
                if any(_value(of, around, guess.most).least() <= 0 for of in logs):
                    return None
            return stride
        grow = [
            max(more, need + need // 8 + 2) if rate else 0
            for rate, need, more in zip(rates, needed, grow, strict=True)
        ]
        if any(
            more > max(one, size)
            for more, size in zip(grow, (t.size() for t in exact[: len(grow)]), strict=True)
        ):
            return None
    return None


# --- The box of the errors. ---


_FINE = 1 << 80


def _turn(
    guess: _Guess, old: Sequence[Tube], scale: Sequence[int]
) -> tuple[list[Tube], list[list[int]], bool] | None:
    """New tubes that hold the old ones, with all errors in a box that lies along them.

    See `_turned` in `certificates.py` for why that is enough. `scale` has a usual size of each
    atom, so that metres and kilograms can be compared. It gives nothing if a root or something that
    is divided by has come too close to zero. With the tubes come the numbers for the checker, and
    whether an error was too wide for the box.

    **How wide the box is.** Let g be the gap of each atom that moves: what it is off from the part
    of its tube that has no error. A gap has a number g[p] for each old error p, and its `off`. A
    new error lies along a direction q. It is the sum of q g / s over the atoms, with their scales
    s, divided by its width w. The checker gets this as whole numbers C = q `one`^3 // (`_FINE` s
    w), in `back`. For the error to be from -1 to 1, it asks that

        the sum over p of |the sum of C g[p]|, and the sum of |C| `off`, are at most `one`^2 in all.

    Were nothing rounded, the left side would be S `one`^2 / (`_FINE` w), where S is the sum over p
    of |the sum of q g[p] `one` / s|, and the sum of |q| `off` `one` / s. So w = S / `_FINE` would
    do, which is how far the gaps go along q. Three things are rounded, each by less than 1:

    - Each q g[p] `one` // s in `sums`, down. So for each p, the true sum is less than `size` more
      than what was found.
    - Each |q| `off` `one` // s in `sums`, down. For that, 1 is added to it.
    - Each C, down. With numbers that are off by less than 1, the left side is off by less than
      the sizes of all gaps and their `off`, which is `missing`.

    So the left side is at most R `one`^2 / (`_FINE` w) + `missing`, where R is the sum of `sums`
    and `size` for each p. This is at most `one`^2 for w = R `one`^2 / (`_FINE` (`one`^2 -
    `missing`)), rounded up, and that is the width. The first two are not a unit together, as
    `_FINE` is large. The third is a share of the width, `missing` / `one`^2, which is how wide the
    errors are over `one`. With 12 digits `one` is 2^73 at least, so errors that add up to 1 make
    the box wider by one part in 2^73. So the box is a unit or two wider than the gaps along it, and
    how many steps there are does not matter.

    A width has 20 bits at least, so that `times` has some digits. What is rounded in `times`, and
    what the directions are off from a right angle, needs no room in the box. It is `missed`, which
    is found as the checker finds it, and is the `off` of the new tube.

    **Out of the box.** The numbers C are about `one`^2 over the gap. For a gap of more than
    `one`^2 they would be less than 1, so whole numbers cannot say them. An atom whose gap is more
    than `one`^2 / (2 `size`) is `outside`: its C are 0, no new error is in its tube, and its gap is
    the `off` of that. Its error then grows as fast as a bound without a direction does. The others
    keep their box, and their `missing` is at most half of `one`^2, so no width is more than twice
    what the gaps are along it. With 12 digits, such a gap is an error of about 10^21, as of a
    number that has grown from 1 to 10^32.
    """
    one, first = guess.one, 1 + guess.many
    moving = sorted(guess.moving)
    size = len(moving)
    plain = [{p: n for p, n in tube.terms.items() if not any(p[first:])} for tube in old]
    gaps = [
        Tube({p: n for p, n in old[atom].terms.items() if any(p[first:])}, old[atom].off, one)
        for atom in moving
    ]
    outside = [2 * size * (gap.size() + gap.off) > one * one for gap in gaps]
    inner = [Tube({}, 0, one) if out else gap for gap, out in zip(gaps, outside, strict=True)]
    missing = sum(gap.size() + gap.off for gap in inner)
    places = sorted({powers for gap in inner for powers in gap.terms})
    columns = [
        [gap.terms.get(p, 0) * _FINE // scale[a] for a, gap in zip(moving, inner, strict=True)]
        for p in places
    ]
    along = _directions(columns, size)
    # Each error is what is left along its direction, over the most that this can be.
    wide = []
    for row in along:
        sums = [
            abs(
                sum(
                    q * gap.terms.get(p, 0) * one // scale[a]
                    for q, a, gap in zip(row, moving, inner, strict=True)
                )
            )
            for p in places
        ]
        sums += [
            abs(q) * gap.off * one // scale[a] + 1
            for q, a, gap in zip(row, moving, inner, strict=True)
        ]
        most = (sum(sums) + len(places) * size) * one * one
        wide.append(max(-(-most // (_FINE * (one * one - missing))), 1 << 20))
    back = [
        [
            0 if out else q * one**3 // (_FINE * scale[a] * w)
            for q, a, out in zip(row, moving, outside, strict=True)
        ]
        for row, w in zip(along, wide, strict=True)
    ]
    times = [
        [
            0 if out else row[at] * w * scale[a] // (_FINE * one)
            for row, w in zip(along, wide, strict=True)
        ]
        for at, (a, out) in enumerate(zip(moving, outside, strict=True))
    ]
    tubes: dict[int, Tube] = {}
    for atom, (kind, _) in enumerate(guess.kinds):
        if kind != "unknown":
            continue
        tubes[atom] = Tube(plain[atom], old[atom].off, one)
        if atom in moving:
            at = moving.index(atom)
            errors = {
                tuple(int(n == first + e) for n in range(len(guess.nothing))): number
                for e, number in enumerate(times[at])
                if number
            }
            missed = 0
            for n, gap in enumerate(gaps):
                product = sum(b * row[n] for b, row in zip(times[at], back, strict=True))
                missed += abs(one * one * (at == n) - product) * (gap.size() + gap.off)
            tubes[atom] = Tube({**plain[atom], **errors}, -(-missed // (one * one)), one)
    for atom, (kind, _) in enumerate(guess.kinds):  # Each comes after those that it is made of.
        if kind != "unknown":
            beside = guess.beside(_in_order(tubes, len(guess.kinds), guess))
            value = _value(guess.of[atom], beside, guess.most)
            found = _solve(guess, kind, value)
            if found is None:
                return None
            tubes[atom] = found
    return _in_order(tubes, len(guess.kinds), guess), back, any(outside)


def _directions(columns: Sequence[Sequence[int]], size: int) -> list[list[int]]:
    """As many directions as there are unknowns, each at a right angle to the others.

    They come from the columns, as Gram and Schmidt did it. All have length 1, in units of 1 /
    `_FINE`. The next one is always from the column that has most left outside the directions before
    it. No column then reaches further along a direction than the one that it came from, so the box
    is at most as many times wider as there are columns. The longest column would not do: near a
    close pass most columns point nearly the same way. Little is left of the second longest, and the
    others may reach much further along that little than it does itself.
    """
    found: list[list[int]] = []
    left = [list(column) for column in columns]
    while left and len(found) < size:
        best = max(range(len(left)), key=lambda n: _square(left[n]))
        one = _apart_from(found, _of_length_one(left.pop(best)))
        if not any(one):
            break  # Nothing is left of any column.
        found.append(one)
        left = [_less(column, one) for column in left]
    for at in range(size):
        one = _apart_from(found, [_FINE * (n == at) for n in range(size)])
        if any(one) and len(found) < size:
            found.append(one)
    return found


def _apart_from(found: Sequence[Sequence[int]], one: list[int]) -> list[int]:
    """What is left of a direction at a right angle to others, with length 1, or zeros if nothing.

    Less than a millionth of it counts as nothing, as it may be all from what was rounded.
    """
    for _ in range(2):  # Once more for what was rounded.
        for other in found:
            one = _less(one, other)
    return _of_length_one(one) if _square(one) > _FINE * _FINE >> 40 else [0] * len(one)


def _less(one: Sequence[int], other: Sequence[int]) -> list[int]:
    """What is left of something without its share along a direction."""
    share = sum(x * y for x, y in zip(one, other, strict=True)) // _FINE
    return [x - share * y // _FINE for x, y in zip(one, other, strict=True)]


def _square(column: Sequence[int]) -> int:
    return sum(x * x for x in column)


def _of_length_one(column: Sequence[int]) -> list[int]:
    length = isqrt(_square(column))
    return [x * _FINE // length if length else 0 for x in column]


# --- The moment at which something is zero. ---


def _crossing(
    guess: _Guess, tubes: Sequence[Tube], step: Stride, of: Polynomial
) -> tuple[Tube | None, Stride | None, bool]:
    """When a formula passes through zero in a step, from 0 to 1, for each place in the box.

    If only some of the motions have passed by its end, this gives a shorter step to go on with, so
    that all of them pass in the next. The last says whether it may be zero in this step at all.
    """
    one, most = guess.one, guess.most
    value = _value(of, step.tubes(), most)
    nothing = Tube({}, 0, one)
    side = 1 if value.at(0).least() > 0 else -1
    if nothing.plus(value.at(0), side).least() <= 0:
        return None, None, True  # It begins there, so wait until it has left.
    cells = 64
    passed = next(
        (
            n
            for n in range(1, cells + 1)
            if nothing.plus(_at(value, Fraction(n, cells)), side).least() <= 0
        ),
        None,
    )
    if passed is None:
        return None, None, False
    when = _moment(guess, value, side)
    if when:
        return when, None, True
    # Stop well before the first one passes, so that the next step has room on both sides.
    stop = (passed - 1) * 3 // 4
    if not stop:
        return None, None, True
    return None, _step_of(guess, tubes, step.time * Fraction(stop, cells)), True


def _moment(guess: _Guess, value: Tube, side: int) -> Tube | None:
    """The time at which something passes through zero, as a polynomial in the places."""
    one, most = guess.one, guess.most
    middle = [0] * (max(powers[0] for powers in value.terms) + 1)
    for powers, number in value.terms.items():
        if not any(powers[1:]):
            middle[powers[0]] = number

    def at_middle(time: int, slope: bool = False) -> int:
        total = 0
        for power in range(len(middle) - 1, int(slope) - 1, -1):
            total = total * time // one + middle[power] * (power if slope else 1)
        return total

    cells = [one * n // 64 for n in range(65)]
    late = next((time for time in cells if at_middle(time) * side <= 0), None)
    if not late:
        return None
    early = late - one // 64
    while late - early > 1:
        half = (early + late) // 2
        early, late = (half, late) if at_middle(half) * side > 0 else (early, half)
    slope = at_middle(late, slope=True)
    if slope * side >= 0:
        return None
    time = Tube({guess.nothing: late}, 0, one)
    for _ in range(2 * guess.motion.bends + 2):  # Each time, one more power of a place is right.
        gap = value.when(time, most)
        time = time.plus(Tube({p: -n * one // slope for p, n in gap.terms.items()}, 0, one))
    gap = value.when(time, most)
    off = 2 * (gap.size() + gap.off) * one // abs(slope) + 2
    for _ in range(8):
        when = Tube(time.terms, off, one)
        if min(when.least(), Tube({guess.nothing: one}, 0, one).plus(when, -1).least()) < 0:
            return None
        sooner, later = (value.when(_later(time, more), most) for more in (-off, off))
        room = value.off // 8  # The checker puts it in another order, and so rounds in another.
        if min(_on(sooner, side), _on(later, -side)) > room:
            return when
        off *= 2
    return None


def _on(value: Tube, side: int) -> int:
    """How far something is above zero at least, or below it if `side` is -1."""
    return Tube({}, 0, value.one).plus(value, side).least()


def _later(time: Tube, by: int) -> Tube:
    nothing = (0,) * len(next(iter(time.terms)))
    return time.plus(Tube({nothing: by}, 0, time.one))


def _step_of(guess: _Guess, tubes: Sequence[Tube], long: Fraction) -> Stride | None:
    """A step of just this time."""
    return _tried(guess, tubes, _series(guess, tubes, long), long)


def _at(value: Tube, time: Fraction) -> Tube:
    """What a tube is at one time within the step, nearly."""
    total: dict[tuple[int, ...], int] = {}
    for powers, number in value.terms.items():
        rest = (0, *powers[1:])
        total[rest] = total.get(rest, 0) + round(number * time ** powers[0])
    return Tube(total, value.off, value.one)
