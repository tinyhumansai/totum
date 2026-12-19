"""A motion followed in boxes from one exact start, for a stretch of time: `encloses`.

A differential equation `x' = f(x)` with a smooth rate `f` has a unique local solution
from every start in its domain. This does not say how long that is, or where it goes.
`encloses` says both, for one exact start and a time, with boxes that it checks by Picard and
Lindelof: in a box, the map that takes a path to the start plus the integral of `f` along it
stays in the box, and shrinks distances. So there is one path, and it never leaves the box.

**Nothing here is trusted.** It guesses the length of each step and each box, with exact numbers.
`_check_encloses` in `certificates.py` works out everything again, and `encloses` is only true once
that has passed. So an error here can lose a proof, but not make one.

**Next to `reaches`.** That one follows every motion from a box, with Taylor polynomials, to a
goal at one moment, and says nothing between. This one starts from one point, and says where the
motion is at every moment of an interval, as boxes. It keeps boxes between steps and uses a
Taylor bound at each step's end.
"""

import sys
from collections.abc import Mapping, Sequence
from dataclasses import replace
from fractions import Fraction
from math import ceil, floor

from totum.certificates import (
    Atom,
    Interval,
    Polynomial,
    Refused,
    _end_of_step,
    _flow_box,
    _flow_derivatives,
    _interval_of,
    check,
)
from totum.errors import ChemError
from totum.evidence import assume, keep_shown
from totum.orbits import _how_long, _refuse_what_cannot_start
from totum.prover import (
    Claim,
    Unknown,
    _about_motion,
    _all_names_in,
    _as_claims,
    _choices_hold,
    _forgotten,
    _formula,
    _is_unknown,
    _itself,
    _listed,
    _Name,
    _names,
    _names_in,
    _rates,
    _said_of_fixed,
    _said_of_forgotten,
    _unknowns_in,
    set_aside,
)
from totum.prover_motion import Shown
from totum.units import Quantity
from totum.witness import Book, Enclosure, enclosure_rates, motion_denominators, motion_unknowns

_MOST_STEPS = 4000
_TOO_BIG = 2**60
_Box = dict[int, Interval]


def encloses(
    rates: object,
    start: Sequence[object],
    time: object,
    goal: Sequence[object] = (),
    always: Sequence[object] = (),
    digits: int = 12,
    steps: int = 1,
) -> bool:
    """Show where the one motion from an exact start is, for a stretch of time, as boxes.

        encloses([(x, v), (v, -x)], start=[x == 1, v == 0], time=1,
                 goal=[x > exact("0.5"), x < exact("0.6")], always=[x > 0, x <= 1])

    `rates` is as for `lasts`, with sums, products, division, exp and log. Every step must
    keep the arguments of logs positive and denominators away from zero. `start` gives each
    unknown's exact starting number, as in `x == 1`, including those without rates.

    It shows that there is one motion from there, for the whole `time`, and that it meets each
    claim of `goal` at the end of the time, and each claim of `always` at every moment from 0 to
    the end. A claim is `>`, `>=`, `<` or `<=`. Each is shown from boxes that hold the motion, so a
    claim that is true but finer than the boxes is refused. `digits` is how fine the ends of each
    box are: a multiple of 1 / 16^digits. `steps` is how many steps to use at least: more of them
    make the boxes at the end narrower, at the cost of time. It takes more where it has to.

    It says nothing of any other start, or of a time past the end. As the first temporal link in
    `joined`, its `goal` and `always` claims are available at the certified end time. The `always`
    claims are not carried past that time. No later theorem can reuse the enclosure from another
    start.
    """
    motion = _read("encloses", rates, start, time, digits, steps)
    claims = {word: _claims(found, word) for word, found in (("goal", goal), ("always", always))}
    still = [*motion.still(claims["goal"], claims["always"])]
    assume(
        [*(f"at the start: '{claim}'" for claim in motion.begins), *_said_of_fixed(still)],
        sys._getframe(1).f_code,
    )
    keep_shown(_checked_enclosure(motion, still, claims["goal"], claims["always"]))
    return True


def _checked_enclosure(
    motion: _Motion, still: Sequence[_Name], goal: Sequence[Claim], always: Sequence[Claim]
) -> Shown:
    """Follow the motion and have the certificate checker replay the enclosure."""
    shown = _about_motion(
        "encloses",
        motion.rates,
        still,
        [],
        start=motion.begins,
        always=always,
        goal=goal,
    )
    shown = replace(shown, path=_follow(motion, shown)[0])
    book = Book()
    number = book.number(shown)
    book.theorems.append({"name": "it", "file": "", "shows": [number]})
    problems = check(book.data()).problems
    if problems:
        raise ChemError(
            f"the motion was followed, but not closely enough to show this ({problems[0]}); "
            "ask for more digits, a shorter time, or claims that are less fine"
        )
    return shown


def _check_motion_example(statement: Shown, case: Mapping[int, Fraction], time: object) -> None:
    """Check a bounded run without adding its claims to the enclosing theorem's proof."""
    assert statement.rates is not None
    rates = [(_itself(_names[number]), rate) for number, rate in statement.rates.items()]
    always = list(statement.throughout)
    goal = list(statement.goal)
    if statement.settling is not None:
        # The limit is an output of the motion. Check the bound and the direction
        # of change from which the rule derives existence of a limit.
        [value] = statement.limits.values()
        bound = statement.settling.bound
        rate = value.change(statement.rates)
        assert rate is not None
        if statement.settling.falls:
            always.extend((Claim(value - bound, ">="), Claim(-rate, ">=")))
        else:
            always.extend((Claim(bound - value, ">="), Claim(rate, ">=")))
        goal = []
    names = motion_unknowns(
        [*(one for pair in rates for one in pair), *(c.of for c in (*goal, *always))]
    )
    start = []
    for name in names:
        if name.number not in case:
            raise ChemError(f"the example gives no number for {name.text}")
        start.append(Claim(_itself(name) - Quantity(case[name.number], name.dimension), "=="))
    with set_aside():
        motion = _read("motion example", rates, start, time, digits=12, steps=1)
        end = _example_bounds(goal, "goal")
        throughout = _example_bounds(always, "throughout")
        _checked_enclosure(motion, motion.still(end, throughout), end, throughout)


def _example_bounds(claims: Sequence[Claim], word: str) -> list[Claim]:
    """Write equalities and disequalities as bounds for the enclosure checker."""
    bounds: list[Claim] = []
    for claim in claims:
        if claim.kind == "==":
            bounds.extend((Claim(claim.of, ">="), Claim(-claim.of, ">=")))
        elif claim.kind == "!=":
            bounds.append(Claim(claim.of**2, ">"))
        else:
            bounds.append(claim)
    return _claims(bounds, word)


def enclosure(
    rates: object,
    start: Sequence[object],
    time: object,
    of: Sequence[object] = (),
    digits: int = 12,
    steps: int = 1,
) -> list[Claim]:
    """What `encloses` can show about each formula in `of` at the end of the time, as claims.

    It bounds each formula in `of` from both sides, or else each unknown that has a rate. It shows
    nothing by itself: give the claims, or rounder ones that you can read, to `encloses`.
    """
    motion = _read("enclosure", rates, start, time, digits, steps)
    asked = [_formula(one) for one in _listed(of, "of", "formulas")]
    if any(one is None or not _plain(one) for one in asked):
        raise ChemError("`of` takes polynomials, with no division or root")
    formulas = [one for one in asked if one is not None] or motion.moving()
    still = motion.still([], [Claim(one, ">=") for one in formulas])
    shown = _about_motion("encloses", motion.rates, still, [], start=motion.begins)
    _, place = _follow(motion, shown)
    found = []
    grid = Fraction(1, 10**digits)
    for one in formulas:
        low, high = _interval_of(dict(one.top), place)
        low, high = floor(low / grid) * grid, ceil(high / grid) * grid
        found.append(Claim(one - Quantity(low, one.dimension), ">="))
        found.append(Claim(-(one - Quantity(high, one.dimension)), ">="))
    return found


# --- What was asked. ---


class _Motion:
    def __init__(
        self,
        rates: dict[int, Unknown],
        begins: list[Claim],
        value: dict[int, Fraction],
        time: Fraction,
        digits: int,
        steps: int,
    ) -> None:
        self.rates, self.begins, self.value = rates, begins, value
        self.time, self.digits, self.steps = time, digits, steps

    def moving(self) -> list[Unknown]:
        """Each unknown that has a rate."""
        return [_itself(_names[number]) for number in self.rates]

    def still(self, goal: Sequence[Claim], always: Sequence[Claim]) -> list[_Name]:
        """The unknowns without a rate. Each of them has to begin at a number."""
        formulas = [*self.rates.values(), *(c.of for c in (*self.begins, *goal, *always))]
        found = [one for one in motion_unknowns(formulas) if one.number not in self.rates]
        for one in found:
            if one.number not in self.value:
                raise ChemError(f"say where {one.text} starts, as in {one.text} == 1")
        return found


def _plain(formula: Unknown) -> bool:
    """Whether a formula is a polynomial of plain unknowns, without other function atoms."""
    return (
        not formula.below
        and not _forgotten(formula)
        and not motion_denominators([formula])
        and all(_is_unknown(one) and not one.whole for one in _names_in(formula.top))
    )


def _check_rate(rate: Unknown) -> None:
    """Require smooth expressions of the forms supported by the enclosure checker."""
    lost = _forgotten(rate)
    for one in lost:
        if one.square is not None:
            raise ChemError(
                "a rate cannot use a root. It was made with "
                f"{_said_of_forgotten(one)}, so write it without that"
            )
    names = _all_names_in(rate.top, *motion_denominators([rate]), *(n.log or {} for n in lost))
    if any(
        one.whole
        or not (
            _is_unknown(one)
            or one.exp is not None
            or one.log is not None
            or one.inverse is not None
        )
        for one in names
    ):
        raise ChemError("a rate takes polynomials, division, exp and log")


def _claims(found: object, word: str) -> list[Claim]:
    claims = _as_claims(_listed(found, word, "claims"), word)
    if any(claim.kind not in (">", ">=") for claim in claims):
        raise ChemError(f"`{word}` takes claims with <, <=, >=, or >")
    if any(not _plain(claim.of) for claim in claims):
        raise ChemError(f"`{word}` takes polynomials, with no division or root")
    return claims


def _read(
    word: str, rates: object, start: object, time: object, digits: int, steps: int
) -> _Motion:
    changing = _rates(rates)
    _choices_hold(word, changing)
    if not changing:
        raise ChemError("nothing moves; say how each unknown changes, such as [(place, speed)]")
    if type(digits) is not int or not 1 <= digits <= 60:
        raise ChemError("`digits` is a whole number from 1 to 60")
    if type(steps) is not int or not 1 <= steps <= _MOST_STEPS:
        raise ChemError(f"`steps` is a whole number from 1 to {_MOST_STEPS}")
    for number, rate in changing.items():
        _check_rate(rate)
        if any(one.above is not None for one in motion_unknowns([rate, _itself(_names[number])])):
            raise ChemError("an unknown with a bound cannot be followed; say it in a claim")
    begins = _as_claims(_listed(start, "start", "claims"), "start")
    value: dict[int, Fraction] = {}
    for claim in begins:
        top = claim.of.top
        names = _unknowns_in([claim.of])
        if claim.kind != "==" or not _plain(claim.of) or len(names) != 1:
            raise ChemError(f"`start` says where each unknown begins, as in x == 1, not '{claim}'")
        alone = ((names[0].number, 1),)
        if alone not in top or not set(top) <= {alone, ()}:
            raise ChemError(f"`start` says where each unknown begins, as in x == 1, not '{claim}'")
        if names[0].number in value:
            raise ChemError(f"{names[0].text} begins at two numbers")
        value[names[0].number] = -top.get((), Fraction(0)) / top[alone]
    for number in changing:
        if number not in value:
            raise ChemError(
                f"say where {_names[number].text} starts, as in {_names[number].text} == 1"
            )
    _refuse_what_cannot_start(begins, changing)
    return _Motion(changing, begins, value, _how_long(time, changing), digits, steps)


# --- Guessing the steps. ---


def _follow(motion: _Motion, shown: Shown) -> tuple[Enclosure, _Box]:
    """Steps of time with a box each, and the place that the last one ends in."""
    table, rates = enclosure_rates(shown)
    numbers = {table.name(_names[n]): n for n in motion.value}
    place: _Box = {atom: (motion.value[n], motion.value[n]) for atom, n in numbers.items()}
    atoms = table.atoms
    slopes, second = _flow_derivatives(atoms, rates)
    bits = 4 * motion.digits
    steps: list[tuple[Fraction, _Box, _Box]] = []
    left, ceiling = motion.time, motion.time / motion.steps
    try:
        _flow_box(atoms, place)
    except Refused as error:
        raise ChemError(f"a formula in `rates` may have no value at the start: {error}") from None
    while left > 0:
        # Keep every step on the same dyadic grid, even at the end. Halving the
        # time left repeatedly near a pole would keep growing its denominator.
        h = ceiling
        while h > left:
            h /= 2
        while True:
            domain = ""
            try:
                found = _step(atoms, rates, slopes, second, place, h, bits)
            except Refused as error:
                domain = f"{error}. "
                found = None
            if found is not None:
                break
            h /= 2
            if h < motion.time / 2**40:
                raise ChemError(
                    "no step could be followed: "
                    + (
                        domain
                        or "the motion may leave every box, as a path that "
                        "reaches infinity in a finite time. "
                    )
                    + "Ask for a shorter time"
                )
        box, place = found
        steps.append(
            (h, {numbers[n]: box[n] for n in rates}, {numbers[n]: place[n] for n in rates})
        )
        left -= h
        if len(steps) > _MOST_STEPS:
            raise ChemError("the motion took too many steps to follow")
    return Enclosure(motion.time, tuple(steps)), {n: place[atom] for atom, n in numbers.items()}


def _step(
    atoms: Sequence[Atom],
    rates: dict[int, Polynomial],
    slopes: dict[int, dict[int, Polynomial]],
    second: dict[int, Polynomial],
    place: _Box,
    h: Fraction,
    bits: int,
) -> tuple[_Box, _Box] | None:
    """A box for one step and where it ends, or none if this step is too long."""
    unit = Fraction(1, 2**bits)

    def round_out(low: Fraction, high: Fraction) -> Interval:
        return (Fraction(floor(low / unit)) * unit, Fraction(ceil(high / unit)) * unit)

    def wider(low: Fraction, high: Fraction) -> Interval:
        pad = (high - low) / 8 + unit
        return round_out(low - pad, high + pad)

    box = {n: wider(*place[n]) if n in rates else place[n] for n in place}
    for _ in range(20):
        full_box = _flow_box(atoms, box)
        speed = {n: _interval_of(rates[n], full_box) for n in rates}
        image = {
            n: (
                place[n][0] + h * min(Fraction(0), speed[n][0]),
                place[n][1] + h * max(Fraction(0), speed[n][1]),
            )
            for n in rates
        }
        if all(box[n][0] <= image[n][0] and image[n][1] <= box[n][1] for n in rates):
            break
        if any(max(abs(end) for end in image[n]) > _TOO_BIG for n in rates):
            return None  # The path goes off at once; a shorter step may do.
        box = {
            **box,
            **{n: wider(min(box[n][0], image[n][0]), max(box[n][1], image[n][1])) for n in rates},
        }
    else:
        return None
    most = max(
        sum(
            max(abs(end) for end in _interval_of(slope, full_box)) for slope in slopes[one].values()
        )
        for one in rates
    )
    if h * most > Fraction(1, 8):
        return None  # The checker takes up to 1, but a box from a longer step is too wide.
    end = _end_of_step(rates, second, place, box, speed, h, atoms=atoms)
    if end is None:
        return None
    end = {n: round_out(*end[n]) if n in rates else end[n] for n in end}
    return box, end
