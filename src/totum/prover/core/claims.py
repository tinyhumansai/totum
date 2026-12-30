"""A comparison of formulas, and the guard for the answers that it gives a program.

`Claim` says that a formula is above zero, at least zero, zero, or not zero. Asking whether it is
true (`bool(claim)`) asks for a proof, and the answer is a choice that may pick a formula, as in
`if x > 0:`. So this module also holds the choices (`_Choice`, `choices_of_a_claim`, `kept_inside`)
and the reading of the frames of the program that asked, to see whether the answer was used or
may be caught. `Unknown` makes a `Claim` from each comparison, so it imports this module where it
does.
"""

import dis
import sys
from collections.abc import Iterable, Iterator, Sequence
from contextlib import contextmanager
from fractions import Fraction
from types import CodeType, FrameType
from typing import Protocol, cast

from totum.checking.evidence import STATED_ONLY as _STATED_ONLY
from totum.checking.evidence import keep_shown, note, stating
from totum.errors import ChemError
from totum.numbers.agreement import agrees as _agrees
from totum.prover.core.arithmetic import _multiply, _written_out
from totum.prover.core.cases import _HIGH_DEGREE, _a_case, _spoken
from totum.prover.core.domains import _is_defined
from totum.prover.core.search import _degree, _not_zero, _shown
from totum.prover.core.state import _Choice, _Name, _now
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _dimension,
    _forgotten,
    _in_parts,
    _is_plain,
    _mentions,
    _note_measurements,
    _parts_of,
    _said_of_forgotten,
)
from totum.prover.motion import Shown
from totum.prover.polynomials import Polynomial, add
from totum.prover.proofs import AtPoint, ByRates, Ended, FromClaim, Kept, Proof, Sum, Use, _Fact


class Claim:
    """A comparison of formulas: that one is above zero, at least zero, zero, or not zero.

    Asking whether it is true asks for a proof. It is true if it holds in every case, false if it
    fails in every case, and otherwise a `ChemError`, as nobody can tell.
    """

    __slots__ = ("_parts", "kind", "of", "same_as", "shown_by", "sides")

    def __init__(
        self, of: Unknown, kind: str, sides: tuple[Unknown, Unknown] | None = None
    ) -> None:
        """Claim that `of` is `kind` zero. `sides` is for one that compares two formulas: the
        larger one, then the smaller. `monotone.py` reads them, and nothing else does."""
        self.of, self.kind, self.sides = of, kind, sides
        self.shown_by: Proof | Use | Kept | ByRates | AtPoint | Ended | None = None
        """Why it may be used, if it is not assumed but follows from what was given before it."""
        self.same_as: Claim | None = None
        self._parts: Polynomial | None = None

    def parts(self) -> Polynomial:
        """What the claim is about, as `_in_parts` writes it."""
        if self._parts is None:
            self._parts = _in_parts(self.of)
        return self._parts

    def facts(self, split: bool = False) -> list[_Fact]:
        """What follows if this is given: for the top of the formula, or for its parts."""
        top = self.parts() if split else _written_out(self.of.top)
        if self.kind == "!=":  # Its sign is not known, but that of its square is.
            return [_Fact(_written_out(_multiply(top, top)), True, FromClaim(self, split))]
        facts = [_Fact(top, self.kind == ">", FromClaim(self, split))]
        if self.kind == "==":
            facts.append(_Fact(add({}, top, -1), False, FromClaim(self, split, True)))
        return facts

    def once_shown(self, by: Proof | Use | Kept | ByRates | AtPoint | Ended) -> Claim:
        """The same claim, to be given to what comes next, with why it is so."""
        known = Claim(self.of, self.kind)
        known.shown_by, known.same_as = by, self
        return known

    def opposite(self) -> Claim:
        """What is true where this is not."""
        if self.kind in ("==", "!="):
            return Claim(self.of, "!=" if self.kind == "==" else "==")
        return Claim(-self.of, ">=" if self.kind == ">" else ">")

    def holds(self, hints: Sequence[Polynomial] = (), quickly: bool = False) -> bool:
        """Whether a proof was found that covers every case. `quickly` skips the long searches."""
        return self.proof(hints, quickly) is not None

    def proof(self, hints: Sequence[Polynomial] = (), quickly: bool = False) -> Proof | None:
        """A proof that covers every case, if one was found.

        A program that asks for one, or asks whether the claim `holds`, may choose by the answer,
        as with an `if`. So that is remembered as a choice, as `__bool__` does.
        """
        found = self._proof(hints, quickly)
        if found is not None and _now.choices is not None and self.of.top and not _now.moving:
            asked_in = sys._getframe(1)
            if asked_in.f_code is _HOLDS and asked_in.f_back is not None:
                asked_in = asked_in.f_back
            if not _is_totum(asked_in):
                said = f"'{self}' was shown{_placed_in(asked_in)}, which may pick a formula"
                _chose(_Choice(self, said))
        return found

    def _proof(self, hints: Sequence[Polynomial], quickly: bool) -> Proof | None:
        """A proof, with each premise at every point put in where the claim needs it."""
        if not _now.everywhere or _now.instancing:
            return self._proof_here(hints, quickly)
        # Imported here, not at the top: `premises.py` imports this module.
        from totum.prover.core.premises import _instances

        added = _instances(self)
        _now.given.extend(added)
        try:
            return self._proof_here(hints, quickly)
        finally:
            _now.given[:] = [one for one in _now.given if not any(one is a for a in added)]

    def _note_what_it_speaks_of(self) -> None:
        """Note what each proof of this claim notes first, before it asks anything: the
        measurements that it speaks of, and the trig circle for a wave or the exact pi in it."""
        names = _all_names_in(self.of.top, *(key.base for key in self.of.below))
        _note_measurements(names)
        if any(name.trig is not None or name.pi_symbol or name.whole_turn for name in names):
            note(trig=True)

    def _waits_for_an_end(self) -> list[_Name]:
        """Each number that a motion defines, in what this claim is made of, that has no value
        yet. A proof of a claim that has no value stops at the first of them (`_proof_here`)."""
        from totum.prover.core.domains import _ended  # It imports this module.

        return [
            one
            for one in _all_names_in(*_parts_of(self.of))
            if one.follow is not None and not _ended(one)
        ]

    def _proof_here(self, hints: Sequence[Polynomial], quickly: bool) -> Proof | None:
        self._note_what_it_speaks_of()
        # A first derivative with no tangents in its argument has no value from any step: refused
        # in every claim that a proof is asked to show, with `ends` or without (ADR 155).
        for name in _all_names_in(*_parts_of(self.of)):
            if name.follow is not None:
                _ask_its_tangents(name)
        if not _is_defined(self.of):
            waiting = self._waits_for_an_end()
            if waiting:
                raise ChemError(
                    f"'{self}' speaks of {waiting[0].text}, a number that a motion defines, which "
                    "has a value only where the motion gets to its end: show that with `ends` in "
                    "`using` of `show`"
                )
            lost = _forgotten(self.of)
            seen = Unknown(self.of.top, self.of.below, self.of.dimension)
            what = (
                f"was made with {_said_of_forgotten(lost[0])}"
                if lost and _is_defined(seen)
                else "divides by what could be zero, or takes a root of what could be below it"
            )
            raise ChemError(
                f"'{self}' {what}. If that was ruled out in a `with given(...):` block, ask for "
                "the proof inside the block, as in `return show(...)`"
            )
        # A verbatim polynomial premise already is a proof. Joins can carry large
        # nonlinear contexts in which even an unsuccessful counterexample search is costly.
        if self.kind != "!=" and self.of.top and _is_plain(self.of):
            for known in reversed(_now.given):
                if (
                    known.kind == self.kind
                    and known.of.dimension == self.of.dimension
                    and known.of.top == self.of.top
                    and _is_plain(known.of)
                ):
                    copies = tuple(
                        Sum(fact.of, fact.strict, [(Fraction(1), (fact,), ())])
                        for fact in known.facts()
                    )
                    return Proof(self, tuple(_now.given), by=copies)
        # Before the squares of roots are written out, which can take long. Even the quick search
        # is long for a goal of high degree, as a wave of a multiple is, so that gets every try now.
        every = _degree(self.of.top) >= _HIGH_DEGREE
        tries = 400 if every else 20
        if self.of.top and _a_case([*_now.given, self.opposite()], tries) is not None:
            return None
        given = tuple(_now.given)
        top = _written_out(self.of.top)
        if self.kind == "!=":
            why = _not_zero(top)
            return Proof(self, given, by=why) if why else None
        if self.kind == "==":
            if not top:
                return Proof(self, given)
            if not quickly and not every and _a_case([*_now.given, self.opposite()]) is not None:
                return None
            above = _shown(top, False, hints)
            below = _shown(add({}, top, -1), False, hints) if above else None
            return Proof(self, given, by=(above, below)) if above and below else None
        strict = self.kind == ">"
        forms = [(top, False)]
        if self.of.below:
            forms.insert(0, (self.parts(), True))
        elif any(claim.of.below for claim in _now.given):
            # A goal that divides by nothing seldom needs a name for one over what is given.
            forms.append((self.parts(), True))
        for quick in (True,) if quickly else (True, False):
            if not quick and not every and _a_case([*_now.given, self.opposite()]) is not None:
                return None  # A long search would end the same way, much later.
            for form, split in forms:
                found = _shown(form, strict, hints, split, quick)
                if found:
                    return Proof(self, given, split, (found,))
        return None

    def __bool__(self) -> bool:
        return self._answer(sys._getframe(1), kept=True)

    def _is_so(self) -> bool:
        """Whether this is so, asked by Totum itself to see that a step may be taken.

        A root has to be of what is not below zero, and a log of what is above it. The answer is
        the same as a program gets, and a claim that is not shown either way is refused in the same
        way. But what was found is a step, and not what the theorem says, so it is not kept as
        shown: one statement would else have another text for each way to prove it. Nothing is lost,
        as the proof of each claim with that root or log shows again that it has a value.
        """
        return self._answer(sys._getframe(1), kept=False)

    def _answer(self, asked_in: FrameType, *, kept: bool) -> bool:
        """The answer to this claim, asked in this frame, and whether the theorem says it."""
        for claim, answer in ((self, True), (self.opposite(), False)):
            proof = claim.proof()
            if proof is not None:
                if kept:
                    keep_shown(Shown("numbers", tuple(_now.given), (claim,), proofs=(proof,)))
                noted = _now.choices is not None and self.of.top and not _now.moving
                if noted and not _only_guards(asked_in, answer):
                    said = f"'{self}' was answered {'yes' if answer else 'no'}"
                    where = _placed_in(asked_in)
                    _chose(_Choice(claim, f"{said}{where}, which may pick a formula"))
                return answer
        if _now.cases is not None:
            return _now.cases.split(self, asked_in)
        raise _not_shown(self)

    def __eq__(self, other: object) -> bool:
        raise ChemError("claims are not compared with each other; ask for each claim by itself")

    __hash__ = None  # type: ignore[assignment]

    def __str__(self) -> str:
        return f"{self.of} {self.kind} 0"

    __repr__ = __str__


def _not_shown(claim: Claim) -> ChemError:
    case = _a_case([*_now.given, claim.opposite()])
    if case is not None and not case:
        # A case is a number for each unknown. The claim has none, so there is one case and no more.
        return ChemError(f"'{claim}' does not hold: there is no unknown in it, and it is false")
    if case is not None:
        return ChemError(f"'{claim}' does not hold in every case: it fails for {_spoken(case)}")
    return ChemError(
        f"cannot show '{claim}' for every case. It may still be true: split it into smaller steps, "
        "or name what helps with show(claim, using=[...])"
    )


# --- Choices: comparisons whose answers made formulas, asked again where things move. ---
def _only_guards(asked_in: FrameType, answer: bool) -> bool:
    """Whether this answer, to a comparison asked in this frame, picks no formula.

    Totum asks so itself, to see that a root or a division has a value: a yes lets the work go on,
    and a no stops it with an error. A program asks so in an `assert`. Only an answer that lets the
    work go on picks nothing. A program may catch the error that a no makes, and go on in another
    way, so a no is a choice. Anything else that a program asks picks what comes next, and so
    may pick a formula: an `if`, `while`, `and`, `or`, `not`, `x if c else y`, and `max` or `min`,
    which Python asks in the program's own line. `agrees` gives its answer back to the program, so
    the program is where it counts.
    """
    frame: FrameType | None = asked_in
    while frame is not None and _is_totum(frame):
        if frame.f_code not in _PASSED_ON:
            return answer
        frame = frame.f_back
    if frame is None:
        return answer
    return _goes_on_after(frame.f_code, frame.f_lasti) is answer and not may_be_caught(frame)


def _is_totum(frame: FrameType) -> bool:
    return str(frame.f_globals.get("__name__", "")).partition(".")[0] == "totum"


_ON_THE_WAY = frozenset({"CALL", "TO_BOOL", "COMPARE_OP", "NOT_TAKEN", "CACHE"})
"""Steps between where Python asks whether a claim is true and the jump that uses the answer."""


_ASSERTS: dict[tuple[CodeType, int], bool | None] = {}


def _goes_on_after(code: CodeType, at: int) -> bool | None:
    """The answer to the step at `at` that lets an `assert` go on, if it is asked for an assert.

    The answer goes to a jump, maybe through a `not`. One way goes on, and the other raises
    `AssertionError`. Anything else is not an assert, and gives `None`.
    """
    if (code, at) in _ASSERTS:
        return _ASSERTS[(code, at)]
    steps = list(dis.get_instructions(code))
    place = {step.offset: n for n, step in enumerate(steps)}
    n, turned = place.get(at, len(steps)), False
    while n < len(steps) and (steps[n].opname in _ON_THE_WAY or steps[n].opname == "UNARY_NOT"):
        turned ^= steps[n].opname == "UNARY_NOT"
        n += 1
    found: bool | None = None
    if n < len(steps) and steps[n].opname in ("POP_JUMP_IF_TRUE", "POP_JUMP_IF_FALSE"):
        jump = steps[n]
        taken = jump.opname == "POP_JUMP_IF_TRUE"  # The value with which it jumps.
        ways = {taken: place.get(jump.argval, len(steps)), not taken: n + 1}
        for value, way in ways.items():
            while way < len(steps) and steps[way].opname == "NOT_TAKEN":
                way += 1
            if way < len(steps) and steps[way].argrepr == "AssertionError":
                found = (not value) ^ turned  # The other value goes on.
    _ASSERTS[(code, at)] = found
    return found


def _chose_a_sign(rooted: Unknown, base: Polynomial) -> None:
    """Remember that the root of `rooted` is written as it is only where `base` is above zero.

    The root of `1 / x^2` is `1 / x` where `x > 0`, and `-1 / x` where `x < 0`. Which one it is
    was found from what was given where it was made. Inside a word about a motion nothing is
    remembered, as there it is shown from what is true at every moment.
    """
    if _now.choices is None or _now.moving:
        return
    above = Claim(Unknown(base, {}, _dimension(base)), ">")
    where = _placed_in(sys._getframe(1))
    said = f"the root of '{rooted}'{where} was written as it is where '{above}'"
    _chose(_Choice(above, said))


class _Handler(Protocol):
    """Where `dis` says that a handler catches errors: from `start` up to `end`, at `target`."""

    start: int
    end: int
    target: int


class _WithHandlers(Protocol):
    """`dis.Bytecode`, which has its handlers since Python 3.11, though its stubs do not say so."""

    exception_entries: list[_Handler]


_CATCHES: dict[tuple[CodeType, int], bool] = {}


_RUNS_CLAIMS = frozenset({"totum.prover.branches", "totum.checking.checker"})
"""What runs a claim, or the top of a program. Above them, nothing the program wrote catches."""


def may_be_caught(frame: FrameType | None) -> bool:
    """Whether an error raised here may be caught by the program, which then goes on another way.

    An `assert` that holds, or the range of a law that holds, lets the work go on, and so picks no
    formula. Inside a `try` it does: the program goes on in its `except` where it fails. So each
    frame of the program up the stack is looked at, for a `try` around where it is now. A `with`
    is taken to let errors through, as `given` does. One whose manager swallows them is not seen.
    """
    while frame is not None and frame.f_globals.get("__name__") not in _RUNS_CLAIMS:
        if not _is_totum(frame):
            key = (frame.f_code, frame.f_lasti)
            if key not in _CATCHES:
                _CATCHES[key] = _in_a_try(frame.f_code, frame.f_lasti)
            if _CATCHES[key]:
                return True
        frame = frame.f_back
    return False


def _in_a_try(code: CodeType, at: int) -> bool:
    """Whether the step at `at` is inside a `try` that can catch, or end with `return`."""
    found = dis.Bytecode(code)
    steps = [step.opname for step in found]
    place = {step.offset: n for n, step in enumerate(found)}
    for entry in cast("_WithHandlers", found).exception_entries:
        if entry.start <= at < entry.end and entry.target in place:
            first = place[entry.target]
            then = steps[first + 1] if first + 1 < len(steps) else ""
            # A `with` hands the error to its manager, and a plain `finally` raises it again.
            if steps[first] == "PUSH_EXC_INFO" and then not in ("WITH_EXCEPT_START", "RERAISE"):
                return True
    return False


def _placed_in(frame: FrameType | None) -> str:
    """Where the program that runs now asked, as " on line 9 of falls.totum.py"."""
    while frame is not None and _is_totum(frame):
        frame = frame.f_back
    if frame is None:
        return ""
    return f" on line {frame.f_lineno} of {frame.f_code.co_filename.rpartition('/')[2]}"


class Guard:
    """A check that runs code of a program, such as the range of a law, and stops if it fails.

    What that code answers is remembered as any choice is. If the check passes, the work goes on as
    it would without it, so those answers chose nothing, and they are forgotten. If it fails, the
    error may be caught, so they stay. Say which with `passed`.
    """

    def __init__(self) -> None:
        """Begin the check."""
        self._from = None if _now.choices is None else len(_now.choices)
        self._passed = False

    def passed(self, inside: bool) -> bool:
        """Say whether the check passed, and give that back."""
        self._passed = inside
        return inside

    def __enter__(self) -> Guard:
        return self

    def __exit__(self, *error: object) -> None:
        chosen, start = _now.choices, self._from
        if not self._passed or start is None or chosen is None:
            return
        if not may_be_caught(sys._getframe(1)):
            del chosen[start:]


def _chose(choice: _Choice) -> None:
    """Remember a choice. If it may rest on more than its own numbers, look at what is outside.

    It may rest on what is given, or on the side of an `if` that took cases, both of which end
    with the claim, or on what an unknown is `above`. Then a formula that it picked must not be
    handed to another claim. So what the claim can reach outside itself is seen now, before it can
    put the formula there, and again as it ends: see `kept_inside`.
    """
    if _now.choices is None:
        return
    _now.choices.append(choice)
    if _now.watch is not None and (_now.given or _has_a_floor(choice.shown)):
        _now.watch.begin()


def _has_a_floor(claim: Claim) -> bool:
    """Whether the claim is about an unknown that is `above` something."""
    names = _all_names_in(claim.of.top, *(key.base for key in claim.of.below))
    return any(name.above is not None for name in names)


@contextmanager
def choices_of_a_claim() -> Iterator[list[_Choice]]:
    """Remember the choices made while a claim runs, and forget them when it ends.

    Those of the program it is in stay, as its formulas were made with them. So do those that the
    claim puts in the list that this gives: it may hand a formula that they made to another, by
    what it changed outside itself (see `kept_inside`).
    """
    kept: list[_Choice] = []
    if _now.choices is None:
        _now.choices = []
        try:
            yield kept
        finally:
            _now.choices = None
        return
    before = len(_now.choices)
    try:
        yield kept
    finally:
        del _now.choices[before:]
        _now.choices.extend(kept)


def kept_inside(
    what: str, line: int, changed: Sequence[str], since: int, sides: Sequence[Claim]
) -> list[_Choice]:
    """Refuse a claim that changed what is outside it, if it chose by what ends with it.

    `changed` names what the claim changed outside itself, once it made its first choice that may
    rest on more than its own numbers. Its choices from `since` on are asked again, with nothing
    given. One that is not shown then rested on what is given in the claim, and a side that it took
    in an `if` rests on that side. Another claim has neither, so the claim is refused, and the
    refusal is kept for the program, even if the program catches it. A choice that is still shown
    rests only on what an unknown is `above`, which holds in every claim. Those are given back, to
    be kept for the program: a word about a motion asks them again.
    """
    chosen = (_now.choices or [])[since:]
    if not changed:
        return []
    before, path, moving = _now.given[:], _now.path, _now.moving
    _now.given[:], _now.path, _now.moving = [], [], frozenset()
    try:
        why = [f"it took the side '{side}' of an `if` that takes cases" for side in sides[:1]]
        for one in chosen:
            if why:
                break
            try:
                holds = one.shown.proof() is not None
            except ChemError:
                holds = False  # It has no value without what is given.
            if not holds:
                why.append(one.what)
    finally:
        _now.given[:], _now.path, _now.moving = before, path, moving
    if not why:
        return [one for one in chosen if _has_a_floor(one.shown)]
    names = ", ".join(changed[:3]) + (", and more" if len(changed) > 3 else "")
    message = (
        f"{what} changed {names}, outside it, after {why[0]}. That rests on what is given in it, "
        "or on a side that it took, and another claim has neither. Yet what was changed may hold "
        "a formula that it picked. Make each formula in the claim that uses it, and change "
        "nothing outside a claim that chooses so"
    )
    _now.refused.append((line, message))
    raise ChemError(message)


def refused_here() -> list[tuple[int, str]]:
    """The claims of the program that runs now that were refused for what they changed."""
    return _now.refused[:]


def reached(defined: object, name: str) -> None:
    """Note what a program that this one `use`s defines: a claim may change what is in it."""
    _now.used.append((defined, f'use("{name}")'))
    if _now.watch is not None:
        _now.watch.include(defined, f'use("{name}")')


def _choices_hold(word: str, moving: Iterable[int], assumed: Sequence[Claim] | None = None) -> None:
    """Refuse a motion if what moves may leave a choice that made one of its formulas.

    A choice was shown from what is given, and from what unknowns are `above`. Of something that
    moves, both may be true only at the start. So each choice about what moves is asked again,
    with neither: if it is still shown, it holds at every moment, and the formula it made too.
    `assumed` holds what the word takes for true at every moment, its `throughout`.
    """
    if word not in ("tells", "goes") and stating():
        raise ChemError(_STATED_ONLY)
    numbers = frozenset(moving)
    about = [one for one in _now.choices or () if _mentions(one.shown.of, numbers)]
    if not about:
        return
    before, was_moving = _now.given[:], _now.moving
    _now.given[:] = [claim for claim in before if not _mentions(claim.of, numbers)]
    _now.given.extend(assumed or ())
    _now.moving = was_moving | numbers
    try:
        asked: set[str] = set()
        for one in about:
            if one.what in asked:
                continue
            asked.add(one.what)
            try:
                holds = one.shown.proof() is not None
            except ChemError:
                holds = False  # It has no value without what is given.
            if not holds:
                raise ChemError(_left_by_the_motion(word, one, numbers, assumed is not None))
    finally:
        _now.given[:], _now.moving = before, was_moving


def _left_by_the_motion(word: str, one: _Choice, moving: frozenset[int], takes: bool) -> str:
    names = ", ".join(
        sorted(
            name.text
            for name in _all_names_in(one.shown.of.top, *(key.base for key in one.shown.of.below))
            if name.number in moving
        )
    )
    instead = "write a formula with no choice in it, or one theorem for each side, joined where "
    instead += "the motion crosses"
    if takes:
        instead += ". If nature keeps it so at every moment, say so in `throughout`"
    return (
        f"{one.what}. That came from what is given, or from what an unknown is `above`, and it is "
        f"about {names}, which `{word}` moves. So it may be true only at the start, and the motion "
        f"may leave it. Do not let what moves choose a formula: {instead}"
    )


_HOLDS = Claim.holds.__code__


_PASSED_ON = frozenset({Unknown.agrees.__code__, _agrees.__code__})
"""Code of Totum that gives a program the answer to a comparison, for the program to use."""


def _ask_its_tangents(name: _Name) -> None:
    """Refuse a first derivative of a number that a motion defines with no tangents in its
    argument, in a claim that a proof is asked to show: only the step `jet` gives it a value, from
    those tangents, and `ends` gives it no fact (`follows._jets`). An open statement says it with
    none (ADR 155), and asks no proof of it; the second checker refuses it in a statement that is
    shown, in its own words."""
    applied = name.follow
    if applied is None or not isinstance(applied.by, int):
        return
    definition = applied.definition
    if any(i == applied.by for _, i, _ in definition.tangents):
        return
    axis = definition.arguments[applied.by]
    raise ChemError(
        f"a derivative in {axis.text} needs the derivatives of the motion in it: give them in "
        f"`along`, as along=[({axis.text}, [(x, dx), ...])]"
    )
