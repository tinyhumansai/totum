"""Taking cases: each way through an `if` on unknown numbers, followed by itself.

`if x > 0:` asks whether `x > 0` in every case, and it is so in some only. Instead of giving up,
the claim is run once with `x > 0` given, and once more with `x <= 0` given. Each run is one path,
named by the sides that it took, and each has to hold. So the claim holds in every case, as every
case is on one path.

**What has to be trusted.** That the two sides of a comparison are every case: `Claim.opposite`.
That each path is run as a case on it would run, which is why a claim that takes cases must not
print, set a name outside it, or ask something else when it is run again. And that no path is left
out. `_Walk` picks the next one, and is not trusted with that: `_all_ways` goes through the
finished paths once more, and shares nothing with it.

Each thing that a path showed keeps the sides of the path in what it was given, so it is true by
itself, whatever becomes of the walk.

**By cases.** If two paths show the same claim, one where `x > 0` and one where `x <= 0`, with the
same given besides, then `_joined_by_cases` keeps the claim without either. That is a rule of its
own, "cases", with its part in `certificates/`. It does not rest on the walk: it takes two
statements that were shown, and asks only that their sides are the two sides of one comparison.
"""

import dis
import sys
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from inspect import CO_NEWLOCALS
from io import StringIO
from types import CodeType, FrameType, FunctionType
from typing import Any, TextIO

from totum.checking.evidence import Evidence, forget_shown, is_written_in, keep_shown, shown_here
from totum.errors import ChemError, TheoremError
from totum.numbers.dimensions import Dimension
from totum.prover.core.cases import _a_case, _spoken
from totum.prover.core.claims import Claim, _not_shown, kept_inside
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import nothing_given
from totum.prover.core.placement import _need
from totum.prover.core.state import _Choice, _Name, _now
from totum.prover.core.unknowns import _named
from totum.prover.motion import ABOUT_NUMBERS, Shown
from totum.prover.outside import Outside
from totum.prover.proofs import Proof, Use

PATHS = 32
"""The most paths that one claim may take. Each is a run of the whole claim, with its proofs."""


@dataclass(frozen=True)
class _Split:
    """A comparison that was true in some cases only, and the side that a run took."""

    asked: str
    file: str
    line: int
    yes: bool

    def is_asked_again_by(self, other: _Split) -> bool:
        """Whether the other is the same comparison in the same place, whichever side it took."""
        return (self.asked, self.file, self.line) == (other.asked, other.file, other.line)


def _all_ways(paths: Sequence[Sequence[_Split]]) -> bool:
    """Whether these paths are every way through one tree of comparisons, each of them once.

    One path that asked nothing is the whole of it. Otherwise all of them asked the same first, some
    took one side and some the other, and what is left of each side is such a tree again.
    """
    if len(paths) == 1:
        return not paths[0]
    if not paths or any(not path for path in paths):
        return False
    first = paths[0][0]
    if not all(first.is_asked_again_by(path[0]) for path in paths):
        return False
    return all(
        _all_ways([path[1:] for path in paths if path[0].yes is side]) for side in (True, False)
    )


def _set_outside(body: CodeType) -> str | None:
    """A name outside this code that it sets or deletes, if there is one."""

    def search(code: CodeType, inside: frozenset[str]) -> str | None:
        inside = inside | frozenset(code.co_cellvars)
        own_names = code is not body or bool(code.co_flags & CO_NEWLOCALS)
        for step in dis.get_instructions(code):
            word = step.opname.partition("_")[2]
            if step.opname.partition("_")[0] not in ("STORE", "DELETE"):
                continue
            if word == "GLOBAL" or (word == "NAME" and not own_names):
                return str(step.argval)
            if word == "DEREF" and step.argval not in inside:
                return str(step.argval)
        parts = (part for part in code.co_consts if isinstance(part, CodeType))
        return next(filter(None, (search(part, inside) for part in parts)), None)

    return search(body, frozenset())


_Made = dict[tuple[int, str, Dimension, Fraction | None], _Name]
"""The unknowns that the runs of a claim made, by the place in a run where each was made, so that
a run made again makes the same ones (`_Walk.name`)."""


class _Walk:
    """One claim, run once for each path, and what each run asked."""

    def __init__(
        self, what: str, body: CodeType, evidence: Evidence, reaches: _Reaches, made: _Made
    ) -> None:
        """Begin with the path that takes the first side of all that it asks. `made` holds the
        unknowns that runs before made, which this one makes again in the same places."""
        self.what, self.body, self.evidence = what, body, evidence
        self.reaches = reaches
        """The names of the program, and what else the claim can reach outside itself."""
        self.planned: list[_Split] = []
        """What the run under way asks first, if it does as the one before, and which side."""
        self.taken: list[_Split] = []
        self.sides: list[Claim] = []
        self.finished: list[tuple[_Split, ...]] = []
        self.described: list[str] = []
        self.refused: ChemError | None = None
        """Why the claim cannot take cases. It stays so, even if the claim catches the error."""
        self._names = made
        self._made = 0
        self._began = self._since = 0
        self._printed: StringIO | None = None
        self._output: TextIO | None = None

    # --- What the prover asks, while a run is under way. ---

    def name(self, text: str, dimension: Dimension, above: Fraction | None) -> _Name:
        """The unknown that the run makes now: the one that each run before made in this place.

        So a run that is repeated asks about the same numbers, and what two paths showed is about
        the same ones.
        """
        key = (self._made, text, dimension, above)
        self._made += 1
        if key not in self._names:
            self._names[key] = _named(text, dimension, above)
        return self._names[key]

    def split(self, claim: Claim, asked_in: FrameType) -> bool:
        """The side of a comparison that this run takes. It is then given until the run ends."""
        if self.refused is not None:
            raise self.refused
        code = asked_in.f_code
        if code is _truth.__code__:
            raise _not_shown(claim)  # It is what the claim says, and not a step of it.
        outside = self._first_outside(asked_in)
        if outside is not None:
            raise ChemError(f"{_not_shown(claim)}. {_ONLY_IN_ITSELF}, and not {outside}")
        if not self._sides_are_given():
            raise self._refuse(
                f"{self.what} cannot take cases on '{claim}' here, as what is given is being "
                "worked on. Ask it before, and not in what is handed to `lasts` or `repeats`"
            )
        asked = _Split(str(claim), code.co_filename, asked_in.f_lineno, True)
        at = len(self.taken)
        if at < len(self.planned):
            if not self.planned[at].is_asked_again_by(asked):
                raise self._refuse(self._asked_before(at, f"asked whether {_placed(asked)}"))
            asked = self.planned[at]
            forget_shown(self._began)  # Up to here, the run before showed all of this.
        else:
            if not self.finished and not at:
                self._begin()
            if len(self.finished) + sum(one.yes for one in self.taken) + 2 > PATHS:
                raise self._refuse(self._too_many(asked))
        if _now.watch is not None:
            _now.watch.begin()  # What it does from here on may rest on the side.
        self.taken.append(asked)
        side = claim if asked.yes else claim.opposite()
        _now.given.insert(len(_now.path), side)
        _now.path.append(side)
        self.sides.append(side)
        self._since = len(shown_here())
        return asked.yes

    # --- One run after another. ---

    def run(self, claim: Callable[[], object], judge: Callable[[object], str | None]) -> None:
        """Run the claim down the planned path, and refuse it unless it holds there."""
        self.taken, self.sides, self._made = [], [], 0
        _now.path = []
        self._began = self._since = len(shown_here())
        with nothing_given() as kept:
            since = len(_now.choices or ())
            own, roots = self.reaches
            watch, outer = Outside(own, roots, _now.used), _now.watch
            _now.watch = watch
            try:
                try:
                    complaint = judge(_truth(claim()))
                except Exception as error:
                    if self.refused is not None:
                        raise self.refused from None
                    if self.sides:
                        error.args = (f"{error} (on the path where {self._path()})".lstrip(),)
                    raise
                finally:
                    self._take_back_sides()
                    _now.watch = outer
                self._check_it_can_be_run_again()
            except BaseException:
                self._kept_inside(watch, since, quietly=True)
                raise
            kept += self._kept_inside(watch, since, quietly=False)
            if complaint is not None:
                raise TheoremError(complaint + self._where())
        nothing = "" if len(shown_here()) > self._since else ", where nothing was shown"
        self.finished.append(tuple(self.taken))
        self.described.append(self._path() + nothing)

    def _kept_inside(self, watch: Outside, since: int, quietly: bool) -> list[_Choice]:
        """The choices to keep for the program, from what the run changed outside the claim.

        A run that is refused for it raises, unless it fails `quietly` already. Either way it stays
        refused for the program.
        """
        try:
            return kept_inside(
                self.what, self.body.co_firstlineno, watch.changed(), since, self.sides
            )
        except ChemError:
            if quietly:
                return []
            raise

    def plan_next(self) -> bool:
        """Plan the path that takes the other side of the last comparison that still has one."""
        for at in reversed(range(len(self.taken))):
            if self.taken[at].yes:
                self.planned = [*self.taken[:at], replace(self.taken[at], yes=False)]
                return True
        return False

    def end(self) -> None:
        """Let the claim print again."""
        if self._output is not None:
            sys.stdout, self._output = self._output, None

    # --- What is refused, and how it is said. ---

    def _begin(self) -> None:
        """Before the first split: from here on, the claim will be run more than once."""
        name = _set_outside(self.body)
        if name is not None:
            raise self._refuse(
                f"{self.what} sets '{name}', which is outside it, and {_RUN_AGAIN}, so keep what "
                "it changes inside it"
            )
        self._output, self._printed = sys.stdout, StringIO()
        sys.stdout = self._printed

    def _check_it_can_be_run_again(self) -> None:
        if self.refused is not None:
            raise self.refused
        if self._printed is not None and self._printed.getvalue():
            raise self._refuse(f"{self.what} prints, and {_RUN_AGAIN}, so print in @main instead")
        if len(self.taken) < len(self.planned):
            raise self._refuse(self._asked_before(len(self.taken), "did not ask"))

    def _first_outside(self, asked_in: FrameType) -> str | None:
        """What stands between the claim and the code that asks, if that is not all its own.

        A helper can remember what it gave, and would then not ask when the claim is run again. And
        a generator goes on when something takes its next value, which a rule may do half way
        through its work on what is given.
        """
        frame: FrameType | None = asked_in
        while frame is not None and frame.f_code is not self.body:
            if not is_written_in(self.evidence, frame.f_code):
                if frame.f_globals.get("__name__", "").startswith("totum."):
                    return "where a rule takes the next value of a generator; hand it a list"
                return f"in '{frame.f_code.co_name}'"
            frame = frame.f_back
        return None if frame is not None else "here"

    def _refuse(self, why: str) -> ChemError:
        self.refused = ChemError(why)
        return self.refused

    def _asked_before(self, at: int, now: str) -> str:
        return (
            f"{self.what} asked whether {_placed(self.planned[at])}, and when it was run again "
            f"for the next path it {now}. A theorem that takes cases has to do the same each "
            "time: it must not depend on what it changed, on chance, or on what a helper remembers"
        )

    def _too_many(self, asked: _Split) -> str:
        text = (
            f"{self.what} takes more than {PATHS} paths, and each is run by itself. Show some of "
            "them in a theorem of their own"
        )
        again = sum(one.line == asked.line and one.file == asked.file for one in self.taken)
        if again < PATHS // 2:
            return text
        return (
            f"{text}. The comparison on line {asked.line} was asked again on each turn of a loop. "
            "If the number of turns depends on an unknown, no number of paths is enough, and "
            "`repeats` shows what holds after any number of steps"
        )

    def _path(self) -> str:
        return " and ".join(f"'{side}'" for side in self.sides)

    def _where(self) -> str:
        if not self.sides:
            return ""
        example = _a_case(self.sides)
        if example is not None:
            return f" on the path where {self._path()}, as for {_spoken(example)}"
        return (
            f" on the path where {self._path()}; no case was found on this path, so it may have "
            "none, and then the comparison is to be shown, and not asked in an `if`"
        )

    # --- The sides of the path, among what is given. ---

    def _sides_are_given(self) -> bool:
        """Whether the sides taken so far are still the first of what is given, in their order."""
        given, path = _now.given, _now.path
        return len(given) >= len(path) and all(a is b for a, b in zip(given, path, strict=False))

    def _take_back_sides(self) -> None:
        """End the path. What is still given then was left by a block that did not close."""
        _now.given[:] = [one for one in _now.given if not any(one is side for side in _now.path)]
        _now.path = []


_RUN_AGAIN = "a theorem that takes cases is run once for each path"
_ONLY_IN_ITSELF = "Cases can be taken only in the theorem or assert itself"


def _placed(asked: _Split) -> str:
    return f"'{asked.asked}' on line {asked.line}"


def _truth(result: object) -> object:
    """What a claim gave back, as true or false if it is a comparison of unknowns.

    That comparison is what the claim says. So it is not a place to take cases: where it is false,
    the claim is false.
    """
    return bool(result) if isinstance(result, Claim) else result


_Reaches = tuple[dict[str, Any], Sequence[tuple[object, str]]]
"""The names of a program, and what else a claim in it can reach, each with its name."""


def reached_by(claim: Callable[[], object]) -> _Reaches:
    """What a claim written as a function can reach outside itself: its names, cells, defaults."""
    if not isinstance(claim, FunctionType):
        return {}, []
    cells = list(zip(claim.__closure__ or (), claim.__code__.co_freevars, strict=True))
    defaults = f"the defaults of {claim.__name__}"
    more = [(claim.__defaults__, defaults), (claim.__kwdefaults__, defaults)]
    return claim.__globals__, [*cells, *more, (vars(claim), claim.__name__)]


def every_path(
    what: str,
    body: CodeType,
    evidence: Evidence,
    claim: Callable[[], object],
    judge: Callable[[object], str | None],
    reaches: _Reaches,
    made: _Made,
) -> None:
    """Run a claim that is being checked, once for each path that it takes, and note the paths.

    `judge` says what is wrong with what a run gave back, if it is not true. `what` names the claim
    in messages, such as "theorem 'it'". `reaches` says what the claim can reach outside itself:
    it must not change that once it chose by what ends with it. `made` holds the unknowns that an
    earlier run of the whole claim made, and gets those that this one makes (`second_run.py`).
    """
    walk = _Walk(what, body, evidence, reaches, made)
    cases, path = _now.cases, _now.path
    _now.cases = walk
    try:
        walk.run(claim, judge)
        while walk.plan_next():
            walk.run(claim, judge)
    finally:
        _now.cases, _now.path = cases, path
        walk.end()
    if not _all_ways(walk.finished):
        raise ChemError(
            f"the paths of {what} are not every way through it. This is a mistake in Totum, "
            "so please report it with the program"
        )
    if len(walk.finished) > 1:
        evidence.paths += walk.described
    for found in _joined_by_cases([one for one in shown_here() if isinstance(one, Shown)]):
        keep_shown(found)


# --- By cases: one claim, shown on both sides of a comparison. ---


def _same(a: Claim, b: Claim) -> bool:
    """Whether two claims are written as the same formula. A "no" only loses a proof."""
    one, other = a.of, b.of
    return (
        a.kind == b.kind
        and one.dimension == other.dimension
        and dict(one.top) == dict(other.top)
        and dict(one.below) == dict(other.below)
    )


def _all_among(some: Sequence[Claim], others: Sequence[Claim]) -> bool:
    return all(any(_same(one, other) for other in others) for one in some)


def _joined_by_cases(shown: Sequence[Shown]) -> list[Shown]:
    """What follows from pairs of statements that differ only in the side of one comparison.

    It goes on with what it finds, so four paths that show one claim give it with nothing given.
    Nothing is made that a statement already says with less given.
    A statement with a premise about partial derivatives is not joined.
    """
    # A join is a "cases" statement, which has no residual to replay a premise about derivatives.
    known = [
        one
        for one in shown
        if one.rule in ABOUT_NUMBERS
        and len(one.always) == 1
        and not any(claim.of._has_partial for claim in one.given)
    ]
    found: list[Shown] = []

    def next_one() -> Shown | None:
        for a, b in _nearest_pairs(known):
            if len(a.given) != len(b.given) or not _same(a.always[0], b.always[0]):
                continue
            for at, side in enumerate(a.given):
                rest = [claim for n, claim in enumerate(a.given) if n != at]
                other = _other_side_in(b, side, rest)
                if other is None or any(
                    _same(one.always[0], a.always[0]) and _all_among(one.given, rest)
                    for one in known
                ):
                    continue
                made = _both_sides(a, b, side, other, rest)
                if made is not None:
                    return made
        return None

    while (made := next_one()) is not None:
        known.append(made)
        found.append(made)
    return found


def _nearest_pairs(known: Sequence[Shown]) -> Iterator[tuple[Shown, Shown]]:
    """Each two of them, those first that were shown one after the other, as two sides are."""
    for apart in range(1, len(known)):
        for first in range(len(known) - apart):
            yield known[first], known[first + apart]


def _other_side_in(b: Shown, side: Claim, rest: Sequence[Claim]) -> Claim | None:
    """The other side of `side` as `b` was given it, if `b` was given that and `rest` only."""
    others = [claim for claim in b.given if _same(claim, side.opposite())]
    kept = [claim for claim in b.given if not any(claim is one for one in others[:1])]
    if not others or not _all_among(kept, rest) or not _all_among(rest, kept):
        return None
    return others[0]


def _both_sides(
    a: Shown, b: Shown, side: Claim, other: Claim, rest: Sequence[Claim]
) -> Shown | None:
    """The claim of both with only `rest` given: `a` was given `side` too, and `b` its other side.

    Wherever `rest` is true, `side` is true or it is not, as long as it has a value there. So that
    is asked first. Then the claim is shown twice, each time from one of the two statements, and
    `certificates/` checks both again.
    """
    claim = a.always[0]
    before = _now.given[:]
    try:
        _now.given[:] = rest
        if not _is_defined(side.of) or not _is_defined(claim.of):
            return None
        proofs: list[Proof] = []
        for taken, one in ((side, a), (other, b)):
            _now.given[:] = [*rest, taken]
            needs = tuple(_need(needed, "it was given") for needed in one.given)
            _now.given.append(one.always[0].once_shown(Use(one, 0, {}, needs, {})))
            proof = claim.proof(quickly=True)
            if proof is None:
                return None
            proofs.append(proof)
    except ChemError:
        return None  # Then nothing is added, and the two statements stay as they are.
    finally:
        _now.given[:] = before
    return Shown("cases", given=tuple(rest), always=(claim,), proofs=tuple(proofs), on=side)
