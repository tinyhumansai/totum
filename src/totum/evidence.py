"""What a claim rests on, gathered while the claim is checked.

A claim that passes may hold only if some measurements are as good as they say, or may show
only that two numbers were not found to differ. It may use a formula in place of the raw physics,
or follow a world in steps of time that are only so small. It may have a step that nobody has shown
yet, or use another claim that has one. Otherwise it follows from the numbers
written in the program, though nothing here can tell whether those are right.
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from contextlib import contextmanager
from dataclasses import dataclass, field
from types import CodeType, FunctionType
from typing import TYPE_CHECKING

from totum.errors import ChemError

if TYPE_CHECKING:
    from totum.units import MeasurementContext, Source


@dataclass(frozen=True)
class Sorry:
    """A step of a proof that is still missing."""

    why: str
    """What is still to be shown, in the words of whoever left it open."""
    claim: str
    file: str
    line: int


@dataclass(frozen=True)
class Limit:
    """An unknown that stands for one number: the one at which a formula settles."""

    name: str
    of: str
    key: object
    """What the formula is, so that two can be compared."""


@dataclass(frozen=True)
class UnknownEvidence:
    """An unknown that a theorem declares or refers to."""

    name: str
    role: str
    description: str
    fixed: bool = False
    unused: bool = False


@dataclass
class Evidence:
    """What the checks behind one claim relied on."""

    claim: str
    measured: bool = False
    """A measured number was looked at, so the claim holds only if its bound does."""
    agreement: bool = False
    """`agrees` found two inexact numbers consistent, which does not show they are equal."""

    reduction: bool = False
    """A formula stood in for raw physics that it was compared with in a few cases only."""

    law: bool = False
    """The claim used a stated law of nature."""

    steps: bool = False
    """A world was followed in steps of time, whose error has no bound."""

    trig: bool = False
    """A wave of a symbolic angle was used, which rests on the exact trig-circle rule."""

    sorry: list[Sorry] = field(default_factory=list)
    """Steps that were left out, here or in a theorem that this claim uses."""

    assumed: list[str] = field(default_factory=list)
    """What a proof for every case takes for true, so that it holds only where that is so."""

    limits: dict[int, Limit] = field(default_factory=dict)
    """The unknowns that stand for where something settles, by their numbers in the prover."""

    paths: list[str] = field(default_factory=list)
    """Each way through a claim that took cases, by the sides it took. They are every case."""

    unknowns: list[UnknownEvidence] = field(default_factory=list)
    """Unknowns named by this theorem, with the role and meaning given at declaration."""

    fixed_unknowns: set[str] = field(default_factory=set)
    """Names fixed by a given linear equality, and therefore candidates for a definition."""
    outside_modules: set[str] = field(default_factory=set)
    """Imported modules outside the exact standard-library allowlist."""

    sources: set[Source] = field(default_factory=set)
    """The bibliographic sources whose measured values the claim uses."""

    contexts: set[MeasurementContext] = field(default_factory=set)
    """Exact conditions and sample labels recorded with measured values used by the claim."""

    def __str__(self) -> str:
        relied = ["measurements"] * self.measured + ["agreement"] * self.agreement
        relied += ["reductions"] * self.reduction
        relied += ["laws"] * self.law
        relied += ["steps in time"] * self.steps
        relied += ["the trig circle"] * self.trig
        relied += ["sorry"] * bool(self.sorry)
        relied += ["assumptions"] * bool(self.assumed)
        text = f"{self.claim}: rests on {_listed(relied) or 'nothing but its own numbers'}"
        sources = [f"source: {one}" for one in sorted(self.sources, key=str)]
        contexts = [f"context: {one}" for one in sorted(self.contexts, key=str)]
        return "\n    ".join(
            [text, *sources, *contexts, *self.assumed, *(f"path: {path}" for path in self.paths)]
        )


def _listed(words: list[str]) -> str:
    return " and ".join(filter(None, [", ".join(words[:-1]), *words[-1:]]))


@dataclass
class _Claim:
    """A claim that is being checked, and the code that it is written in."""

    evidence: Evidence
    body: CodeType | None
    shown: list[object] = field(default_factory=list)
    """What proofs for every case showed here, each in full, for other claims to build on."""
    stated: str = ""
    """Inside `stated`: what is still to be shown. What is said here then is stated, not shown."""
    declarations: list[object] = field(default_factory=list)


_open: list[_Claim] = []
_left_out: list[list[Sorry]] = []


def body_of(function: object) -> CodeType | None:
    """The code that a plain function is written in, or `None` if it is wrapped in something.

    What is wrapped may not run each time it is called, such as under `@lru_cache`. Its gaps would
    then be noted for the first claim that calls it, and for no other.
    """
    if not isinstance(function, FunctionType) or hasattr(function, "__wrapped__"):
        return None
    return function.__code__


@contextmanager
def gather(claim: str, body: CodeType | None = None) -> Iterator[Evidence]:
    """Collect what is noted inside the `with` block as the evidence for a claim.

    `body` is the code of the claim. Without it, no step can be left out.
    """
    evidence = Evidence(claim)
    _open.append(_Claim(evidence, body))
    try:
        yield evidence
    finally:
        _open.pop()
        # A claim that is made inside another is a part of how that one is argued. Nobody can tell
        # whether it mattered, so its gaps and what it assumes are passed on.
        if _open:
            _add(evidence.sorry, _open[-1].evidence.sorry)
            _add(evidence.assumed, _open[-1].evidence.assumed)
    settle(evidence.limits)


def note(
    *,
    measured: bool = False,
    agreement: bool = False,
    reduction: bool = False,
    steps: bool = False,
    trig: bool = False,
    law: bool = False,
    sources: frozenset[Source] = frozenset(),
    contexts: frozenset[MeasurementContext] = frozenset(),
) -> None:
    """Record what a step relied on, if a claim is being checked."""
    # Only the innermost claim is credited: an outer one does not rest on what an inner one tried.
    if _open:
        evidence = _open[-1].evidence
        evidence.measured |= measured
        evidence.agreement |= agreement
        evidence.reduction |= reduction
        evidence.steps |= steps
        evidence.trig |= trig
        evidence.law |= law
        evidence.sources.update(sources)
        evidence.contexts.update(contexts)
        evidence.measured |= bool(sources)


def mark_fixed_unknown(name: str) -> None:
    """Remember that a given equation fixes one unknown in the current claim."""
    if _open:
        _open[-1].evidence.fixed_unknowns.add(name)


@contextmanager
def left_out() -> Iterator[list[Sorry]]:
    """Collect every step that one program leaves out, whatever becomes of the claim around it.

    A theorem that was replaced by another of its name is not among the claims of a program. Nor is
    the program a part of a claim elsewhere that happened to be the first to use it.
    """
    outside = _open[:]
    _open.clear()
    _left_out.append([])
    try:
        yield _left_out[-1]
    finally:
        _left_out.pop()
        _open[:] = outside


def leave_out(why: object, caller: CodeType, line: int) -> None:
    """Record that the claim being checked has a step that is still missing."""
    if not isinstance(why, str) or not why.strip():
        raise ChemError('say what is still to be shown, as in sorry("the orbit never closes")')
    if not _open:
        raise ChemError(
            "sorry stands in for a missing step of a proof, "
            "so write it inside a theorem or an assert"
        )
    _refuse_helper("sorry stands in for a step of one claim", caller)
    evidence = _open[-1].evidence
    gap = Sorry(" ".join(why.split()), evidence.claim, caller.co_filename, line)
    _add([gap], evidence.sorry)
    for gaps in _left_out[-1:]:
        _add([gap], gaps)


STATED_ONLY = (
    "only `show` and `tells` can be stated without a proof, so far; "
    "state what this needs with one of them"
)


def keep_shown(what: object) -> None:
    """Keep what a proof showed, if a claim is being checked. It is true whatever the claim does.

    Inside `stated`, only what is stated is kept: a statement with a proof there would be shown by a
    claim that also says it is not.
    """
    if _open:
        if _open[-1].stated and not getattr(what, "open", ""):
            raise ChemError(STATED_ONLY)
        _open[-1].shown.append(what)


def stating() -> str:
    """What is still to be shown, inside `stated` in the claim being checked; otherwise ""."""
    return _open[-1].stated if _open else ""


def begin_stating(why: str) -> None:
    """Begin `stated` in the claim being checked. `leave_out` has already refused a bad `why`."""
    if _open[-1].stated:
        raise ChemError("a claim is stated once: write one `stated` around what it says")
    _open[-1].stated = " ".join(why.split())


def end_stating() -> None:
    """End `stated` in the claim being checked."""
    if _open:
        _open[-1].stated = ""


def shown_here() -> tuple[object, ...]:
    """All that proofs showed so far in the claim being checked."""
    return tuple(_open[-1].shown) if _open else ()


def keep_declaration(value: object) -> None:
    """Record an unknown declared while a theorem runs."""
    if _open:
        _open[-1].declarations.append(value)


def declarations_here() -> tuple[object, ...]:
    """The unknowns that the active theorem declared while running."""
    return tuple(_open[-1].declarations) if _open else ()


def forget_shown(after: int) -> None:
    """Keep only the first `after` of what was shown, as the rest was only shown once more."""
    if _open:
        del _open[-1].shown[after:]


def is_written_in(evidence: Evidence, code: CodeType) -> bool:
    """Whether this claim is the one being checked, and the code is written in it."""
    if not _open or _open[-1].evidence is not evidence:
        return False
    body = _open[-1].body
    return body is not None and _inside(code, body)


def use_theorem(name: str, other: Evidence, caller: CodeType, assumed: bool = True) -> None:
    """Let the claim being checked rest on all that a theorem rests on.

    Without `assumed`, what the theorem takes for true is left out, as it is shown here instead.
    """
    if not _open:
        # A True kept in a variable would lose what it rests on.
        raise ChemError(f"theorem '{name}' can only be used inside another theorem or an assert")
    _refuse_helper(f"theorem '{name}' is a step of the claim that calls it", caller)
    rest_on(other, assumed)


def rest_on(other: Evidence, assumed: bool = True) -> None:
    """Let the claim being checked rest on all that another rests on, if one is being checked."""
    note(
        measured=other.measured,
        agreement=other.agreement,
        reduction=other.reduction,
        steps=other.steps,
        trig=other.trig,
        law=other.law,
        sources=frozenset(other.sources),
        contexts=frozenset(other.contexts),
    )
    if _open:
        _open[-1].evidence.outside_modules.update(other.outside_modules)
        _add(other.sorry, _open[-1].evidence.sorry)
        _add(other.assumed if assumed else [], _open[-1].evidence.assumed)
        settle(other.limits if assumed else {})


def assume(what: list[str], caller: CodeType) -> None:
    """Record what the claim being checked takes for true, in words."""
    if not _open:
        # A True that rests on it could be kept, and used later without its mark.
        raise ChemError(
            "write `given`, `lasts`, `gronwall`, `happens`, `settles`, `settles_at`, "
            "`repeats`, `joined`, and `reaches` "
            "inside a theorem or an assert"
        )
    _refuse_helper(
        "`given`, `lasts`, `gronwall`, `happens`, `settles`, `settles_at`, "
        "`repeats`, `joined`, `reaches`, and `encloses` say what one claim assumes",
        caller,
    )
    _add(what, _open[-1].evidence.assumed)


def settle(limits: Mapping[int, Limit]) -> None:
    """Note what settles at some unknowns, each of which stands for one thing in all of a claim.

    Two theorems may each say `w` of another limit. Both are true. But a claim that says both would
    read as if the two were the same number.
    """
    if not _open:
        return
    known = _open[-1].evidence.limits
    for number, limit in limits.items():
        if known.setdefault(number, limit).key != limit.key:
            raise ChemError(
                f"'{limit.name}' is already the number at which '{known[number].of}' settles here, "
                f"so give another name to where '{limit.of}' does"
            )


def _refuse_helper(what: str, caller: CodeType) -> None:
    """Refuse a step that is not written in the claim itself.

    A helper can remember its answer, as many do. It would then run for the first claim that calls
    it, and every later one would look finished.
    """
    body = _open[-1].body
    if body is None or not _inside(caller, body):
        raise ChemError(
            f"{what}, so write it in the body of the theorem or assert itself, and not in a helper"
        )


def _inside(code: CodeType, body: CodeType) -> bool:
    """Whether some code is that of a claim, or of a loop or function written inside it."""
    return code is body or any(
        _inside(code, part) for part in body.co_consts if isinstance(part, CodeType)
    )


def _add[T](some: list[T], to: list[T]) -> None:
    to += [one for one in some if one not in to]
