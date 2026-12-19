"""The records that describe what a motion claim showed.

The prover constructs these records while checking claims. The certificate writer turns them into
independent proof data; this module only defines their shape.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from fractions import Fraction

    from totum.prover import Claim, InProportion, Proof, Unknown, _Case, _Name


def _given_witness() -> _Case | None:
    """Capture the checked assignment of the active premise block."""
    from totum.prover import _now

    return _now.given_case


@dataclass(frozen=True)
class MatrixRank:
    """Formula operands for the two bounds on a matrix rank."""

    matrix: tuple[tuple[Unknown, ...], ...]
    pivots: tuple[int, ...]
    left_inverse: tuple[tuple[Unknown, ...], ...]
    null_vectors: tuple[tuple[Unknown, ...], ...]


@dataclass(frozen=True)
class Shown:
    """One thing that a theorem showed, in full: what it took for true, and what follows.

    Without `rates` it is about numbers: whatever they are, if `given` is true of them, so is
    `always`. The rule "cases" says the same, and shows it for both sides of the comparison `on`.
    With `rates` it is about every motion that obeys them, in which the unknowns in `fixed` never
    change, and `given` and `throughout` are true at each moment. If `start` is true at some
    moment, then `always` is true from then on. If there is a `goal`, there is first a moment at
    which all of `goal` is true, and `always` is true from that one on. With `at_once`, that is
    the same moment, so nothing has to be waited for.

    An unknown in `limits` is not any number. It is the one at which its formula there settles in
    this motion: the greatest floor of what never rises, or the least ceiling of what never falls.
    If all that is taken for true is, then there is such a number. What is taken for true of that
    number itself is not used to show that it is there.
    """

    rule: str
    """The rule that shows it: "numbers" for `show`, or the word that the program used."""
    given: tuple[Claim, ...]
    example_start: tuple[Claim, ...] = field(default=(), kw_only=True)
    """Initial givens about moving unknowns, used only when checking an exact example."""
    finite_claim: tuple[dict[str, Any], list[Any]] | None = field(default=None, kw_only=True)
    """For a finite-state theorem, the graph and proposition checked on it."""
    linear_program: dict[str, object] | None = field(default=None, kw_only=True)
    """An independently checked primal/dual or Farkas witness."""
    matrix_rank: MatrixRank | None = field(default=None, kw_only=True)
    always: tuple[Claim, ...] = ()
    rates: Mapping[int, Unknown] | None = None
    fixed: frozenset[int] = frozenset()
    start: tuple[Claim, ...] = ()
    throughout: tuple[Claim, ...] = ()
    goal: tuple[Claim, ...] = ()
    at_once: bool = False
    proofs: tuple[Proof | InProportion, ...] = ()
    """Of all that the rule asks for, in its order."""
    counts: tuple[Unknown, Unknown] | None = None
    """What counts down to the goal, and by how much at least. For "hits": level and rise."""
    clocked: tuple[Unknown, Unknown] | None = None
    """For "hits", if it says when: the clock, and the deadline that it is not past at the hit."""
    steps: Steps | None = None
    links: tuple[Link, ...] = ()
    path: object = None
    """For "reaches": the steps in which `orbits.py` followed the motion."""
    events: tuple[Jump, ...] = ()
    """For `lasts`: the events that the motion may have, between its flights."""
    limits: Mapping[int, Unknown] = field(default_factory=dict)
    """Each in terms of those before it."""
    settling: Settling | None = None
    convergence: Convergence | None = None
    on: Claim | None = None
    """For "cases": the comparison that the first proof takes for true, and the second for false."""
    each: tuple[Claim, ...] = ()
    """For "each_n": what is true for each n, in numbers that may be others for each n."""
    large: tuple[Claim, ...] = ()
    """For "each_n": what is true of n from some n on, such as `n * a + b >= 0`."""
    varies: frozenset[int] = frozenset()
    """For "each_n": the unknowns that are other numbers for each n."""
    grows: int | None = None
    """For "each_n": the one among them that passes every number."""
    back: Shown | None = None
    """For "comes_back": what says that the motion is where it began, at a later moment."""
    endings: tuple[Any, ...] = ()
    """For "tells": the answers that the method may give, each an `Ending` of `methods.py`."""
    method: object = None
    """For "tells": the `Method` of `methods.py`, with its proofs."""
    open: str = ""
    """What is still to be shown, if this was stated in `stated` and not shown. It has no proofs
    then, and what builds on it rests on it."""
    root: Rooted | None = None
    """For "root": the formula, the unknown that runs, the ends, the rise, and the root."""
    weight: Unknown | None = None
    """For "dulac": the formula that the two rates are weighed by before their divergence."""
    given_case: _Case | None = field(default_factory=_given_witness, compare=False)
    """The candidate checked against the given assumptions."""
    witness_case: Mapping[int, Fraction] | None = None
    """An exact point that meets the givens and meets or refutes the conclusion."""
    witness_terms: Mapping[int, Unknown] = field(default_factory=dict)
    """Simultaneous polynomial witnesses for the bound unknowns of an existential claim."""
    refuted: Shown | None = None
    """For a refutation, the earlier statement the point makes false."""

    def witness_assignments(self) -> list[str]:
        """Show each choice made by a witness, in the prover's notation."""
        from totum.prover import _names

        if self.witness_case is not None:
            return [f"{_names[n].text} = {value}" for n, value in self.witness_case.items()]
        return [f"{_names[n].text} = {term}" for n, term in self.witness_terms.items()]


ABOUT_NUMBERS = ("numbers", "cases")
"""The rules for what is so whatever the numbers are: `show`, and two of those put together."""


@dataclass(frozen=True)
class Steps:
    """What `repeats` was told: where each unknown starts, what a step makes of it, what is new."""

    first: Mapping[int, Unknown]
    after: Mapping[int, Unknown]
    fresh: tuple[int, ...]


@dataclass(frozen=True)
class Rooted:
    """What `root_between` was told: a formula of a runner, an interval, a rise, and the root.

    The proofs of the statement are, in order: that the ends are in order, that the formula is not
    above zero at the start and not below it at the end, that the rise is above zero, and that the
    formula less rise times runner does not fall from the start to the end.
    """

    runner: Unknown
    of: Unknown
    start: Unknown
    end: Unknown
    rise: Unknown
    at: Unknown


@dataclass(frozen=True)
class Settling:
    """What `settles` was told, beside its one limit: the margin, the bound, and which way it goes.

    Its proofs are that the formula never passes the bound, and that it never turns back.
    """

    margin: int
    bound: Unknown
    falls: bool


@dataclass(frozen=True)
class Convergence:
    """A compact orbit, its Lyapunov polynomial, and the state it approaches."""

    invariant: Shown
    box: Mapping[int, tuple[Unknown, Unknown]]
    point: Mapping[int, Unknown]
    formula: Unknown
    margin: int
    lyapunov: Unknown
    order: int
    at_limit: tuple[Claim, ...]


@dataclass(frozen=True)
class Jump:
    """An event that `lasts` was given: what it makes of the unknowns, and what holds before it.

    `proofs` has one for each claim that lasts, in the order of `start`: that it is true of what the
    event makes of a state in which all that holds at each moment is true, and all of `when`.
    """

    steps: Mapping[int, Unknown]
    when: tuple[Claim, ...]
    proofs: tuple[Proof, ...]
    case: _Case


@dataclass(frozen=True, eq=False)
class Link:
    """One theorem about a motion in a chain, and why it fits where it is."""

    shown: Shown
    by: Mapping[int, Unknown]
    rates: Mapping[int, Proof]
    """That an unknown there changes here as it does there. Not for what is the same formula."""
    bounds: Mapping[int, Proof]
    given: tuple[Proof, ...]
    throughout: tuple[Proof, ...]
    start: tuple[Proof, ...]
    always: tuple[Claim, ...]
    goal: tuple[Claim, ...]
    known: tuple[Claim, ...] = ()
    """What was true at every moment when it was reached."""


def _about_motion(
    rule: str,
    rates: Mapping[int, Unknown],
    still: Iterable[_Name],
    given: Iterable[Claim],
    start: Iterable[Claim] = (),
    throughout: Iterable[Claim] = (),
    always: Iterable[Claim] = (),
    goal: Iterable[Claim] = (),
    proofs: Iterable[Proof | InProportion] = (),
    counts: tuple[Unknown, Unknown] | None = None,
    links: Iterable[Link] = (),
    at_once: bool = False,
    events: Iterable[Jump] = (),
    limits: Mapping[int, Unknown] | None = None,
    settling: Settling | None = None,
    clocked: tuple[Unknown, Unknown] | None = None,
    *,
    example_start: Iterable[Claim] = (),
    convergence: Convergence | None = None,
) -> Shown:
    """Build the common record for a theorem about a motion."""
    return Shown(
        rule,
        given=tuple(given),
        example_start=tuple(example_start),
        always=tuple(always),
        rates=dict(rates),
        fixed=frozenset(name.number for name in still),
        start=tuple(start),
        throughout=tuple(throughout),
        goal=tuple(goal),
        proofs=tuple(proofs),
        counts=counts,
        links=tuple(links),
        at_once=at_once,
        events=tuple(events),
        limits=dict(limits or {}),
        settling=settling,
        clocked=clocked,
        convergence=convergence,
    )
