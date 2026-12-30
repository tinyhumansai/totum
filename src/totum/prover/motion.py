"""The records that describe what a motion claim showed.

The prover constructs these records while checking claims. The certificate writer turns them into
independent proof data; this module only defines their shape.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from totum.certificates.follows import _IN_RATES, _POLYNOMIAL_ARGUMENTS, _in_no_rate
from totum.errors import ChemError

if TYPE_CHECKING:
    from fractions import Fraction

    from totum.prover.core.cases import _Case
    from totum.prover.core.claims import Claim
    from totum.prover.core.fields import Field
    from totum.prover.core.premises import Premise
    from totum.prover.core.state import _Name
    from totum.prover.core.unknowns import Unknown
    from totum.prover.motions.eventually import InProportion
    from totum.prover.proofs import Proof


def _everywhere_now() -> tuple[Premise, ...]:
    """What the open `everywhere` blocks take for true at every point."""
    from totum.prover.core.state import _now

    return tuple(_now.everywhere)


def _lets_now() -> tuple[Unknown, ...]:
    """The formulas that `let` named so far in the claim that runs now (ADR 124)."""
    from totum.checking.evidence import lets_here
    from totum.prover.core.unknowns import Unknown

    return tuple(one for one in lets_here() if isinstance(one, Unknown))


def _given_witness() -> _Case | None:
    """Capture the checked assignment of the active premise block."""
    from totum.prover.core.state import _now

    return _now.given_case


@dataclass(frozen=True)
class InStartShown:
    """The derivatives in the start of a statement, by the numbers of its unknowns (ADR 125).

    `tracked` are the unknowns whose start is moved; each move is a direction, a formula for each
    of them, or the number of an unknown that is moved wherever it is; each block is a multi-index
    and a derivative of each tracked unknown, in the same order.
    """

    tracked: tuple[int, ...]
    moves: tuple[tuple[tuple[Unknown, ...] | None, int | None], ...]
    blocks: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]
    said: bool = False
    """Whether the blocks are said, and not worked out (ADR 155): no rate or start of a block is
    written, and only a stated `goes` or `tells` takes them."""

    def blocks_numbers(self) -> list[int]:
        """The unknowns of the blocks, block by block."""
        return [w for _, ws in self.blocks for w in ws]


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
    gene_reaction: dict[str, object] | None = field(default=None, kw_only=True)
    """A coding sequence and gene rule checked under cited assignments."""
    linear_program: dict[str, object] | None = field(default=None, kw_only=True)
    """An independently checked primal/dual or Farkas witness."""
    finite_spectrum: dict[str, object] | None = field(default=None, kw_only=True)
    """A finite Hermitian spectrum or open-chain density proof."""
    hopf: dict[str, object] | None = field(default=None, kw_only=True)
    """The exact polynomial family and claims of a Hopf bifurcation."""
    production: dict[str, Any] | None = field(default=None, kw_only=True)
    """An independently checked network production witness."""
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
    by: tuple[Unknown, Unknown] | None = None
    """For "joined" with `by`: the clock, and the deadline. If the motion is still going on at the
    moment the clock is at the deadline, the moment of `goal` has come by then."""
    first: tuple[Claim, Claim] | None = None
    """For "joined" with `first`: the comparison `g >= 0` or `g == 0`, and the claim `g == 0` that
    the proofs of `goal` take for true. `goal` is about the first moment at which the comparison
    is true, if there is one. Its last two proofs are that `-g >= 0` at the start, and that `g`
    has a value at every moment."""
    moments: tuple[Moment, ...] = ()
    """For "joined": moments one after another, each from the one before, with what is so at
    each (ADR 130). It has no `goal`, `by` or `first` then, and `always` is so from the last one
    on. Its links hold a `Reached` at the end of the stretch of each moment."""
    steps: Steps | None = None
    links: tuple[Link | Assumption | Reached, ...] = ()
    initial: tuple[Claim, ...] = ()
    """For "repeats": the claims proved at step zero, with the initial formulas substituted."""
    path: object = None
    """For "reaches": the steps in which `orbits.py` followed the motion."""
    section: tuple[int, Fraction, Fraction, Fraction] | None = None
    """Axis, level, and interval of a certified planar return."""
    events: tuple[Jump, ...] = ()
    """For `lasts`: the events that the motion may have, between its flights."""
    so_when: tuple[Claim, ...] = ()
    """For `lasts`: the claims of `always` after `start` are said only where all of these are. For
    the `joined` that shows a part of an ending or a way: that part's `when`."""
    so: tuple[Claim, ...] = ()
    """For the `joined` that shows a part of an ending or a way: its `so`, said at each moment at
    which all of `so_when` is, from the moment reached on. Its last proofs are of these."""
    limits: Mapping[int, Unknown] = field(default_factory=dict)
    """Each in terms of those before it."""
    settling: Settling | None = None
    convergence: Convergence | None = None
    stretch: Stretch | None = None
    """For "lasts_for": its clock, how long it lasts, its box, and what keeps it there."""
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
    parts: tuple[Shown, ...] = ()
    """For "handover": the motion that is followed first, and the one that goes on from its goal.
    For "whether": the statement that shows the side of the question, or the two of `asked`."""
    endings: tuple[Any, ...] = ()
    """For "tells": the answers that the method may give, each an `Ending` of `methods.py`. For
    "goes": the ways that the motion may go."""
    method: object = None
    """For "tells": the `Method` of `methods.py`, with its proofs. For "goes": how it is shown, a
    record of `goes.py`."""
    assuming: tuple[Any, ...] = ()
    """For "goes": what it assumes of each motion, each an `Ending` of `methods.py`, unnamed."""
    past: tuple[Any, ...] = ()
    """For "goes": what it says of the past of each motion, each an `Ending` of `methods.py`,
    unnamed: parts of the motion from the start with each rate times minus one (ADR 141)."""
    exact: bool = False
    """For "goes": that it speaks only of fractions for what is fixed."""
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
    in_start: InStartShown | None = None
    """For "joined", "tells" and "goes" of a `tangent`: the derivatives in the start (ADR 125)."""
    inner: Shown | None = None
    """For `same_for_all`: the statement that its `show` made, with each formula given. Nothing
    builds on it, and its own fields say nothing: what it says is in this one. None where `show`
    said several claims, which are in `under_one_choice`."""
    under_one_choice: tuple[Shown, ...] = ()
    """For `same_for_all` whose `show` said several claims (ADR 140): one whole one-claim
    `same_for_all` for each, in order, with the one choice. This one has no `inner` then."""
    chosen: tuple[tuple[int, tuple[int, ...]], ...] = ()
    """For `same_for_all`: each number, in order, with the unknowns of its list."""
    choice: tuple[tuple[Unknown, Claim], ...] = ()
    """For `same_for_all` that is shown: the formula of each number, in the order of `chosen`,
    with the claim `number == formula` that `inner` is given. `proofs` shows what is claimed of
    the numbers, with the formulas put in."""
    fields_chosen: tuple[tuple[Field, tuple[int, ...]], ...] = ()
    """For `same_for_all`: each field that it says there is, in order, with the unknowns of its
    list, beside its coordinates (ADR 121)."""
    fields_listed: tuple[tuple[Field, tuple[Field, ...]], ...] = ()
    """For a stated `same_for_all`: each field of `fields_chosen` whose list holds fields of the
    statement, with those fields, in the order written (ADR 157)."""
    polynomial_fields: frozenset[int] = frozenset()
    """For `same_for_all`: the ids of the `Field` objects of `fields_chosen` that it says are
    polynomials (ADR 139). They live as long as this does, as `fields_chosen` holds them."""
    field_choice: tuple[tuple[Unknown, Premise], ...] = ()
    """For `same_for_all` that is shown: the witness of each field, in the order of
    `fields_chosen`, with the premise `F(y) == W(y)` at every point that `inner` takes for true."""
    field_proofs: tuple[tuple[tuple[Claim, ...], tuple[Proof | tuple[Proof, ...], ...]], ...] = ()
    """For `same_for_all` that is shown: for each premise of `inner` that is claimed of what is
    chosen, in order, where it holds with the witnesses put in, and a proof of each of its claims
    so, from what is given of the lists alone and that. A bound has a proof of each partial of the
    witness in its range, in the second checker's order (ADR 159)."""
    everywhere: tuple[Premise, ...] = field(default_factory=_everywhere_now, kw_only=True)
    """What is taken for true at every point, of the fields of a motion (ADR 113)."""
    side: str = ""
    """For "whether": "yes" or "no", the side of the question that the one statement in `parts`
    shows. Empty for a question that is stated and open."""
    asked: Shown | None = None
    """For "whether" about a motion: the `goes` that it asks, stated (ADR 132). `parts` is the side
    yes then, or, for no, the `goes` from the point and the `lasts_for` that says how long."""
    failing: object = None
    """For "whether" about a motion answered no: the `FailsAt` of `motions/questions.py`, with the
    point, the clock and how each way fails."""
    lets: tuple[Unknown, ...] = field(default_factory=_lets_now, compare=False, kw_only=True)
    """The formulas that `let` named in the code of the claim that made this, before it was made
    (ADR 124). Its words may print those names, beside the names of what it says. No proof reads
    them."""

    def __post_init__(self) -> None:
        """Refuse a premise about partial derivatives under a rule that cannot write it down.

        Only `show` about numbers writes a residual for each premise, which `certificates/`
        replays. Another rule would be accepted here and then refused when its proof is written.
        """
        if self.rule != "numbers" and any(claim.of._has_partial for claim in self.given):
            raise ChemError(
                "a premise about partial derivatives is allowed only in `show` of a claim about "
                f"numbers, not under the rule '{self.rule}'; `there_is`, `refutes`, and motion "
                "claims do not take one"
            )

        if self.everywhere:
            self._ask_premises()
        self._ask_defined_numbers()
        if self.rule not in FIELDS_IN_MOTION and (self.rates is not None or self.rule == "repeats"):
            said = [*self.given, *self.always, *self.start, *self.throughout, *self.goal]
            said += [claim for at in self.moments for claim in at.claims()]
            # The ways of `goes`, and what it assumes and says of the past, are what it says too.
            said += [
                claim
                for one in (*self.endings, *self.assuming, *self.past)
                for part in one.parts
                for claim in part.claims()
            ]
            formulas = [*(self.rates or {}).values(), *(claim.of for claim in said)]
            if any(one.has_field for one in formulas):
                raise ChemError(
                    f"a field is not taken in a motion under the rule '{self.rule}' yet; only "
                    f"{', '.join(FIELDS_IN_MOTION)} take one"
                )

    def _ask_defined_numbers(self) -> None:
        """Refuse a number that a motion defines where `certificates/` refuses it (ADRs 119-126).

        It is in the claims of `show`; in the rates of the rules that the second checker lists
        (`NUMBERS_IN_RATES`), by its value, and in those of `goes` at polynomials in plain
        unknowns, moving or fixed (ADRs 120, 137); and in what a motion says, rule by rule, as
        `follows._without_held` leaves it. Never in what is given, and the unknowns and arguments
        of its motion are in no other part of the statement.
        """
        from totum.prover.core.claims import Claim
        from totum.prover.core.unknowns import _all_names_in, _is_ordinary_name, _parts_of

        def names_in(*formulas: object) -> list[_Name]:
            parts = [
                part
                for one in formulas
                for part in _parts_of(one.of if isinstance(one, Claim) else one)  # type: ignore[arg-type]
            ]
            return _all_names_in(*parts)

        parts = [
            claim
            for one in (*self.endings, *self.assuming, *self.past)
            for part in one.parts
            for claim in part.claims()
        ]
        moments = [
            *(self.by or ()),
            *(self.first or ()),
            *(
                one
                for ending in self.endings
                for part in ending.parts
                for one in (*(part.by or ()), *([part.first] if part.first is not None else []))
            ),
        ]
        # And the deadline and the first moment of each of moments one after another (ADR 130).
        chains = [
            *self.moments,
            *(one for ending in self.endings for part in ending.parts for one in part.moments),
        ]
        moments += [
            one
            for at in chains
            for one in (*(at.by or ()), *([at.first] if at.first is not None else []))
        ]
        said = [*self.given, *self.always, *self.start, *self.throughout, *self.goal, *parts]
        # What is so at each moment of a chain and up to it, as for a part's (`Says.claims`).
        said += [claim for at in self.moments for claim in (*at.goal(), *at.up_to)]
        rates = list((self.rates or {}).values())
        names = names_in(*rates, *said, *moments)
        defined = [name for name in names if name.follow is not None]
        if not defined:
            _ask_fresh(names, [*rates, *said, *moments])
            return
        if self.rule not in DEFINED_IN:
            raise ChemError(
                "a number that a motion defines is only for a claim about numbers, with `show`, "
                f"the rates of {', '.join(NUMBERS_IN_RATES)}, and what a motion, a way of goes or "
                f"an ending of tells says, so far, and not for the rule '{self.rule}'"
            )
        if any(name.follow is not None for name in names_in(*self.given)):
            raise ChemError(
                "what is given speaks of no number that a motion defines, so say it in the claim, "
                "with `ends` in `using`"
            )
        rest = _refused_here(self)
        jumps = [
            one for jump in self.events for one in (*jump.formulas(), *(c.of for c in jump.when))
        ]
        # And the `when` of a part of an ending or a way, as that of `lasts`.
        whens = [c.of for ending in self.endings for part in ending.parts for c in part.when]
        _refuse_numbers_said([*rest, *moments, *jumps, *(c.of for c in self.so_when), *whens])
        if self.rule == "lasts" and self.events:
            _refuse_numbers_said([*self.start, *self.throughout])
        if rates and any(name.follow is not None for name in names_in(*rates)):
            if self.rule not in NUMBERS_IN_RATES:
                raise ChemError(
                    "a number that a motion defines is in the rates of "
                    f"{', '.join(NUMBERS_IN_RATES)} alone, so far"
                )
            jets = [
                name.follow
                for name in names_in(*rates)
                if name.follow and name.follow.by is not None
            ]
            if jets:
                # In the second checker's words, of order 1 if any is (ADR 149).
                raise ChemError(_in_no_rate(min(one.definition.order for one in jets)))
            arguments = [
                argument
                for name in names_in(*rates)
                if name.follow is not None
                for argument in name.follow.arguments
            ]
            if self.rule == "goes" and not all(
                not one.below
                and not one.needs
                and all(_is_ordinary_name(part) for part in _all_names_in(one.top))
                for one in arguments
            ):
                raise ChemError(_POLYNOMIAL_ARGUMENTS)
        own = {
            one.number
            for name in defined
            for one in (*name.follow.definition.unknowns, *name.follow.definition.arguments)  # type: ignore[union-attr]
        }
        if any(name.number in own for name in names):
            raise ChemError(
                "the unknowns and arguments of a motion that defines numbers are its own: speak of "
                "its numbers at other formulas"
            )
        _ask_fresh(names, [*rates, *said, *moments])

    def _ask_premises(self) -> None:
        """Refuse a premise at every point that this rule cannot write, or that is not fresh."""
        from totum.prover.core.unknowns import _all_names_in, _parts_of

        if self.rule not in PREMISES_IN:
            raise ChemError(premises_refused(self.rule))
        said = [*self.given, *self.always, *self.start, *self.throughout, *self.goal]
        formulas = [*(self.rates or {}).values(), *(claim.of for claim in said)]
        formulas += [
            one for jump in self.events for one in (*jump.formulas(), *(c.of for c in jump.when))
        ]
        # And the ways of `tells` and `goes`, and what `goes` assumes (ADR 122), as
        # `certificates/` reads them: their numbers are another for each motion.
        ways = (*self.endings, *self.assuming, *self.past)
        formulas += [claim.of for one in ways for part in one.parts for claim in part.claims()]
        numbers = {n for one in ways for n in one.some}
        numbers |= {n for one in ways for part in one.parts for n in part.for_each}
        named = {
            name.number for name in _all_names_in(*(p for f in formulas for p in _parts_of(f)))
        }
        named |= set(self.rates or {}) | numbers
        if any(claim.of.has_field for claim in self.given):
            raise ChemError(
                "with what holds at every point, what is given is about no field: say it in "
                "`everywhere`"
            )
        about_numbers = self.rule == "numbers"
        if about_numbers:
            from totum.prover.core.premises import _ask_points_around_numbers

            # As `certificates/` asks it, first: a point is no name that an integral binds,
            # nor one of a motion that defines numbers.
            _ask_points_around_numbers(
                self.everywhere, [claim.of for claim in (*self.given, *self.always)]
            )
        for premise in self.everywhere:
            points = {name.number for name in premise.at}
            if points & named:
                raise ChemError(_POINT_ELSEWHERE if about_numbers else _POINT_IN_THE_MOTION)
            inside = {
                name.number for one in premise.formulas() for name in _all_names_in(*_parts_of(one))
            }
            if (inside - points) & set(self.rates or {}):
                raise ChemError("what holds at every point is about what never changes")
            if (inside - points) & numbers:
                raise ChemError(
                    "what holds at every point names a number of an ending, a way, or an "
                    "assumption, which may be another for each motion: it is about what never "
                    "changes"
                )
        if self.rule == "numbers":
            from totum.prover.core.premises import _ask_steady

            # A claim about numbers has no `fixed`: what a premise may name beside its points is
            # worked out as `certificates/` works it out (ADR 150).
            _ask_steady(self.everywhere, [claim.of for claim in (*self.given, *self.always)])

    def witness_assignments(self) -> list[str]:
        """Show each choice made by a witness, in the prover's notation."""
        from totum.prover.core.state import _names

        if self.witness_case is not None:
            return [f"{_names[n].text} = {value}" for n, value in self.witness_case.items()]
        return [f"{_names[n].text} = {term}" for n, term in self.witness_terms.items()]


def _ask_fresh(names: Sequence[_Name], said: Sequence[object]) -> None:
    """Refuse an unknown or an argument of any motion that defines numbers of the statement among
    the names of what it says, as `certificates.follows._check_definitions` asks of every
    statement (its rule 5), in its words. The motions are those of each number said, also inside
    a bound on partial derivatives, and of each number that their rates, start or end hold, all
    the way down (`premises._Held`), as the file holds each of them. The check above asks it of
    the motions of the numbers said alone, in its own words, and this asks the rest."""
    from totum.prover.core.claims import Claim
    from totum.prover.core.premises import _HELD_ELSEWHERE, _Held
    from totum.prover.core.unknowns import Unknown

    if not any(name.follow is not None or name.bound is not None for name in names):
        return
    formulas: list[Unknown] = []
    for one in said:
        formula = one.of if isinstance(one, Claim) else one
        assert isinstance(formula, Unknown)
        formulas.append(formula)
    held = _Held.of((), formulas)
    if {name.number for name in names} & (held.own | held.held):
        raise ChemError(_HELD_ELSEWHERE)


_POINT_IN_THE_MOTION = (
    "a point of `everywhere` is an unknown that the motion claim does not speak of"
)
_POINT_ELSEWHERE = "a point of a premise is in no other part of the statement"
"""For a claim about numbers, in the words of `certificates/` (ADR 150)."""


FIELDS_IN_MOTION = ("lasts", "happens", "hits", "eventually", "joined", "tells", "goes")
"""The rules about a motion that take a field in their rates and claims, as `certificates/` does."""


PREMISES_IN = ("numbers", *FIELDS_IN_MOTION)
"""The rules that take what holds at every point, as `certificates/` does: a motion with a field,
and a claim about numbers that `show` makes (ADR 150)."""


def premises_refused(rule: str) -> str:
    """Why a statement of `rule` takes no premise at every point."""
    return (
        "what holds at every point is for a claim about numbers that `show` makes, and for a "
        f"motion of {', '.join(FIELDS_IN_MOTION)}, and not for the rule '{rule}'"
    )


def _refused_here(shown: Shown) -> list[Claim]:
    """The claims that hold no number that a motion defines, by the rule, as `follows._without_held`
    leaves them: by their fields. What is given, the moments of `by` and `first`, events and `when`
    are asked apart."""
    if shown.rule in ("numbers", "joined"):
        return []
    if shown.rule == "lasts":
        return list(shown.goal)
    if shown.rule in ("happens", "hits", "eventually"):
        return [*shown.always, *shown.start, *shown.goal]
    if shown.rule == "goes":
        return [*shown.always, *shown.goal]
    return [*shown.always, *shown.start, *shown.throughout, *shown.goal]


def _refuse_numbers_said(formulas: Iterable[object]) -> None:
    """Refuse a number that a motion defines in a part of what a motion statement says that holds
    none, as `certificates/` refuses it (ADR 126, Decision 1): what counts down, a level, an event,
    `when`, the moment of `by` or `first`, and every part of a rule that `_refused_here` names.
    """
    from totum.prover.core.claims import Claim
    from totum.prover.core.unknowns import _all_names_in, _parts_of

    parts = [
        part
        for one in formulas
        for part in _parts_of(one.of if isinstance(one, Claim) else one)  # type: ignore[arg-type]
    ]
    if any(name.follow is not None for name in _all_names_in(*parts)):
        raise ChemError(
            "a number that a motion defines is not in this part of what the rule says, so far"
        )


NUMBERS_IN_RATES: tuple[str, ...] = _IN_RATES
"""The rules whose rates may have numbers that a motion defines: the second checker's own list,
so the two take the same (ADRs 120, 137)."""


DEFINED_IN = ("numbers", *NUMBERS_IN_RATES, "tells")
"""The rules that may speak of numbers that a motion defines at all, as `certificates/` has it."""


ABOUT_NUMBERS = ("numbers", "cases")
"""The rules for what is so whatever the numbers are: `show`, and two of those put together."""


type Indexed = tuple[
    Unknown, tuple[tuple[Unknown, Unknown, Unknown], ...], tuple[tuple[str, Unknown, Unknown], ...]
]


@dataclass(frozen=True)
class Steps:
    """What `repeats` was told: where each unknown starts, what a step makes of it, what is new."""

    first: Mapping[int, Unknown]
    after: Mapping[int, Unknown]
    fresh: tuple[int, ...]
    indexed: Indexed | None = None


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
class Stretch:
    """What `lasts_for` was told: the clock, the time, the box, and the `lasts` that keeps it.

    `smooth` shows from `given`, the box, and the clock between 0 and `until` that each root or
    log in the rates is of what is above zero; `smooth_given` is what it was given.
    """

    clock: int
    until: Unknown
    box: Mapping[int, tuple[Unknown, Unknown]]
    invariant: Shown
    long: Proof
    inside: tuple[Proof, ...]
    """That each face of the box follows from `given` and the start, without the motion."""
    smooth: tuple[Proof, ...]
    smooth_given: tuple[Claim, ...]
    end_given: tuple[Claim, ...]
    """What the proofs of what is so at the end were given: the clock is `until` among it."""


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
    level: Unknown | None = None
    """If the event has to happen: g, for the first moment at which g >= 0."""
    below: Claim | None = None
    """For such an event: that g is not above zero, which each proof about a flight may take."""
    value: Proof | None = None
    """For such an event: that g and its change have a value at every moment of a flight."""
    leaves: tuple[tuple[Claim, Proof], ...] = ()
    """For such an event: that g is below zero just after it. Each claim is of the state before
    the event, and its proof is of the claim about what the event makes of that state: g below
    zero, or g not above zero and its change below zero."""
    guards: tuple[Claim, ...] = ()
    """For an event that chooses (ADR 142): its guards. Its proofs are then in `cases`."""
    chosen: Mapping[int, tuple[Unknown, ...]] = field(default_factory=dict)
    """For an event that chooses: for each unknown that it chooses for, its formula in each case."""
    cases: tuple[Jump, ...] = ()
    """For an event that chooses: the event in each case, with its whole steps and its proofs."""
    facts: tuple[Claim, ...] = ()
    """For one case of an event that chooses: what its proofs took for true beside `when`."""

    def formulas(self) -> list[Unknown]:
        """What it makes of the unknowns in every case, and its guards."""
        found = [*self.steps.values(), *(one for values in self.chosen.values() for one in values)]
        return [*found, *(guard.of for guard in self.guards)]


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
    """What was true at every moment when it was reached, with what `ends` and the like said then:
    what its placement was checked with, which the writer gives it where it has no proof."""
    first: bool = False
    """In a join with `first`: that what it takes for true at every moment is only that `g` is
    not above zero, which is so up to the first moment. So that is not shown."""
    deadline: Proof | None = None
    """In a join with `by`, for a theorem that waits: that its deadline is not after that one."""
    comes: bool = False
    """In a join of moments one after another: that it is the theorem that waits for a moment at
    which the first moment of its stretch has come, and shows that it comes."""


@dataclass(frozen=True, eq=False)
class Moment:
    """One of moments one after another, each from the one before (ADR 130). `moment` makes it.

    With `first`, the first moment at which that comparison is so, at the one before or later, or
    after it with `after`, if there is one. With `by`, the clock and the deadline, the moment comes
    by then, if the motion is still going on then. With neither, it is the moment that a theorem
    waits for. All of `once` is so at it.
    """

    once: tuple[Claim, ...]
    first: Claim | None = None
    after: bool = False
    by: tuple[Unknown, Unknown] | None = None
    comes: bool = False
    """With `first`: the moment comes, unless the motion ends first. The one theorem of its
    stretch that waits shows it."""
    theorem: object = None
    """In `joined`, as it is written: the theorem of `comes`, which `joined` puts last in the
    stretch of the moment, and takes out of what is kept."""
    up_to: tuple[Claim, ...] = ()
    """With `first`: what is so at every moment from the moment before up to it, and at it."""

    def goal(self) -> tuple[Claim, ...]:
        """What is so at it, as written: with `by`, also that the clock is not past the
        deadline."""
        from totum.prover.core.claims import Claim

        if self.by is None:
            return self.once
        clock, late = self.by
        return (*self.once, Claim(late - clock, ">="))

    def claims(self) -> tuple[Claim, ...]:
        """All that it says: what is so at it and up to it, its deadline, and what it is the
        first moment of."""
        return (*self.goal(), *self.up_to, *([self.first] if self.first is not None else []))


@dataclass(frozen=True, eq=False)
class Reached:
    """In a join of moments one after another: the end of the stretch of one, and its proofs.

    `goal` shows what is so at the moment. For the first moment of something, `sign` shows that
    `-g >= 0` at the moment before (not with `after`), and `value` that `g` has a value at every
    moment; `then` is what is taken for true at the moment, `g == 0` and, with `after`, that its
    change is not below zero.
    """

    number: int
    moment: Moment
    goal: tuple[Proof, ...]
    sign: Proof | None = None
    value: Proof | None = None
    comes: Proof | None = None
    """With `comes`: that the formula is above zero (with `after`), or not below it, at the
    moment that the theorem marked `comes` waits for."""
    leaves: tuple[Proof, ...] = ()
    """With `after` and `comes`: that `-g > 0`, or `-g >= 0` and minus its change `> 0`, at the
    moment before."""
    up_to: tuple[Proof, ...] = ()
    """With `up_to`: each of its claims, from what is so from the moment before on, what holds up
    to the moment, and `below`."""
    below: tuple[Claim, ...] = ()
    """With `up_to`: `-g >= 0`, which is so at every moment up to the moment."""
    then: tuple[Claim, ...] = ()
    start: bool = False
    """Whether it is the first moment, whose sign may take the start for true."""


@dataclass(frozen=True, eq=False)
class Assumption:
    """A link of the `joined` that shows a part of a way of `goes`: one part of an assumption.

    `which` is the assumption and its part, by their places. `each` has what is put in for each
    number of its `for_each`, and `known` what was true at every moment when it was reached, which
    may say why each has a value.
    """

    which: tuple[int, int]
    each: Mapping[int, Unknown]
    known: tuple[Claim, ...] = ()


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
    links: Iterable[Link | Assumption | Reached] = (),
    at_once: bool = False,
    events: Iterable[Jump] = (),
    limits: Mapping[int, Unknown] | None = None,
    settling: Settling | None = None,
    clocked: tuple[Unknown, Unknown] | None = None,
    *,
    example_start: Iterable[Claim] = (),
    convergence: Convergence | None = None,
    by: tuple[Unknown, Unknown] | None = None,
    first: tuple[Claim, Claim] | None = None,
    so_when: Iterable[Claim] = (),
    moments: Iterable[Moment] = (),
    so: Iterable[Claim] = (),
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
        by=by,
        first=first,
        convergence=convergence,
        so_when=tuple(so_when),
        moments=tuple(moments),
        so=tuple(so),
    )
