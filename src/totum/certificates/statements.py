"""What a statement is once it is read: its atoms, claims, endings, and the statements it rests on.

These are the dataclasses `Statement`, `Ending`, `Says`, `Jump`, `Emergence`, `Move`, `InStart`
and `Let`, and `_Cited`, which notes each earlier statement that a proof reads, so that a theorem
knows what it rests on. They carry data and check nothing themselves.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import chain
from typing import Any

from .atoms import Atom
from .core import Claim, Polynomial, _ask
from .polynomials import _add


@dataclass
class Moment:
    """One of the moments of a chain, each from the one before it (ADR 130). See `Says.moments`.

    With `first`, `g >= 0` or `g == 0`, it is the first moment, at the one before or later, at
    which that is so, if there is one; with `after`, the first after the one before, and not at it.
    With `comes`, a first moment comes, unless the motion ends first: a link of its stretch shows
    that. With `up_to`, its claims are so at every moment from the one before up to a first
    moment, and at it. With `by`, the clock and the deadline, it comes by then if the motion is
    still going on at it, and the last claim of `goal` is that the clock is not past it. With
    neither, it is the moment that a link waits for, at the one before or later. All of `goal` is
    so at it.
    """

    goal: list[Claim]
    first: Claim | None = None
    after: bool = False
    by: tuple[Polynomial, Polynomial] | None = None
    comes: bool = False
    up_to: list[Claim] = field(default_factory=list)


@dataclass
class Says:
    """One thing that an ending says of the motion from its start on. See `Ending`."""

    each: set[int]
    """The unknowns that may be any numbers in it: it is said for each of them."""
    goal: list[Claim]
    """True together at the start or at a later moment, unless the motion ends first."""
    always: list[Claim]
    """True from that moment on, or from the start on if there is no `goal`."""
    by: tuple[Polynomial, Polynomial] | None = None
    """With `by`, the clock and the deadline: the moment of `goal` comes by then if the motion is
    still going on at it, and the last claim of `goal` is that the clock is not past it, as for a
    "joined" with `by`."""
    first: Claim | None = None
    """With `first`, `g >= 0` or `g == 0`: `goal` is so at the first moment at which it is, if
    there is one, as for a "joined" with `first`. There is no `always`."""
    moments: list[Moment] = field(default_factory=list)
    """Moments one after another, the first from the start, each later one from the one before
    (ADR 130). Then `goal` is empty, there is no `by` or `first`, and `always` is true from the
    last moment on, as for a "joined" with `moments`. Never with `so`."""
    so: list[Claim] = field(default_factory=list)
    """True at each moment at which all of `when` is, from the moment of `goal` on, or from the
    start on if there is no `goal`. Never with `first` or `moments`. A file writes `so` and `when`
    together, or neither, and neither empty."""
    when: list[Claim] = field(default_factory=list)
    """The moments at which `so` is said."""
    sure: bool = False
    """Only in what "goes" assumes: the motion gets to the moment of `goal`, so one that ends first
    is not spoken of (ADR 133). No step of a proof reads it."""


@dataclass(frozen=True)
class Premise:
    """What holds at every point: at each point `at` of which `where` is true, so is `claims`.

    `at` are the point unknowns, which are any numbers, and in no other part of the statement. Each
    formula is a polynomial in unknowns and in jets of fields, which have a value at every point.
    The other unknowns in it never change in the motion that the statement is about.
    """

    at: tuple[int, ...]
    where: tuple[Claim, ...]
    claims: tuple[Claim, ...]


@dataclass(frozen=True)
class Extreme:
    """The least, or the greatest, of a formula over a window of a definition's motion (ADR 148).

    `formula` is made of the motion's own unknowns (not its tangents) and its arguments. At the
    arguments A, the number is the greatest lower bound (for a least) or the least upper bound of
    `formula` over every moment from the start to the moment at which the motion ends, while it
    goes on: it need not be reached, and it is neither smooth nor continuous in A.
    """

    name: str
    least: bool
    formula: Polynomial


@dataclass(frozen=True)
class Definition:
    """A motion that defines numbers: what its unknowns are at the moment that it ends (ADR 119).

    Each unknown in `unknowns` has its rate in `rates` and its start in `start`, both at the same
    place. The start is made of the `arguments`, and the rates of the unknowns and the arguments.
    `clock` is one of the unknowns, with the rate 1 and the start 0. The motion ends at the first
    moment at which `until` is not below zero; with `timed`, `until` is the clock less a formula
    of the arguments, and it ends when the clock is that. Each of `tangents` is an unknown x, the
    place of an argument, and the unknown w that is how x changes with that argument, at the same
    time after the start. The unknowns that are no such w are the base of the motion.
    """

    name: str
    unknowns: tuple[int, ...]
    arguments: tuple[int, ...]
    rates: tuple[Polynomial, ...]
    start: tuple[Polynomial, ...]
    clock: int
    until: Polynomial
    timed: bool = False
    tangents: tuple[tuple[int, int, int], ...] = ()
    holds: frozenset[str] = frozenset()
    """What its rates hold beside `follows._OWN`, once it is checked: "follow" if they
    hold numbers of an earlier definition (ADR 145). It is no part of the key."""
    fields: frozenset[str] = frozenset()
    """The names of the fields whose derivatives its rates, `until` or start hold, once it
    is checked (ADR 146). It is no part of the key, which names each jet by its field."""
    extremes: tuple[Extreme, ...] = ()
    """The least and greatest of formulas over its window, from the start to the moment at which
    it ends (ADR 148). They are no part of the key, so an end number keeps its identity; each
    such number is keyed by its own `Follow.extreme_key`."""
    order: int = 1
    """The highest order of a derivative of its numbers that a statement may speak of (ADR 149):
    1, or 2 to 12 as the file writes it. It is part of the key when it is not 1."""
    said_along: frozenset[int] = frozenset()
    """The places of the arguments in which an open statement says a first derivative of its
    numbers with no tangents in that argument, once it is checked (ADR 155). It is no part of the
    key. The words move each such argument after the definition's lines, as they do one with
    tangents (ADR 136)."""

    def __post_init__(self) -> None:
        """Note the place of each unknown, the first if one is there twice, so that its rate and
        its start are found at once, and not by a pass over the unknowns for each."""
        places: dict[int, int] = {}
        for place, x in enumerate(self.unknowns):
            places.setdefault(x, place)
        object.__setattr__(self, "_places", places)

    def base(self) -> tuple[int, ...]:
        """The unknowns of the motion itself, in their order: all but the tangents."""
        tangents = {w for _, _, w in self.tangents}
        return tuple(x for x in self.unknowns if x not in tangents)

    def _place(self, x: int) -> int:
        """Where an unknown is among the unknowns; one that is not there is refused as by
        `tuple.index`."""
        places: dict[int, int] = self.__dict__["_places"]
        return places[x] if x in places else self.unknowns.index(x)

    def rate(self, x: int) -> Polynomial:
        """The rate of one of the unknowns."""
        return self.rates[self._place(x)]

    def begins(self, x: int) -> Polynomial:
        """The start of one of the unknowns."""
        return self.start[self._place(x)]


@dataclass(frozen=True)
class Move:
    """One way in which the start of a motion is moved by a number h (ADR 125).

    Either a direction, one formula of what never changes for each tracked unknown, so that the
    start is moved by h times it, or a `parameter`: an unknown that never changes, moved by h
    wherever it is, in the rates and in the start.
    """

    direction: tuple[Polynomial, ...] | None = None
    parameter: int | None = None


@dataclass(frozen=True)
class InStart:
    """Derivatives of any order in the start (ADR 125): `_check_in_start` argues why they are so.

    `tracked` are the unknowns of the motion whose start the moves move, in one order. Each block
    is a multi-index, one whole number for each move, and one unknown for each tracked unknown, in
    that order: at each moment, the derivative at h = 0 of that unknown at the same time, that many
    times in each h.
    """

    tracked: tuple[int, ...]
    moves: tuple[Move, ...]
    blocks: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]
    moved_start: tuple[Polynomial, ...] | None = None
    """When a number is moved: the start S of each tracked unknown, in the order of `tracked`, from
    its one claim `x - S == 0` at first, as `_check_in_start` found it. The words print it."""
    said: bool = False
    """Whether the blocks are said, and not worked out (ADR 155): then no block has a rate or a
    start, the statement is an open "goes" or "tells", and `_check_said_in_start` asks only what
    makes the derivatives exist. No rule takes such a statement for shown."""

    def derivatives(self) -> list[int]:
        """The unknowns of the blocks, block by block, each in the order of `tracked`."""
        return [w for _, ws in self.blocks for w in ws]

    def parameters(self) -> set[int]:
        """The unknowns that are moved wherever they are."""
        return {move.parameter for move in self.moves if move.parameter is not None}

    def order(self) -> int:
        """The largest order of a block: how many times it is differentiated in all."""
        return max(sum(index) for index, _ in self.blocks)


@dataclass(frozen=True)
class Let:
    """A name that the words of a statement print for a formula (ADR 124).

    `expansion` is the formula in atoms alone, with every earlier name put in for its formula. No
    rule reads a name: each sees the formulas of the statement as they are written, expanded. Only
    `in_words` prints the name, in a line `name stands for ...` before all others, and wherever a
    formula of the words is the name's formula times something, or the name's atom.

    `expansion` holds the atom numbers of the file. A caller that numbers the atoms of a statement
    again must number them here too, or leave the names out, with `replace(s, lets=())`.
    """

    name: str
    expansion: Polynomial


@dataclass(frozen=True)
class Jump:
    """One event of a motion: what each of its cases makes of the unknowns, and what is so before.

    `cases` holds the whole step of each case, with the steps that every case shares, so that a
    reader that asks what an event makes of an unknown finds it in each case, and one that still
    reads an event as a pair of steps and `when` fails at once. An event that does not choose has
    one case. One that chooses (ADR 142) has one more case than `guards`: case i is so where guard
    i is, and no guard before it, and the last where none is. Each guard is a claim with `>=` or `>`
    about the state just before the event. `when` is what holds just before it.
    """

    cases: tuple[dict[int, Polynomial], ...]
    guards: tuple[Claim, ...] = ()
    when: tuple[Claim, ...] = ()

    def moved(self) -> set[int]:
        """Each unknown that some case of the event steps."""
        return {atom for case in self.cases for atom in case}

    def formulas(self) -> list[Polynomial]:
        """Every formula of the event: each step of each case, each guard, and `when`."""
        found = [of for case in self.cases for of in case.values()]
        return [*found, *(of for _, of in (*self.guards, *self.when))]

    def facts(self, number: int) -> list[Claim]:
        """What is true just before the event in case `number`, beside `when`: its guard, and the
        other side of each guard before it (`rules_cases._other_side`, which a guard has, as it
        has a value)."""
        before = [_not(claim) for claim in self.guards[:number]]
        return [*before, *([self.guards[number]] if number < len(self.guards) else [])]

    def shared(self) -> dict[int, Polynomial]:
        """The steps that every case has alike."""
        first, *rest = self.cases
        return {atom: of for atom, of in first.items() if all(one.get(atom) == of for one in rest)}


def _not(claim: Claim) -> Claim:
    """The other side of a guard, a claim with `>=` or `>` (`rules_cases._other_side`)."""
    kind, of = claim
    return (">=" if kind == ">" else ">", _add({}, of, -1))


@dataclass
class Ending:
    """One of the answers that a method may give in "tells", and what it then says.

    It says that there are numbers, one for each unknown in `some`, with which all of `says` is
    true of the motion. The same numbers do for all of it, and they are there before any number in
    `each` is chosen. They may be others for another start.
    """

    name: str
    some: set[int]
    says: list[Says]


@dataclass
class Statement:
    """What was shown: whatever the unknowns are, if what is needed is so, then so is the rest.

    See `Shown` in `prover_motion.py` for what each part means. Here it is read again by itself:

    - "numbers", "cases": if all of `given` is true, so is all of `always`. A claim of
      "numbers" may speak of the numbers that its `follows` define: then each of those in it has
      a value there, and the claim is true (`Definition`, ADR 119).
    - "lasts", "happens", "hits", "settles", "settles_at", "joined": for each motion obeying
      `rates`, where the unknowns in `fixed` never change and `given` and `throughout` hold at each
      moment. If `start` is true at a moment, there is a later one, or the same, at which all of
      `goal` is true, or the motion ends first. From that moment on, `always` is true. Without a
      `goal`, it is the first moment.
      For "lasts", the motion may also jump at any of its `events`, at a moment at which the `when`
      of that event is true. From there it goes on from what the event makes of the state. With
      `must`, its one event has to happen instead: at the first moment after the start, and after
      each event, at which `must` is not below zero, and at no other moment. `must` is below zero
      at the start. Nothing is said from a moment at which events pile up. With `so_when`, the
      claims of `always` after `start` are said only at the moments at which all of it is true.
      For "settles" and "joined", an unknown in `limits` is not any number. It is the one at which
      its formula settles in this motion: the greatest floor of what never rises from some moment
      on, or the least ceiling of what never falls. That there is such a number rests on no claim
      that is about it, or about one that comes after it in `limits`.
      For "joined" with `by`, a clock t and a deadline T: if the motion is still going on at the
      moment t is T, there is such a moment, and its last claim of `goal` is `T - t >= 0`. With
      `first`, a comparison `g >= 0` or `g == 0`: if at some moment, at the start or later, it is
      true, then all of `goal` is true at the first such moment. It has no `always`.
      "settles_at" proves existence for all forward time and two-sided convergence to the
      checked point. Its `goal` is reached on the maximal solution and `always` holds thereafter.
    - "each_n": if there are numbers that meet `each` for each n, with `grows` as large as you like
      and the unknowns in `varies` other for each n, then all of `always` is true. `given` and
      `always` are about no unknown in `varies`. Each claim in `large` is `grows * a + b >= 0`,
      with `a` above 0 by `given`, so it is true for large `grows`.
    - "reaches": the same as "happens", for motions that start in a box and are followed there. And
      the motion does not end first: the moment of `goal` comes. `sure` says that, and "joined" and
      "comes_back" have it too where all that they wait for has it, and a "joined" also follows or
      adds up each unknown that moves in it (`_carried`).
    - "encloses": `start` says exactly where each unknown begins, and `rates` are polynomials. Then
      the motion exists and is the only one from the start, for the whole `time`. At every moment
      from 0 to `time`, all of `always` is true, and at the moment `time`, all of `goal` is. Each
      claim is `>` or `>=`.
    - "emerges": `rates` has a clock, which begins at 0, where the other rates are singular.
      There is one motion that is regular there: each other unknown is its series in the clock
      plus a power of the clock times a number in a box. It goes on until the clock is `until`,
      and at that moment all of `goal` is true. `start` is the place that the series has at the
      clock 0.
    - "handover": two statements in `links`, in order, each about a motion with rates of its own.
      Every motion that obeys the rates of the first from `start` reaches the goal of the first,
      and then obeys the rates of the second from there, as one that begins at that state, and
      reaches `goal`. It has no rates of its own. Each claim of the second's `start` and `given`
      follows from one fact at the moment of the hand-over: a claim of the first's `goal`, or one
      of its `given` or `start` that is about nothing that moves in the first. `sure` is true if
      both are. It does not say that the hand-over is the first moment at which that goal is met.
    - "repeats": `always` is true after any number of steps, if `given` is true, and `throughout`
      is true at each step.
    - "tells": there is one method, made of exact sums, products, divisions, and comparisons. Put in
      any fractions for the unknowns in `fixed` of which `given` is true. Then it stops, and gives
      one of `endings`. What that ending says is true of each motion that obeys `rates` and begins
      as `start` says, which is one state. The method is the same for all those fractions. It is
      in the file, and not in the words. `_check_tells` argues why its proof is enough.
    - "goes": for each motion that obeys `rates` and begins as `start` says, cut where a claim of
      `throughout` first fails, in which the unknowns in `fixed` never change, and that goes as
      each of `assumed` says, one of `endings`, its ways, is true. With `past`, it speaks of each
      motion through the start whose past, the motion of the rates times minus one from there, cut
      as this one is, goes as each of `past` says (ADR 141). An ending is true of a motion if
      there are numbers for its `some` with which all of its `says` are. With `exact`, it is said
      only where each unknown in `fixed` is a fraction. `_check_goes` argues why its proof is
      enough. Nothing builds on it but another "goes": it is no link of any other rule.
    - "same_for_all": there are numbers, one for each unknown in `chosen`, each made of the
      unknowns of its own list alone, with which all of `inner` is so. `inner` is a statement of
      another rule, read with the same atoms, which has the formula of each number among what it
      is given (at the places in `witnessed`, once that is checked). Its words leave the formulas
      out: see `_check_same_for_all` and `in_words`. It may say there are fields too, each made
      of its coordinates and its own list alone, in `fields_chosen` (ADR 121): `inner` then holds
      the witness of each as a premise at every point, at the place in `field_witnessed`. A stated
      one's list may hold fields of the statement too, in `fields_listed` (ADR 157).
    - "comes_back": all of it is made of plain unknowns, so `rates` are polynomials. Each unknown
      that changes is a clock or comes back. A clock changes at the rate 1 and is in no other rate;
      `start` says that it is 0, and `goal` that it is above 0. One that comes back begins at a
      formula of what is fixed, by a claim with `==` in `start`, and `goal` has that claim too.
      The rest is as for "joined": for each motion that obeys `rates` and begins as `start` says,
      there is a later moment at which all of `goal` is true, or the motion ends first. A turn is
      the time from the start to that moment. If there is such a moment, then from it on, for as
      long as the motion goes on, each unknown that comes back is what it was one turn before. And
      then nothing ends it: one motion from that start goes on for ever, and any other from there
      is a part of it.
    - "lasts_for": `rates` has a clock, with the rate 1, which `start` says is 0, and `stretch`
      names it and the time h. Each motion from a state that meets `start` goes on at least until
      the clock is h, and at that moment all of `goal` is true. `sure` says that it gets there.
      It says nothing of a later moment, and nothing builds on it but a method's step.

    - "whether": a question, whether all of `always`, which is one claim, is true in every case in
      which all of `given` is. It is answered by an earlier statement that it names, which shows
      one side: that it is (yes), or a case in which it is not (no). See `_check_whether`.

    `bounds` has the unknowns that also have to be above their bound.
    """

    rule: str
    atoms: list[Atom]
    given: list[Claim]
    always: list[Claim]
    start: list[Claim]
    throughout: list[Claim]
    goal: list[Claim]
    rates: dict[int, Polynomial]
    fixed: set[int]
    witness: dict[int, Fraction] = field(default_factory=dict)
    """An exact assignment that meets every given claim."""
    bounds: set[int] = field(default_factory=set)
    at_once: bool = False
    """For "joined": that `goal` is true at the first moment, and not only at some later one."""
    steps: dict[int, tuple[Polynomial, Polynomial]] = field(default_factory=dict)
    """For "repeats": what each unknown starts at, and what a step makes it."""
    initial: list[Claim] = field(default_factory=list)
    """For "repeats": the claims proved at the initial state."""
    fresh: set[int] = field(default_factory=set)
    """For "repeats": the unknowns that are other numbers at each step."""
    events: list[Jump] = field(default_factory=list)
    """For "lasts": what each case of each event makes of the unknowns, and what is true just
    before it (`Jump`)."""
    must: Polynomial | None = None
    """For "lasts": the level of its one event that has to happen (`first` in the file), which is
    below zero at the start. The event happens at the first moment at which the level is not below
    zero, after the start and after each event, and at no other moment."""
    so_when: list[Claim] = field(default_factory=list)
    """For "lasts": the claims of `always` after `start` are said only where all of these are. For
    the "joined" that shows one part of an ending or a way: the `when` of that part, where `so` is
    said."""
    so: list[Claim] = field(default_factory=list)
    """For the "joined" that shows one part of an ending or a way (`_Method._say`): its `so`, true
    at each moment at which all of `so_when` is, from the moment reached on. No file writes it for
    a "joined": it is no link of any other."""
    limits: dict[int, Polynomial] = field(default_factory=dict)
    """For "settles" and "joined": what settles at each of these unknowns."""
    each: list[Claim] = field(default_factory=list)
    """For "each_n": what is true for each n."""
    large: list[Claim] = field(default_factory=list)
    """For "each_n": what is true from some n on."""
    varies: set[int] = field(default_factory=set)
    """For "each_n": the unknowns that are other numbers for each n."""
    grows: int | None = None
    """For "each_n": the unknown among them that is as large as you like."""
    root_at: int = -1
    """For "root": the unknown that stands for the root."""
    time: Fraction | None = None
    """For "encloses": how long the motion is followed, from the start."""
    endings: list[Ending] = field(default_factory=list)
    """For "tells": the answers that the method may give. For "goes": its ways."""
    assumed: list[Ending] = field(default_factory=list)
    """For "goes": what each motion that it speaks of is assumed to do, each without a name. For the
    "joined" that shows a part of one of its ways: the same, which an `assumed` link may take."""
    past: list[Ending] = field(default_factory=list)
    """For "goes": what each motion that it speaks of was before its start, each without a name, as
    parts of the motion from that start with each rate times minus one (ADR 141). The file calls it
    `before`. No proof reads it: no link takes it, and nothing builds on it but the readers that
    compare it, each list with its own."""
    exact: bool = False
    """For "goes": that it speaks only of fractions for the unknowns in `fixed`."""
    open: str = ""
    """What is still to be shown, for a statement that is stated and not shown. It has no proof,
    and is not checked. What a proof reads of it rests on it: see `check`."""
    weight: Polynomial | None = None
    """For "no_closed_orbit": the formula that the two rates are weighed by."""
    sure: bool = False
    """That the moment of `goal` comes, as the motion does not end before it. "reaches" shows
    that, for the unknowns that it follows. "joined" passes it on from what it waits for, but only
    if it has no `throughout`, as a claim at every moment may stop being true first and the
    motion ends there, and only if each link that it waits for carries each unknown that moves in
    the join (`_carried`): one that no link follows may have no value before the goal, as `w` in
    `w' = w^2` has none at `y = 1` beside a clock that gets to 5. "comes_back" takes `sure` from
    the statement that it builds on, and has no `throughout` that ends it. What is given is about
    nothing that moves, in each of the three. Without `sure`, they say only that the motion gets
    there, or ends first."""
    section: tuple[int, Fraction, Fraction, Fraction] | None = None
    """Axis, level and interval of a checked existential periodic return."""
    point_witness: dict[int, Fraction] = field(default_factory=dict)
    """An exact assignment used by a point witness for `there_is` or `refutes`."""
    witness_terms: dict[int, Polynomial] = field(default_factory=dict)
    """Terms substituted simultaneously for bound unknowns."""
    refuted: int | None = None
    """The earlier statement whose one claim a refutation makes false."""
    given_words: list[str] = field(default_factory=list)
    """The checked givens when a premise uses partial derivatives."""
    partial_words: list[str] = field(default_factory=list)
    """The checked residual, including any partial derivatives marked in the statement."""
    explicit_words: list[str] = field(default_factory=list)
    """The checked statement of a rule whose input is separate from scalar claims."""
    matrix_rank: tuple[list[list[Polynomial]], int] | None = None
    """The verified matrix and rank for a scalar statement with matrix products."""
    indexed: tuple[int, list[int], list[tuple[str, int, Polynomial]]] | None = None
    """The position, family values and verified folds of an indexed induction."""
    emergence: Emergence | None = None
    """For "emerges": the clock, the series, and the boxes of what is left over."""
    handed: list[str] = field(default_factory=list)
    """For "handover": the rates of each stage, in words, as the stage says them."""
    by: tuple[Polynomial, Polynomial] | None = None
    """For "joined" with `by`, and for "hits" with a clock: the clock, and the deadline. If the
    motion is still going on at the moment the clock is at the deadline, the moment of `goal` has
    come by then. A "joined" that waits for one with it may wait by a deadline of its own."""
    first: Claim | None = None
    """For "joined" with `first`: `g >= 0` or `g == 0`. `goal` is about the first moment at which
    it is true, if there is one. Nothing builds on that, as the moment may never come."""
    moments: list[Moment] = field(default_factory=list)
    """For "joined": moments one after another, the first from the start, each later one from the
    one before, each with what is so at it (ADR 130). It then has no `goal`, `by`, `first` or
    `at_once` of its own, and `always` is true from the last moment on. Nothing builds on it, as
    a moment of it may never come. See `_check_chain`."""
    in_start: InStart | None = None
    """For "joined", "tells" and "goes": derivatives of any order in the start. At each moment each
    unknown of a block is a derivative at h = 0 of its tracked unknown at the same time after a
    start moved as the moves say, with all else as it was. `_check_in_start` argues why."""
    inner: Statement | None = None
    """For "same_for_all": the statement that is so with the numbers, with the same atoms. None
    for several claims under one choice, which are in `under_one_choice`."""
    under_one_choice: list[Statement] = field(default_factory=list)
    """For "same_for_all" with several claims under one choice (ADR 140): one statement of
    "same_for_all" for each claim, with that claim as its `inner`, its own `witnessed` and
    `field_witnessed`, and the `chosen`, `fields_chosen` and `polynomials` of this one, which it
    shares. Each is checked as a statement of one claim is, and this one has no `inner`: so what
    reads only `inner` reads nothing here, and refuses."""
    chosen: dict[int, list[int]] = field(default_factory=dict)
    """For "same_for_all": each number, in order, with the unknowns that it is made of."""
    witnessed: list[int] = field(default_factory=list)
    """For "same_for_all": where in the `given` of `inner` the formula of each number is, once
    that is checked. A stated one has none."""
    fields_chosen: dict[str, list[int]] = field(default_factory=dict)
    """For "same_for_all": each field that it says there is, by its name, in order, with the
    unknowns that it is made of beside its coordinates (ADR 121)."""
    fields_listed: dict[str, list[str]] = field(default_factory=dict)
    """For a stated "same_for_all": each field of `fields_chosen` whose list holds fields of the
    statement, by its name, with those fields by name, in the order written (ADR 157). The field is
    then made of them too: their lines and their premises print before the line of what is chosen.
    A shown one has none, as no witness reads a field yet."""
    of_the_lists: tuple[int, ...] = ()
    """For a stated "same_for_all" with `fields_listed`: the places in the `everywhere` of `inner`
    of the premises of the lists (`words._premises_of_the_lists`), noted once they are asked
    (ADR 157). Each is taken for true before the line of what is chosen, and its example and value
    are shown from what is given of the lists alone."""
    field_witnessed: list[int] = field(default_factory=list)
    """For "same_for_all": where in the `everywhere` of `inner` the witness of each field is, once
    that is checked. A stated one has none."""
    polynomials: set[str] = field(default_factory=set)
    """For "same_for_all": the fields of `fields_chosen`, by name, that it says are polynomials
    with fractions for their coefficients (ADR 139). The words of each say so, and its witness has
    no whole power of an exact number in it."""
    everywhere: list[Premise] = field(default_factory=list)
    """What is taken for true at every point, of the fields of the statement (ADR 113)."""
    examples: dict[str, Polynomial] = field(default_factory=dict)
    """For each field, by its name, a polynomial in its coordinates and in what never changes,
    with which every premise in `everywhere` is true: so the premises can be met."""
    stretch: tuple[int, Polynomial] | None = None
    """For "lasts_for": the clock, and the formula of fixed unknowns that it gets to."""
    answer: str = ""
    """For "whether": the side that the statement it names shows, in words. It is the last line
    that the question prints, and the only one that depends on the side. Empty while it is open."""
    asked: Statement | None = None
    """For "whether" about a motion: what it asks, an open "goes" with the same atoms, which no
    rule takes for true (ADR 132). The question's own claims are then empty."""
    follows: list[Definition] = field(default_factory=list)
    """The motions that define the numbers that its claims, or its rates, speak of: for "numbers"
    (ADR 119), for the rates of lasts, happens, hits, eventually and joined (ADR 120) and of goes
    (ADR 137), and for what a motion says (ADR 126)."""
    nested: frozenset[int] = frozenset()
    """The unknowns and arguments of the definitions whose rates hold numbers of another:
    the numbers in those rates are at them, and no step may be (ADR 145)."""
    held: frozenset[str] = frozenset()
    """The names of the fields that its definitions hold, once they are checked (ADR 146): where
    the statement is used, a jet of one stands only for the same jet (`Placed`)."""
    lets: tuple[Let, ...] = ()
    """The names that its words print for formulas, in order (ADR 124). Nothing but `in_words`
    reads them, so the statement is the same, to every rule, as the one without them. For
    "same_for_all" they are here, and not on `inner`, whose words they print too. They hold the
    atom numbers of the file: `replace(s, lets=())` is the statement without them, whose words are
    the words of the file with `let` deleted."""
    values: dict[int, bool] = field(default_factory=dict, compare=False, repr=False)
    """Which of its atoms have a value whatever is true, by their place, as `_has_a_value` finds
    each once: every rule that asks of the statement's atoms gives it this, so that an atom is
    not asked again by the next. It is a record of the atoms by their places alone, so a copy of
    the statement with the same atoms keeps it, and a caller that numbers the atoms again drops
    it, with `replace(s, atoms=..., values={})`, as it does `lets`."""
    valued: dict[int, tuple[int, ...]] = field(default_factory=dict)
    """For the statement inside a stated "same_for_all": each premise that it claims and that holds
    numbers that a motion defines, by its place, with those numbers and the jets of fields at them,
    in order, as `premises._ask_shape` finds them once it is checked (ADR 156). Their value is
    claimed, and the words say so. Nothing else holds such a number in a premise."""


@dataclass
class Emergence:
    """For "emerges": what is said of the one motion that is regular at a singular point.

    Each unknown z that moves, but the clock, is `series[z]` plus the clock to the power `order`
    times a number in `box`, as far as the clock goes, up to `until`. `remainders` names, for some
    of them, the unknown that stands for what is left of z over its series at the end.
    """

    clock: int
    until: Fraction
    series: dict[int, Polynomial]
    orders: dict[int, int]
    boxes: dict[int, tuple[Fraction, Fraction]]
    remainders: dict[int, int]


def _inside(s: Statement) -> list[Statement]:
    """The statements inside one, whose words it prints: the one inside "same_for_all", or each of
    its claims under one choice (ADR 140), and what a question about a motion asks (ADR 132).
    Every walk of what a statement says inside goes through this, so none reads one claim alone."""
    found = [view.inner for view in s.under_one_choice if view.inner is not None]
    return [*found, *(one for one in (s.inner, s.asked) if one is not None)]


def _pi_twice(tables: Iterable[Sequence[Atom]]) -> bool:
    """Whether an unknown is named pi in a file that has the angle pi. The two print the same."""
    atoms = list(chain.from_iterable(tables))
    named = any(atom.kind in ("unknown", "whole") and atom.name == "pi" for atom in atoms)
    return named and any(atom.kind == "pi" for atom in atoms)


class _Cited(Sequence["Statement"]):
    """The statements before one, which notes each that its proof reads.

    A proof imports a premise by indexing this sequence. A refutation reads the statement it is
    disproving by `statement`, which does not take that claim as a premise.
    """

    def __init__(self, statements: Sequence[Statement]) -> None:
        """Begin with nothing read."""
        self.statements = statements
        self.read: set[int] = set()

    def __len__(self) -> int:
        return len(self.statements)

    def __getitem__(self, number: Any) -> Any:
        _ask(type(number) is int, "a statement is named by its number")
        found = self.statement(number)
        self.read.add(number % len(self.statements))
        return found

    def statement(self, number: int) -> Statement:
        """Read a statement to identify its terms without assuming that they hold."""
        return self.statements[number]
