"""The words that write a method that tells how a motion ends, for every exact start.

`lasts`, `happens`, and `joined` say what follows from a start that something is known of. A
question such as "does it come back?" is another one. The answer is not the same for every start,
and what is asked is whether there is a way to find it: one method, for all starts, that always
stops, and is never wrong.

`ending` says what an answer means, with `says` for each thing that it says of the motion. `asks`,
`goes_on`, `goes_by`, and `answers` are what a method is made of. `tells`, in `method_proofs.py`,
shows that the method stops, and that each answer is true when it is given. The records that it
returns, `Method` and the places in it, are here.
"""

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, replace

from totum.certificates.endings import _CHAIN_SO, _MOST_MOMENTS, _SURE_OF_NOTHING
from totum.errors import ChemError
from totum.prover import (
    Claim,
    Moment,
    Placed,
    Proof,
    Shown,
    Unknown,
    Usable,
    _alone,
    _as_claims,
    _formula,
    _is_ordinary_name,
    _itself,
    _listed,
    _mentions,
    _names,
    _pairs,
)
from totum.prover.motion import _refuse_numbers_said

# --- What an answer means. ---


@dataclass(frozen=True, eq=False)
class Says:
    """One thing that an ending says of a motion. Make it with `says`."""

    once: tuple[Claim, ...]
    always: tuple[Claim, ...]
    for_each: tuple[int, ...]
    by: tuple[Unknown, Unknown] | None = None
    """With `by`: the clock and the deadline. The moment of `once` comes by the deadline, if the
    motion is still going on then, and `once` does not have the claim that says so: the joined that
    shows it adds that, as last of its goal, and so does what is written."""
    first: Claim | None = None
    """With `first`: `once` is so at the first moment at which this is, if there is one."""
    moments: tuple[Moment, ...] = ()
    """Moments one after another, each from the one before (ADR 130). Then `once`, `by` and
    `first` are empty, and `always` is so from the last moment on."""
    so: tuple[Claim, ...] = ()
    """With `when`: true at each moment at which all of `when` is, from the moment of `once` on, or
    from the start on without it."""
    when: tuple[Claim, ...] = ()
    """The moments at which `so` is said."""
    sure: bool = False
    """Only in what `goes` assumes: the motion gets to the moment of `once`."""

    def claims(self) -> tuple[Claim, ...]:
        """All that it says, also of its moment: its deadline, or what it is the first moment of,
        and what it says at the moments of `when`, with those."""
        moment = [Claim(self.by[1] - self.by[0], ">=")] if self.by is not None else []
        moment += [self.first] if self.first is not None else []
        chain = [claim for one in self.moments for claim in one.claims()]
        return (*self.once, *self.always, *moment, *chain, *self.so, *self.when)

    def where(self, pairs: Sequence[object]) -> Assumes:
        """This, as an assumption of `goes`, with a formula put in for each number of `for_each`.

        It is for `because` of an answer of `goes`, as in `says_it_leaves.where([(M, 2 * k * N)])`.
        """
        return Assumes(self, _pairs(pairs, "where"))


@dataclass(frozen=True, eq=False)
class Assumes:
    """A part of what `goes` assumes, with numbers in for its `for_each`. Make it with `where`."""

    part: Says
    each: Mapping[int, Unknown]


@dataclass(frozen=True, eq=False)
class Ending:
    """One way in which a motion can go, as an answer of a method. Make it with `ending`."""

    name: str
    parts: tuple[Says, ...]
    some: tuple[int, ...]

    def __repr__(self) -> str:
        return f"ending({self.name!r})"

    def where(self, pairs: Sequence[object]) -> Assumes:
        """Its one part, as an assumption of `goes`, with numbers put in: see `Says.where`."""
        if len(self.parts) != 1:
            raise ChemError(
                f"{self!r} says {len(self.parts)} things, so put numbers in for one of its parts, "
                "as in it.parts[0].where([...])"
            )
        return self.parts[0].where(pairs)


def _free_unknowns(found: object, word: str) -> tuple[int, ...]:
    """The unknowns that stand for numbers of an ending: plain ones, with no bound."""
    numbers = []
    for one in _listed(found, word, "unknowns"):
        name = _alone(one) if isinstance(one, Unknown) else None
        if name is None or not _is_ordinary_name(name):
            raise ChemError(f"`{word}` takes ordinary unknowns, as in {word}=[N], and not {one!r}")
        if name.above is not None:
            raise ChemError(
                f"{name.text} is above {name.above} by its own bound. A number of an ending is "
                "any number, or one that the method chooses, so make it without a bound"
            )
        if name.number in numbers:
            raise ChemError(f"`{word}` has {name.text} twice")
        numbers.append(name.number)
    return tuple(numbers)


def says(
    once: Sequence[object] = (),
    always: Sequence[object] = (),
    for_each: Sequence[object] = (),
    by: object = None,
    first: object = None,
    after: bool = False,
    then: Sequence[object] = (),
    comes: bool = False,
    up_to: Sequence[object] = (),
    so: Sequence[object] = (),
    when: Sequence[object] = (),
    sure: bool = False,
) -> Says:
    """One thing that an ending says of the motion from its start on.

    All claims in `once` come true together, at the start or at a later moment, and all in `always`
    are true from that moment on. Without `once`, they are true from the start on. Each unknown in
    `for_each` may be any number, and it is said for each of them. So this says that `r` goes past
    every number, and stays past it:

        says(once=[r > N], always=[r > N], for_each=[N])

    As with `happens`, the motion may end before the moment of `once` comes, as at a collision.

    `by=(t, T)` says that the moment comes by the time T on the clock t, if the motion is still
    going on then, as `joined` with `by` does, and `first=g >= 0` that `once` is so at the first
    moment at which `g >= 0`, if there is one, as `joined` with `first` does. Each needs `once`.
    `always` after a first moment is so from that moment on (below). The answer or the way is
    shown by a `joined` with the same `by` or `first`.

    **Moments one after another** (ADR 130). `after=True`, with `first`, says the first moment
    after the start at which `g >= 0`, and not at it. `then=[moment(...), ...]` says later moments,
    each from the one before, and `always` is then so from the last one on, as it is also after a
    first moment alone. `comes=True`, with `first`, says that the moment comes, unless the
    motion ends first: the one theorem of its stretch that waits, in `because`, shows that. The
    joined that shows such a part takes one list of theorems for each stretch, as `joined` with
    `then` does. `up_to=[...]`, with `first`, says what is so at every moment from the start
    up to that moment, and at it.

    `so` with `when` says what is so at each moment at which all of `when` is, from the moment of
    `once` on, or from the start on without it, as `lasts` says it: so at each crossing of the
    bottom moving right, a swing has the energy that it had at the start,

        says(so=[v**2 - E == 0], when=[x == 0, v > 0])

    Each claim of `so` is shown at such a moment from `when`, from what is so at every moment, and
    from what the theorems say from the moment of `once` on, and not from what is so at the start
    alone. It takes claims of every kind, and is not in what `goes` assumes, nor with `first`, nor
    with moments one after another, nor in an answer from later.

    `sure=True` is for what `goes` assumes: the motion gets to the moment of `once`, so one that
    ends first is not spoken of. "The puck is still on the table at t = 5" is
    `says(once=[t >= 5], sure=True)`.
    """
    soon, later = _as_claims(once, "once"), _as_claims(always, "always")
    until = _as_claims(up_to, "up_to")
    at_them, whens = _as_claims(so, "so"), _as_claims(when, "when")
    if bool(at_them) != bool(whens):
        raise ChemError(
            "`so` and `when` go together, and neither is empty: say what is so, and at which "
            "moments, as in says(so=[v**2 - E == 0], when=[x == 0])"
        )
    if not isinstance(sure, bool):
        raise ChemError(f"`sure` is True or False, and not {sure!r}")
    if not soon and not later and not until and not at_them:
        raise ChemError("say what is then so, as in says(always=[x > 0])")
    # It is taken for true at its moments, as the `when` of `lasts` is (ADR 126).
    _refuse_numbers_said(whens)
    numbers = _free_unknowns(for_each, "for_each")
    deadline = _a_deadline(by)
    moment = _a_first_moment(first)
    if deadline is not None and moment is not None:
        raise ChemError("say `by` or `first`, and not both")
    if (deadline is not None or moment is not None) and not soon and not until:
        raise ChemError("with `by` or `first`, say in `once` what is so at that moment")
    if not isinstance(comes, bool):
        raise ChemError(
            f"in `says`, `comes` is True or False, and not {comes!r}: the theorem that shows it is "
            "the one of its stretch, in `because`, that waits"
        )
    if moment is not None and at_them:
        raise ChemError(
            "with `first`, nothing is said in `so`, as the first moment of something says what is "
            "so then: say in `once` what is so at that moment"
        )
    chain = _chain_of(soon, moment, after, deadline, then, bool(later), comes, until)
    if any(one.theorem is not None for one in chain):
        raise ChemError(
            "in `says`, `comes` is True or False: the theorem that shows it is the one of its "
            "stretch, in `because`, that waits"
        )
    if chain and at_them:
        raise ChemError(_CHAIN_SO)
    if chain:
        made = Says((), tuple(later), numbers, moments=chain)
    else:
        made = Says(
            tuple(soon),
            tuple(later),
            numbers,
            deadline,
            moment,
            so=tuple(at_them),
            when=tuple(whens),
        )
    if sure and (not made.once or made.moments):
        raise ChemError(_SURE_OF_NOTHING)
    made = replace(made, sure=sure)
    for number in numbers:
        if not any(_mentions(claim.of, {number}) for claim in made.claims()):
            raise ChemError(
                f"{_names[number].text} is in `for_each`, and nothing that is said is about it"
            )
    return made


def moment(
    once: Sequence[object] = (),
    first: object = None,
    after: bool = False,
    by: object = None,
    comes: object = False,
    up_to: Sequence[object] = (),
) -> Moment:
    """One later moment, for `then` of `says` or of `joined` (ADR 130): from the moment before.

    `first=g >= 0` says the first moment, at the one before or later, at which `g >= 0`, if there
    is one, and with `after=True` the first after it, and not at it. `by=(t, T)` says that the
    moment comes by the time T on the clock t, if the motion is still going on then. With neither,
    it is the moment that a theorem of its stretch waits for. With `first`, `comes` says that the
    moment comes, unless the motion ends first: True in `says`, and in `joined` the theorem that
    waits for a moment at which the formula is not below zero (above it, with `after`). `up_to`
    says what is so at every moment from the moment before up to it, with `first`. `once` is what
    is so at it:

        says(first=-x >= 0, after=True, once=[v + w == 0],
             then=[moment(first=x >= 0, after=True, once=[v - w == 0])])
    """
    soon, until = _as_claims(once, "once"), _as_claims(up_to, "up_to")
    if not soon and not until:
        raise ChemError("say what is so at the moment, as in moment(once=[x == 0], first=x >= 0)")
    deadline = _a_deadline(by)
    level = _a_first_moment(first)
    if deadline is not None and level is not None:
        raise ChemError("say `by` or `first`, and not both")
    _ask_after(level, after)
    _ask_up_to(level, until)
    made = Moment(tuple(soon), level, after, deadline, up_to=tuple(until))
    return _with_comes(made, comes)


def _ask_up_to(level: Claim | None, until: Sequence[Claim]) -> None:
    """`up_to` is for the first moment of something."""
    if until and level is None:
        raise ChemError("`up_to` is for the first moment of something: say `first` too")


def _ask_moments_in_all(endings: Sequence[Ending]) -> None:
    """A statement holds at most 16 moments one after another, in all its parts, as the second
    checker asks: so that what a chain is checked for stays a fixed number of proofs for each."""
    count = sum(len(part.moments) for one in endings for part in one.parts)
    if count > _MOST_MOMENTS:
        raise ChemError(
            f"a statement has at most {_MOST_MOMENTS} moments one after another, in all its parts"
        )


def _with_comes(one: Moment, comes: object) -> Moment:
    """A moment, with `comes` if it says so: True, or the theorem that shows it."""
    if comes is False:
        return one
    if one.first is None:
        raise ChemError("`comes` is for the first moment of something: say `first` too")
    if one.first.kind != ">=":
        raise ChemError(
            f"the first moment at which '{one.first}' that comes may come from above zero as well "
            "as from below, so say it with >=, as in first=x >= 0"
        )
    if comes is True:
        return replace(one, comes=True)
    if not isinstance(comes, Usable | Placed):
        raise ChemError(f"`comes` takes a theorem by name, without calling it, and not {comes!r}")
    return replace(one, comes=True, theorem=comes)


def _ask_after(level: Claim | None, after: object) -> None:
    """`after` is a truth value, for the first moment of something with >=."""
    if not isinstance(after, bool):
        raise ChemError(f"`after` is True or False, and not {after!r}")
    if after and level is None:
        raise ChemError("`after` is for the first moment of something: say `first` too")
    if after and level is not None and level.kind != ">=":
        raise ChemError(
            f"the first moment after another at which '{level}' may come from above zero as well "
            "as from below, so say it with >=, as in first=x >= 0"
        )


def _chain_of(
    once: Sequence[Claim],
    level: Claim | None,
    after: object,
    deadline: tuple[Unknown, Unknown] | None,
    then: Sequence[object],
    always: bool,
    comes: object = False,
    up_to: Sequence[Claim] = (),
) -> tuple[Moment, ...]:
    """The moments one after another that a part or a join says, or none if it says what one of
    today's moments says: the first from what it says of its own moment, then those of `then`.
    `always` after a first moment is so from it on, which a moment of today does not say."""
    _ask_after(level, after)
    _ask_up_to(level, up_to)
    later = [one for one in _listed(then, "then", "moments")]
    chained = [one for one in later if isinstance(one, Moment)]
    if len(chained) != len(later):
        raise ChemError("`then` takes later moments, each made with `moment`")
    if comes is False and not (after or chained or up_to or (level is not None and always)):
        return ()
    if not once and not up_to:
        raise ChemError("say in `once` what is so at the first moment, as in once=[x == 0]")
    made = Moment(tuple(once), level, bool(after), deadline, up_to=tuple(up_to))
    first = _with_comes(made, comes)
    return (first, *chained)


def _a_deadline(by: object) -> tuple[Unknown, Unknown] | None:
    """The clock and the deadline of `by` in `says`. `tells` and `goes` ask that the clock has the
    rate 1 and that the deadline is fixed, as `joined` does."""
    if by is None:
        return None
    if not isinstance(by, tuple) or len(by) != 2:
        raise ChemError("`by` takes a clock and a deadline, as in by=(t, T)")
    clock, deadline = by
    name = _alone(clock) if isinstance(clock, Unknown) else None
    late = _formula(deadline)
    if name is None or not _is_ordinary_name(name) or late is None:
        raise ChemError("in `by`, the clock is one unknown, and the deadline a formula or a number")
    return _itself(name), late


def _a_first_moment(first: object) -> Claim | None:
    """The comparison of `first` in `says`: with >= or ==, as for `joined`."""
    if first is None:
        return None
    if not isinstance(first, Claim):
        raise ChemError(f"`first` takes one comparison, as in first=x <= 0, and not {first!r}")
    if first.kind not in (">=", "=="):
        raise ChemError(
            f"'{first}' may have no first moment at which it is true: the moments at which "
            "something is above zero, or not zero, may come ever closer to one without it. Say >= "
            "or ==, as in first=x >= 0"
        )
    return first


def ending(name: object, *parts: object, some: Sequence[object] = ()) -> Ending:
    """One way in which a motion can go, which a method may give as its answer.

    `name` is plain words, such as "it comes back". Each of `parts` is a `says`, and the ending says
    all of them. An unknown in `some` is a number that there is, such as a size that a motion
    never gets past. It is the same number in all parts, and it is there before any number in
    `for_each` is chosen:

        ending("it stays near", says(always=[r <= R]), some=[R])
    """
    plain = isinstance(name, str) and len(name) <= 80 and name.isascii()
    if not (plain and isinstance(name, str) and name[:1].isalpha() and _is_plain_words(name)):
        raise ChemError(
            f"an ending has a name of plain words, such as 'it comes back', and not {name!r}"
        )
    if not parts or not all(isinstance(one, Says) for one in parts):
        raise ChemError("say what an ending means, as in ending('it stays', says(always=[x > 0]))")
    found = tuple(one for one in parts if isinstance(one, Says))
    numbers = _free_unknowns(some, "some")
    # All that the parts say, also of their moments, as for a number of `for_each` in `says`.
    said = [c for one in found for c in one.claims()]
    for number in numbers:
        text = _names[number].text
        if any(number in one.for_each for one in found):
            raise ChemError(f"{text} cannot be both some number and any number")
        if not any(_mentions(c.of, {number}) for c in said):
            raise ChemError(f"{text} is in `some`, and nothing that is said is about it")
    return Ending(name, found, numbers)


def _is_plain_words(name: str) -> bool:
    return all(word.isalnum() for word in name.split(" "))


# --- What a method is made of. ---


@dataclass(frozen=True, eq=False)
class Asks:
    """A question that a method asks of its numbers. Make it with `asks`."""

    claim: Claim
    yes: Step
    no: Step


@dataclass(frozen=True, eq=False)
class GoesOn:
    """A step that changes what a method keeps in mind. Make it with `goes_on`."""

    after: Mapping[int, Unknown]
    using: tuple[object, ...]


@dataclass(frozen=True, eq=False)
class Answers:
    """The end of a method: an ending, and why it is true. Make it with `answers`."""

    ending: Ending
    because: tuple[object, ...]
    some: Mapping[int, Unknown]
    using: tuple[object, ...]
    later: bool = False
    """That the theorems are about the motion from the place, and not from the start."""


@dataclass(frozen=True, eq=False)
class MovesOn:
    """A step that follows the motion for a time, to a new place. Make it with `moves_on`."""

    after: Mapping[int, Unknown]
    by: Unknown
    stays: object
    arrives: object
    using: tuple[object, ...]


@dataclass(frozen=True, eq=False)
class GoesBy:
    """A method that goes on as another theorem's method does. Make it with `goes_by`."""

    theorem: Usable
    using: tuple[object, ...]


Step = Asks | GoesOn | MovesOn | GoesBy | Answers


def _is_step(one: object) -> bool:
    return isinstance(one, Asks | GoesOn | MovesOn | GoesBy | Answers)


def asks(claim: object, yes: object, no: object) -> Asks:
    """A method asks whether a comparison of its numbers is true, and takes one of two ways.

    `yes` and `no` are each an `asks`, a `goes_on`, a `moves_on`, a `goes_by`, or an `answers`.
    What is shown on each way may use the answer.
    """
    if not isinstance(claim, Claim):
        raise ChemError(
            f"a method asks for a comparison of unknowns, such as asks(x > 0, ...), not {claim!r}"
        )
    for one in (yes, no):
        if not _is_step(one):
            raise ChemError(
                f"a method goes on with `asks`, `goes_on`, `goes_by`, or `answers` after a "
                f"question, and not with {one!r}"
            )
    assert isinstance(yes, Asks | GoesOn | MovesOn | GoesBy | Answers)
    assert isinstance(no, Asks | GoesOn | MovesOn | GoesBy | Answers)
    return Asks(claim, yes, no)


def goes_on(to: Sequence[object], using: Sequence[object] = ()) -> GoesOn:
    """A method changes what it keeps in mind, all at once, and begins again at the top.

    `to` has a pair for each number that changes, as in `goes_on([(n, n - 1)])`. `using` holds
    claims and theorems about numbers that help to show what the step has to keep, as for `show`.
    """
    after = _pairs(to, "to")
    if not after:
        raise ChemError("say what the step changes, as in goes_on([(n, n - 1)])")
    return GoesOn(after, tuple(_listed(using, "using", "claims and theorems")))


def moves_on(
    to: Sequence[object], by: object, because: Sequence[object], using: Sequence[object] = ()
) -> MovesOn:
    """A method follows the motion for the time `by`, to a new place, and begins again at the top.

    It is for a method that keeps a `place` (see `tells`). `to` changes what it keeps in mind, as
    for `goes_on`, and the time `tau` of the method has to become `tau + by` with it. `because`
    has two theorems about every motion from a state in the place, with a clock `s` beside the
    unknowns that move: one that used `lasts`, with `throughout=[s <= by]` and nothing else, which
    says what is so at every moment of that time; and one that used `lasts_for(by, ...)`, which
    says that the motion goes on that long, and where it is then. Use `theorem.where(...)` to put
    the method's numbers in for theirs. The new place follows from where the second says the
    motion is, and the new `so_far` from the old one and from what the first says.
    """
    after = _pairs(to, "to")
    if not after:
        raise ChemError("say what the step changes, as in moves_on([(tau, tau + h)], by=h, ...)")
    time = _formula(by)
    if time is None:
        raise ChemError("say for how long the step follows the motion, as in by=h")
    pair = _listed(because, "because", "theorems")
    if len(pair) != 2:
        raise ChemError(
            "`because` takes two theorems: one that used `lasts` for the stretch, and one that "
            "used `lasts_for` to its end"
        )
    stays, arrives = pair
    return MovesOn(
        after, time, stays, arrives, tuple(_listed(using, "using", "claims and theorems"))
    )


def goes_by(theorem: object, using: Sequence[object] = ()) -> GoesBy:
    """A method goes on as that of another theorem does, and gives what that one gives.

    `theorem` is one that used `tells` about the same motion, from the same start, with the same
    unknowns. What it was given has to follow from what is known by then. So a hard question can be
    split by what a method can ask: one theorem for each side, and one that puts them together. Each
    ending of that theorem has to be one here too. `using` is as for `answers`.
    """
    if isinstance(theorem, Placed):
        raise ChemError("`goes_by` takes a theorem as it is, without `where`")
    if not isinstance(theorem, Usable):
        raise ChemError(f"`goes_by` takes a theorem by name, without calling it, not {theorem!r}")
    return GoesBy(theorem, tuple(_listed(using, "using", "claims and theorems")))


def answers(
    which: object,
    because: Sequence[object] = (),
    some: Sequence[object] = (),
    using: Sequence[object] = (),
    later: bool = False,
) -> Answers:
    """A method stops, and says which ending it is.

    `because` holds the theorems that show it, in the order in which `joined` would take them. If
    the ending has several parts, it holds a list of theorems for each part. `some` has a pair for
    each number that the ending says there is, as in `some=[(R, 2 * a)]`. `using` holds claims and
    theorems about the numbers of the method, as for `show`. They are shown first, so they may say
    why a number in `some` has a value, and then count for all of `because`. An `ends(...)` there,
    at the state, helps each proof of what the ending says at a moment instead (ADR 126).

    With `later=True`, `because` is about the motion from the method's `place`, where it is by
    now. What the ending says from the start on is then shown of the moments before from
    `so_far`, and of the moments after by the theorems.
    """
    if not isinstance(which, Ending):
        raise ChemError(f"a method answers with an `ending`, and not with {which!r}")
    if type(later) is not bool:
        raise ChemError("`later` is True or False")
    return Answers(
        which,
        tuple(_listed(because, "because", "theorems")),
        _pairs(some, "some"),
        tuple(_listed(using, "using", "claims and theorems")),
        later,
    )


# --- A method with its proofs. ---


@dataclass(frozen=True)
class Asked:
    """A question with what was known when it was asked, and what follows either answer."""

    known: tuple[Claim, ...]
    claim: Claim
    yes: Place
    no: Place


@dataclass(frozen=True)
class Went:
    """A step with its proofs: that it keeps what it has to, and that what counts down falls."""

    known: tuple[Claim, ...]
    after: Mapping[int, Unknown]
    keeps: tuple[Proof, ...]
    count: Proof
    falls: Proof
    place: tuple[Proof, ...] = ()
    """That the place is kept, once the numbers are what the step makes them."""
    so_far: tuple[Proof, ...] = ()
    """That `so_far` is kept, once the numbers are what the step makes them."""
    place_known: tuple[Claim, ...] = ()
    so_far_known: tuple[Claim, ...] = ()


@dataclass(frozen=True)
class Stepped:
    """A theorem that a step which moves on cites, with what it was given and where it starts."""

    shown: Shown
    by: Mapping[int, Unknown]
    known: tuple[Claim, ...]
    """What its `given` and `start` are shown from: the numbers, the place, the clock at 0."""
    given: tuple[Proof, ...]
    start: tuple[Proof, ...]
    facts: tuple[Claim, ...] = ()
    """What is known of the numbers alone, from which its rates are shown to have a value."""


@dataclass(frozen=True)
class MovedOn:
    """A step that follows the motion, with its proofs. The time is `by`, the clock `clock`."""

    went: Went
    by: Unknown
    clock: int
    stays: Stepped
    arrives: Stepped
    then: tuple[Claim, ...]
    """What the new place is shown from: the numbers, where `arrives` says it is, the clock."""
    so_far: tuple[tuple[Proof, Proof], ...]
    """For each claim so far: from the old ones, and from what `stays` says."""
    before: tuple[Claim, ...]
    during: tuple[Claim, ...]


@dataclass(frozen=True)
class Answered:
    """An answer with a theorem about the motion for each thing that it says."""

    known: tuple[Claim, ...]
    which: int
    some: Mapping[int, Unknown]
    named: tuple[Claim, ...]
    """That each number in `some` is the one that was chosen for it, in the same order."""
    parts: tuple[Shown, ...]
    later: bool = False
    before: tuple[tuple[Proof, ...], ...] = ()
    """With `later`, for each part, what it says from the start on, shown from `so_far`."""
    before_known: tuple[Claim, ...] = ()


@dataclass(frozen=True)
class WentBy:
    """The method of another theorem, and that what it was given is so."""

    known: tuple[Claim, ...]
    shown: Shown
    given: tuple[Proof, ...]


Place = Asked | Went | MovedOn | WentBy | Answered
"""One place in a method, with all that can follow."""


@dataclass(frozen=True)
class Method:
    """What `tells` was told of the method, with its proofs."""

    begins: Mapping[int, Unknown]
    keeps: tuple[Claim, ...]
    first: tuple[Proof, ...]
    """That what it keeps is so of the first numbers."""
    count: tuple[Unknown, Unknown] | None
    sure: Proof | None
    """That what it counts down by is above zero."""
    tree: Place
    place: tuple[Claim, ...] = ()
    so_far: tuple[Claim, ...] = ()
    tau: int | None = None
    placed: tuple[Proof, ...] = ()
    """That the place and `so_far` are so of the start, with the first numbers."""
    placed_known: tuple[Claim, ...] = ()
