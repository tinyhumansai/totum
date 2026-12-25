"""Questions about a motion: `whether` around `goes`, its sides, and the other side of its ways.

`whether(lambda by: goes(..., by=by), yes=..., no=...)` asks whether each motion from a set of
starts goes one of some ways, in words that are the same whichever side is shown (ADR 132). The
function of `by` states what is asked with `by=None`, and shows it with `by=yes`. A side no names
an exact point, the theorem that shows how the motion from it goes (`shown_by`), the other side
of the question, which `other_side` forms, and the theorem that shows how long it goes on
(`lasting`).

The second checker forms the other side itself, and compares everything. So before it answers,
`whether` writes the question with its sides as the file will have them, and checks it with the
checker's own session: what the checker refuses is refused here, in its words.
"""

from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from types import CodeType

from totum.certificates.motion_questions import (
    _EQUAL_COMES,
    _FIRST_BY_OR_UP_TO,
    _IN_TURN,
    _LATER_DEADLINE,
    _NO_MOMENT,
    _UP_TO,
)
from totum.checking.evidence import (
    begin_stating,
    end_stating,
    forget_shown,
    keep_shown,
    note_answer,
    shown_here,
    stating,
    use_theorem,
)
from totum.errors import ChemError
from totum.motions.goes import _assumption
from totum.motions.methods import Ending, Says
from totum.prover import (
    Claim,
    Unknown,
    Usable,
    _alone,
    _formula,
    _itself,
    _listed,
    _mentions,
    _names,
    _number_alone,
    _pairs,
)
from totum.prover.core.placement import _put_into
from totum.prover.motion import Moment, Shown

_FORMS = ("moment", "never", "never_when", "again", "then_never", "first")
"""The forms in which a part of a way fails, as the second checker forms them."""


@dataclass(frozen=True, eq=False)
class Fails:
    """How the other side of a question makes one way false. Make it with `fails`."""

    form: str
    part: int
    claim: int | None
    then: int | None
    each: tuple[tuple[int, Unknown], ...]
    deadline: Unknown | None
    after: int | None
    moment: int | None = None


@dataclass(frozen=True, eq=False)
class FailsAt:
    """A side no of a question about a motion. Make it with `fails_at`."""

    point: tuple[tuple[int, Fraction], ...]
    clock: int
    fails: tuple[Fails, ...]
    shown_by: Usable
    lasting: Usable
    sure: tuple[tuple[int, int, Unknown], ...] = ()


def fails(
    form: str,
    *,
    part: int = 0,
    claim: int | None = None,
    then: int | None = None,
    each: Sequence[object] = (),
    deadline: object = None,
    after: object = None,
    moment: int | None = None,
) -> Fails:
    """How one way of a question about a motion is false of the motion from a point.

    `part` is the part of the way that fails, by its place, and `claim` the claim of it that
    fails. `form` is one of these, with c the clock of `fails_at`, D a `deadline` made of what is
    fixed, and T a fresh unknown `after`:

    - "moment", for a part that says what is so from the start on: a moment comes, by D if there
      is one, at which the claim fails (a claim of `so` fails at a moment at which `when` holds);
    - "never", for a part with `once`: the claim fails at every moment;
    - "never_when", for a part with `once` of two claims or more: the claim fails at each moment
      at which the rest of `once` holds;
    - "again", for a part with `once` and `always`: for each T, a moment after c is T comes at
      which the claim of `always` fails;
    - "then_never", for a part with `once` and `always`: the claim of `always` fails at a moment,
      and the claim `then` of `once` fails from that moment on;
    - "first", for a part with `first`: the moment of `first` comes, by D if there is one, and the
      claim fails at it.

    `each` gives a formula for each number that the part is said for each of, made of what is
    fixed and of the numbers that the way and what is assumed say there are.

    A part with moments one after another (ADR 130) fails at the moment of its place `moment`, or,
    without one, with "moment" at what is so from the last on. Each moment before is a first
    moment. At a first moment it fails with "first" (the first one by D or not, a later one for
    ever), or, if it comes, with "never", and no claim; at a moment that a theorem waits for, with
    "never", or with "never_when" if it is the first.
    """
    if form not in _FORMS:
        raise ChemError(f"a part fails as one of {', '.join(_FORMS)}, and not {form!r}")
    for word, value in (("part", part), ("claim", claim), ("then", then), ("moment", moment)):
        if value is not None and (type(value) is not int or value < 0):
            raise ChemError(f"`{word}` is the place of one in its list, such as 0")
    if (then is None) != (form != "then_never"):
        raise ChemError("`then` is the claim of `once` that fails, for `then_never` alone")
    if (after is None) != (form != "again"):
        raise ChemError("`after` is a fresh unknown T, for `again` alone")
    if deadline is not None and form not in ("moment", "first"):
        raise ChemError("only a part that fails at a moment fails by a deadline")
    pairs = _pairs(each, "each")
    fresh = None if after is None else _plain(after, "after")
    due = None if deadline is None else _a_formula(deadline, "deadline")
    return Fails(form, part, claim, then, tuple(pairs.items()), due, fresh, moment)


def _plain(one: object, word: str) -> int:
    """The number of an ordinary unknown with no bound."""
    name = _alone(one) if isinstance(one, Unknown) else None
    if name is None or name.above is not None or name.below is not None or name.between:
        raise ChemError(f"`{word}` takes a fresh unknown with no bound, and not {one!r}")
    return name.number


def _a_formula(one: object, word: str) -> Unknown:
    """A formula, or a number made one."""
    found = None if isinstance(one, bool) else _formula(one)
    if found is None:
        raise ChemError(f"`{word}` takes a formula of what is fixed, and not {one!r}")
    return found


def fails_at(
    point: Sequence[object],
    *,
    clock: object,
    fails: Sequence[object],
    shown_by: object,
    lasting: object,
    sure: Sequence[object] = (),
) -> FailsAt:
    """The side no of a question about a motion: a point, and the motion from it.

    `point` gives an exact value to each fixed unknown, and to each moving one at the start.
    `fails` holds one `fails` for each way, in order. `shown_by` is an earlier theorem that shows
    how the motion from the point goes: with the given `w == 1` for each fixed unknown, the start
    `x == 0` for each moving one and `c == 0` for the clock, the rates and `throughout` of the
    question and `(c, 1)`, and the one way `other_side(...)`. `lasting` is an earlier
    `lasts_for` about the same rates and clock, from starts that hold the point, whose time is
    made of what is fixed, or is a fresh unknown h given only `h > 0`, for ever.
    """
    pairs = _pairs(point, "point")
    found = []
    for number, value in pairs.items():
        exact = _number_alone(value)
        if exact is None:
            raise ChemError(f"a point gives an exact value to {_names[number].text}")
        found.append((number, exact))
    found_fails = _listed(fails, "fails", "failing parts")
    if not all(isinstance(one, Fails) for one in found_fails):
        raise ChemError("`fails` takes what `fails` makes, one for each way")
    theorems = []
    for word, one in (("shown_by", shown_by), ("lasting", lasting)):
        if not isinstance(one, Usable):
            raise ChemError(f"`{word}` takes an earlier theorem, and not {one!r}")
        theorems.append(one)
    chosen = tuple(one for one in found_fails if isinstance(one, Fails))
    return FailsAt(
        tuple(found), _plain(clock, "clock"), chosen, theorems[0], theorems[1], _sure_of(sure)
    )


def _sure_of(found: Sequence[object]) -> tuple[tuple[int, int, Unknown], ...]:
    """The deadline of each moment that what is asked assumes to come, by the place of its
    assumption and of its part: `(i, j, D)`."""
    made = []
    for one in _listed(found, "sure", "triples"):
        if not (isinstance(one, tuple) and len(one) == 3 and all(type(n) is int for n in one[:2])):
            raise ChemError(
                "`sure` takes (assumption, part, deadline) for each moment that is assumed to "
                "come, as in sure=[(0, 0, 2)]"
            )
        made.append((one[0], one[1], _a_formula(one[2], "sure")))
    return tuple(made)


def other_side(
    ways: Sequence[object],
    fails: Sequence[object],
    *,
    clock: object,
    assuming: Sequence[object] = (),
    sure: Sequence[object] = (),
) -> Ending:
    """The way that the motion from the point of a side no has to go: what is assumed, as
    written, and for each way the parts that `fails` makes false of it, with the clock `clock`.

    The second checker forms the same way itself, and the theorem `shown_by` of `fails_at` shows
    it, as any way of `goes`. A moment that what is assumed says comes (`sure`) is copied without
    it: `sure=[(i, j, D)]` gives the part j of assumption i a deadline D, above zero, by which it
    comes, and one with none needs a motion that goes on for ever.
    """
    endings = _listed(ways, "ways", "endings")
    if not endings or not all(isinstance(one, Ending) for one in endings):
        raise ChemError("`ways` takes the ways of the question, as in ways=[it_stays]")
    chosen = _listed(fails, "fails", "failing parts")
    if len(chosen) != len(endings) or not all(isinstance(one, Fails) for one in chosen):
        raise ChemError("`fails` takes what `fails` makes, one for each way, in order")
    c = _plain(clock, "clock")
    assumed = [_assumption(one) for one in _listed(assuming, "assuming", "assumptions")]
    some = tuple(n for one in assumed for n in one.some)
    # A moment that is assumed to come is copied without `sure`: by its deadline, as
    # `motion_questions._other_side` makes it, or for ever without one.
    due = {(i, j): deadline for i, j, deadline in _sure_of(sure)}
    parts = [
        replace(part, sure=False, by=(_itself(_names[c]), due[i, j]) if (i, j) in due else None)
        if part.sure
        else part
        for i, one in enumerate(assumed)
        for j, part in enumerate(one.parts)
    ]
    for way, entry in zip(endings, chosen, strict=True):
        assert isinstance(way, Ending) and isinstance(entry, Fails)
        parts += _failing(way, entry, _itself(_names[c]))
    return Ending("the other side", tuple(parts), some)


def _failing(way: Ending, entry: Fails, clock: Unknown) -> list[Says]:
    """The parts that make one part of a way false, as `motion_questions._failing` forms them."""
    if not 0 <= entry.part < len(way.parts):
        raise ChemError(f"the way '{way.name}' has no part {entry.part}")
    part = way.parts[entry.part]
    each = dict(entry.each)
    if set(each) != set(part.for_each):
        raise ChemError(
            "give a formula in `each` for each number that the part is said for each of"
        )
    after = None if entry.after is None else _itself(_names[entry.after])

    def put(claims: Sequence[Claim]) -> tuple[Claim, ...]:
        return tuple(_put_into(one, each) if each else one for one in claims)

    def pick(claims: Sequence[Claim], which: int | None) -> Claim:
        if which is None or not 0 <= which < len(claims):
            raise ChemError(f"a part of the way '{way.name}' has no such claim")
        return claims[which]

    def says(
        once: Sequence[Claim],
        always: Sequence[Claim] = (),
        by: tuple[Unknown, Unknown] | None = None,
        first: Claim | None = None,
        so: Sequence[Claim] = (),
        when: Sequence[Claim] = (),
        moments: Sequence[Moment] = (),
    ) -> Says:
        named = [*once, *always, *so, *when, *([first] if first is not None else [])]
        named += [claim for one in moments for claim in one.claims()]
        own = [n for n in way.some if any(_mentions(c.of, {n}) for c in named)]
        if entry.after is not None:
            own.append(entry.after)
        return Says(
            tuple(once),
            tuple(always),
            tuple(own),
            by,
            first,
            moments=tuple(moments),
            so=tuple(so),
            when=tuple(when),
        )

    by = None if entry.deadline is None else (clock, entry.deadline)
    if part.moments:
        return _failing_in_turn(part, entry, by, put, pick, says)
    if entry.form == "moment":
        claims = [*part.always, *part.so]
        failed = pick(claims, entry.claim).opposite()
        made = [failed] if (entry.claim or 0) < len(part.always) else [*part.when, failed]
        return [says(put(made), by=by)]
    if entry.form == "first":
        if part.first is None:
            raise ChemError("only the first moment of something fails as one")
        (level,) = put([part.first])
        failed = put([pick(part.once, entry.claim)])[0].opposite()
        return [says([Claim(level.of, ">=")], by=by), says([failed], first=level)]
    if entry.form == "never":
        return [says([], always=put([pick(part.once, entry.claim).opposite()]))]
    if entry.form == "never_when":
        rest = [one for k, one in enumerate(part.once) if k != entry.claim]
        failed = pick(part.once, entry.claim).opposite()
        return [says([], so=put([failed]), when=put(rest))]
    failed = put([pick(part.always, entry.claim).opposite()])[0]
    if entry.form == "again":
        assert after is not None
        return [says([Claim(clock - after, ">"), failed])]
    assert entry.then is not None
    then = put([pick(part.once, entry.then).opposite()])
    return [says([failed], always=then)]


def _failing_in_turn(
    part: Says,
    entry: Fails,
    by: tuple[Unknown, Unknown] | None,
    put: Callable[[Sequence[Claim]], tuple[Claim, ...]],
    pick: Callable[[Sequence[Claim], int | None], Claim],
    says: Callable[..., Says],
) -> list[Says]:
    """The parts that make a part with moments one after another false, as
    `motion_questions._failing_in_turn` forms them."""
    moments = part.moments
    where = entry.moment
    # As the checker asks it, in its order and its words (`motion_questions._failing_in_turn`).
    if moments[0].by is not None or moments[0].up_to:
        raise ChemError(_FIRST_BY_OR_UP_TO)
    if where is not None and not 0 <= where < len(moments):
        raise ChemError(_NO_MOMENT)
    before = moments if where is None else moments[:where]
    if any(one.first is None for one in before):
        raise ChemError(_IN_TURN)
    if any(one.up_to for one in (moments if where is None else moments[: where + 1])):
        raise ChemError(_UP_TO)
    if where != 0 and by is not None:
        raise ChemError(_LATER_DEADLINE)

    def coming(one: Moment, once: Sequence[Claim]) -> Moment:
        assert one.first is not None
        if one.first.kind != ">=":
            raise ChemError(_EQUAL_COMES)
        (level,) = put([one.first])
        return Moment(tuple(once), level, one.after, comes=True)

    came = [coming(one, put(one.once)) for one in before]
    if where is None:
        failed = put([pick(part.always, entry.claim)])[0].opposite()
        return [says([], moments=[*came, Moment((failed,))])]
    one = moments[where]
    if one.first is None:
        failed = put([pick(one.once, entry.claim)])[0].opposite()
        if entry.form == "never":
            return [says([], always=[failed], moments=came)]
        rest = [claim for k, claim in enumerate(one.once) if k != entry.claim]
        return [says([], so=[failed], when=put(rest))]
    (level,) = put([one.first])
    if entry.form == "never":
        return [says([], always=[Claim(-level.of, ">")], moments=came)]
    failed = put([pick(one.once, entry.claim)])[0].opposite()
    if where > 0:
        if level.kind != ">=":
            raise ChemError(_EQUAL_COMES)
        return [says([], moments=[*came, Moment((failed,), level, one.after, comes=True)])]
    reached = says([Claim(level.of, ">" if one.after else ">=")], by=by)
    if one.after:
        return [reached, says([], moments=[Moment((failed,), level, True)])]
    return [reached, says([failed], first=level)]


def whether_it_goes(
    ask: Callable[[object], object],
    yes: object,
    no: object,
    using: Sequence[object],
    caller: CodeType,
) -> bool:
    """`whether` about a motion: see `totum.prover.core.show.whether`.

    The asked statement is what `ask(None)` states. A side yes is `ask(yes)`, shown, or an
    earlier theorem that shows one `goes`; a side no is `fails_at(...)`.
    """
    if using:
        raise ChemError("a question about a motion is answered by its sides; leave out `using`")
    why = stating()
    asked = _said(ask, None, stated=True)
    if why:
        if yes is not False or no is not None:
            raise ChemError(
                "a question that is stated is not answered yet: leave out `yes` and `no`"
            )
        question = Shown("whether", (), asked=asked, open=why)
        _as_the_checker_says(question)
        keep_shown(question)
        return True
    if (yes is False) == (no is None):
        raise ChemError(
            "answer the question on one side: `yes` shows how it goes, as in yes=answers(...), "
            "and `no` gives a point at which it fails, as in no=fails_at(...)"
        )
    if no is not None:
        if not isinstance(no, FailsAt):
            raise ChemError("`no` takes what `fails_at` makes, for a question about a motion")
        shown_by = _one(no.shown_by, "goes", "shown_by")
        lasting = _one(no.lasting, "lasts_for", "lasting")
        for one in (no.shown_by, no.lasting):
            use_theorem(one.name, one.evidence, caller, assumed=False)
        question = Shown(
            "whether", (), asked=asked, parts=(shown_by, lasting), side="no", failing=no
        )
        point = ", ".join(f"{_names[n].text} = {value}" for n, value in no.point)
        said = f"no, the motion from {point} goes none of the ways"
    else:
        if isinstance(yes, Usable):
            side = _one(yes, "goes", "yes")
            use_theorem(yes.name, yes.evidence, caller, assumed=False)
        elif isinstance(yes, bool):
            raise ChemError(
                "`yes` takes how it goes, as in yes=answers(...), or an earlier theorem"
            )
        else:
            side = _said(ask, yes, stated=False)
        question = Shown("whether", (), asked=asked, parts=(side,), side="yes")
        said = "yes, it goes one of the ways"
    _as_the_checker_says(question)
    keep_shown(question)
    note_answer(said)
    return True


def _said(ask: Callable[[object], object], by: object, *, stated: bool) -> Shown:
    """The one `goes` that `ask(by)` says, which is not kept as shown by the theorem.

    What `ask` showed is forgotten even if it fails after it, so a theorem that goes on after the
    error shows only what it shows itself, and no statement open for the question alone."""
    if not callable(ask):
        raise ChemError(
            "a question about a motion takes a function of `by`, as in lambda by: goes(...)"
        )
    before = len(shown_here())
    opened = stated and not stating()
    if opened:
        begin_stating("asked")
    try:
        ask(by)
        found = shown_here()[before:]
    finally:
        if opened:
            end_stating()
        forget_shown(before)
    if len(found) != 1 or not isinstance(found[0], Shown) or found[0].rule != "goes":
        raise ChemError(
            "a question about a motion asks how it goes: its function of `by` says one `goes`"
        )
    return found[0]


def _one(theorem: Usable, rule: str, word: str) -> Shown:
    """The one statement of a rule that an earlier theorem shows."""
    shown = [one for one in theorem.shown if isinstance(one, Shown)]
    if len(shown) != 1 or shown[0].rule != rule:
        raise ChemError(f"`{word}` takes a theorem that shows one `{rule}`")
    return shown[0]


def _as_the_checker_says(question: Shown) -> None:
    """Write the question as the file will have it, with its sides before it, and refuse it in
    the words of the second checker if that refuses it."""
    # Imported here: the book imports the words of the language that import this module.
    from totum.prover.witness.book import Book
    from totum.prover.witness.table import NotWritten

    book = Book()
    try:
        with book._writing_proofs():
            book.number(question)
    except NotWritten as error:
        raise ChemError(str(error)) from error
    refusal = book._session.refused[-1]
    if refusal is not None:
        raise ChemError(str(refusal))
