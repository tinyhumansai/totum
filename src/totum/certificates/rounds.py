"""The rules for a motion that goes round: `handover` and `comes_back`.

`handover` shows that one motion takes over from another where an event happens. `comes_back` shows
that a motion returns to where it began, and that a claim then holds again. Each claim that is
carried from one statement into the other is charged a pass, its numbers added by `work`'s charged
sum, and each that is compared with the facts of the first is charged too (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence
from fractions import Fraction

from .atoms import _atoms_in
from .core import _MOTIONS, Claim, Json, Polynomial, _ask
from .formulas import _unknowns
from .frees import _atoms_in_all
from .polynomials import _add, _says
from .printing import _formula_in_words
from .statements import Statement
from .tubes import _check_periodic_continuation, _moved
from .words import _clocks
from .work import _add_numbers, _divide_numbers, _pass_work, _spend

_HANDED_FIRST = ("reaches", "emerges")
"""The rules of the statement that a hand-over begins with. Its `given` and `start` are read as
about what does not move in it, which a "handover" could not say of each of its stages."""


_HANDED_SECOND = ("reaches", "handover")
"""The rules of the statement that a hand-over goes on with, from a state that it names."""


def _handed_claims(
    s: Statement, other: Statement, into: Json, claims: Iterable[Claim]
) -> list[Claim]:
    """Claims of another statement, in the atoms of this one. Each atom is a plain unknown."""
    found: list[Claim] = []
    for kind, of in claims:
        _spend(_pass_work(of))
        put: Polynomial = {}
        for monomial, number in of.items():
            pairs = []
            for atom, power in monomial:
                here = into[atom]
                _ask(type(here) is int and 0 <= here < len(s.atoms), "a hand-over has no such atom")
                one, there = other.atoms[atom], s.atoms[here]
                _ask(
                    one.kind == "unknown" and there.kind == "unknown",
                    "a hand-over reads only plain unknowns",
                )
                _ask(
                    (one.name, one.above, one.below, one.range)
                    == (there.name, there.above, there.below, there.range),
                    "an unknown is not the same unknown, with the same bounds, in both",
                )
                pairs.append((here, power))
            monomial_here = tuple(sorted(pairs))
            put[monomial_here] = _add_numbers(put.get(monomial_here, Fraction(0)), number)
        found.append((kind, {m: n for m, n in put.items() if n}))
    return found


def _follows_from_one(fact: Claim, claim: Claim) -> bool:
    """Whether a claim follows from one fact: it is a positive multiple of it, and a number more.

    With C = mu F + kappa: F > 0 gives C > kappa, F >= 0 gives C >= kappa, and F == 0 gives
    C == kappa, whatever mu is but zero. Nothing is searched for, and no other fact is combined.
    """
    fact_kind, rest = fact
    kind, of = claim
    # The sort of the fact's terms: a pass for each level of it.
    _spend(_pass_work(rest) * max(1, len(rest).bit_length()))
    leading = sorted(m for m in rest if m)
    if not leading:
        return False
    mu = _divide_numbers(of.get(leading[0], Fraction(0)), rest[leading[0]])
    if mu == 0:
        return False
    remainder = _add(of, rest, -mu)
    if any(monomial for monomial in remainder):
        return False
    kappa = remainder.get((), Fraction(0))
    if fact_kind == "==":
        return {"==": kappa == 0, ">": kappa > 0, ">=": kappa >= 0, "!=": kappa != 0}[kind]
    if fact_kind == "!=":
        return kind == "!=" and kappa == 0
    if mu < 0:
        return False
    if kind == ">":
        return kappa > 0 or (fact_kind == ">" and kappa >= 0)
    return kind == ">=" and kappa >= 0


def _check_handover(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Two motions, the second beginning where the first reached its goal. See `handed_over`.

    The two have rates of their own and this has none. Their claims are put into the atoms of this
    statement, which are plain unknowns that are the same in both: by name and by bound. At the
    moment of the hand-over the first has met its `goal`, and what it has `given` or at `start`
    about unknowns that do not move in it is still so. Each claim that the second takes for its
    `start`, and each that it is `given`, has to follow from one of those facts (see
    `_follows_from_one`), or else be a `given` about unknowns that the first has nothing to do
    with: it is then taken as given here too. So there is a state at the moment of the hand-over
    from which the second's motions are all followed, and each reaches its goal, as the second
    says. Both have to be sure of their goals, as the motion would otherwise end first, and
    neither has what is taken for true at every moment (`throughout`). Nothing is said of the
    hand-over being the first moment at which the goal of the first is met, as `reaches` does not
    say that either.
    """
    _ask(
        not (s.rates or s.fixed or s.limits or s.always or s.throughout or s.at_once),
        "not for this",
    )
    links = data["links"]
    _ask(isinstance(links, list) and len(links) == 2, "a hand-over is of two statements")
    placed: list[tuple[Statement, Json]] = []
    for link, allowed in zip(links, (_HANDED_FIRST, _HANDED_SECOND), strict=True):
        number = link["statement"]
        _ask(type(number) is int and 0 <= number < len(before), "no such statement yet")
        other = before[number]
        _ask(other.rule in allowed, "a hand-over takes these motions, in this order only")
        _ask(
            other.sure and not other.throughout,
            "a hand-over takes a motion that does not end first",
        )
        into = link["into"]
        _ask(
            isinstance(into, list) and len(into) == len(other.atoms),
            "a hand-over says where each atom of a statement goes",
        )
        used = [here for here in into if here is not None]
        _ask(len(set(used)) == len(used), "two atoms of a statement go to one")
        placed.append((other, into))
    (first, first_into), (second, second_into) = placed
    moving = first.rates.keys()
    fixed_claims = [
        claim
        for claim in [*first.given, *first.start]
        if not _unknowns(first.atoms, claim[1]) & moving
    ]
    there = [
        *_handed_claims(s, first, first_into, first.goal),
        *_handed_claims(s, first, first_into, fixed_claims),
    ]
    names = {one.name for one in first.atoms if one.kind == "unknown"}
    carried: list[Claim] = []
    for word, claims in (("start", second.start), ("given", second.given)):
        for original, claim in zip(
            claims, _handed_claims(s, second, second_into, claims), strict=True
        ):
            if any(_follows_from_one(fact, claim) for fact in there):
                continue
            about = {second.atoms[atom].name for atom in _unknowns(second.atoms, original[1])}
            _ask(
                word == "given" and not about & names,
                f"the second motion needs a claim of its {word} that nothing in the first gives",
            )
            carried.append(claim)
    _ask(
        s.start == _handed_claims(s, first, first_into, first.start),
        "the start is not that of the first",
    )
    _ask(
        s.given == [*_handed_claims(s, first, first_into, first.given), *carried],
        "what is given is not what the first gives, and what the second needs apart from it",
    )
    _ask(
        s.goal == _handed_claims(s, second, second_into, second.goal),
        "the goal is not that of the second",
    )
    for when, (other, _) in zip(("first", "after the hand-over"), placed, strict=True):
        s.handed += [
            f"{when}, {other.atoms[atom].name} changes at the rate "
            f"{_formula_in_words(other.atoms, rate)}"
            for atom, rate in sorted(other.rates.items())
        ]
    s.sure = True


def _check_comes_back(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A motion that is back where it began goes round for ever. See `comes_back` in `joins.py`.

    `back` is the number of an earlier statement about this motion, which says that at a later
    moment all of `goal` is true. Nothing is searched for and no proof is read here: this rule
    asks that both speak of one motion, and that `goal` says what is needed.

    1. **It builds on that statement as it is.** Each unknown here is the one by that name there,
       with the same bound. The rates and what is fixed are the same. All that it takes for true
       there is taken for true here, and `goal` here has nothing that it does not show there.
    2. **The moment is a later one.** A clock changes at the rate 1, is 0 at the start, and above 0
       by `goal`. So that moment is not the first. Nothing in `throughout` is about a clock: what
       is so at every moment is then so one turn later too.
    3. **Everything else is back.** No rate has a clock in it, and each unknown in a rate has a
       rate itself or is fixed. So the other unknowns move by rates in themselves and in what never
       changes, and nothing pushes them from outside. Each begins at a formula of what is fixed,
       and `goal` says that it is that again.

    **Why that is enough.** Say that some motion gets to that moment, T after the start. If none
    does, this says nothing, as the statement that it builds on does. The motion from T on, with the
    clock set back by T, obeys the same rates, as none of them has a clock in it, and begins where
    the motion began. The rates are polynomials, so they change by at most a fixed multiple of
    how far two states are apart, near any state. Then two motions from one start are the same for
    as long as both go on (Picard and Lindelof). So at each moment m from T on, the unknowns that
    come back are what they were at m - T. The piece from the start to T, laid end to end again
    and again, obeys the rates too, also where two pieces meet. That is a motion from the start
    that never ends, and by the same theorem any other is a part of it. A clock adds nothing to
    this: it is the time, and it never ends.

    What this trusts beside the statement that it builds on: that theorem of Picard and Lindelof.
    """
    number = data.get("back")
    _ask(type(number) is int and 0 <= number < len(before), "no such statement yet")
    other = before[number]
    if other.rule == "periodic_orbit":
        _check_periodic_continuation(s, other)
        return
    # A later one of moments one after another may never come, as the first of something may not.
    _ask(not other.moments, "nothing builds on moments one after another: a later one may not come")
    waits = other.rule in _MOTIONS and bool(other.goal) and not other.at_once
    _ask(waits, "it builds on nothing that is so at a later moment")
    # The first moment of something may never come, and these words say that it comes, or ends.
    _ask(other.first is None, "nothing builds on the first moment of something: it may not come")
    _ask(not other.limits and not other.events, "it builds on what settles, or jumps")
    _ask(not other.everywhere, "it builds on what takes a premise at every point")
    lone = not (s.always or s.limits or s.at_once or s.events or s.steps or s.each or s.large)
    _ask(lone, "it says only what is so at the later moment, and that it goes round")
    _ask(
        all(atom.kind == "unknown" for atom in s.atoms),
        "a motion goes round by this rule only if all that is said of it is of plain unknowns",
    )
    here = {atom.name: n for n, atom in enumerate(s.atoms)}
    to: dict[int, int] = {}
    for there, atom in enumerate(other.atoms):
        if atom.kind == "unknown" and atom.name in here:
            _ask(s.atoms[here[atom.name]] == atom, "an unknown is not the one that it builds on")
            to[there] = here[atom.name]
    _ask(len(to) == len(s.atoms), "an unknown is not the one that it builds on")
    same = "it is about another motion than what it builds on"
    _ask(all(atom in to for atom in (*other.rates, *other.fixed)), same)
    _ask({to[atom]: _moved(rate, to) for atom, rate in other.rates.items()} == s.rates, same)
    _ask({to[atom] for atom in other.fixed} == s.fixed, same)
    less = "it takes less for true than what it builds on"
    for needed, taken in (
        (other.given, s.given),
        (other.throughout, s.throughout),
        (other.start, s.start),
    ):
        _ask(all(_says(taken, kind, _moved(of, to)) for kind, of in needed), less)
    _ask(all(atom in to for atom in other.bounds), less)
    s.bounds |= {to[atom] for atom in other.bounds}
    shown = [(kind, _moved(of, to)) for kind, of in other.goal]
    _ask(
        all(_says(shown, kind, of) for kind, of in s.goal),
        "it says more of the later moment than what it builds on",
    )
    # One that may be another number at each moment would push the motion from outside. Then the
    # same place at a later time is another start.
    said = [of for _, of in (*s.given, *s.throughout, *s.start, *s.goal)]
    _ask(
        _atoms_in_all(*said, *s.rates.values()) <= s.rates.keys() | s.fixed,
        "an unknown has no rate, and is not said to be fixed",
    )
    held = _atoms_in_all(*(of for _, of in s.given)) | s.bounds
    _ask(not held & s.rates.keys(), "what is given is about something that moves")
    clocks = _clocks(s)
    # A clock never comes back. What is taken as true of it at every moment is not true of a
    # motion that goes on for ever, or is said of nothing.
    timed = _atoms_in_all(*(of for _, of in s.throughout)) & clocks
    _ask(not timed, "what is so at every moment is about a clock")
    for atom in s.rates.keys() - clocks:
        _ask(_is_back(s, atom), f"{s.atoms[atom].name} is not said to be back where it began")
    _ask(bool(clocks), "no clock says that the moment is a later one")
    # It gets to that moment if the statement that it builds on says so. Then it goes round.
    s.sure = other.sure and not s.throughout


def _is_back(s: Statement, atom: int) -> bool:
    """Whether `start` says where this unknown begins, and `goal` says that it is there again."""
    alone = ((atom, 1),)
    for kind, of in s.start:
        rest = {monomial: number for monomial, number in of.items() if monomial != alone}
        if kind == "==" and alone in of and _atoms_in(rest) <= s.fixed and _says(s.goal, "==", of):
            return True
    return False
