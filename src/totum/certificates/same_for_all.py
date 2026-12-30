"""The rule `same_for_all`: numbers, each made of its own list alone, with which a statement is so.

`_check_same_for_all` checks one such statement: its numbers and their formulas, and then the
statement inside it by that one's own rule, which `driver.py` hands it. `_check_open_same_for_all`
checks one that is stated, and has no proof. No other statement may read one, so no other rule
names this one. The value of a number at the witness works each atom out once, with a list of its
own, and charges each operation on two numbers before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Generator, Mapping, Sequence, Set
from dataclasses import replace
from fractions import Fraction

from .atoms import Atom, _atoms_in
from .core import _SAME_FOR_ALL, Claim, Json, Polynomial, _ask
from .fields_chosen import _ask_premises_claimed, _check_claimed_premises, _check_field_choice
from .formulas import _has_a_value, _reachable, _unknowns, _vanishes
from .frees import _fields_named, _free, _Frees
from .polynomials import _add, _atom, _polynomial, _put_atoms
from .premises import _check_premises, _steady
from .shapes import _waited
from .statements import Statement
from .steps import Run
from .witnesses import _allow, _check_open, _check_witness, _shows
from .words import (
    _all_listed,
    _listed_fields,
    _numbers_givens,
    _premises_of_the_lists,
    _premises_split,
    _said,
    _witness_bound_claims,
)
from .work import (
    _TERM,
    _add_numbers,
    _divide_numbers,
    _multiply_numbers,
    _one_term_power_work,
    _spend,
)

type Rule = Callable[[Statement, Json, Sequence[Statement]], None]
"""What checks one statement of a rule, as the table of `driver.py` holds it."""


_KINDS_OF_FORMULA = ("unknown", "whole", "inverse")
"""What a formula of a number may be made of, so far: sums, products, and divisions of what its
list holds, plain unknowns and whole numbers, and exact numbers. Such a formula has an exact value
at an exact point, and a whole number is a fraction."""


def _ask_formula(s: Statement, number: int, formula: Polynomial) -> None:
    """A formula is made of the unknowns of its own list alone, by sums, products, and divisions.

    Every atom that it is made of, all the way down, is asked of, and not only its unknowns: a
    field value, a whole number that is not in the list, a floor, an open integral, or a limit has
    another value in another case for the same list. A whole number in the list is one of what the
    list holds, and a fraction. In `tells` this is so whatever other formulas may be later, as a
    method reads the number as a fraction, and it is one only if it is made so of fractions. The
    same holds of a "goes" with `exact`, whose words say that the fixed numbers are fractions.
    """
    inner = s.inner
    assert inner is not None
    for atom in _reachable(inner.atoms, formula):
        kind = inner.atoms[atom].kind
        if inner.rule == "goes" and inner.exact:
            _ask(
                kind in _KINDS_OF_FORMULA,
                "with `exact`, a number is made of sums, products, and divisions of its list "
                "alone, so that it is a fraction wherever they are",
            )
        if inner.rule == "tells":
            _ask(
                kind in _KINDS_OF_FORMULA,
                "in `tells` a number is made of sums, products, and divisions of its list alone, "
                "so that it is a fraction wherever they are",
            )
        _ask(
            kind in _KINDS_OF_FORMULA,
            "a number is made of sums, products, and divisions of its list alone, so far: not of "
            "a root, pi, e to a power, a log, a wave, a field, a floor, a least, or an integral",
        )
        _ask(
            kind not in ("unknown", "whole") or atom in s.chosen[number],
            "a formula of a number is made of what is not in its list",
        )


def _named(s: Statement, frees: _Frees) -> tuple[set[int], set[str]]:
    """The chosen numbers and fields that the statement inside names, beside the formulas of the
    numbers and the witnesses of the fields."""
    inner = s.inner
    assert inner is not None
    given = [claim for n, claim in enumerate(inner.given) if n not in s.witnessed]
    premises = [p for n, p in enumerate(inner.everywhere) if n not in s.field_witnessed]
    said = _said(replace(inner, given=given, bounds=set(), everywhere=premises))
    numbers = s.chosen.keys() & _free(inner.atoms, *said, frees=frees)
    # The fields are walked only where some are chosen, as before several claims were (ADR 140):
    # with none, there is nothing to find, and the walk would cost a statement of numbers alone.
    if not s.fields_chosen:
        return set(numbers), set()
    fields = s.fields_chosen.keys() & _fields_named(inner.atoms, *said, fields=frees.fields)
    return set(numbers), set(fields)


_ONE_NUMBER_INSIDE = (
    "a number that same_for_all is made of is one number of the claim inside: not a point of a "
    "premise, a coordinate, or a name that the claim binds"
)
"""Why a number or a member of a list of `same_for_all` around a claim about numbers that takes a
premise at every point is steady there (ADR 150): else it would be free in one line and bound in
the next."""


def _ask_numbers(s: Statement, frees: _Frees, *, alone: bool = True) -> None:
    """What the numbers and their lists may be, and what the statement inside says of them.

    It is asked of one that is stated, too, as it is about what is said and not about why.
    `frees` is the statement's one table of what each atom names (`frees._Frees`), which every
    claim asked of here shares, so that an atom that many claims reach is walked once.

    - Each number, and each unknown of a list, is one number for all of the statement: a plain
      unknown that never changes in the motion, if there is one, and that is not where something
      settles, nor a name that runs inside an integral or is an axis of a field. In a claim about
      numbers there is no motion, and none has a rate.
    - Each number is named by what the statement says, beside its formula.
    - What is taken for true at every moment, or at first, or at the moments of a part's `when`,
      and names a number, also names something that moves. Otherwise it is said of the numbers
      and their lists alone, and with a bad choice of number it could make the statement say
      nothing.
    - What is claimed of the numbers has each of them as a plain factor, so that its formula can
      be put in for it.
    """
    inner = s.inner
    assert inner is not None
    if inner.follows:
        _ask_defined_numbers(s)
    # A choice could make the level, or a guard, of a number alone (ADR 143): not yet argued.
    _ask(
        not (inner.rule == "goes" and inner.events),
        "numbers the same for all are not around a `goes` with an event, so far",
    )
    _ask_hypotheses_keep_a_value(s)
    outside = (s.given, s.always, s.start, s.throughout, s.goal, s.rates, s.fixed, s.witness)
    _ask(
        not any(outside) and not s.limits and not s.at_once,
        "numbers the same for all say nothing but what the statement inside says",
    )
    numbers = s.chosen.keys()
    top = numbers | _all_listed(s)
    # What is fixed has no rate (`_read_statement`), so none of them moves, and without a motion
    # nothing has a rate.
    if inner.rates:
        _ask(top <= inner.fixed, "a number, and what it is made of, never change in the motion")
    _ask(
        not top & inner.limits.keys(), "a number, or what it is made of, is where something settles"
    )
    if inner.in_start is not None:
        # A moved number moves while all else is as it was, so a number made of it would be
        # held while it moves, and the words would not say so (ADR 125).
        moved = inner.in_start.parameters()
        _ask(not moved & numbers, "a number the same for all is not a moved number")
        _ask(
            not moved & _all_listed(s),
            "a moved number is not in the list of a number or a field the same for all",
        )
    for one in inner.atoms:
        if one.kind in ("integral", "open"):
            _ask(
                one.by not in top and not one.rates.keys() & top,
                "a number, or what it is made of, runs inside an integral",
            )
        if one.jet is not None:
            _ask(
                not {axis for axis, _ in one.jet.coordinates} & top,
                "a number, or what it is made of, is an axis of a field",
            )
    if inner.rule == "numbers" and inner.everywhere:
        # A claim about numbers has no `fixed` to hold the lists to (ADR 150): each member is one
        # number of the claim inside, as `_steady` works it out, and so not a point of a premise.
        _spend(_TERM * len(top))
        _ask(top <= _steady(inner).numbers, _ONE_NUMBER_INSIDE)
    # Each number is named by more than its formula, and each field by more than its witness: by
    # a claim, a rate, or what is claimed. Of several claims under one choice, by some claim, which
    # `_check_claims_under_one_choice` asks (ADR 140): one that does not name a number says
    # something true whatever it is, so of the one chosen too.
    named, fields_named = _named(s, frees)
    _ask(not alone or numbers <= named, "a number that the statement never names")
    if s.fields_chosen:
        _ask(
            not alone or s.fields_chosen.keys() <= fields_named,
            "a field that the statement never names, beside its witness",
        )
        _ask_premises_claimed(s, frees)
        if s.fields_listed:
            _ask_lists_of_fields(s, frees)
    else:
        # With numbers alone nothing is claimed at every point (ADR 122): such a premise would be
        # printed among what the numbers do, with no proof of it and no example. What is claimed
        # of the numbers is said in `given`, and a premise about a number and a field would be a
        # hypothesis about the number, which is not taken.
        claimed_here, _ = _premises_split(s, frees)
        _ask(
            not claimed_here,
            "with numbers alone, a premise at every point names a number that is chosen: say what "
            "is claimed of the numbers in `given`, as a premise about a number and a field is not "
            "taken yet",
        )
    # An assumption of "goes" is taken for true of each motion that it speaks of, as `throughout`
    # is: with only numbers in it, `always c <= 0` with a hidden c = 1 would leave no motion. So is
    # what it says of the past (ADR 141), which would leave no past.
    ends = [*inner.assumed, *inner.past]
    assumed = [of for one in ends for part in one.says for _, of in part.goal]
    assumed += [of for one in ends for part in one.says for _, of in part.always]
    for of in [*(of for _, of in [*inner.throughout, *inner.start]), *assumed]:
        _ask_moves(s, of, frees)
    # So is the `when` of a part, which says at which moments its `so` is: of the numbers alone it
    # is so at every moment or at none, and a bad choice of number would make it so at none.
    for _, of in _whens(inner):
        _ask_moves(s, of, frees, _AT_ITS_MOMENTS)
    parts = [part for one in ends for part in one.says]
    come = [of for part in parts if part.sure for _, of in part.goal]
    why = _choosing_a_moment(inner.atoms, come, numbers, s.fields_chosen.keys())
    _ask(why is None, why or "")
    firsts = [inner.first] if inner.first is not None else []
    firsts += [part.first for one in inner.endings for part in one.says if part.first is not None]
    # So is the first moment of each moment of a chain (ADR 130).
    chains = [
        *inner.moments,
        *(at for one in inner.endings for part in one.says for at in part.moments),
    ]
    firsts += [at.first for at in chains if at.first is not None]
    for first in firsts:
        # The moment is taken to be one at which it is so. Of the numbers alone it is either so
        # at the start or never, and a bad choice of number would make the moment never come.
        _ask(
            _moves(s, first[1], frees),
            "the first moment of something that names a number and nothing that moves may never "
            "come: say it in `given`, where it is claimed and shown",
        )
    _, claimed, _ = _numbers_givens(s, frees)
    for _, of in claimed:
        _ask(
            all(
                inner.atoms[atom].kind == "unknown"
                or not _unknowns(inner.atoms, _atom(atom)) & numbers
                for atom in _atoms_in(of)
            ),
            "what is claimed of the numbers has one inside a root, a division, or another atom, "
            "so far: write each as a plain factor",
        )


_OUTSIDE_THE_LISTS = (
    "a premise of a field that a chosen field is made of names what no list holds, so far: put "
    "it in the list"
)
"""Why a premise of the lists names nothing outside them (ADR 157): it prints before the line of
what is chosen, so what it names has to be bound there."""

_EXAMPLE_OUTSIDE = (
    "the example of a field that a chosen field is made of is a polynomial in its coordinates and "
    "what the lists hold, so far"
)
"""Why such an example names nothing else (ADR 157, review S1): it shows that for every value of
the lists some field meets the premises of the lists, which print before what is chosen."""

_GIVEN_OF_A_FIELD = "a given names no field where a list holds one, so far: say it in a premise"
"""Why a given names no field when a list holds one (ADR 157): a given prints by the unknowns it
names, above or below the line of what is chosen, and a field it names could be bound after it."""


def _ask_lists_of_fields(s: Statement, frees: _Frees) -> None:
    """What a stated `same_for_all` whose lists hold fields asks (ADR 157), and notes.

    - Each premise of the lists (`_premises_of_the_lists`) names no field but those of the lists,
      and no unknown but what the lists hold and its own points: it prints before the line of what
      is chosen, so it is about what is bound there. One that names something else would be printed
      after that line, and say what is chosen of every field, met or not: it is refused. Its places
      are noted in `s.of_the_lists`, whose examples and values are shown from what is given of the
      lists alone (`_check_open_claim`).
    - The example of each field of the lists is a polynomial in its coordinates and what the lists
      hold: so its proofs show such a field for every value of the lists (review S1).
    - No given names a field: a given prints by its unknowns, and the field could be bound after it.
    """
    inner = s.inner
    assert inner is not None
    atoms = inner.atoms
    found = _premises_of_the_lists(s, frees)
    fields = set(_listed_fields(s))
    listed = _all_listed(s)
    for index in found:
        premise = inner.everywhere[index]
        formulas = [of for _, of in (*premise.where, *premise.claims)]
        _ask(
            _fields_named(atoms, *formulas, fields=frees.fields) <= fields
            and _free(atoms, *formulas, frees=frees) <= {*premise.at, *listed},
            _OUTSIDE_THE_LISTS,
        )
    s.of_the_lists = tuple(found)
    for name in sorted(fields & inner.examples.keys()):
        jet = next(one.jet for one in atoms if one.jet is not None and one.name == name)
        allowed = {axis for axis, _ in jet.coordinates} | listed
        named = _reachable(atoms, inner.examples[name])
        _spend(_TERM * len(named))
        _ask(
            all(atoms[n].kind not in ("unknown", "whole") or n in allowed for n in named),
            _EXAMPLE_OUTSIDE,
        )
    given = [of for n, (_, of) in enumerate(inner.given) if n not in s.witnessed]
    _spend(_TERM * len(given))
    _ask(not _fields_named(atoms, *given, fields=frees.fields), _GIVEN_OF_A_FIELD)


def _ask_defined_numbers(s: Statement) -> None:
    """Numbers that a motion defines in the statement inside are fresh (ADR 126).

    No unknown or argument of a definition is a number, or in a list: the definitions are closed,
    made of their own unknowns and arguments, so they read no number that is chosen.
    """
    inner = s.inner
    assert inner is not None
    own = {x for d in inner.follows for x in (*d.unknowns, *d.arguments)}
    _ask(
        not own & (s.chosen.keys() | _all_listed(s)),
        "an unknown or an argument of a motion that defines numbers is a number the same for "
        "all, or in a list",
    )


_DEFINED_AT_A_CHOICE = (
    "a number that a motion defines, in what is taken for true of the motion, is at a number or a "
    "field that is chosen: a bad choice would leave it no value, and the statement would say "
    "nothing. Say it in what is shown"
)
_CHOSEN_INSIDE = (
    "a root, one over something, a log, or another atom that may have no value, in the rates or in "
    "what is taken for true of the motion, is of a number or a field that is chosen: a bad choice "
    "would leave it no value, and the statement would say nothing. Say it in what is shown"
)


def _losing_a_value(
    atoms: Sequence[Atom],
    formulas: Sequence[Polynomial],
    chosen: Set[int],
    fields: Set[str],
    known: dict[int, bool] | None = None,
) -> str | None:
    """Why one of these formulas may have no value for some choice, or `None` (ADR 126).

    That is an atom of them, at any depth, that may have no value whatever is true
    (`_has_a_value`), and that is made of an atom in `chosen` or of a jet of a field named in
    `fields`. The prover asks it of its own table before it writes the statement down, so the
    two refuse the same atoms. `known` is a record of which atoms have a value, as
    `_has_a_value` keeps it; without one, this call keeps its own.
    """
    known = {} if known is None else known
    for atom in sorted(_reachable(atoms, *formulas)):
        if _has_a_value(atoms, atom, known):
            continue
        inside = _reachable(atoms, _atom(atom))
        if inside & chosen or {atoms[n].name for n in inside if atoms[n].jet is not None} & fields:
            return _DEFINED_AT_A_CHOICE if atoms[atom].kind == "follow" else _CHOSEN_INSIDE
    return None


def _choosing_a_moment(
    atoms: Sequence[Atom], come: Sequence[Polynomial], chosen: Set[int], fields: Set[str]
) -> str | None:
    """Why a moment that is assumed to come may be put out of reach by a choice, or `None`.

    `come` is what is so at each moment that a "goes" assumes to come, with `sure` (ADR 133). A
    motion may end at a finite time, or be cut there by what holds at every moment. With `t >= C`
    assumed to come, a C past every such end would leave no motion to speak of, and what is said
    for some C would then say nothing. So no atom in `chosen`, and no jet of a field named in
    `fields`, is in what is so then, at any depth. The prover asks it of its own table.
    """
    inside = _reachable(atoms, *come)
    if inside & chosen or {atoms[n].name for n in inside if atoms[n].jet is not None} & fields:
        return (
            "a moment that is assumed to come names no number that is chosen: a choice could put "
            "it past the end of every motion, and the goal would say nothing"
        )
    return None


def _ask_hypotheses_keep_a_value(s: Statement) -> None:
    """What is taken for true of the motion has a value whatever the numbers are (ADR 126).

    That is its rates, what holds at first and at every moment, and what a "goes" assumes and says
    of the past; in
    `lasts` the claims that last are its start; and the `when` of a part of an ending or a way,
    which its `so` takes for true. No atom of them that may have no value, such as a
    root, one over something, a log, or a number that a motion defines, is made of a number or a
    field that is chosen, at any depth (`_losing_a_value`). A motion obeys its rates only where
    they have a value, and the motion is cut where what holds at every moment fails, so else a
    solver could choose C at which `sqrt(C - 2)` in a rate, or `climb.s(C)` in
    `x + climb.s(C) > 5`, has no value: then no motion is spoken of, and the statement says nothing
    for any claim. A claim that is shown may read one: its proof gives it its value, as by `ends`.
    The root of what is written as a square, as `abs(x - C)` is, has a value wherever what it is
    the square of has one, so it is taken; `sqrt(1 + C^2)` and `1 / (1 + C^2)` have one for every
    C too, and are still refused, as only a square is read as written (ADR 126, What is not done).

    A moving unknown pinned to C by what holds at every moment (`y - C == 0` with y of rate 0),
    or a polynomial that C makes false, is not caught: that is the known limit of ADR 110 for any
    formula, as with `start: y - 3 == 0`.
    """
    inner = s.inner
    assert inner is not None
    taken = [*inner.rates.values(), *(of for _, of in [*inner.start, *inner.throughout])]
    # And what it says of the past (ADR 141), which is taken for true of the motion run back.
    taken += [
        of for one in [*inner.assumed, *inner.past] for part in one.says for _, of in part.goal
    ]
    taken += [
        of for one in [*inner.assumed, *inner.past] for part in one.says for _, of in part.always
    ]
    # And the `when` of a part, which its `so` takes for true at its moments.
    taken += [of for _, of in _whens(inner)]
    why = _losing_a_value(inner.atoms, taken, s.chosen.keys(), s.fields_chosen.keys(), inner.values)
    _ask(why is None, why or "")


def _whens(inner: Statement) -> list[Claim]:
    """The claims of the `when` of each part of an ending or a way of the statement inside."""
    return [claim for one in inner.endings for part in one.says for claim in part.when]


def _moves(s: Statement, of: Polynomial, frees: _Frees) -> bool:
    """Whether a formula names no number, or names what moves too, by the statement's table."""
    inner = s.inner
    assert inner is not None
    names = _free(inner.atoms, of, frees=frees)
    chosen = (
        names & s.chosen.keys()
        or _fields_named(inner.atoms, of, fields=frees.fields) & s.fields_chosen.keys()
    )
    return not chosen or bool(names & inner.rates.keys())


_AT_ANY = "what is taken for true at every moment, at first, or at an event"
"""What the refusals of `_ask_moves` begin with, of a claim that is taken for true of a motion."""


_AT_ITS_MOMENTS = "a `when`, which is taken for true at its own moments,"
"""What they begin with instead, of a claim of the `when` of a part."""


def _ask_moves(s: Statement, of: Polynomial, frees: _Frees, what: str = _AT_ANY) -> None:
    """A claim that is taken for true of a motion, and names a number or a chosen field, names
    what moves too. `what` says what the claim is, in the words of the refusal."""
    inner = s.inner
    assert inner is not None
    _ask(
        _moves(s, of, frees) or not _free(inner.atoms, of, frees=frees) & s.chosen.keys(),
        f"{what} names a number and nothing that moves: say it in `given`, where it is claimed "
        "and shown",
    )
    _ask(
        _moves(s, of, frees),
        f"{what} names a field that is chosen and nothing that moves: say it at every point, "
        "where it is claimed and shown",
    )


def _about_the_lists(
    s: Statement, steps: Json, before: Sequence[Statement], lists: Sequence[Claim]
) -> Run:
    """A proof that takes for true only what is given of the lists, and their bounds. No motion
    is at hand, so it gives nothing a value by one."""
    run = Run(s.atoms, before)
    run.go(steps)
    _allow(run, lists)
    _ask(
        run.bounds <= _all_listed(s),
        "a proof about the numbers uses a bound of what is not in their lists",
    )
    return run


def _value_at(s: Statement, formula: Polynomial, values: Mapping[int, Fraction]) -> Fraction:
    """A formula of a number at an exact point. `_ask_formula` lets in only unknowns, and one
    over a formula of them, so it is exact, and it has to have a value there.

    Each atom is worked out once, however many terms it is in, and waits on a list of its own
    while what it is made of is worked out, not in a call (`shapes._waited`): so the atoms are
    worked out, and refused, in the order of the calls that this replaces, and neither the depth
    of the atoms nor the ways down to them make it longer. Each power, product, sum and quotient
    is charged before it is made.
    """
    known: dict[int, Fraction] = {}

    def total(of: Polynomial) -> Generator[int, Fraction, Fraction]:
        found = Fraction(0)
        for monomial, number in of.items():
            term = number
            for atom, power in monomial:
                worth = known[atom] if atom in known else (yield atom)
                _spend(_one_term_power_work(worth, 0, power))
                term = _multiply_numbers(term, worth**power)
            found = _add_numbers(found, term)
        return found

    def value(atom: int) -> Generator[int, Fraction, Fraction]:
        _spend(_TERM)
        one = s.atoms[atom]
        if one.kind in ("unknown", "whole"):
            _ask(atom in values, "the witness gives no value to what a number is made of")
            known[atom] = values[atom]
            return known[atom]
        assert one.kind == "inverse"
        below = yield from total(one.of)
        _ask(below != 0, "a formula of a number has no value at the witness")
        known[atom] = _divide_numbers(1, below)
        return known[atom]

    return _waited(total(formula), value)


def _check_same_for_all(
    s: Statement, data: Json, before: Sequence[Statement], rules: Mapping[str, Rule]
) -> None:
    """There are numbers, each made of its own list alone, with which the statement inside is so,
    or each of several claims under one choice (`_check_claims_under_one_choice`, ADR 140)."""
    if s.under_one_choice:
        _check_claims_under_one_choice(s, data, before, rules)
        return
    _check_one_claim(s, data, before, rules, _Frees(s.atoms))


def _check_one_claim(
    s: Statement,
    data: Json,
    before: Sequence[Statement],
    rules: Mapping[str, Rule],
    frees: _Frees,
    *,
    alone: bool = True,
) -> tuple[dict[int, Polynomial], dict[str, Polynomial]]:
    """There are numbers, each made of its own list alone, with which the statement inside is so.
    Gives the formula of each number and the witness of each field. `frees` is the one table of
    what each atom names, for the statement's atoms; one claim of several under one choice is not
    `alone`, and is not asked to name every number and field itself.

    **What is asked.** `choice` gives each number a formula, and says which given of the
    statement inside is that formula.

    1. The numbers, their lists, and the formulas are as `_ask_numbers` and `_ask_formula` say.
    2. That given, less the number less its formula, vanishes: it is the formula wherever all of
       its atoms have a value, in whatever form it was written, as an ending's `some` is asked in
       `tells`.
    3. Each formula, and each atom of its given, has a value wherever what is given of the lists
       alone holds, with the bounds of what they hold: `defined` has a proof of that for each,
       from those alone. So the given says the formula there, and nothing more, such as that
       `k != 0`, which `(C - 1) k / k == 0` would let a proof take for true.
    4. Each bound of a number, and each given that is claimed of the numbers, is shown with the
       formulas put in for them, from the same: `claimed` has a proof for each, in that order.
    5. The statement inside is checked by its own rule, with the formulas among what it is
       given. Nothing else is added to it.
    6. Its exact witness gives a value to all but the numbers. Each number is its formula there,
       which is exact, and every given is asked to hold at that point.

    **Why that is enough.** Take numbers that meet what is given of the lists alone. By 3 each
    formula has a value there; let each number be it. It is made of its own list alone, so two
    cases that agree on that list give it one value: it is the same for all, as the words say. By
    4 what is claimed of the numbers is true, and their bounds too. Then whatever the rest is, if
    it meets the rest of what is given, the statement inside is true by 5: all that it is given
    holds, the formulas too, as by 3 each given has a value there and by 2 it then is the formula.
    Its proof knew nothing of a number but its given, and could take that for true whole, as 3
    gives each of its atoms a value wherever what it rests on holds. In
    `tells` a formula is made by sums, products, and divisions of fractions, so it is one, as the
    words of a method say of what it reads. By 6 what is given can be met, so the statement does
    not say nothing for want of a case. And no statement reads this one: each rule that reads
    another asks for its own rules by name, and none names this one.

    **Fields (ADR 121).** It may say that there are fields too, each made of its coordinates and
    its own list alone. `field_choice` gives each a witness, a polynomial in those, and the place
    of the premise of `inner` that says the field is it at every point (`_check_field_choice`).
    What names a chosen field or number at every point is claimed of them, and `field_claimed`
    shows it with the witnesses and formulas put in, from what is given of the lists alone
    (`_check_claimed_premises`). Then the premises of `inner` are checked with their example,
    which for a chosen field is its witness. Take the witness for the field: it is defined, with
    every derivative, at every point, and made of its list alone, so it is a field as the words
    say. It meets its premise and each claimed one, so `inner`, true of every field that meets its
    premises, is true of it.
    """
    inner = s.inner
    assert inner is not None and inner.rule in _SAME_FOR_ALL
    choice = data["choice"]
    _ask(
        isinstance(choice, list) and len(choice) == len(s.chosen),
        "each number needs one formula",
    )
    formulas: dict[int, Polynomial] = {}
    for number, pair in zip(s.chosen, choice, strict=True):
        _ask(
            isinstance(pair, list) and len(pair) == 2,
            "a formula of a number names the given that says it",
        )
        of, index = pair
        formula = _polynomial(of, len(s.atoms))
        _ask_formula(s, number, formula)
        _ask(
            type(index) is int and 0 <= index < len(inner.given) and index not in s.witnessed,
            "a formula of a number names no given of its own",
        )
        kind, given = inner.given[index]
        gap = _add(given, _add(_atom(number), formula, -1), -1)
        _ask(kind == "==" and _vanishes(s.atoms, gap), "a given is not the formula of its number")
        formulas[number] = formula
        s.witnessed.append(index)
    witnesses = _check_field_choice(s, data) if s.fields_chosen else {}
    # One table of what each atom names serves every question of this statement about its atoms,
    # and of each claim under one choice, as they share the atoms. The walk of the table by each
    # of several claims is paid for; one claim pays what it paid before (ADR 140).
    if not alone:
        _spend(_TERM * len(inner.atoms))
    _ask_numbers(s, frees, alone=alone)
    lists, claimed, _ = _numbers_givens(s, frees)
    defined = data["defined"]
    _ask(
        isinstance(defined, list) and len(defined) == len(formulas),
        "each formula of a number needs a proof that it has a value",
    )
    for (formula, place), steps in zip(
        zip(formulas.values(), s.witnessed, strict=True), defined, strict=True
    ):
        # The given, too: it is the formula only where all of its atoms have a value, and the
        # proof inside may take it whole, and so take those atoms to have one, as `tells` asks.
        run = _about_the_lists(s, steps, before, lists)
        written = inner.given[place][1]
        _ask(
            _atoms_in(formula) | _atoms_in(written) <= run.exist,
            "a formula of a number may have no value",
        )
    wanted = [
        claim
        for number, formula in formulas.items()
        for claim in _witness_bound_claims(s.atoms[number], formula)
    ]
    wanted += [(kind, _put_atoms(of, formulas, keep=True)) for kind, of in claimed]
    proofs = data["claimed"]
    _ask(
        isinstance(proofs, list) and len(proofs) == len(wanted),
        "each claim about the numbers needs a proof",
    )
    for (kind, of), steps in zip(wanted, proofs, strict=True):
        _shows(_about_the_lists(s, steps, before, lists), kind, of)
    if s.fields_chosen:
        _check_claimed_premises(
            s,
            data,
            witnesses,
            formulas,
            lambda steps, where: _about_the_lists(s, steps, before, [*lists, *where]),
            frees,
        )
    else:
        _ask(
            "field_choice" not in data and "field_claimed" not in data,
            "a proof gives a field a witness, and no field is chosen",
        )
    if inner.everywhere:
        # The premises of the statement inside, the witnesses among them, can be met: the example
        # of each chosen field is its witness, and of another field what the file gives. The
        # driver checks only the statement around, so this is the one check of them, with
        # numbers alone too (ADR 122). What is claimed was shown just now from what is given of
        # the lists alone, which asks more than its example proof would, so it is not shown
        # again. The example proofs take what is given but the formulas: so they pass where the
        # numbers are any that meet what is claimed of them, as a stated goal is checked too.
        claimed_here, _ = _premises_split(s, frees)
        unwitnessed = [claim for n, claim in enumerate(inner.given) if n not in s.witnessed]
        _check_premises(
            inner,
            data["inner"],
            before,
            open_ones=set(claimed_here),
            taken=unwitnessed,
            about=lambda steps, where: _about_the_lists(s, steps, before, [*lists, *where]),
            witnessed=s.fields_chosen.keys(),
        )
    rules[inner.rule](inner, data["inner"], before)
    _ask(bool(inner.always or inner.goal or inner.endings or inner.moments), "it says nothing")
    # What `lasts` takes for true at events, at the moments of `so`, and in each flight before an
    # event that has to happen, is read by its rule, and so it is asked here, after it.
    for jump in inner.events:
        # And the guards of an event that chooses (ADR 142), read as `when` is.
        for _, of in (*jump.when, *jump.guards):
            _ask_moves(s, of, frees)
    for _, of in inner.so_when:
        _ask_moves(s, of, frees)
    if inner.must is not None:
        _ask_moves(s, inner.must, frees)
    values = dict(inner.witness)
    _ask(
        not values.keys() & formulas.keys(),
        "the witness gives a number a value, which is worked out from its formula there",
    )
    for number, formula in formulas.items():
        values[number] = _value_at(s, formula, values)
    _check_witness(s.atoms, inner.given, values)
    return formulas, witnesses


def _check_open_same_for_all(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A statement of numbers the same for all that is stated, and not shown.

    It has no formulas. What the statement inside says is asked as `_check_open` asks it of a
    statement by itself, and what it says of the numbers as for one that is shown. All that it
    is given is claimed of the numbers, or taken for true, as `_numbers_givens` splits it. Each
    of several claims under one choice is asked so, and then as one that is shown is, but for the
    formulas and witnesses, which it has none of (ADR 140).
    """
    if s.under_one_choice:
        frees = _Frees(s.atoms)
        for view, one in zip(s.under_one_choice, data["inner"], strict=True):
            _check_open_claim(view, one["inner"], before, frees, alone=False)
        _ask_one_choice(s, frees)
        return
    _check_open_claim(s, data, before, _Frees(s.atoms))


def _check_open_claim(
    s: Statement, data: Json, before: Sequence[Statement], frees: _Frees, *, alone: bool = True
) -> None:
    """One claim of `_check_open_same_for_all`."""
    inner = s.inner
    assert inner is not None
    _check_open(inner)
    if not alone:
        _spend(_TERM * len(inner.atoms))
    _ask_numbers(s, frees, alone=alone)
    if inner.everywhere:
        # What is claimed at every point is open with the rest. What is taken for true there is
        # checked with its example, as for a shown one, so it can be met.
        # What is claimed has a value where it holds, from what is given of the lists alone, as
        # for a shown one: here that is all that is checked of it (ADR 123).
        # A premise of the lists (ADR 157) prints before the line of what is chosen: so its
        # example and value are shown from what is given of the lists alone, and not from what is
        # claimed of what is chosen, nor from the rest, which are said after it.
        claimed, _ = _premises_split(s, frees)
        lists, _, _ = _numbers_givens(s, frees)
        _check_premises(
            inner,
            data,
            before,
            open_ones=set(claimed),
            about=lambda steps, where: _about_the_lists(s, steps, before, [*lists, *where]),
            stated=True,
            of_the_lists=set(s.of_the_lists),
        )


def _check_claims_under_one_choice(
    s: Statement, data: Json, before: Sequence[Statement], rules: Mapping[str, Rule]
) -> None:
    """Several claims under one choice (ADR 140): there are numbers and fields, each made of its
    own list alone, with which each claim is so.

    **What is asked.**

    1. Each claim is checked as a statement of one claim is (`_check_one_claim`), as its own
       statement of "same_for_all", a view with that claim inside, the shared `chosen` and fields,
       and its own record of the file: its formulas, witnesses and their proofs.
    2. Every claim gives each number the same formula, and each field the same witness, as
       polynomials in the one table of atoms, term for term.
    3. What is given of the lists, and what the words above the claims say, are one for all of
       them (`_ask_one_choice`).

    **Why that is enough.** Take values of what the lists hold that meet what is given of them,
    which is one list for all the claims (3). By 1 and ADR 110 and 121, the formulas and witnesses
    of each claim have values there, are made of their lists alone, and with them the claim is
    so. By 2 they are the same for every claim. So there are numbers and fields, made of their
    lists alone, with which each claim is so, as the words say. A claim that names no number is
    true whatever the number is, so it need not name one, if some claim does (3).
    """
    frees = _Frees(s.atoms)
    found = [
        _check_one_claim(view, one, before, rules, frees, alone=False)
        for view, one in zip(s.under_one_choice, data["inner"], strict=True)
    ]
    (formulas, witnesses), others = found[0], found[1:]
    for theirs, their_witnesses in others:
        _spend(_TERM * sum(len(of) for of in (*theirs.values(), *their_witnesses.values())))
        _ask(
            all(_add(formulas[number], theirs[number], -1) == {} for number in formulas),
            "each claim under one choice gives a number the same formula",
        )
        _ask(
            all(_add(witnesses[name], their_witnesses[name], -1) == {} for name in witnesses),
            "each claim under one choice gives a field the same witness",
        )
    _ask_one_choice(s, frees)


def _ask_one_choice(s: Statement, frees: _Frees) -> None:
    """What several claims under one choice share, shown or stated (ADR 140).

    - What is given of the lists alone is the same in each, as a set of claims: it is printed once,
      above them, and each claim's formulas and proofs rest on it. Two lists that cannot hold at
      once would let each claim have its own example, and the statement none.
    - Each number and field is named by some claim, beside its formula or witness.
    - A point of what is claimed at every point is in no other claim's lines: it is printed in the
      line of what is chosen, above all of them, and binds there.
    """
    views = s.under_one_choice

    def keys(found: Sequence[Claim]) -> set[tuple[str, frozenset[object]]]:
        _spend(_TERM * sum(len(of) for _, of in found))
        return {(kind, frozenset(of.items())) for kind, of in found}

    lists = [keys(_numbers_givens(view, frees)[0]) for view in views]
    _ask(
        all(one == lists[0] for one in lists[1:]),
        "each claim under one choice is given the same of the lists",
    )
    if s.fields_listed:
        # The premises of the lists print once, above the claims (ADR 157): each claim takes the
        # same, by their atoms, points too.
        def premises(view: Statement) -> set[tuple[object, ...]]:
            inner = view.inner
            assert inner is not None
            found = [inner.everywhere[n] for n in view.of_the_lists]
            return {
                (one.at, frozenset(keys(one.where)), frozenset(keys(one.claims))) for one in found
            }

        taken = [premises(view) for view in views]
        _ask(
            all(one == taken[0] for one in taken[1:]),
            "each claim under one choice has the same premises of the lists",
        )
    named: set[int] = set()
    fields: set[str] = set()
    for view in views:
        numbers, chosen_fields = _named(view, frees)
        named |= numbers
        fields |= chosen_fields
    _ask(s.chosen.keys() <= named, "a number that no claim under one choice names")
    _ask(
        s.fields_chosen.keys() <= fields,
        "a field that no claim under one choice names, beside its witness",
    )
    # Each claim's points and lines are found once, and each atom of the lines is counted by the
    # claims that speak of it: so this is one walk of each claim, however many there are.
    points: list[set[int]] = []
    speaking: dict[int, set[int]] = {}
    for index, view in enumerate(views):
        inner = view.inner
        assert inner is not None
        claimed, _ = _premises_split(view, frees)
        points.append({point for n in claimed for point in inner.everywhere[n].at})
        said = _said(replace(inner, everywhere=[]))
        for atom in _reachable(inner.atoms, *said) | inner.rates.keys() | inner.fixed:
            speaking.setdefault(atom, set()).add(index)
    _ask(
        all(
            not speaking.get(point, set()) - {index}
            for index, at in enumerate(points)
            for point in at
        ),
        "a point of what is claimed at every point is in another claim under one choice",
    )
