"""The words that state and check a claim: `theorem`, `Theorem`, `sorry`, `stated`, and
`same_for_all`.

`_speaks_of_unknowns` reads a theorem's code to refuse one that talks of unknowns but shows
nothing. `_PROVING` lists the words that prove something about unknowns.
"""

import dis
import sys
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from dataclasses import field as dataclass_field
from fractions import Fraction
from inspect import CO_ASYNC_GENERATOR, CO_COROUTINE, CO_GENERATOR
from types import CodeType, FunctionType
from typing import overload

from totum.certificates.names import _LONGEST_NAME, _TOO_LONG
from totum.certificates.same_for_all import _choosing_a_moment, _losing_a_value
from totum.checking.evidence import (
    Evidence,
    begin_stating,
    body_of,
    declarations_here,
    end_stating,
    forget_shown,
    gather,
    keep_shown,
    leave_out,
    shown_here,
    stating,
    use_theorem,
)
from totum.errors import ChemError, TheoremError
from totum.motions.flows import _check_motion_example
from totum.prover import (
    Claim,
    Field,
    Unknown,
    Usable,
    _as_claims,
    _case_for_example,
    _instance_counterexample,
    _mentions,
    _unknown_evidence,
)
from totum.prover.branches import _Made, every_path, reached_by
from totum.prover.core.cases import _a_case
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import _listed
from totum.prover.core.placement import _itself, _named, _need, _numbers_givens, _put_into
from totum.prover.core.premises import Premise, _ask_met, _ask_polynomial, _met, _read_premise
from totum.prover.core.show import _witness_bounds
from totum.prover.core.state import _Name, _names, _now
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    _all_names_in,
    _alone,
    _formula,
    _is_ordinary_name,
    _is_plain_zero,
    _is_unknown,
    _let,
    _names_in,
    _parts_of,
)
from totum.prover.core.unknowns import _named as _new_name
from totum.prover.motion import FIELDS_IN_MOTION, Shown
from totum.prover.motions.follows import meeting
from totum.prover.polynomials import Polynomial
from totum.prover.proofs import Proof
from totum.prover.second_run import with_pi_bounds_if_needed


@dataclass(frozen=True)
class Theorem(Usable):
    """A statement that was checked and holds, but for the steps that its evidence says are missing.

    Call it inside another claim to build on it. That claim then rests on all that this one does.
    Nothing then checks that the two speak of the same things. `show(..., using=[theorem])` and
    `joined` do check that.
    """

    name: str
    statement: str
    evidence: Evidence
    shown: tuple[object, ...] = dataclass_field(default=(), compare=False, repr=False)
    """The checked statements made by `show` and the rules for motions."""
    instance_checked: bool = dataclass_field(default=False, compare=False, repr=False)
    """That an exact example checked a goal; this does not stand in for a proof."""

    def __call__(self) -> bool:
        """Use this theorem as a step of another claim."""
        use_theorem(self.name, self.evidence, sys._getframe(1).f_code)
        return True


def let(name: str, formula: object) -> Unknown:
    """Name a formula, so that the printed words of a theorem that says it are short (ADR 124).

    `r = let("r", sqrt(x**2 + y**2))` is the formula itself: every proof, and the checker, read
    it as written out. Only the words use the name. A theorem whose claims, rates or start were
    built with it prints a line `r stands for sqrt(x**2 + y**2)` first, and then `r` wherever that
    root is, and a name of a sum or a product wherever a formula is that sum or product times
    something. A name of one atom, such as a root that a law writes, also names that atom in a
    statement made after it in the theorem's code. A name stands for its formula wherever it is
    printed: a statement about a motion says, above its names, that each stands for its formula at
    each moment. The name is the program's, so a statement without one prints as before.

    A name is one word of ASCII letters, digits and _, that begins with a letter. It is no word of
    the name of an unknown or a field of the statement, no word that the printed lines are made of,
    such as `n` or `so`, and no `d` before the parameter of an integral. It stands for more than a
    number or one unknown. It may not stand for a formula of what a part of the words binds, such as
    the parameter of an integral, a number that an ending says there is, the position of a sum over
    indices, or a number of `same_for_all`: a reader could take the name for a number fixed before.
    Where a statement is built with two names of one formula, the first is kept. The checker
    refuses each of these with a message, and a rule whose words are made while it is checked
    (`partials`, `handover`, and the rules that write their own words) takes no name.
    """
    return _let(name, formula)


def sorry(why: str = "") -> bool:
    """Stand in for a step of a proof that nobody has found yet, and say what it has to show.

    It counts as true, so that the rest of a proof can be written and checked before it is
    complete. The claim, and each one that uses it, then says that it rests on `sorry`. Write it in
    the claim itself, and not in a helper:

        @theorem
        def no_orbit_lasts():
            return falls_inwards() and sorry("it also has to lose energy")
    """
    caller = sys._getframe(1)
    leave_out(why, caller.f_code, caller.f_lineno)
    return True


# A claim is stated in a plain function: one that stops part way could leave it stated after it.
_STOPS = CO_GENERATOR | CO_COROUTINE | CO_ASYNC_GENERATOR


class stated:  # A word of the language, written in lower case as the others are.
    """Say a claim for every case without showing it, so that other claims can be shown from it.

    `show`, `tells`, and `whether` inside the block state what they say, and look for no proof.
    A stated `whether` poses a question with no side yet; nothing can be built on it. The claim is
    a gap, as with `sorry(why)`, and each claim that builds on it rests on it. Written down with
    `--proofs`, it is a statement that is open: the second checker shows the rest from it, and says
    which open statements each theorem rests on. So a plan can be checked to give its goal from its
    pieces, before any piece is shown:

        @theorem
        def for_a_fast_one():
            with stated("a fast one goes past every mark"):
                with given(w > 0):
                    return tells(slide, [x == a], [gets_away])

    A method that is stated has no `method`: it says only that there is one.
    """

    def __init__(self, why: str) -> None:
        """Remember what is still to be shown."""
        self.why = why

    def __enter__(self) -> None:
        """Begin: what the claim says from here is stated, and it rests on that."""
        caller = sys._getframe(1)
        if caller.f_code.co_flags & _STOPS:
            raise ChemError("`stated` cannot be used in a generator or a coroutine")
        if stating():
            raise ChemError("a claim is stated once: write one `stated` around what it says")
        leave_out(self.why, caller.f_code, caller.f_lineno)
        begin_stating(self.why)

    def __exit__(self, *_: object) -> None:
        """End: what is said after it is shown again."""
        end_stating()


_SAME_FOR_ALL = (
    "numbers",
    "cases",
    "lasts",
    "happens",
    "hits",
    "eventually",
    "settles",
    "joined",
    "tells",
    "goes",
)
"""What `same_for_all` may say there are numbers for: the rules that its `show` may use."""


def same_for_all(
    numbers: Sequence[object], *, of: Sequence[object], show: Callable[[], object]
) -> bool:
    """Show that there are numbers, each made of its list alone, with which what `show` says is so.

    `numbers` pairs each number with its formula. `of` is one list for all of them, or a pair of
    each number with its own list. `show` is a function that says one claim, with `show`,
    `lasts`, `happens`, `hits`, `eventually`, `settles`, `joined`, `tells`, or `goes`. It runs
    with each number given as its formula:

        @theorem
        def one_bound_for_every_start():
            with given(k > 0):
                return same_for_all(
                    [(C, 1 + 1 / k)],
                    of=[k],
                    show=lambda: joined(
                        [it_keeps_its_energy], spring, start=[x == x0, v == v0],
                        always=[C * (x0**2 + v0**2) - x**2 >= 0],
                    ),
                )

    What the theorem says has no formula in it. So two proofs with two formulas print one text,
    and a goal can be stated before it is shown: inside `stated`, `numbers` are the numbers alone,
    as in `[C]`, and `show` states its claim.

    - A formula is made of the unknowns of its list by sums, products, and divisions, and has to
      have a value wherever what is given of the lists alone holds.
    - What is given that names numbers, and nothing outside their lists, is said of the numbers,
      and so is the bound of a number. Each is shown with the formulas put in, from what is given
      of the lists alone. Write each number in it as a plain factor.
    - A number is a plain unknown, and what a list holds a plain unknown or a whole number, that
      does not move. A list holds no number: write out what an earlier one is made of.
    - What the theorem says cannot be used by another theorem yet.

    A field may be chosen too, paired with its witness, a polynomial in its coordinates and its
    list (ADR 121), which may hold whole numbers, and whole powers of exact numbers made of them,
    as `2 ** -N * q` (ADR 123): `same_for_all([(U, k * q**2 / 2)], of=[k], show=...)` says that
    there is a field U, made of k alone besides its coordinates. While `show` runs, U is its
    witness at every point, and what `claimed_everywhere` says of U inside `show` is claimed, and
    shown with the witness put in. The witness is not in the words. Inside `stated`, `numbers`
    takes the field alone, as `[U]`.
    """
    why = stating()
    if not callable(show):
        raise ChemError(
            "`show` takes a function that says one claim, as in show=lambda: show(C * k >= 1)"
        )
    if _now.formulas or _now.chosen_fields or _now.chosen_lists:
        raise ChemError("numbers the same for all are not said inside what others are said of")
    items = _listed(numbers, "numbers", "numbers")
    picked = [one for one in items if _names_a_field(one)]
    order, formulas = _numbers_of(
        [one for one in items if not _names_a_field(one)], bool(why), bool(picked)
    )
    fields, witnesses = _fields_of(picked, bool(why))
    lists, field_lists = _lists_of(of, order, fields)
    listed = {member.number for members in lists.values() for member in members}
    listed |= {member.number for members in field_lists.values() for member in members}
    for number in [*(one.number for one in order), *listed]:
        if number in _now.moving:
            raise ChemError(f"{_names[number].text} moves here, so it is not one number for all")
    for one in order:
        if one.number in formulas:
            _ask_formula(one, formulas[one.number], lists[one.number])
    for chosen_field in fields:
        if id(chosen_field) in witnesses:
            _ask_witness(chosen_field, witnesses[id(chosen_field)], field_lists[id(chosen_field)])
    _ask_values(order, formulas, listed)
    numbered = {one.number for one in order}
    _ask_premises_around(_now.everywhere, fields, numbered)
    inner, choice, field_choice = _said_by(
        show, order, formulas, fields, witnesses, field_lists, lists
    )
    _ask_no_defined_numbers(inner, numbered, listed, fields)
    _ask_said(inner, {one.number for one in order}, listed, choice, fields, field_choice)
    # A block opened inside `show` is in what it says too, and was not asked above.
    witnessed_premises = [premise for _, premise in field_choice]
    taken = [
        premise
        for premise in inner.everywhere
        if not premise.claimed and not any(premise is other for other in witnessed_premises)
    ]
    _ask_premises_around(taken, fields, numbered)
    # The example of each premise meets it from what is given but the formulas, as
    # `certificates/` asks (ADR 122). A block opened inside `show` was asked with them.
    formula_claims = {id(claim) for _, claim in choice}
    given = [claim for claim in inner.given if id(claim) not in formula_claims]
    for premise in taken:
        _ask_met(premise, given, without_formulas=True)
    chosen = tuple(
        (one.number, tuple(member.number for member in lists[one.number])) for one in order
    )
    picked_fields = tuple(
        (one, tuple(member.number for member in field_lists[id(one)])) for one in fields
    )
    shown = Shown(
        "same_for_all",
        (),
        inner=inner,
        chosen=chosen,
        choice=choice,
        open=why,
        fields_chosen=picked_fields,
        field_choice=field_choice,
        # The premises around it are the inner statement's, which its proofs use (ADR 121, 122).
        # The rule `same_for_all` is not a motion's, and takes nothing at every point itself.
        everywhere=(),
    )
    proofs = () if why else _claimed(shown, order, formulas, listed)
    field_proofs = () if why else _claimed_premises(shown, formulas, witnesses)
    forget_shown(len(shown_here()) - 1)
    keep_shown(replace(shown, proofs=proofs, field_proofs=field_proofs))
    return True


def claimed_everywhere(
    claims: Sequence[object],
    *,
    at: Sequence[object],
    where: Sequence[object] = (),
    show: Callable[[], object],
) -> bool:
    """Claim, inside the `show` of `same_for_all`, what holds at every point of what it chooses.

    `same_for_all([(V, a**2 + b**2)], of=[c], show=lambda: claimed_everywhere([V(y, z) >= 0],
    at=[y, z], show=lambda: lasts(...)))` says that there is a field V, made of c alone besides
    its coordinates, which is at least 0 at every point, and with which what `lasts` says is so.
    The claims are part of what is said to be there: they are shown with the witness put in for
    the field, at every point at which all of `where` is true, from what is given of the lists
    alone. Then what `show` says may use them, as it may use what `everywhere` takes for true.

    Each claim, and each of `where`, is a polynomial in unknowns, whole numbers and fields applied
    to them, with e to a power of fixed numbers in a claim, as `everywhere` takes. A number that
    `same_for_all` chooses is a plain factor of it, and not inside such a power. It
    names a field or a number that `same_for_all` chooses, and nothing else but its points, the
    numbers that it names, and what their lists hold. The points are distinct unknowns with no
    bound that the rest does not speak of. Inside `stated` the claims are not shown: they are what
    is still to be shown.
    """
    chosen = _now.chosen_fields
    if not chosen:
        raise ChemError(
            "`claimed_everywhere` is said inside the `show` of a `same_for_all` that chooses a "
            "field"
        )
    if not callable(show):
        raise ChemError(
            "`show` takes a function that says one claim, as in show=lambda: lasts(...)"
        )
    premise = _claimed_premise(claims, at, where, chosen)
    _now.everywhere.append(premise)
    try:
        said = show()
    finally:
        if premise in _now.everywhere:
            _now.everywhere.remove(premise)
    if said is not True:
        raise ChemError(
            f"the function in `show` gives what the word in it gives, True, not {said!r}"
        )
    return True


def _claimed_premise(
    claims: Sequence[object],
    at: Sequence[object],
    where: Sequence[object],
    chosen: Mapping[int, tuple[Field, Unknown | None, frozenset[int]]],
) -> Premise:
    """Read what is claimed at every point, as `everywhere` reads it, and ask that it names what
    is chosen and nothing outside the lists."""
    points, inside, said = _read_premise(claims, at, where)
    if any(point in premise.at for premise in _now.everywhere for point in points):
        raise ChemError(
            "a point of `claimed_everywhere` is a point of another premise at every point: give "
            "each premise points of its own"
        )
    formulas = [claim.of for claim in (*inside, *said)]
    names = _all_names_in(*(part for one in formulas for part in _parts_of(one)))
    lists = _now.chosen_lists
    named_fields: list[tuple[Field, Unknown | None, frozenset[int]]] = []
    for name in names:
        if name.jet is None:
            continue
        found = chosen.get(id(name.jet.field))
        if found is None:
            raise ChemError(
                f"what is claimed at every point names field {name.jet.field._name}, which "
                "`same_for_all` does not choose: take what is said of it for true around the word"
            )
        if all(found[0] is not one[0] for one in named_fields):
            named_fields.append(found)
    numbers = {name.number for name in names if name.jet is None} & lists.keys()
    if not numbers and not named_fields:
        raise ChemError(
            "what is claimed at every point names no field or number that `same_for_all` chooses"
        )
    allowed = {one.number for one in points} | numbers
    allowed |= {member for number in numbers for member in lists[number]}
    allowed |= {member for _, _, members in named_fields for member in members}
    for name in names:
        if (
            name.jet is None
            and name.exp is None
            and name.log is None
            and name.number not in allowed
        ):
            raise ChemError(
                f"what is claimed at every point names {name.text}, which is not in the list of "
                "what it is claimed of, nor one of its points"
            )
    # A number is put in for by its formula as a plain factor, as in what is claimed of numbers
    # (ADR 110): so none is inside e to a power or a log there (ADR 123).
    for name in names:
        power = name.exp if name.exp is not None else name.log
        if power is not None and any(part.number in lists for part in _all_names_in(power)):
            raise ChemError(
                f"what is claimed at every point has a number that `same_for_all` chooses inside "
                f"{name.text}, so far: write each as a plain factor"
            )
    examples = tuple((one, witness) for one, witness, _ in named_fields if witness is not None)
    premise = Premise(points, inside, said, examples, claimed=True)
    _ask_polynomial(premise, examples=False)
    return premise


def _names_a_field(one: object) -> bool:
    """Whether an item of `numbers` is a field, or a field with its witness."""
    return isinstance(one, Field) or (
        isinstance(one, tuple) and len(one) == 2 and isinstance(one[0], Field)
    )


def _ask_premises_around(
    premises: Iterable[Premise], fields: Sequence[Field], numbered: set[int]
) -> None:
    """Refuse a premise at every point that is taken for true and names what `same_for_all`
    chooses. With a field chosen, what is claimed of them is said with `claimed_everywhere`. With
    numbers alone, what is claimed of them is said in `given`, and a premise about a number and
    a field would be a hypothesis about the number, which `certificates/` does not take."""
    for premise in premises:
        if any(_named_field(premise, chosen_field) for chosen_field in fields) or any(
            _named(formula) & numbered for formula in premise.formulas()
        ):
            if fields:
                raise ChemError(
                    "a premise at every point around `same_for_all` names a field or a number "
                    "that it chooses: say what is claimed of them with `claimed_everywhere` "
                    "inside `show`"
                )
            raise ChemError(
                "a premise at every point names a number that `same_for_all` chooses, and no "
                "field is chosen: say what is claimed of the numbers in a `given` around it, as a "
                "premise about a number and a field is not taken yet"
            )


def _named_field(premise: Premise, chosen: Field) -> bool:
    """Whether a premise at every point names a field, as a jet of it."""
    return any(
        name.jet is not None and name.jet.field is chosen
        for formula in premise.formulas()
        for name in _all_names_in(*_parts_of(formula))
    )


def _fields_of(items: Sequence[object], stated: bool) -> tuple[list[Field], dict[int, Unknown]]:
    """The fields of `same_for_all` in their order, and the witness of each, if it is shown."""
    fields: list[Field] = []
    witnesses: dict[int, Unknown] = {}
    for one in items:
        if stated:
            if not isinstance(one, Field):
                raise ChemError(
                    "inside `stated`, `numbers` takes the fields alone, as in [V], and not a "
                    "field with its witness"
                )
            chosen = one
        else:
            if not isinstance(one, tuple):
                raise ChemError(
                    "`numbers` takes pairs of a field and its witness, as in [(V, a**2 + b**2)], "
                    f"not {one!r}; the fields alone are for `stated`"
                )
            chosen, value = one
            formula = _formula(value)
            if formula is None:
                raise ChemError(f"the witness of field {chosen._name} is a formula, not {value!r}")
            witnesses[id(chosen)] = formula
        if any(chosen is other for other in fields):
            raise ChemError(f"field {chosen._name} is named twice in `numbers`")
        fields.append(chosen)
    return fields, witnesses


def _ask_witness(chosen: Field, witness: Unknown, members: Sequence[_Name]) -> None:
    """A witness is a polynomial in the field's coordinates and its list, in the field's unit.

    So it has a value, and every derivative, at every point, whatever the list is: it is a field
    defined at every point, of any order (ADR 121). It may have whole powers of exact numbers above
    zero, as `2 ** -N` for a whole N of the list, which is a fraction for each N (ADR 123). A
    division, a root, or another function waits for a rule that shows where it has a value.
    """
    allowed = {one.number for one in (*chosen._coordinates, *members)}
    names = _all_names_in(*_parts_of(witness))
    top = _names_in(witness.top)
    if witness.below or any(not _is_unknown(one) and one.exp is None for one in top):
        raise ChemError(
            f"the witness of field {chosen._name} is a polynomial in its coordinates and its list, "
            f"so far, with no division, root, field, or other function, and not '{witness}'"
        )
    wholes = {one.number for one in members if one.whole}
    for one in top:
        if one.exp is not None and not _whole_power_of_exact(one.exp, wholes):
            raise ChemError(
                f"a power in the witness of field {chosen._name} is of exact numbers above zero, "
                f"to whole powers made of whole numbers of its list, as 2 ** -N, so far, and not "
                f"'{witness}'"
            )
    for one in names:
        if one.log is not None or one.exp is not None:
            continue
        if one.number not in allowed:
            raise ChemError(
                f"'{witness}', the witness of field {chosen._name}, is made of {one.text}, which "
                "is neither a coordinate of the field nor in its list"
            )
    if witness.dimension != chosen._dimension and not _is_plain_zero(witness):
        raise ChemError(f"field {chosen._name} has another unit than its witness '{witness}'")


def _whole_power_of_exact(power: Polynomial, wholes: set[int]) -> bool:
    """Whether e to this power is a product of exact numbers above zero, each to a power that is
    a polynomial with whole coefficients in these whole numbers, as `certificates/` asks of a
    witness (ADR 123): a sum of terms M log(b), one log in each, to the first power."""
    for monomial, number in power.items():
        logs = [(name, count) for name, count in monomial if _names[name].log is not None]
        rest = [name for name, _ in monomial if _names[name].log is None]
        if len(logs) != 1 or logs[0][1] != 1 or any(name not in wholes for name in rest):
            return False
        log = _names[logs[0][0]].log
        assert log is not None
        if set(log) != {()} or log[()] <= 0 or number.denominator != 1:
            return False
    return True


def _ask_no_defined_numbers(
    inner: Shown, numbered: set[int], listed: set[int], fields: Sequence[Field]
) -> None:
    """What `certificates/` asks of numbers that a motion defines in the statement inside, and of
    what may have no value in what is taken for true of the motion (ADR 126).

    No unknown or argument of a motion that defines numbers is a number or in a list. And in the
    rates, what holds at first and at every moment, and what a "goes" assumes, no root, one over
    something, log, or number that a motion defines is made of a chosen number or field: a bad
    choice would leave it no value, and the statement would say nothing.
    """
    said = [*inner.given, *inner.always, *inner.start, *inner.throughout, *inner.goal]
    said += [c for one in (*inner.endings, *inner.assuming) for p in one.parts for c in p.claims()]
    formulas = [*(inner.rates or {}).values(), *(claim.of for claim in said)]
    parts = [part for one in formulas for part in _parts_of(one)]
    defined = [name for name in _all_names_in(*parts) if name.follow is not None]
    own = {
        one.number
        for name in defined
        for one in (*name.follow.definition.unknowns, *name.follow.definition.arguments)  # type: ignore[union-attr]
    }
    if own & (numbered | listed):
        raise ChemError(
            "an unknown or an argument of a motion that defines numbers is a number the same for "
            "all, or in a list"
        )

    # Each formula that is taken for true of the motion is written as the file will write it, and
    # asked what the second checker asks of it (`same_for_all._losing_a_value`): so the two refuse
    # the same atoms, of every kind. Imported here, as the writer imports the prover.
    from totum.prover.witness.table import _Table

    taken = [*(inner.rates or {}).values()]
    taken += [claim.of for claim in (*inner.start, *inner.throughout)]
    taken += [c.of for one in inner.assuming for p in one.parts for c in p.claims()]
    # And the `when` of a part of an ending or a way, which its `so` takes for true.
    taken += [c.of for one in inner.endings for p in one.parts for c in p.when]
    table = _Table()
    table.premises = inner.everywhere
    written = [table.formula(one) for one in taken]
    chosen = {table._names[number] for number in numbered if number in table._names}
    named = {table._fields[one] for one in fields if one in table._fields}
    why = _losing_a_value(table.atoms, written, chosen, named)
    if why is not None:
        raise ChemError(why)


def _ask_no_chosen_moment(inner: Shown, numbered: set[int], fields: Sequence[Field]) -> None:
    """What is so at a moment that "goes" assumes to come is made of nothing chosen (ADR 133).

    It is asked as `_ask_no_defined_numbers` asks, of a table and with the checker's own function,
    by `_ask_said` after what is taken for true and before what `first` says, as the checker does.
    """
    from totum.prover.witness.table import _Table

    says = [part for one in inner.assuming for part in one.parts]
    table = _Table()
    table.premises = inner.everywhere
    come = [table.formula(claim.of) for part in says if part.sure for claim in part.once]
    chosen = {table._names[number] for number in numbered if number in table._names}
    named = {table._fields[one] for one in fields if one in table._fields}
    why = _choosing_a_moment(table.atoms, come, chosen, named)
    if why is not None:
        raise ChemError(why)


def _ask_values(order: Sequence[_Name], formulas: Mapping[int, Unknown], listed: set[int]) -> None:
    """Each formula has a value wherever what is given of the lists alone holds."""
    around = _now.given[:]
    _now.given[:] = [claim for claim in around if _named(claim.of) <= listed]
    try:
        for one in order:
            if one.number in formulas and not _is_defined(formulas[one.number]):
                raise ChemError(
                    f"'{formulas[one.number]}', the formula of {one.text}, may have no value where "
                    "what is given of its list alone holds; give what rules that out in a "
                    "`with given(...):` block around it"
                )
    finally:
        _now.given[:] = around


def _ask_said(
    inner: Shown,
    numbered: set[int],
    listed: set[int],
    choice: Sequence[tuple[Unknown, Claim]],
    fields: Sequence[Field] = (),
    field_choice: Sequence[tuple[Unknown, Premise]] = (),
) -> None:
    """What `show` said speaks of the numbers as `certificates/` asks. Each is one number for all
    of it: none moves or is where something settles, and in a motion each is fixed. Each number is
    named by more than its formula, and each field by more than its witness. And what is taken for
    true of the motion and names a number or a chosen field names what moves too; a moment that
    `goes` assumes to come names neither; and what `first` says the moment is of names what moves,
    in the checker's order."""
    said = _said_inside(inner, [claim for _, claim in choice], [p for _, p in field_choice])
    if fields:
        _ask_fields_said(inner, fields, field_choice, said)
    moving = set(inner.rates or ())
    top = numbered | listed
    wrong = sorted((top & (moving | set(inner.limits))) | (top - inner.fixed if moving else set()))
    if wrong:
        raise ChemError(
            f"{_names[wrong[0]].text} moves, or is where something settles, in what `show` says, "
            "so it is not one number of `same_for_all`, nor what one is made of"
        )
    if inner.in_start is not None:
        # As `_check_same_for_all` asks: a moved number moves with all else held (ADR 125).
        moved = {number for _, number in inner.in_start.moves if number is not None}
        if moved & numbered:
            raise ChemError("a number the same for all is not a moved number")
        if moved & listed:
            raise ChemError(
                "a moved number is not in the list of a number or a field the same for all"
            )
    for _, claim in choice:
        if not any(claim is given for given in inner.given):
            raise ChemError(f"what `show` says does not take '{claim}' as given")
    named = set().union(*(_named(one) for one in said))
    unnamed = sorted(numbered - named)
    if unnamed:
        raise ChemError(
            f"what `show` says never names {_names[unnamed[0]].text}, beside its formula"
        )
    taken = [*inner.throughout, *inner.start, *(one for j in inner.events for one in j.when)]
    # And the moments of `so` in `lasts`, and each flight before an event that has to happen.
    taken += [*inner.so_when, *(j.below for j in inner.events if j.below is not None)]
    # And what `goes` assumes of each motion, which is taken for true of it as `throughout` is.
    taken += [one for ending in inner.assuming for part in ending.parts for one in part.always]
    taken += [one for ending in inner.assuming for part in ending.parts for one in part.once]
    any_moment = "is taken for true at every moment, at first, or at an event"
    # And the `when` of a part of an ending or a way, which its `so` takes for true at its moments.
    its_own = "is a `when`, which is taken for true at its own moments"
    whens = [one for ending in inner.endings for part in ending.parts for one in part.when]
    taking = [*((claim, any_moment) for claim in taken), *((claim, its_own) for claim in whens)]
    for claim, how in taking:
        if _fields_in(claim.of, fields) and not _named(claim.of) & (moving | numbered):
            raise ChemError(
                f"'{claim}' {how}, and names a field that `same_for_all` chooses and nothing that "
                "moves: claim it with `claimed_everywhere`, where it is shown"
            )
        if _named(claim.of) & numbered and not _named(claim.of) & moving:
            raise ChemError(
                f"'{claim}' {how}, and names a number and nothing that moves: say it in a `given` "
                "around `same_for_all`, where it is claimed and shown"
            )
    _ask_no_chosen_moment(inner, numbered, fields)
    firsts = [inner.first[0]] if inner.first is not None else []
    firsts += [part.first for one in inner.endings for part in one.parts if part.first is not None]
    # And the first moment of each of moments one after another (ADR 130).
    chains = [
        *inner.moments,
        *(at for one in inner.endings for part in one.parts for at in part.moments),
    ]
    firsts += [at.first for at in chains if at.first is not None]
    for first in firsts:
        if not (_named(first.of) & numbered or _fields_in(first.of, fields)) or (
            _named(first.of) & moving
        ):
            continue
        raise ChemError(
            f"'{first}' says which moment is the first, and names a number and nothing that moves, "
            "so the moment may never come: say it in a `given` around `same_for_all`, where it is "
            "claimed and shown"
        )


def _fields_in(formula: Unknown, fields: Sequence[Field]) -> bool:
    """Whether a formula names one of these fields, as a jet of it."""
    return any(
        name.jet is not None and any(name.jet.field is one for one in fields)
        for name in _all_names_in(*_parts_of(formula))
    )


def _fields_in_premise(premise: Premise, fields: Sequence[Field]) -> bool:
    """Whether a premise at every point names one of these fields."""
    return any(_fields_in(formula, fields) for formula in premise.formulas())


def _said_inside(
    inner: Shown, witnessed: Sequence[Claim], witnesses: Sequence[Premise]
) -> list[Unknown]:
    """The formulas of what `show` said that name its numbers and fields, each of which
    `certificates/` reads as naming them too (`words._said`): but the givens that are formulas of
    numbers (`witnessed`) and the premises that are witnesses of fields (`witnesses`), which name
    what they are of alone. `_ask_said` and `_ask_fields_said` read these same formulas.

    That is the rates, and what is given, always, at first, at every moment and at the end; all
    that each part of an ending, a way or an assumption says, also of its moment and of each of
    its moments one after another (`Says.claims`); the moments one after another of the statement
    itself (ADR 130); what each event makes of the unknowns, and its `when`; the `when` of `so`;
    the deadline of `by` and the comparison of `first`; and what is claimed at every point, which
    is printed with the numbers (ADR 121).
    """
    said = [*(inner.rates or {}).values()]
    said += [one.of for one in inner.given if not any(one is other for other in witnessed)]
    said += [one.of for one in (*inner.always, *inner.start, *inner.throughout, *inner.goal)]
    parts = [part for one in (*inner.endings, *inner.assuming) for part in one.parts]
    said += [claim.of for part in parts for claim in part.claims()]
    said += [claim.of for at in inner.moments for claim in at.claims()]
    said += [of for jump in inner.events for of in jump.steps.values()]
    said += [one.of for jump in inner.events for one in jump.when]
    said += [one.of for one in inner.so_when]
    said += [*(inner.by or ()), *([inner.first[0].of] if inner.first is not None else [])]
    said += [
        one
        for premise in inner.everywhere
        if not any(premise is other for other in witnesses)
        for one in premise.formulas()
    ]
    return said


def _ask_fields_said(
    inner: Shown,
    fields: Sequence[Field],
    field_choice: Sequence[tuple[Unknown, Premise]],
    said: Sequence[Unknown],
) -> None:
    """A field is chosen for a motion, is named by more than its witness in what is `said`
    (`_said_inside`), and a premise that is claimed of what is chosen names a chosen field or
    number (ADR 121)."""
    if inner.rates is None or inner.rule not in FIELDS_IN_MOTION:
        raise ChemError(
            "a field is said to be there only for a motion of "
            f"{', '.join(FIELDS_IN_MOTION)}, so far, and not for '{inner.rule}'"
        )
    witnessed = [premise for _, premise in field_choice]
    for premise in inner.everywhere:
        # A premise that is neither a witness nor claimed is taken for true, and names no chosen
        # field: `certificates/` would take it as claimed, and it has no proof as one.
        if (
            not premise.claimed
            and not any(premise is other for other in witnessed)
            and _fields_in_premise(premise, fields)
        ):
            raise ChemError(
                "a premise at every point that is taken for true names a field that "
                "`same_for_all` chooses: claim it with `claimed_everywhere`"
            )
    for one in fields:
        if not any(_fields_in(formula, [one]) for formula in said):
            raise ChemError(f"what `show` says never names field {one._name}, beside its witness")


def _claimed_premises(
    shown: Shown, formulas: Mapping[int, Unknown], witnesses: Mapping[int, Unknown]
) -> tuple[tuple[tuple[Claim, ...], tuple[Proof, ...]], ...]:
    """Show each claim of each premise that is claimed of what is chosen, with the witnesses and
    formulas put in, where its `where` holds, from what is given of the lists alone (ADR 121)."""
    inner = shown.inner
    assert inner is not None
    about, _, _ = _numbers_givens(shown)
    names = (
        ", ".join(
            sorted(
                {
                    _names[n].text
                    for _, members in (*shown.chosen, *shown.fields_chosen)
                    for n in members
                }
            )
        )
        or "nothing"
    )
    why = f"it is claimed at every point of what is chosen, from what is given of {names} alone"
    found = []
    around = _now.given[:]
    try:
        for premise in inner.everywhere:
            if not premise.claimed:
                continue
            where, claims = _met(premise, dict(witnesses))
            where = [_put_into(claim, formulas) for claim in where]
            _now.given[:] = [*about, *where]
            proofs = tuple(_need(_put_into(claim, formulas), why) for claim in claims)
            found.append((tuple(where), proofs))
    finally:
        _now.given[:] = around
    return tuple(found)


def _claimed(
    shown: Shown, order: Sequence[_Name], formulas: Mapping[int, Unknown], listed: set[int]
) -> tuple[Proof, ...]:
    """Show the bound of each number, and what is claimed of the numbers, with the formulas in.

    Each is shown from what is given of the lists alone, in the order that `certificates/` asks
    for them: the bounds of the numbers in their order, then what is claimed, as it is given.
    """
    about, claimed, _ = _numbers_givens(shown)
    numbered = {one.number for one in order}
    for claim in claimed:
        if any(name.number in numbered for name in _inside(claim.of)):
            raise ChemError(
                f"'{claim}' is claimed of the numbers, and one of them is inside a root, a "
                "division, or another formula there, so far: write each as a plain factor"
            )
    wanted = [bound for one in order for bound in _witness_bounds(one, formulas[one.number])]
    around = _now.given[:]
    _now.given[:] = about
    try:
        wanted += [_put_into(claim, formulas) for claim in claimed]
        names = ", ".join(sorted({_names[number].text for number in listed})) or "nothing"
        why = f"it is claimed of the numbers, from what is given of {names} alone"
        return tuple(_need(claim, why) for claim in wanted)
    finally:
        _now.given[:] = around


def _numbers_of(
    numbers: Sequence[object], stated: bool, fields: bool = False
) -> tuple[list[_Name], dict[int, Unknown]]:
    """The numbers of `same_for_all` in their order, and the formula of each, if it is shown.
    With `fields`, a field is chosen too, and there may be no number."""
    order: list[_Name] = []
    formulas: dict[int, Unknown] = {}
    for one in numbers:
        if stated:
            name = _alone(one) if isinstance(one, Unknown) else None
            if name is None:
                raise ChemError(
                    f"inside `stated`, `numbers` takes the numbers alone, as in [C], not {one!r}"
                )
        else:
            if not (isinstance(one, tuple) and len(one) == 2 and isinstance(one[0], Unknown)):
                raise ChemError(
                    "`numbers` takes pairs of a number and its formula, as in [(C, 1 + 1 / k)], "
                    f"not {one!r}; the numbers alone are for `stated`"
                )
            name, formula = _alone(one[0]), _formula(one[1])
            if name is None:
                raise ChemError(f"a number of `same_for_all` is one unknown, not '{one[0]}'")
            if formula is None:
                raise ChemError(f"the formula of {name.text} is a formula, not {one[1]!r}")
            formulas[name.number] = formula
        if not _is_ordinary_name(name):
            raise ChemError(f"{name.text} is not a plain unknown, so it is not a number here")
        if any(name.number == other.number for other in order):
            raise ChemError(f"{name.text} is named twice in `numbers`")
        order.append(name)
    if not order and not fields:
        raise ChemError("`numbers` names at least one number")
    return order, formulas


def _lists_of(
    of: Sequence[object], order: Sequence[_Name], fields: Sequence[Field] = ()
) -> tuple[dict[int, list[_Name]], dict[int, list[_Name]]]:
    """The list of each number, and of each field by its `id`: one for all, or one of its own
    for each."""
    items = _listed(of, "of", "unknowns")
    pairs = [one for one in items if isinstance(one, tuple)]
    if not pairs:
        members = _members(items, order)
        for one in fields:
            _ask_no_coordinate(one, members)
        return {one.number: members for one in order}, {id(one): members for one in fields}
    if len(pairs) != len(items):
        raise ChemError(
            "`of` is one list for all the numbers, as in [k, m], or a pair of each number with "
            "its own list, as in [(C, [k]), (D, [k, m])], and not both"
        )
    found: dict[int, list[_Name]] = {}
    found_fields: dict[int, list[_Name]] = {}
    for pair in pairs:
        if len(pair) == 2 and isinstance(pair[0], Field) and any(pair[0] is f for f in fields):
            if id(pair[0]) in found_fields:
                raise ChemError(f"`of` gives field {pair[0]._name} two lists")
            found_fields[id(pair[0])] = _members(_listed(pair[1], "of", "unknowns"), order)
            _ask_no_coordinate(pair[0], found_fields[id(pair[0])])
            continue
        number = _alone(pair[0]) if len(pair) == 2 and isinstance(pair[0], Unknown) else None
        if number is None or all(number.number != one.number for one in order):
            raise ChemError(f"`of` gives a list for {pair[0]!r}, which is not a number here")
        if number.number in found:
            raise ChemError(f"`of` gives {number.text} two lists")
        found[number.number] = _members(_listed(pair[1], "of", "unknowns"), order)
    missing = [one.text for one in order if one.number not in found]
    missing += [f"field {one._name}" for one in fields if id(one) not in found_fields]
    if missing:
        raise ChemError(f"`of` gives no list for {', '.join(missing)}")
    return {one.number: found[one.number] for one in order}, found_fields


def _ask_no_coordinate(chosen: Field, members: Sequence[_Name]) -> None:
    """A field is made of its coordinates, always: its list holds what else it is made of, plain
    unknowns and whole numbers that never change (ADR 123)."""
    for one in members:
        if any(one.number == axis.number for axis in chosen._coordinates):
            raise ChemError(
                f"the list of field {chosen._name} holds {one.text}, which is a coordinate of it: "
                "a field is made of its coordinates, and its list says what else"
            )


def _plain_or_whole(name: _Name) -> bool:
    """Whether a name is a plain unknown or a whole number, which may be in a list."""
    return _is_ordinary_name(name) or (name.whole and _is_unknown(name))


def _members(values: Sequence[object], order: Sequence[_Name]) -> list[_Name]:
    """What one list holds: plain unknowns and whole numbers, each once, and no number."""
    found: list[_Name] = []
    for value in values:
        name = _alone(value) if isinstance(value, Unknown) else None
        if name is None or not _plain_or_whole(name):
            raise ChemError(f"a list of `of` holds plain unknowns and whole numbers, not {value!r}")
        if any(name.number == one.number for one in order):
            raise ChemError(
                f"a list holds {name.text}, which is a number here, so far: list what it is "
                "made of instead"
            )
        if any(name.number == one.number for one in found):
            raise ChemError(f"a list holds {name.text} twice")
        found.append(name)
    return found


def _ask_formula(name: _Name, formula: Unknown, members: Sequence[_Name]) -> None:
    """A formula is made of its list alone, by sums, products, and divisions, in its unit."""
    allowed = {one.number for one in members}
    for one in _all_names_in(*_parts_of(formula)):
        if not _plain_or_whole(one):
            raise ChemError(
                f"{name.text} is made of sums, products, and divisions of its list, so far, and "
                f"'{formula}' has {one.text} in it"
            )
        if one.number not in allowed:
            raise ChemError(
                f"'{formula}', the formula of {name.text}, is made of {one.text}, which is not in "
                "its list"
            )
    if formula.dimension != name.dimension and not _is_plain_zero(formula):
        raise ChemError(f"{name.text} has another unit than its formula '{formula}'")


def _inside(formula: Unknown) -> list[_Name]:
    """The names inside a formula: below its line, in what its atoms are made of, and in each root
    or log that it was made of. Not those that are plain factors of its top."""
    atoms = [
        *formula.needs,
        *(one.number for one in _names_in(formula.top) if not _is_unknown(one)),
    ]
    parts = [key.base for key in formula.below]
    parts += [{((number, 1),): Fraction(1)} for number in atoms]
    return _all_names_in(*parts)


def _said_by(
    show: Callable[[], object],
    order: Sequence[_Name],
    formulas: Mapping[int, Unknown],
    fields: Sequence[Field] = (),
    witnesses: Mapping[int, Unknown] | None = None,
    field_lists: Mapping[int, Sequence[_Name]] | None = None,
    number_lists: Mapping[int, Sequence[_Name]] | None = None,
) -> tuple[Shown, tuple[tuple[Unknown, Claim], ...], tuple[tuple[Unknown, Premise], ...]]:
    """Run `show` with each formula given, and take the one claim that it says.

    Each number is worked out from its formula in the cases that are tried meanwhile. Each choice
    that was made then is asked again without the formulas, as the theorem says what it says
    without them. Each field that is chosen, and shown, has its witness taken for true at every
    point while `show` runs: `F(y) == W(y)` at fresh points y (ADR 121).
    """
    witnesses = witnesses or {}
    choice = tuple(
        (formulas[one.number], Claim(_itself(one) - formulas[one.number], "=="))
        for one in order
        if one.number in formulas
    )
    field_choice = tuple(
        (witnesses[id(one)], _witness_premise(one, witnesses[id(one)]))
        for one in fields
        if id(one) in witnesses
    )
    claims = [claim for _, claim in choice]
    before, path, case = len(shown_here()), _now.path[:], _now.given_case
    chose = len(_now.choices) if _now.choices is not None else 0
    _now.given.extend(claims)
    _now.formulas = dict(formulas)
    _now.chosen_fields = {
        id(one): (
            one,
            witnesses.get(id(one)),
            frozenset(member.number for member in (field_lists or {})[id(one)]),
        )
        for one in fields
    }
    _now.chosen_lists = {
        one.number: frozenset(member.number for member in (number_lists or {})[one.number])
        for one in order
    }
    _now.everywhere.extend(premise for _, premise in field_choice)
    try:
        if claims:
            found = _a_case(_now.given, 5000)
            if found is None:
                raise ChemError(
                    "no case was found in which all that is given holds with each number its "
                    "formula, so what `show` says would be about nothing"
                )
            _now.given_case = found
        said = show()
    finally:
        _now.formulas, _now.given_case, _now.chosen_fields = {}, case, {}
        _now.chosen_lists = {}
        for _, premise in field_choice:
            if premise in _now.everywhere:
                _now.everywhere.remove(premise)
        first = len(_now.given) - len(claims)
        if first >= 0 and all(a is b for a, b in zip(_now.given[first:], claims, strict=True)):
            del _now.given[first:]
        else:
            _now.given.clear()
    if len(_now.path) != len(path) or any(a is not b for a, b in zip(_now.path, path, strict=True)):
        raise ChemError(
            "the function in `show` of `same_for_all` takes no cases, as the formulas are given "
            "there and a side could rest on them: take cases around `same_for_all`"
        )
    if said is not True:
        raise ChemError(
            f"the function in `show` gives what the word in it gives, True, not {said!r}"
        )
    made = list(shown_here()[before:])
    if len(made) != 1 or not isinstance(made[0], Shown):
        raise ChemError(
            f"the function in `show` says one claim, with one word that proves, and it said "
            f"{len(made)}. A comparison that it asks, as in `if` or `max`, says one too: ask it "
            "around `same_for_all`"
        )
    inner = made[0]
    if inner.rule not in _SAME_FOR_ALL:
        raise ChemError(
            "numbers the same for all are said of what `show`, `lasts`, `happens`, `hits`, "
            "`eventually`, `settles`, `joined`, `tells`, or `goes` says, so far, and not of "
            f"'{inner.rule}'"
        )
    for made_then in (_now.choices or [])[chose:] if claims else ():
        moving = frozenset(inner.rates or ())
        kept, was_moving = _now.given[:], _now.moving
        _now.given[:] = [claim for claim in kept if not _mentions(claim.of, moving)]
        _now.given.extend(inner.throughout)
        _now.moving = was_moving | moving
        try:
            holds = made_then.shown.proof() is not None
        except ChemError:
            holds = False  # It has no value without the formulas.
        finally:
            _now.given[:], _now.moving = kept, was_moving
        if not holds:
            raise ChemError(
                f"{made_then.what}. That may rest on the formula of a number, which is given "
                "only while `show` runs, and what is said of the numbers leaves the formulas out. "
                "Choose by what is given around `same_for_all`, or write a formula with no choice "
                "in it"
            )
    return inner, choice, field_choice


def _witness_premise(chosen: Field, witness: Unknown) -> Premise:
    """`F(y) == W(y)` at every point y, at fresh points, one for each coordinate in order."""
    points = tuple(_new_name(one.text, one.dimension) for one in chosen._coordinates)
    at = {
        axis.number: _itself(point) for axis, point in zip(chosen._coordinates, points, strict=True)
    }
    value = chosen(*(_itself(point) for point in points))
    return Premise(points, (), (Claim(value - _replaced(witness, at), "=="),), ((chosen, witness),))


@overload
def theorem(
    claim: Callable[[], bool],
    *,
    example: Iterable[object] = (),
    example_time: object = None,
    meets: Iterable[object] = (),
) -> Theorem: ...


@overload
def theorem(
    claim: None = None,
    *,
    example: Iterable[object] = (),
    example_time: object = None,
    meets: Iterable[object] = (),
) -> Callable[[Callable[[], bool]], Theorem]: ...


def theorem(
    claim: Callable[[], bool] | None = None,
    *,
    example: Iterable[object] = (),
    example_time: object = None,
    meets: Iterable[object] = (),
) -> Theorem | Callable[[Callable[[], bool]], Theorem]:
    """Check a claim, raising `TheoremError` unless it returns `True`.

    Use it as a decorator. A claim about unknowns may name an exact instance to check too. That
    catches a false goal, but does not show it for every possible value:

        @theorem
        def water_is_neutral():
            return charge(H * 2 + O) == 0

        @theorem(example=[x == 2])
        def two_is_above_one():
            with stated("x is above 1"):
                return show(x > 1)

    For `happens` or `settles`, `example_time` gives the duration of a verified run from
    the exact start. `happens` checks its goal at the end. `settles` checks the direction
    of change and the floor or ceiling over the run.

    A claim with a number that a motion defines cannot be worked out at an example (ADR 126):
    `meets` holds shown theorems about numbers that say it there, with the example's numbers put
    in, as for `lasts`.
    """
    examples = _as_claims(example, "example")
    # Listed once: what gives them one at a time would be gone after the first statement.
    meeting_theorems = _listed(meets, "meets", "theorems")
    if example_time is not None and not examples:
        raise ChemError("`example_time` needs an exact start in `example`")

    def check(function: Callable[[], bool]) -> Theorem:
        name, body = getattr(function, "__name__", repr(function)), body_of(function)
        if len(name) > _LONGEST_NAME:
            raise ChemError(_TOO_LONG)
        if body is None:
            raise ChemError(
                f"a theorem is a plain function, so take the other decorator away from '{name}'"
            )
        return with_pi_bounds_if_needed(
            lambda made: check_once(function, name, body, made), body, reached_by(function)
        )

    def check_once(function: Callable[[], bool], name: str, body: CodeType, made: _Made) -> Theorem:
        def wrong(result: object) -> str | None:
            if not isinstance(result, bool):
                return f"theorem '{name}' must return True or False, not {result!r}"
            return None if result else f"theorem '{name}' is false"

        with gather(f"theorem '{name}'", body) as evidence:
            every_path(
                f"theorem '{name}'", body, evidence, function, wrong, reached_by(function), made
            )
            shown = shown_here()
            declarations = declarations_here()
        evidence.unknowns = _unknown_evidence(
            function, shown, declarations, frozenset(evidence.fixed_unknowns)
        )
        checked = False
        ran_motion = False
        if examples:
            for said in shown:
                # Numbers the same for all are checked at an example as what is said of them: the
                # example gives the numbers values too.
                statement = said.inner if isinstance(said, Shown) and said.inner else said
                if isinstance(statement, Shown) and statement.rule in {"happens", "settles"}:
                    premises = (*statement.given, *statement.example_start, *statement.throughout)
                    case = _case_for_example(examples, premises)
                    if case is None:
                        continue
                    if example_time is None:
                        raise ChemError(
                            f"theorem '{name}' needs `example_time` for a {statement.rule} example"
                        )
                    try:
                        _check_motion_example(statement, case, example_time)
                    except ChemError as error:
                        raise ChemError(f"theorem '{name}' motion example: {error}") from error
                    ran_motion = checked = True
                    continue
                if (
                    isinstance(statement, Shown)
                    and statement.rule == "whether"
                    and (statement.side != "yes" or statement.asked is not None)
                ):
                    # A question answered no, or still open, says nothing of each case: only that
                    # one case fails, or nothing yet. So an example has no goal to check there.
                    # Nor has a question about a motion, which no exact instance follows in time.
                    continue
                givens = getattr(statement, "given", ())
                goals = (*getattr(statement, "always", ()), *getattr(statement, "goal", ()))
                motion = getattr(statement, "rates", None) is not None
                if motion:
                    if getattr(statement, "rule", "") not in {"encloses", "reaches"} or not getattr(
                        statement, "path", None
                    ):
                        raise ChemError(
                            f"theorem '{name}' has a motion goal that no exact-instance "
                            "checker can follow through time"
                        )
                    # These rules already checked a bounded path and its goal independently.
                    # Require the example to meet the exact start (`encloses`) or the starting
                    # box (`reaches`) of that verified path.
                    givens = (*givens, *getattr(statement, "start", ()))
                    goals = ()
                elif not goals:
                    continue
                if isinstance(statement, Shown) and statement.witness_terms:
                    givens = tuple(
                        one
                        for one in statement.given
                        if not _mentions(one.of, statement.witness_terms)
                    )
                    goals = tuple(one.claim for one in statement.proofs if isinstance(one, Proof))
                elif isinstance(statement, Shown) and statement.rule == "refutes":
                    goals = tuple(goal.opposite() for goal in statement.always)
                with meeting(meeting_theorems, None):
                    matches, failure = _instance_counterexample(examples, givens, goals)
                if not matches:
                    continue
                checked = True
                if failure is not None:
                    raise TheoremError(f"theorem '{name}' fails at its example: {failure}")
            if not checked:
                raise ChemError(
                    f"theorem example {examples!r} does not meet any path's givens in '{name}'"
                )
        if example_time is not None and not ran_motion:
            raise ChemError("`example_time` is for an example of `happens` or `settles`")
        if not shown and _speaks_of_unknowns(function):
            raise ChemError(
                f"theorem '{name}' speaks of unknowns, or of a word that proves, "
                "but shows nothing: no "
                "claim about unknowns was shown on any way through it. Show one, as in "
                "`return show(x != y)`, or say it with numbers"
            )
        if examples and not checked and _speaks_of_unknowns(function):
            raise ChemError(f"theorem '{name}' gives an example but shows no goal to check there")
        # A method that tells how a motion ends is about every start at once, and so is how each
        # motion goes for the rest of its life (`goes`). No exact-instance checker follows one
        # through time, so a theorem that shows nothing else cannot be given a checked instance:
        # it stays a gap, which the plan lists, as `stated` says.
        # A question that is stated has no side yet, so no example can check it either.
        only_methods = bool(shown) and all(
            isinstance(one, Shown)
            and (
                (one.inner or one).rule in ("tells", "goes")
                or (one.rule == "whether" and (one.open or one.asked is not None))
            )
            for one in shown
        )
        if evidence.sorry and _speaks_of_unknowns(function) and not checked and not only_methods:
            raise ChemError(
                f"unproved theorem '{name}' speaks of unknowns but has no checked instance; "
                "give one with `@theorem(example=[x == 2, ...])`"
            )
        return Theorem(name, (function.__doc__ or "").strip(), evidence, shown, checked)

    return check if claim is None else check(claim)


_PROVING = (
    "show",
    "same_for_all",
    "partial",
    "first_order",
    "measured_unknown",
    "there_is",
    "refutes",
    "whether",
    "lasts",
    "lasts_for",
    "happens",
    "hits",
    "returns",
    "settles",
    "settles_at",
    "reaches",
    "encloses",
    "emerges",
    "eventually",
    "joined",
    "repeats",
    "comes_back",
    "handed_over",
    "periodic_orbit",
    "hopf_at",
    "tells",
    "goes",
    "gronwall",
    "lift_angle",
    "no_closed_orbit",
    "for_each_n",
    "increases",
    "root_between",
    "mean_value",
    "taylor_bound",
    "optimum",
    "infeasible",
    "show_gene_reaction",
    "geometric_sum",
    "counted_geometric_sum",
    "power_series_tail",
    "indexed",
    "sum_prefix",
    "product_prefix",
)
"""The words that prove something about unknowns. A theorem that names one has meant to."""
_LOADS = frozenset({"LOAD_GLOBAL", "LOAD_NAME", "LOAD_DEREF", "LOAD_FROM_DICT_OR_GLOBALS"})


def _speaks_of_unknowns(claim: Callable[[], bool]) -> bool:
    """Whether a theorem speaks of unknowns: whether its code, or code that it calls, reads a name
    that holds an unknown or a claim about them, or one of the words that prove.

    This reads the code, and does not run it. So `x is not y` speaks of `x` and `y`, though it
    makes no claim, and `all(show(q > 5) for q in [])` speaks of `show`, though it never calls it.
    A function of the program that the theorem calls is read too, as far as three calls down. Its
    own local names are not looked up, so a local function called `joined` is not the word.
    """
    import totum

    words = {id(getattr(totum, word)) for word in _PROVING}

    def holds(value: object, depth: int = 0) -> bool:
        if isinstance(value, Unknown | Claim | Field) or id(value) in words:
            return True
        if depth < 2 and isinstance(value, list | tuple | set | frozenset):
            return any(holds(one, depth + 1) for one in value)
        if depth < 2 and isinstance(value, dict):
            return any(holds(one, depth + 1) for one in value.values())
        return False

    seen: set[int] = set()

    def reads(function: FunctionType, depth: int) -> bool:
        if id(function.__code__) in seen:
            return False
        seen.add(id(function.__code__))
        cells: dict[str, object] = {}
        for text, cell in zip(
            function.__code__.co_freevars, function.__closure__ or (), strict=True
        ):
            try:
                cells[text] = cell.cell_contents
            except ValueError:  # Not yet set.
                continue
        names = function.__globals__
        builtins = names.get("__builtins__", {})
        codes, read = [function.__code__], set[tuple[bool, str]]()
        while codes:
            code = codes.pop()
            for one in dis.get_instructions(code):
                if one.opname in _LOADS:
                    read.add((one.opname == "LOAD_DEREF", one.argval))
            codes += [one for one in code.co_consts if isinstance(one, CodeType)]
        for inner, text in read:
            # A name read from an enclosing function is the function's own if it was given in a
            # closure, and else a local of the function itself, of which nothing is known here.
            if inner:
                value = cells.get(text)
            elif text in names:
                value = names[text]
            else:
                value = builtins.get(text) if isinstance(builtins, dict) else None
            if holds(value):
                return True
            if (
                isinstance(value, FunctionType)
                and not value.__module__.startswith("totum")
                and depth < 3
                and reads(value, depth + 1)
            ):
                return True
        return False

    return isinstance(claim, FunctionType) and reads(claim, 0)
