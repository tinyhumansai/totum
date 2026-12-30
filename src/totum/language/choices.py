"""`same_for_all` and `claimed_everywhere`: the words that say there are numbers and fields, each
made of its own list alone, with which a claim is so, or each of several claims (ADR 110, 121,
139, 140).

`same_for_all` runs `show` with each formula given and each witness taken for true (`_said_by`),
and asks of what it said what `certificates/` asks: of the numbers and their lists, the formulas
(`_ask_formula`, `_ask_values`), the fields and their witnesses (`_ask_witness`,
`_ask_polynomial_witness`), what the statements inside say of them (`_ask_said`,
`_ask_no_defined_numbers`) and, of several claims, what they share (`_ask_one_kind_of_claim`,
`_ask_named_somewhere`, `_ask_points_apart`). It then shows what is claimed of what is chosen
from what is given of the lists alone (`_claimed`, `_claimed_premises`). So the prover refuses
what the second checker refuses, in its words, before it writes a file.
"""

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import replace
from fractions import Fraction

from totum.certificates.fields_chosen import _CLAIMED_POWER, _NOT_A_POLYNOMIAL, _chosen_in_where
from totum.certificates.same_for_all import (
    _EXAMPLE_OUTSIDE,
    _GIVEN_OF_A_FIELD,
    _OUTSIDE_THE_LISTS,
    _choosing_a_moment,
    _losing_a_value,
)
from totum.certificates.statement_reader import (
    _LISTS_A_CHOSEN_FIELD,
    _MOST_CLAIMS,
    _ONE_KIND,
    _TOO_MANY_CLAIMS,
)
from totum.certificates.statement_reader import _SAID_NOT_SHOWN as _FIELD_OF_A_FIELD_SHOWN
from totum.checking.evidence import (
    forget_shown,
    keep_shown,
    shown_here,
    stating,
)
from totum.errors import ChemError
from totum.prover import (
    Claim,
    Field,
    Unknown,
    _mentions,
)
from totum.prover.core.bounds import _Bounded, _holds_a_bound, _split
from totum.prover.core.cases import _a_case
from totum.prover.core.claimed_values import (
    _ask_claimed_values,
    _ask_tangents_when_shown,
    _left_to_the_shape,
)
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import _listed
from totum.prover.core.placement import (
    _fields_named_by,
    _itself,
    _named,
    _need,
    _numbers_givens,
    _premises_of_the_lists,
    _put_into,
)
from totum.prover.core.premises import (
    Premise,
    _ask_met,
    _ask_one_number_inside,
    _ask_polynomial,
    _examples_of,
    _met,
    _read_premise,
)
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
    _names_in,
    _parts_of,
)
from totum.prover.core.unknowns import _named as _new_name
from totum.prover.motion import FIELDS_IN_MOTION, Shown
from totum.prover.motions.tangents import _said_directions
from totum.prover.polynomials import Polynomial
from totum.prover.proofs import Proof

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
    numbers: Sequence[object],
    *,
    of: Sequence[object],
    show: Callable[[], object],
    polynomial: Sequence[object] = (),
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

    Inside `stated`, a field's list may hold fields of the statement (ADR 157):
    `of=[(Z, [k, D])]` says "there is a field Z, ..., made of the field D, k alone besides (q)".
    D's line and what is taken for true of it print before Z's, so Z may depend on D. Such a
    premise names nothing outside the lists, and its example meets it from what is given of the
    lists alone; no given names a field.

    `polynomial` lists chosen fields that are said to be polynomials (ADR 139):
    `same_for_all([(U, k * q**2)], of=[k], polynomial=[U], show=...)` says "there is a polynomial
    U of (q) and (k), with fractions for its coefficients". Its witness is then a polynomial in
    its coordinates and its list alone, with no whole power of a number in it, as `2 ** -N`.

    `show` may give a list of two to 32 claims, as `show=lambda: [joined(...), joined(...)]`, each
    so with the one choice (ADR 140): one of one rule, all with `exact` or none. Each is checked as
    one claim is, and a number or field need be named by one of them alone.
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
    marked = _polynomials_of(polynomial, fields)
    lists, field_lists, fields_listed = _lists_of(of, order, fields)
    _ask_fields_listed(fields_listed, fields, marked, bool(why))
    if fields_listed and any(_fields_named_by([claim.of]) for claim in _now.given):
        # Asked of what is given around it before `show` runs, which could not meet it.
        raise ChemError(_GIVEN_OF_A_FIELD)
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
            if id(chosen_field) in marked:
                _ask_polynomial_witness(
                    chosen_field, witnesses[id(chosen_field)], field_lists[id(chosen_field)]
                )
    _ask_values(order, formulas, listed)
    numbered = {one.number for one in order}
    _ask_premises_around(_now.everywhere, fields, numbered)
    inners, choice, field_choice = _said_by(
        show, order, formulas, fields, witnesses, field_lists, lists, fields_listed
    )
    several = len(inners) > 1
    if several:
        inners = [
            _fixed_where_unspoken(inner, numbered | listed, choice, field_choice)
            for inner in inners
        ]
    for inner in inners:
        _ask_no_defined_numbers(inner, numbered, listed, fields)
        if several:
            _ask_said(inner, numbered, listed, choice, fields, field_choice, alone=False)
        else:
            _ask_said(inner, numbered, listed, choice, fields, field_choice)
    if several:
        # Each number and field is named by some claim, not by each (ADR 140): a claim that does
        # not name one is true whatever it is, so of the one chosen too.
        _ask_named_somewhere(inners, numbered, fields, choice, field_choice)
        _ask_points_apart(inners, choice, field_choice)
    chosen = tuple(
        (one.number, tuple(member.number for member in lists[one.number])) for one in order
    )
    picked_fields = tuple(
        (one, tuple(member.number for member in field_lists[id(one)])) for one in fields
    )
    listed_fields = tuple(
        (one, tuple(fields_listed[id(one)])) for one in fields if id(one) in fields_listed
    )
    parts = []
    for inner in inners:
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
        shown = Shown(
            "same_for_all",
            (),
            inner=inner,
            chosen=chosen,
            choice=choice,
            open=why,
            fields_chosen=picked_fields,
            fields_listed=listed_fields,
            field_choice=field_choice,
            polynomial_fields=frozenset(marked),
            # The premises around it are the inner statement's, which its proofs use (ADR 121,
            # 122). The rule `same_for_all` is not a motion's, and takes nothing at every point.
            everywhere=(),
        )
        # A premise of the lists (ADR 157) prints before the line of what is chosen: its example
        # meets it from what is given of the lists alone, as `certificates/` asks.
        of_lists = [inner.everywhere[index] for index in _premises_of_the_lists(shown)]
        if listed_fields:
            _ask_lists_of_fields(shown, of_lists, given)
        for premise in taken:
            if any(premise is one for one in of_lists):
                _ask_met(premise, _numbers_givens(shown)[0], lists_alone=True)
            else:
                _ask_met(premise, given, without_formulas=True)
        proofs = () if why else _claimed(shown, order, formulas, listed)
        field_proofs = () if why else _claimed_premises(shown, formulas, witnesses)
        parts.append(replace(shown, proofs=proofs, field_proofs=field_proofs))
    forget_shown(len(shown_here()) - len(inners))
    if several and listed_fields:
        _ask_same_premises_of_the_lists(parts)
    if several:
        # Several claims (ADR 140): each is a whole one-claim statement, and the one
        # around them has no statement inside of its own, so what reads only `inner` reads none.
        keep_shown(
            replace(parts[0], inner=None, under_one_choice=tuple(parts), proofs=(), field_proofs=())
        )
    else:
        keep_shown(parts[0])
    return True


def claimed_everywhere(
    claims: Sequence[object],
    *,
    at: Sequence[object],
    where: Sequence[object] = (),
    show: Callable[[], object],
) -> bool | list[bool]:
    """Claim, inside the `show` of `same_for_all`, what holds at every point of what it chooses.

    Its `show` may say a list of claims under the one choice (ADR 140): each of them then has the
    premise, and the list is given back for `same_for_all` to take.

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
    numbers that it names, and what their lists hold; `where` names no number or field that
    `same_for_all` chooses, as a choice could leave it no point (ADR 162). The points are
    distinct unknowns with no bound that the rest does not speak of. Inside `stated` the claims
    are not shown: they are what is still to be shown.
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
    # A list of claims, each of which then has the premise (ADR 140), is given back as it is, for
    # `same_for_all` to take.
    count = _claims_said(said)
    return True if count == 1 else [True] * count


def _claimed_premise(
    claims: Sequence[object],
    at: Sequence[object],
    where: Sequence[object],
    chosen: Mapping[int, tuple[Field, Unknown | None, frozenset[int]]],
) -> Premise:
    """Read what is claimed at every point, as `everywhere` reads it, and ask that it names what
    is chosen and nothing outside the lists."""
    points, inside, said = _read_premise(claims, at, where)
    formulas = [claim.of for claim in (*inside, *said)]
    shown = any(witness is not None for _, witness, _ in chosen.values())
    if shown:
        _ask_tangents_when_shown(formulas)
    if any(point in premise.at for premise in _now.everywhere for point in points):
        raise ChemError(
            "a point of `claimed_everywhere` is a point of another premise at every point: give "
            "each premise points of its own"
        )
    names = _all_names_in(*(part for one in formulas for part in _parts_of(one)))
    # A bound's template names fields too, as `certificates/` sees inside it (ADR 147, 159): its
    # jets are of chosen fields, and its slots are its own.
    templates = [
        one
        for name in names
        if isinstance(name.bound, _Bounded)
        for formula in name.bound.formulas
        for one in _all_names_in(*_parts_of(formula))
        if one.jet is not None
    ]
    lists = _now.chosen_lists
    named_fields: list[tuple[Field, Unknown | None, frozenset[int]]] = []
    for name in [*names, *templates]:
        found = None if name.jet is None else chosen.get(id(name.jet.field))
        if found is not None and all(found[0] is not one[0] for one in named_fields):
            named_fields.append(found)
    # A field of the lists of the chosen fields it names is one of what they are made of
    # (ADR 157), as their unknowns are.
    through = {
        one
        for chosen_field, _, _ in named_fields
        for one in _now.listed_fields.get(id(chosen_field), ())
    }
    for name in [*names, *templates]:
        if name.jet is None or id(name.jet.field) in chosen or id(name.jet.field) in through:
            continue
        raise ChemError(
            f"what is claimed at every point names field {name.jet.field._name}, which "
            "`same_for_all` does not choose: take what is said of it for true around the word"
        )
    numbers = {name.number for name in names if name.jet is None} & lists.keys()
    if not numbers and not named_fields:
        raise ChemError(
            "what is claimed at every point names no field or number that `same_for_all` chooses"
        )
    allowed = {one.number for one in points} | numbers
    allowed |= {member for number in numbers for member in lists[number]}
    allowed |= {member for _, _, members in named_fields for member in members}
    # A number that a motion defines, or a function of one, is left to `_ask_claimed_values`,
    # which asks it in the checker's words, unless it names a plain unknown outside the lists
    # (ADR 156): then it is named here, before what it is made of.
    left = _left_to_the_shape(formulas, allowed)
    for name in names:
        if name.number in left:
            continue
        if (
            name.jet is None
            and name.exp is None
            and name.log is None
            and name.bound is None
            and name.number not in allowed
        ):
            raise ChemError(
                f"what is claimed at every point names {name.text}, which is not in the list of "
                "what it is claimed of, nor one of its points"
            )
    # `where` is taken for true of the points: with a chosen number or field in it, a choice
    # could leave no point, and the claim would say nothing (ADR 162). `certificates/` asks the
    # same, with these words. A field of the lists (ADR 157) is not chosen: the lists hold it, so
    # `where` may name it, as the checker takes it; any other field was refused above.
    for name in _all_names_in(*(part for claim in inside for part in _parts_of(claim.of))):
        if (name.jet is not None and id(name.jet.field) in chosen) or name.number in lists:
            text = name.jet.field._name if name.jet is not None else name.text
            raise ChemError(_chosen_in_where(text))
    # A number is put in for by its formula as a plain factor, as in what is claimed of numbers
    # (ADR 110): so none is inside e to a power or a log there (ADR 123).
    # Nor inside a bound's members, which `certificates/` reaches through it (ADR 159).
    for name in names:
        power = name.exp if name.exp is not None else name.log
        if isinstance(name.bound, _Bounded):
            reached = _all_names_in(*name.bound.members)
        elif power is not None:
            reached = _all_names_in(power)
        else:
            continue
        if any(part.number in lists for part in reached):
            raise ChemError(
                f"what is claimed at every point has a number that `same_for_all` chooses inside "
                f"{name.text}, so far: write each as a plain factor"
            )
    valued = _ask_claimed_values(said, inside, lists.keys(), shown, through)
    examples = tuple((one, witness) for one, witness, _ in named_fields if witness is not None)
    premise = Premise(points, inside, said, examples, claimed=True)
    _ask_polynomial(premise, examples=False, valued=valued)
    return premise


def _ask_lists_of_fields(shown: Shown, premises: Sequence[Premise], given: Sequence[Claim]) -> None:
    """What `certificates.same_for_all._ask_lists_of_fields` asks, in its words (ADR 157): each
    premise of the lists names no field but those of the lists, and no unknown but what the lists
    hold and its own points; the example of each field of the lists is made of its coordinates and
    the lists; and no given names a field."""
    fields = {id(one) for _, held in shown.fields_listed for one in held}
    listed = {member for _, members in shown.chosen for member in members}
    listed |= {member for _, members in shown.fields_chosen for member in members}
    for premise in premises:
        names = _all_names_in(*(part for one in premise.formulas() for part in _parts_of(one)))
        free = {name.number for name in names if name.jet is None and _is_unknown(name)}
        points = {one.number for one in premise.at}
        if not _fields_named_by(premise.formulas()).keys() <= fields or not free <= {
            *points,
            *listed,
        }:
            raise ChemError(_OUTSIDE_THE_LISTS)
    # The example of each field of the lists is made of its coordinates and the lists (review S1).
    inner = shown.inner
    assert inner is not None
    examples = _examples_of([p for p in inner.everywhere if not p.claimed])
    for _, held in shown.fields_listed:
        for one in held:
            if id(one) not in examples:
                continue
            allowed = {axis.number for axis in one._coordinates} | listed
            names = _all_names_in(*_parts_of(examples[id(one)]))
            if any(_is_unknown(name) and name.number not in allowed for name in names):
                raise ChemError(_EXAMPLE_OUTSIDE)
    if any(_fields_named_by([claim.of]) for claim in given):
        raise ChemError(_GIVEN_OF_A_FIELD)


def _premise_key(premise: Premise) -> tuple[object, ...]:
    """A premise by its points and its claims, as `certificates/` compares them by atoms."""

    def keys(claims: Sequence[Claim]) -> frozenset[tuple[object, ...]]:
        return frozenset(
            (one.kind, frozenset(one.of.top.items()), frozenset(one.of.below.items()))
            for one in claims
        )

    return tuple(one.number for one in premise.at), keys(premise.where), keys(premise.claims)


def _ask_same_premises_of_the_lists(parts: Sequence[Shown]) -> None:
    """Under one choice, each claim takes the same premises of the lists (ADR 157), which the
    words print once above the claims, as `certificates/` asks."""
    taken = []
    for part in parts:
        inner = part.inner
        assert inner is not None
        taken.append(
            {_premise_key(inner.everywhere[index]) for index in _premises_of_the_lists(part)}
        )
    if any(one != taken[0] for one in taken[1:]):
        raise ChemError("each claim under one choice has the same premises of the lists")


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


def _polynomials_of(items: Sequence[object], fields: Sequence[Field]) -> set[int]:
    """The ids of the chosen fields that `polynomial` says are polynomials (ADR 139)."""
    marked: set[int] = set()
    for one in _listed(items, "polynomial", "fields"):
        if not any(one is chosen for chosen in fields):
            name = one._name if isinstance(one, Field) else str(one)
            raise ChemError(f"`polynomial` lists fields that `same_for_all` chooses, not {name}")
        assert isinstance(one, Field)
        if id(one) in marked:
            raise ChemError(f"field {one._name} is named twice in `polynomial`")
        marked.add(id(one))
    return marked


def _ask_polynomial_witness(chosen: Field, witness: Unknown, members: Sequence[_Name]) -> None:
    """A witness of a field said to be a polynomial is made of its coordinates and its list alone,
    as plain unknowns and whole numbers, with exact coefficients: no whole power of a number, no
    log, no division (ADR 139).

    This is the rule that `certificates/fields_chosen.py` asks of the atoms of the file, asked here
    of the prover's own names before anything is written, with the same words. It is an allow list,
    as the checker's is, so that a witness that `_ask_witness` may take one day, on a region, never
    reaches a file of a marked field that its checker would refuse. The two cannot be one function:
    the checker reads the kinds of written atoms, and this reads names that are not written yet.
    """
    allowed = {one.number for one in (*chosen._coordinates, *members)}
    names = _all_names_in(*_parts_of(witness))
    if witness.below or not all(_is_unknown(one) and one.number in allowed for one in names):
        raise ChemError(f"field {chosen._name}: {_NOT_A_POLYNOMIAL}, and not '{witness}'")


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
    said += [
        c
        for one in (*inner.endings, *inner.assuming, *inner.past)
        for p in one.parts
        for c in p.claims()
    ]
    # And what is claimed at every point, which may hold such numbers in a stated one (ADR 156):
    # the checker asks it of every definition of the statement.
    said += [c for premise in inner.everywhere if premise.claimed for c in premise.claims]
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
    _ask_no_chosen_field_inside([name.follow.definition for name in defined], fields)  # type: ignore[union-attr]

    # Each formula that is taken for true of the motion is written as the file will write it, and
    # asked what the second checker asks of it (`same_for_all._losing_a_value`): so the two refuse
    # the same atoms, of every kind. Imported here, as the writer imports the prover.
    from totum.prover.witness.table import _Table

    taken = [*(inner.rates or {}).values()]
    taken += [claim.of for claim in (*inner.start, *inner.throughout)]
    # And what it says of the past (ADR 141), taken for true of the motion run back.
    taken += [c.of for one in (*inner.assuming, *inner.past) for p in one.parts for c in p.claims()]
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


def _ask_no_chosen_field_inside(definitions: Sequence[object], fields: Sequence[Field]) -> None:
    """A field that `same_for_all` chooses is in no motion that defines numbers, nor in one that
    such a motion holds: the second checker's rule 5 of ADR 146, asked as the program says it, in
    its words. A choice could leave the definition with no value, and the words would bind the
    field after its use."""
    if not fields:
        return
    waiting, seen = list(definitions), set[int]()
    while waiting:
        definition = waiting.pop()
        if id(definition) in seen:
            continue
        seen.add(id(definition))
        formulas = [
            *definition.rates.values(),  # type: ignore[attr-defined]
            *definition.start.values(),  # type: ignore[attr-defined]
            definition.until,  # type: ignore[attr-defined]
        ]
        if any(_fields_in(one, fields) for one in formulas):
            raise ChemError(
                "a field that same_for_all chooses is in no motion that defines numbers, so far: "
                "a choice could leave its numbers with no value"
            )
        parts = [part for one in formulas for part in _parts_of(one)]
        waiting += [name.follow.definition for name in _all_names_in(*parts) if name.follow]


def _ask_no_chosen_moment(inner: Shown, numbered: set[int], fields: Sequence[Field]) -> None:
    """What is so at a moment that "goes" assumes to come is made of nothing chosen (ADR 133).

    It is asked as `_ask_no_defined_numbers` asks, of a table and with the checker's own function,
    by `_ask_said` after what is taken for true and before what `first` says, as the checker does.
    """
    from totum.prover.witness.table import _Table

    says = [part for one in (*inner.assuming, *inner.past) for part in one.parts]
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


def _ask_no_event_inside(inner: Shown) -> None:
    """As `same_for_all._ask_numbers` refuses it: a choice could make the level, or a guard, of a
    number alone (ADR 143)."""
    if inner.rule == "goes" and inner.events:
        raise ChemError("numbers the same for all are not around a `goes` with an event, so far")


def _ask_said(
    inner: Shown,
    numbered: set[int],
    listed: set[int],
    choice: Sequence[tuple[Unknown, Claim]],
    fields: Sequence[Field] = (),
    field_choice: Sequence[tuple[Unknown, Premise]] = (),
    *,
    alone: bool = True,
) -> None:
    """What `show` said speaks of the numbers as `certificates/` asks. Each is one number for all
    of it: none moves or is where something settles, and in a motion each is fixed. Each number is
    named by more than its formula, and each field by more than its witness: by this claim if it
    is `alone`, and else by some claim under the choice (`_ask_named_somewhere`). And what is
    taken for true of the motion and names a number or a chosen field names what moves too; a
    moment that `goes` assumes to come names neither; and what `first` says the moment is of
    names what moves, in the checker's order."""
    _ask_no_event_inside(inner)
    said = _said_inside(inner, [claim for _, claim in choice], [p for _, p in field_choice])
    if fields:
        _ask_fields_said(inner, fields, field_choice, said, alone=alone)
    moving = set(inner.rates or ())
    top = numbered | listed
    wrong = sorted((top & (moving | set(inner.limits))) | (top - inner.fixed if moving else set()))
    if wrong:
        raise ChemError(
            f"{_names[wrong[0]].text} moves, or is where something settles, in what `show` says, "
            "so it is not one number of `same_for_all`, nor what one is made of"
        )
    if inner.rule == "numbers" and inner.everywhere:
        # A claim about numbers has no `fixed`: each is one number of it, as `certificates/`
        # works that out (ADR 150), and so no point of a premise.
        claims = [claim.of for claim in (*inner.given, *inner.always)]
        _ask_one_number_inside(inner.everywhere, claims, top)
    if inner.in_start is not None:
        # As `_check_same_for_all` asks: a moved number moves with all else held (ADR 125).
        moved = {number for _, number in inner.in_start.moves if number is not None}
        if moved & numbered:
            raise ChemError("a number the same for all is not a moved number")
        if moved & listed:
            raise ChemError(
                "a moved number is not in the list of a number or a field the same for all"
            )
    _ask_not_bound_inside(said, top)
    for _, claim in choice:
        if not any(claim is given for given in inner.given):
            raise ChemError(f"what `show` says does not take '{claim}' as given")
    named = set().union(*(_named(one) for one in said))
    unnamed = sorted(numbered - named) if alone else []
    if unnamed:
        raise ChemError(
            f"what `show` says never names {_names[unnamed[0]].text}, beside its formula"
        )
    taken = [*inner.throughout, *inner.start, *(one for j in inner.events for one in j.when)]
    # And the guards of an event that chooses, each taken for true in its case (ADR 142).
    taken += [one for j in inner.events for one in j.guards]
    # And the moments of `so` in `lasts`, and each flight before an event that has to happen.
    taken += [*inner.so_when, *(j.below for j in inner.events if j.below is not None)]
    # And what `goes` assumes of each motion, which is taken for true of it as `throughout` is.
    # And what it says of the past (ADR 141), which would leave no past.
    ends = (*inner.assuming, *inner.past)
    taken += [one for ending in ends for part in ending.parts for one in part.always]
    taken += [one for ending in ends for part in ending.parts for one in part.once]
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


def _ask_not_bound_inside(said: Sequence[Unknown], top: set[int]) -> None:
    """No number, nor what one is made of, runs inside an integral or is an axis of a field in
    what `show` said, as `certificates/` asks in the same words: there it would be another number
    at each point, and not one number for all."""
    names = _all_names_in(*(part for one in said for part in _parts_of(one)))
    for name in names:
        inside = name.integral if name.integral is not None else name.opened
        if inside is not None and (inside.by.number in top or set(inside.rates) & top):
            raise ChemError("a number, or what it is made of, runs inside an integral")
    for name in names:
        axes = () if name.jet is None else name.jet.field._coordinates
        if any(axis.number in top for axis in axes):
            raise ChemError("a number, or what it is made of, is an axis of a field")


def _fields_in(formula: Unknown, fields: Sequence[Field]) -> bool:
    """Whether a formula names one of these fields, as a jet of it."""
    return any(
        name.jet is not None and any(name.jet.field is one for one in fields)
        for name in _all_names_in(*_parts_of(formula))
    )


def _fields_in_premise(premise: Premise, fields: Sequence[Field]) -> bool:
    """Whether a premise at every point names one of these fields."""
    return any(_fields_in(formula, fields) for formula in premise.formulas())


def _fixed_where_unspoken(
    inner: Shown,
    top: set[int],
    choice: Sequence[tuple[Unknown, Claim]],
    field_choice: Sequence[tuple[Unknown, Premise]],
) -> Shown:
    """One of several claims under one choice (ADR 140), with each number of the choice, and
    each unknown of a list, that its motion never speaks of among what never changes in it.

    A motion fixes the unknowns that it speaks of and that have no other part. A claim need not
    name each number, only some claim must, and a claim that does not speak of D is true whatever
    D is, so it is true with D one number for all of it. The second checker asks that each number
    and what it is made of never change in each claim's motion, so the file says so. In a proof,
    the given that is the formula of D speaks of D and of each unknown of its list that it uses,
    so they are fixed already, and an unknown of the list that neither it nor the claim speaks of
    is fixed here; inside `stated` there is no formula, and all are fixed here. The words print
    only what a claim names, so they do not change. A number that the claim does speak of, as
    one of a way or a point, is left as it is, and `_ask_said` refuses it.
    """
    if not inner.rates:
        return inner
    said = _said_inside(inner, [claim for _, claim in choice], [p for _, p in field_choice])
    spoken = set().union(
        *(_named(one) for one in said), *(_named(of) for of in inner.limits.values())
    )
    spoken |= set(inner.rates) | set(inner.limits) | inner.fixed
    parts = [part for one in (*inner.endings, *inner.assuming, *inner.past) for part in one.parts]
    spoken |= {number for part in parts for number in part.for_each}
    spoken |= {
        number for one in (*inner.endings, *inner.assuming, *inner.past) for number in one.some
    }
    spoken |= {point.number for premise in inner.everywhere for point in premise.at}
    if inner.in_start is not None:
        spoken |= {number for _, number in inner.in_start.moves if number is not None}
    unspoken = top - spoken
    return replace(inner, fixed=inner.fixed | unspoken) if unspoken else inner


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
    the deadline of `by` and the comparison of `first`; the directions of a said tangent (ADR
    155), as a worked one names them in its block starts; and what is claimed at every point,
    which is printed with the numbers (ADR 121).
    """
    said = [*(inner.rates or {}).values()]
    said += [one.of for one in inner.given if not any(one is other for other in witnessed)]
    said += [one.of for one in (*inner.always, *inner.start, *inner.throughout, *inner.goal)]
    parts = [part for one in (*inner.endings, *inner.assuming, *inner.past) for part in one.parts]
    said += [claim.of for part in parts for claim in part.claims()]
    said += [claim.of for at in inner.moments for claim in at.claims()]
    said += [of for jump in inner.events for of in jump.formulas()]
    said += [one.of for jump in inner.events for one in jump.when]
    said += [one.of for one in inner.so_when]
    said += [*(inner.by or ()), *([inner.first[0].of] if inner.first is not None else [])]
    # The directions of a said tangent, which its words print and no block start names (ADR 155).
    said += _said_directions(inner.in_start)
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
    *,
    alone: bool = True,
) -> None:
    """A field is chosen for a motion, is named by more than its witness in what is `said`
    (`_said_inside`), if this claim is `alone`, and a premise that is claimed of what is chosen
    names a chosen field or number (ADR 121)."""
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
    for one in fields if alone else ():
        if not any(_fields_in(formula, [one]) for formula in said):
            raise ChemError(f"what `show` says never names field {one._name}, beside its witness")


def _ask_points_apart(
    inners: Sequence[Shown],
    choice: Sequence[tuple[Unknown, Claim]],
    field_choice: Sequence[tuple[Unknown, Premise]],
) -> None:
    """A point of what is claimed at every point in one claim under one choice is in no other
    claim's lines, as `certificates/` asks (ADR 140): it is printed above all of them."""
    for index, inner in enumerate(inners):
        points = {
            point.number for premise in inner.everywhere if premise.claimed for point in premise.at
        }
        for other in [*inners[:index], *inners[index + 1 :]]:
            said = _said_inside(
                replace(other, everywhere=()),
                [claim for _, claim in choice],
                [p for _, p in field_choice],
            )
            lines = set().union(*(_named(one) for one in said)) | set(other.rates or ())
            lines |= set(other.fixed)
            if points & lines:
                raise ChemError(
                    "a point of what is claimed at every point is in another claim under one choice"
                )


def _ask_named_somewhere(
    inners: Sequence[Shown],
    numbered: set[int],
    fields: Sequence[Field],
    choice: Sequence[tuple[Unknown, Claim]],
    field_choice: Sequence[tuple[Unknown, Premise]],
) -> None:
    """Each number is named by more than its formula, and each field by more than its witness,
    in some claim under one choice (ADR 140), as `certificates/` asks."""
    said = [
        one
        for inner in inners
        for one in _said_inside(inner, [claim for _, claim in choice], [p for _, p in field_choice])
    ]
    named = set().union(*(_named(one) for one in said))
    unnamed = sorted(numbered - named)
    if unnamed:
        raise ChemError(f"no claim of `show` names {_names[unnamed[0]].text}, beside its formula")
    for one in fields:
        if not any(_fields_in(formula, [one]) for formula in said):
            raise ChemError(f"no claim of `show` names field {one._name}, beside its witness")


def _claimed_premises(
    shown: Shown, formulas: Mapping[int, Unknown], witnesses: Mapping[int, Unknown]
) -> tuple[tuple[tuple[Claim, ...], tuple[Proof | tuple[Proof, ...], ...]], ...]:
    """Show each claim of each premise that is claimed of what is chosen, with the witnesses and
    formulas put in, where its `where` holds, from what is given of the lists alone (ADR 121). A
    bound on partial derivatives is shown by each partial of the witness in its range, in the second
    checker's order, and refused past 10,000 such goals or with a witness that has a power of a
    number (ADR 159)."""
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
            for claim in premise.claims:
                if _holds_a_bound(claim):
                    _ask_witnesses_without_powers(claim, witnesses)
            where, met = _met(premise, dict(witnesses), most_goals=_MOST_GOALS)
            where = [_put_into(claim, formulas) for claim in where]
            _now.given[:] = [*about, *where]
            # A bound is shown by each partial of the witness in its range, in the second
            # checker's order (`_instances_of`), each from the same givens (ADR 159).
            proofs = tuple(
                tuple(_proofs_needed([_put_into(one, formulas) for one in claim], why))
                if isinstance(claim, list)
                else _need(_put_into(claim, formulas), why)
                for claim in met
            )
            found.append((tuple(where), proofs))
    finally:
        _now.given[:] = around
    return tuple(found)


_MOST_GOALS = 10_000
"""The most goals of the partials of a witness that a bound claimed of a chosen field may need,
after the degree cut (ADR 159). The second checker has no cap: its count is spent first."""


def _ask_witnesses_without_powers(claim: Claim, witnesses: Mapping[int, Unknown]) -> None:
    """A bound claimed of a chosen field is of fields whose witnesses are polynomials, with no
    whole power of a number, as `certificates/` asks, in its words (ADR 159)."""
    split = _split(claim)
    if split is None:
        return
    bounded = split[0].bound
    assert isinstance(bounded, _Bounded)
    for name in _all_names_in(*(part for one in bounded.formulas for part in _parts_of(one))):
        if name.jet is None or id(name.jet.field) not in witnesses:
            continue
        witness = witnesses[id(name.jet.field)]
        if any(
            one.exp is not None or one.log is not None for one in _all_names_in(*_parts_of(witness))
        ):
            raise ChemError(_CLAIMED_POWER)


def _proofs_needed(claims: Sequence[Claim], why: str) -> list[Proof]:
    """A proof of each claim, with what is given now, one search for each claim that differs, as
    the partials of a witness are often one claim many times; each refused as `_need` refuses."""
    found: dict[tuple[object, ...], Proof] = {}
    proofs = []
    for claim in claims:
        key = (claim.kind, frozenset(claim.of.top.items()), frozenset(claim.of.below.items()))
        if key not in found:
            found[key] = _need(claim, why)
        proofs.append(found[key])
    return proofs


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
) -> tuple[dict[int, list[_Name]], dict[int, list[_Name]], dict[int, list[Field]]]:
    """The list of each number, and of each field by its `id`: one for all, or one of its own
    for each. A field's list may hold fields too (ADR 157), which come back apart, by the `id` of
    the field whose list holds them; a number's list holds none."""
    items = _listed(of, "of", "unknowns")
    pairs = [one for one in items if isinstance(one, tuple)]
    if not pairs:
        held = [one for one in items if isinstance(one, Field)] if not order else []
        members = _members([one for one in items if not any(one is f for f in held)], order)
        for one in fields:
            _ask_no_coordinate(one, members)
        listed = {id(one): held for one in fields if held}
        return (
            {one.number: members for one in order},
            {id(one): members for one in fields},
            listed,
        )
    if len(pairs) != len(items):
        raise ChemError(
            "`of` is one list for all the numbers, as in [k, m], or a pair of each number with "
            "its own list, as in [(C, [k]), (D, [k, m])], and not both"
        )
    found: dict[int, list[_Name]] = {}
    found_fields: dict[int, list[_Name]] = {}
    found_listed: dict[int, list[Field]] = {}
    for pair in pairs:
        if len(pair) == 2 and isinstance(pair[0], Field) and any(pair[0] is f for f in fields):
            if id(pair[0]) in found_fields:
                raise ChemError(f"`of` gives field {pair[0]._name} two lists")
            values = _listed(pair[1], "of", "unknowns")
            held = [one for one in values if isinstance(one, Field)]
            if held:
                found_listed[id(pair[0])] = held
            found_fields[id(pair[0])] = _members(
                [one for one in values if not isinstance(one, Field)], order
            )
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
    return {one.number: found[one.number] for one in order}, found_fields, found_listed


_NUMBERS_LIST_HOLDS_A_FIELD = "a number's list holds no field, so far"
"""Why a number is made of no field (ADR 110, 157): a number has a formula of its list, and the
words of a field made of another say "the field D" in a field's list alone."""


def _ask_fields_listed(
    listed: Mapping[int, Sequence[Field]],
    fields: Sequence[Field],
    marked: set[int],
    stated: bool,
) -> None:
    """The fields in the lists of the chosen fields (ADR 157), asked as `certificates/` reads
    them: only in a stated `same_for_all`, each once in a list, none in a polynomial's, and none a
    chosen field."""
    if not listed:
        return
    if not stated:
        raise ChemError(_FIELD_OF_A_FIELD_SHOWN)
    for chosen_field in fields:
        held = listed.get(id(chosen_field), ())
        for index, one in enumerate(held):
            if any(one is other for other in held[:index]):
                raise ChemError(f"a list holds field {one._name} twice")
        if held and id(chosen_field) in marked:
            raise ChemError("a polynomial is made of no field, so far")
    if any(one is chosen for held in listed.values() for one in held for chosen in fields):
        raise ChemError(_LISTS_A_CHOSEN_FIELD)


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
        if isinstance(value, Field):
            # A field's own list takes it apart (`_lists_of`, ADR 157); here it is a number's.
            raise ChemError(_NUMBERS_LIST_HOLDS_A_FIELD)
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
    fields_listed: Mapping[int, Sequence[Field]] | None = None,
) -> tuple[list[Shown], tuple[tuple[Unknown, Claim], ...], tuple[tuple[Unknown, Premise], ...]]:
    """Run `show` with each formula given, and take the one claim that it says, or each of the
    claims of the list that it gives (ADR 140).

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
    _now.listed_fields = {
        chosen_id: frozenset(id(one) for one in held)
        for chosen_id, held in (fields_listed or {}).items()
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
        _now.chosen_lists, _now.listed_fields = {}, {}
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
    count = _claims_said(said)
    made = list(shown_here()[before:])
    if len(made) != count or not all(isinstance(one, Shown) for one in made):
        raise ChemError(
            (
                "the function in `show` says one claim, with one word that proves, "
                if count == 1
                else "the function in `show` says one claim for each of the list that it gives, "
                "with one word that proves each, "
            )
            + f"and it said {len(made)}. A comparison that it asks, as in `if` or `max`, says one "
            "too: ask it around `same_for_all`"
        )
    inners = [one for one in made if isinstance(one, Shown)]
    for inner in inners:
        if inner.rule not in _SAME_FOR_ALL:
            raise ChemError(
                "numbers the same for all are said of what `show`, `lasts`, `happens`, `hits`, "
                "`eventually`, `settles`, `joined`, `tells`, or `goes` says, so far, and not of "
                f"'{inner.rule}'"
            )
    _ask_one_kind_of_claim(inners)
    # With several claims, a choice made while `show` ran is asked again with what moves in any
    # of them, and with nothing that one takes for true at every moment: that asks more, never
    # less, as it cannot be told which claim a choice was made for.
    moving = frozenset(name for inner in inners for name in inner.rates or ())
    throughout = list(inners[0].throughout) if len(inners) == 1 else []
    for made_then in (_now.choices or [])[chose:] if claims else ():
        kept, was_moving = _now.given[:], _now.moving
        _now.given[:] = [claim for claim in kept if not _mentions(claim.of, moving)]
        _now.given.extend(throughout)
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
    return inners, choice, field_choice


def _claims_said(said: object) -> int:
    """How many claims the `show` of `same_for_all` says: one if it gives True, as each word that
    proves does, or one for each item of a list of two or more of them (ADR 140)."""
    if said is True:
        return 1
    if not isinstance(said, list):
        raise ChemError(
            f"the function in `show` gives what the word in it gives, True, not {said!r}"
        )
    if len(said) < 2 or not all(one is True for one in said):
        raise ChemError(
            "the function in `show` gives what the word in it gives, True, or a list of two or "
            f"more of them, one for each claim, not {said!r}"
        )
    # The list is what `show` gives back, once every word in it has run and proved its claim: so
    # the claims cannot be counted before they are proved. A 33rd costs its proof, and is refused
    # here, before anything is kept or written.
    if len(said) > _MOST_CLAIMS:
        raise ChemError(_TOO_MANY_CLAIMS)
    return len(said)


def _ask_one_kind_of_claim(inners: Sequence[Shown]) -> None:
    """Several claims under one choice share the words that are said once, above them: so they
    are of one rule, and alike in `exact` and in having a motion, as `certificates/` asks."""
    first = inners[0]
    if any(
        one.rule != first.rule or one.exact != first.exact or bool(one.rates) != bool(first.rates)
        for one in inners[1:]
    ):
        raise ChemError(_ONE_KIND)


def _witness_premise(chosen: Field, witness: Unknown) -> Premise:
    """`F(y) == W(y)` at every point y, at fresh points, one for each coordinate in order."""
    points = tuple(_new_name(one.text, one.dimension) for one in chosen._coordinates)
    at = {
        axis.number: _itself(point) for axis, point in zip(chosen._coordinates, points, strict=True)
    }
    value = chosen(*(_itself(point) for point in points))
    return Premise(points, (), (Claim(value - _replaced(witness, at), "=="),), ((chosen, witness),))
