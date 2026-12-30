"""A field in `same_for_all`: its witness, the premise that says it, and what is claimed of it.

`same_for_all` may say that there is a field, made of its coordinates and its own list alone, with
which the statement inside is so (ADR 121). Its proof gives the field a witness: a polynomial in
its coordinates and its list. The statement inside takes the witness for true as a premise at
every point, `F(y) == W(y)`, and what is claimed of the field is a premise too, which is shown here
with the witness put in: a bound on partial derivatives by each partial of the witness in its range
(ADR 159). `_check_field_choice` checks the witness and its premise,
`_ask_premises_claimed` what may be claimed, and `_check_claimed_premises` the proofs of it.
Each look through the atoms for the field of a witness is charged before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Mapping, Sequence

from .atoms import Atom, _atoms_in
from .bounded_partials import _example_goals
from .bounds_shape import _bound_split, _holds_a_bound
from .claimed_values import _SAID_NOT_SHOWN, _field_through
from .core import Claim, Json, Polynomial, _ask
from .formulas import _change, _reachable, _unknowns, _unknowns_and_wholes
from .frees import _fields_named, _free, _Frees
from .polynomials import _add, _atom, _number, _polynomial, _put_atoms, _weight
from .statements import Statement
from .steps import Run
from .witnesses import _shows
from .words import _premises_split
from .work import _TERM, _keeping, _Kept, _spend

_NOT_A_POLYNOMIAL = (
    "a witness of a field that is said to be a polynomial is one in its coordinates and its list, "
    "with fractions for its coefficients: not a whole power of a number, as 2 ** -N, a division, "
    "a root, or another function"
)
"""Why a witness of a field that `same_for_all` says is a polynomial is refused (ADR 139). The
prover checks the same rule on its own names, before it writes a file, with these words."""


def _chosen_in_where(name: str) -> str:
    """Why the `where` of a claimed premise that names a chosen number or field is refused (ADR
    162). The prover checks the same rule on its own names, before it writes a file, with these
    words."""
    return (
        f"the `where` of what is claimed at every point names {name}, which is chosen: a choice "
        "could leave no point there, and the claim would say nothing. Name in `where` its points "
        "and what the lists hold alone"
    )


def _jet_of(atoms: Sequence[Atom], name: str) -> tuple[tuple[int, ...], int | None]:
    """The coordinates of a field, as atoms, and its order (None: every order, ADR 160)."""
    jet = next(one.jet for one in atoms if one.jet is not None and one.name == name)
    return tuple(axis for axis, _ in jet.coordinates), jet.order


def _check_field_choice(s: Statement, data: Json) -> dict[str, Polynomial]:
    """The witness of each field, and the premise of the statement inside that says it.

    - The witness is a polynomial in the field's coordinates and in the unknowns and whole numbers
      of its list, with exact numbers, and with whole powers of exact numbers above zero, as
      `2 ** -N` (`_ask_power_of_exact`, ADR 123). No root, division, jet or other atom, even of
      the list alone. So for each value of the list it is a polynomial in the coordinates with
      exact coefficients: it has a value, with every derivative, at every point, and is a field
      defined at every point, of every order.
    - Its premise is at the place that the proof names, which no other field names. It is at
      distinct points, which `_check_premises` asks to be in no other part of the statement, one
      for each coordinate, in order; it holds everywhere, as `where` is empty; and it says one
      thing: the field at those points, as the jet with no derivative, less the witness with
      those points put in for the coordinates, is 0 (or the same with the sign turned).
    - The example of the field, which `_check_premises` checks every premise against, is the
      witness itself.

    Gives the witness of each field, by its name, and notes the places of their premises.
    """
    inner = s.inner
    assert inner is not None
    atoms = inner.atoms
    choice = data.get("field_choice")
    _ask(
        isinstance(choice, list) and len(choice) == len(s.fields_chosen),
        "each field needs one witness",
    )
    witnesses: dict[str, Polynomial] = {}
    for (name, members), pair in zip(s.fields_chosen.items(), choice, strict=True):
        _ask(
            isinstance(pair, list) and len(pair) == 2,
            "a witness of a field names the premise that says it",
        )
        of, index = pair
        witness = _polynomial(of, len(atoms))
        axes, _ = _jet_of(atoms, name)
        _ask(
            all(atoms[atom].kind in ("unknown", "whole", "exp") for atom in _atoms_in(witness)),
            "a witness of a field is a polynomial in its coordinates and its list alone, so far: "
            "not a division, a root, a field, or another function",
        )
        # A field said to be a polynomial has its coordinates and list alone, as plain unknowns
        # and whole numbers, with exact coefficients: so it is one with fractions for them, as its
        # words say. This is an allow list, and stays one when other witnesses are taken.
        _ask(
            name not in s.polynomials
            or all(atoms[atom].kind in ("unknown", "whole") for atom in _atoms_in(witness)),
            _NOT_A_POLYNOMIAL,
        )
        for atom in _atoms_in(witness):
            if atoms[atom].kind == "exp":
                _ask_power_of_exact(atoms, atoms[atom].of, members)
        _ask(
            _unknowns_and_wholes(atoms, witness) <= {*axes, *members},
            "a witness of a field names something that is neither its coordinates nor in its list",
        )
        _ask(
            type(index) is int
            and 0 <= index < len(inner.everywhere)
            and index not in s.field_witnessed,
            "a witness of a field names no premise of its own",
        )
        premise = inner.everywhere[index]
        _ask(
            not premise.where and len(premise.claims) == 1 and len(premise.at) == len(axes),
            "the premise of a witness holds at every point, and says one thing, at a point for "
            "each coordinate",
        )
        [(kind, said)] = premise.claims
        _spend(_TERM * len(atoms))
        field = next(
            (
                n
                for n, one in enumerate(atoms)
                if one.jet is not None
                and one.name == name
                and not any(one.jet.index)
                and one.members == tuple(_atom(point) for point in premise.at)
            ),
            None,
        )
        _ask(field is not None, "the premise of a witness is not about the field at its points")
        assert field is not None
        at = dict(zip(axes, (_atom(point) for point in premise.at), strict=True))
        gap = _add(_atom(field), _put_atoms(witness, at, keep=True), -1)
        _ask(
            kind == "==" and (_add(said, gap, -1) == {} or _add(said, gap) == {}),
            "the premise of a witness is not the field less its witness",
        )
        _ask(
            _add(inner.examples.get(name, {}), witness, -1) == {} and name in inner.examples,
            "the example of a field that is chosen is its witness",
        )
        witnesses[name] = witness
        s.field_witnessed.append(index)
    return witnesses


def _ask_power_of_exact(atoms: Sequence[Atom], power: Polynomial, members: Sequence[int]) -> None:
    """e to this power, in a witness, is a product of exact numbers above zero, each to a power
    that is a whole number for each value of the whole numbers of the list (ADR 123).

    The power is a sum of terms `M log(b)`: each log is of an exact number b above zero, with no
    atom in it, to the first power, and each M is a polynomial with whole coefficients in whole
    numbers of the list alone. So `2 ** -N` and `3 ** (2 N + 1)` are taken. For each value of
    the list e to it is then a fraction, and the witness a polynomial in its coordinates with
    exact coefficients, as ADR 121 asks of a field made of its list. Refused: a term with no log,
    as `exp(1 + N log(2))`, which is e times 2^N; a fraction of a whole number, as `N/2 log(2)`,
    which is a root; a log squared; e to a power inside; and a log of an unknown, which has no
    value where it is zero or below.
    """
    wholes = {member for member in members if atoms[member].kind == "whole"}
    for monomial, number in power.items():
        logs = [(atom, count) for atom, count in monomial if atoms[atom].kind == "log"]
        _ask(
            len(logs) == 1
            and logs[0][1] == 1
            and not _atoms_in(atoms[logs[0][0]].of)
            and atoms[logs[0][0]].of.get((), 0) > 0
            and number.denominator == 1
            and all(atom in wholes for atom, _ in monomial if atom != logs[0][0]),
            "a power in a witness of a field is of exact numbers above zero, to whole powers made "
            "of whole numbers of its list, as 2 ** -N, so far",
        )


def _ask_premises_claimed(s: Statement, frees: _Frees) -> None:
    """What may be claimed at every point of what is chosen, and what may be taken for true.

    A premise that names a chosen field or number is claimed. It names no other field, and no
    unknown but its own points, the numbers it names, and what the lists of the fields and the
    numbers that it names hold: then it says something of them alone, and is shown with the
    witnesses and formulas put in. One that names a chosen field or number and something else
    would be a hypothesis about them, and is not taken, so far. Its `where` names no chosen number
    or field: it is taken for true of the points, and a choice could leave it none (ADR 162).
    A chosen number is a plain factor of it, as of what is claimed of the numbers (ADR 110, ADR
    123): its formula is put in at the top only, so one inside e to a power would be left out.

    A field of the lists of the chosen fields it names (ADR 157) is one of what they are made of:
    the premise may name it, as it names their unknowns.

    A number that a motion defines in it (ADR 156) reads no field through its motion, at any
    depth (`_field_through`), but those of the lists of the chosen fields it names (ADR 157): any
    other field's line prints after the line of what is chosen, so the words would say that what
    is chosen is the same for every such field. And it is in a stated
    `same_for_all` alone: in a shown one it is refused, as no step gives it a value at a witness.
    Both are asked only of a premise that holds one.
    """
    inner = s.inner
    assert inner is not None
    atoms = inner.atoms
    claimed, _ = _premises_split(s, frees)
    bounded = any(atom.bound is not None for atom in atoms)
    if bounded:
        # The pass that found it, charged only where there is one, so a program without a bound
        # spends what it spent before W5-J (ADR 129, review n1).
        _spend(_TERM * len(atoms))
    for index in claimed:
        premise = inner.everywhere[index]
        formulas = [of for _, of in (*premise.where, *premise.claims)]
        # A bound on partial derivatives may be claimed (ADR 159): one whose template holds a
        # chosen field is claimed, as `_premises_split` sees inside the template, and the rules
        # below ask its template's jets, its members and B as every part of the premise. It is
        # shown from the witness by each of its partials (`_check_claimed_premises`).
        fields = _fields_named(atoms, *formulas, fields=frees.fields)
        named = _free(atoms, *formulas, frees=frees)
        numbers = named & s.chosen.keys()
        allowed = {*premise.at, *numbers}
        allowed |= {member for number in numbers for member in s.chosen[number]}
        allowed |= {
            member for name in fields & s.fields_chosen.keys() for member in s.fields_chosen[name]
        }
        # And the fields that the lists of the chosen fields it names hold (ADR 157), as their
        # unknowns: those fields are bound before what is chosen, which is made of them.
        through = {one for name in fields & s.fields_listed.keys() for one in s.fields_listed[name]}
        _ask(
            fields <= s.fields_chosen.keys() | through and named <= allowed,
            "a premise at every point names what is chosen and what is not in its list: what is "
            "claimed of a field or a number names its list alone, and a premise about them and "
            "another thing is not taken yet",
        )
        # Its `where` is taken for true of the points, and names its points and the lists alone:
        # with a chosen number or field there, a choice could leave no point, as C = -1 does
        # for `C - y**2 > 0`, and the claim would hold of anything (ADR 162). Asked only where
        # there is a `where`, so a premise without one spends what it did before.
        if premise.where:
            where = [of for _, of in premise.where]
            chosen = sorted(_free(atoms, *where, frees=frees) & s.chosen.keys())
            chosen_fields = sorted(
                _fields_named(atoms, *where, fields=frees.fields) & s.fields_chosen.keys()
            )
            names = [atoms[number].name for number in chosen] + chosen_fields
            _ask(not names, _chosen_in_where(names[0]) if names else "")
        # A number is put in for by its formula at the top only (`_check_claimed_premises`), as
        # ADR 110 asks of what is claimed of numbers. So none is inside another atom, such as
        # `exp(2 N log(C))`; a jet of a chosen field is put in for, and what it reaches is asked.
        reached = _reachable(atoms, *formulas)
        _ask(
            all(
                atoms[atom].kind in ("unknown", "whole")
                or atoms[atom].jet is not None
                or not _unknowns(atoms, _atom(atom)) & s.chosen.keys()
                for atom in reached
            ),
            "what is claimed of the numbers has one inside a root, a division, or another atom, "
            "so far: write each as a plain factor",
        )
        numbers_defined = [atom for atom in sorted(reached) if atoms[atom].follow is not None]
        if numbers_defined:
            why = _field_through(atoms, inner.follows, numbers_defined, through)
            _ask(why is None, why or "")
            _ask(bool(inner.open), _SAID_NOT_SHOWN)


def _witness_values(
    atoms: Sequence[Atom], witnesses: Mapping[str, Polynomial], kept: _Kept
) -> dict[int, Polynomial]:
    """Each jet of a chosen field, as its witness differentiated by each coordinate as often as its
    count, at the arguments of the jet. An argument may have a jet in it, which is worked out
    before, as an atom comes after what it is made of. Other jets stay as they are. Each is kept in
    `kept` by its weight, for as long as the caller holds them."""
    values: dict[int, Polynomial] = {}
    for number, one in enumerate(atoms):
        jet = one.jet
        if jet is None or one.name not in witnesses:
            continue
        found = witnesses[one.name]
        for (axis, _), count in zip(jet.coordinates, jet.index, strict=True):
            for _ in range(count):
                found = _change(atoms, found, {axis: _number(1)}, set())
        arguments = {
            axis: _put_atoms(argument, values, keep=True)
            for (axis, _), argument in zip(jet.coordinates, one.members, strict=True)
        }
        values[number] = _put_atoms(found, arguments, keep=True)
        kept.add(_weight(values[number]))
    return values


def _check_claimed_premises(
    s: Statement,
    data: Json,
    witnesses: Mapping[str, Polynomial],
    formulas: Mapping[int, Polynomial],
    prove: Callable[[Json, Sequence[Claim]], Run],
    frees: _Frees,
) -> None:
    """Each claim of each claimed premise, with the witnesses and the formulas put in, is shown at
    its points, which may be any numbers, from its `where` (with them put in too) and what is given
    of the lists alone: `field_claimed` has a proof of each, premise by premise, in order. A bound
    on partial derivatives has a proof of each of its goals (`_bound_goals`, ADR 159).

    `prove` runs a proof that may take for true what is given of the lists, their bounds, and the
    claims that it is handed, and nothing else: no other premise, nor what is taken for true of
    the motion. So the field that is the witness has each claimed property for every value of the
    lists that meets what is given of them, as the words say.
    """
    inner = s.inner
    assert inner is not None
    with _keeping() as kept:
        values = _witness_values(inner.atoms, witnesses, kept)

        def put(of: Polynomial) -> Polynomial:
            # The jets first: then all that is left is a polynomial in unknowns, in which a number's
            # formula is put in for it as a plain factor.
            return _put_atoms(_put_atoms(of, values, keep=True), dict(formulas), keep=True)

        claimed, _ = _premises_split(s, frees)
        proofs = data.get("field_claimed")
        _ask(
            isinstance(proofs, list) and len(proofs) == len(claimed),
            "each premise that is claimed of a field needs its proofs",
        )
        for index, shown in zip(claimed, proofs, strict=True):
            premise = inner.everywhere[index]
            _ask(
                isinstance(shown, list) and len(shown) == len(premise.claims),
                "each claim of a premise that is claimed of a field needs a proof",
            )
            where = [(kind, put(of)) for kind, of in premise.where]
            for (kind, of), steps in zip(premise.claims, shown, strict=True):
                if _holds_a_bound(inner.atoms, of):
                    # The look for the bound, a pass over the claim, is charged where it finds one:
                    # so a program with no bound claimed of a chosen field spends what it did
                    # before (ADR 129, 159). It is linear in the claim, which `put` charges too.
                    _spend(_TERM * len(of))
                    met = _bound_goals(inner.atoms, of, steps, witnesses, values, formulas)
                else:
                    met = [(kind, put(of), steps)]
                for goal_kind, goal, one in met:
                    _ask(isinstance(one, list), "a proof is a list of steps")
                    _shows(prove(one, where), goal_kind, goal)


_CLAIMED_SHAPE = (
    "a bound that is claimed of a chosen field needs a proof for each partial derivative of its "
    "witness in its range"
)

_CLAIMED_COUNT = (
    "each partial derivative of the witness in the range of a bound that is claimed needs its "
    "proof, and B one more past the witness's degree"
)

_CLAIMED_POWER = (
    "a bound claimed of a chosen field whose witness has a power of a number is not shown yet"
)
"""A witness with `2 ** -N` (ADR 123) in the template of a claimed bound: its powers would be
constants of the goals, which `_example_goals` takes only of examples, which have none (ADR 159).
The prover refuses it in these words too."""


def _bound_goals(
    atoms: Sequence[Atom],
    of: Polynomial,
    steps: Json,
    witnesses: Mapping[str, Polynomial],
    values: Mapping[int, Polynomial],
    formulas: Mapping[int, Polynomial],
) -> list[tuple[str, Polynomial, Json]]:
    """What a claim `B - P >= 0` of a claimed premise is shown by (ADR 159), each goal with its
    proof: the goals that an example of a premise has to meet of it (`_example_goals`), with the
    witnesses in the place of the examples, then the formulas of the numbers put in at the top.

    A witness is a polynomial in its coordinates and its list, so each formula of the template,
    with the witnesses put in, is one in the slots: its partials past its degree are 0, and the
    goals up to it, and `B >= 0` past it, are the claim at the point, as for an example. The proof
    of each is `{"partials": [...]}`, one for each goal in order, asked before the goals are listed;
    the count of the goals is spent by `_example_goals` before any is."""
    _ask(
        isinstance(steps, dict)
        and set(steps) == {"partials"}
        and isinstance(steps["partials"], list),
        _CLAIMED_SHAPE,
    )
    split = _bound_split(atoms, of)
    assert split is not None
    bound = atoms[split[0]].bound
    assert bound is not None
    # Each look at a witness's atoms is charged by `_atoms_in`.
    powered = {
        name
        for name, witness in witnesses.items()
        if any(atoms[atom].kind == "exp" for atom in _atoms_in(witness))
    }
    _ask(
        not any(
            atoms[atom].jet is not None and atoms[atom].name in powered
            for atom in _reachable(atoms, *bound.formulas)
        ),
        _CLAIMED_POWER,
    )
    goals = [
        _put_atoms(goal, dict(formulas), keep=True)
        for goal in _example_goals(atoms, of, dict(values))
    ]
    _ask(len(steps["partials"]) == len(goals), _CLAIMED_COUNT)
    return [(">=", goal, one) for goal, one in zip(goals, steps["partials"], strict=True)]
