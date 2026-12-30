"""Writers of the statements about numbers, and of the facts that bring their own witness.

`_write_numbers` writes a proof by sum of products, `_write_point` and `_write_witness_terms` an
exact set of numbers, `_write_cases` a proof by cases, `_write_each_n` a claim for each n, and
`_write_whether` a question, by the number of the statement that shows its side.
`_partial_residual` records the residual of a partial derivative before it disappears into
ordinary algebra. A finite-state table, a gene reaction, a network, a linear program, a finite
spectrum, and a Hopf point are checked by their own modules, so their writers pass their witness on.
"""

from collections.abc import Sequence
from typing import TYPE_CHECKING, Any

from totum.certificates.atoms import _atoms_in
from totum.certificates.formulas import _reachable
from totum.prover.core.claims import Claim
from totum.prover.core.domains import (
    _on_zero,
    _partial_domain,
    _root_checks,
    _zero_givens,
    _zero_point,
)
from totum.prover.core.fields import _differentiate
from totum.prover.core.placement import _numbers_givens, _premises_of_the_lists
from totum.prover.core.premises import _example_proofs, _examples_of
from totum.prover.core.search import _shown
from totum.prover.core.state import _Name, _names
from totum.prover.core.substitution import _one_put_in, _put_in
from totum.prover.core.unknowns import Unknown, _in_parts
from totum.prover.motion import Shown
from totum.prover.witness.motions import _rate_of
from totum.prover.witness.table import _ONE, NotWritten, Step, _alone, _data, _Table
from totum.prover.witness.writer import _defined, _one_of, _proofs, _Writer

if TYPE_CHECKING:
    from totum.prover.witness.book import Book


def _partial_residual(writer: _Writer, formula: Unknown, given: Sequence[Claim]) -> list[Step]:
    """Record one residual before its partial derivatives disappear into ordinary algebra."""
    table = writer.table
    rows: list[Step] = []
    known: dict[int, int] = {}

    def domain_atoms(one: Unknown) -> set[int]:
        domain: set[int] = set()
        for part in _partial_domain(one):
            domain |= {table.name(_names[n]) for n in part.needs}
            domain |= {table.inverse(key.base) for key in part.below}
        return domain

    def at_zero(one: Unknown, source: Unknown, axis: _Name, part: int | None) -> Step:
        by = table.name(axis)
        before, result = table.formula(source), table.formula(one)
        domain = domain_atoms(source)
        assumptions = _zero_givens(given, axis)
        zero_writer = _Writer(writer.book, table, writer.whole)
        with zero_writer.within(assumptions):
            formal = _differentiate(source, axis, formal=True)
        # The next jets live at the original arguments before specializing at zero.
        table.formula(formal)
        domain_atoms(formal)
        rates = {by: _ONE}
        derivative, needed = _rate_of(table, before, rates)
        for n in sorted(domain - _atoms_in(before)):
            if table.atoms[n].jet is not None:
                _, retained = _rate_of(table, _alone(n), rates)
                needed |= retained
        signs = [(part, table.formula(part)) for part in _root_checks(source)]
        reach = _reachable(
            table.atoms,
            before,
            derivative,
            *(_alone(n) for n in domain | needed),
            *(of for _, of in signs),
        )
        point = _zero_point(axis)

        def sign(formula: Unknown, strict: bool) -> int:
            proof = _shown(_in_parts(formula), strict, split=True)
            if proof is None:
                raise NotWritten("a first_order domain needs a proof at zero")
            return zero_writer.polynomial_proof(proof, assumptions)

        entries = []
        with zero_writer.within(assumptions):
            for n in sorted(reach):
                kind = table.atoms[n].kind
                if kind in ("unknown", "pi"):
                    continue
                original = table.made_of[n]
                if kind == "inverse":
                    base, _ = original
                    put = _put_in(base, point, True, specialize_jets=True)._inverse()
                else:
                    assert isinstance(original, _Name)
                    put = _one_put_in(original, point, True, specialize_jets=True)
                value = table.formula(put)
                zero_writer.let_exist(_atoms_in(value), assumptions)
                entry: Step = [n, _data(value)]
                if kind == "root":
                    square = _put_in(original.square, point, True, specialize_jets=True)
                    entry.extend((sign(square, True), sign(put, False)))
                if kind == "log":
                    argument = _put_in(original.log, point, True, specialize_jets=True)
                    entry.append(sign(argument, True))
                entries.append(entry)
            roots = [[_data(of), sign(_on_zero(base, axis), True)] for base, of in signs]
            zero_writer.let_exist(_atoms_in(result), assumptions)
        return [
            "first_order" if part is None else "first_order_from",
            _data(before) if part is None else part,
            sorted(domain),
            by,
            "0",
            _data(result),
            entries,
            zero_writer.steps,
            roots,
        ]

    def visit(one: Unknown) -> int:
        if id(one) in known:
            return known[id(one)]
        shape = one._construction or one.shape
        row: Step
        if not one._has_partial:
            of = table.formula(one)
            domain = domain_atoms(one)
            writer.let_exist(_atoms_in(of) | domain, given)
            row = ["formula", _data(of), sorted(domain)]
        else:
            match shape:
                case ("first_order", Unknown() as source, _Name() as axis, _, _):
                    row = at_zero(one, source, axis, visit(source) if source._has_partial else None)
                case (
                    ("first_order_sum" | "first_order_product") as op,
                    Unknown() as left,
                    Unknown() as right,
                ):
                    row = [op, visit(left), visit(right)]
                case ("first_order_value", Unknown() as coefficient):
                    row = ["first_order_value", visit(coefficient)]
                case ("partial", Unknown() as source, _Name() as axis):
                    part = visit(source)
                    by = table.name(axis)
                    before, after = table.formula(source), table.formula(one)
                    domain = domain_atoms(source)
                    derived = domain_atoms(one)
                    rates = {by: _ONE}
                    _, needed = _rate_of(table, before, rates)
                    for n in sorted(domain - _atoms_in(before)):
                        if table.atoms[n].jet is not None:
                            _, retained = _rate_of(table, _alone(n), rates)
                            needed |= retained
                    needed |= derived
                    writer.let_exist(needed | domain | _atoms_in(after), given)
                    roots = []
                    inside = _reachable(table.atoms, before, *(_alone(n) for n in domain))
                    for root in sorted(n for n in inside if table.atoms[n].kind == "root"):
                        name = table.made_of[root]
                        with writer.within(given):
                            positive = _shown(name.square, True)
                        if positive is None:
                            raise NotWritten("a partial derivative needs a strictly positive root")
                        roots.append([root, writer.polynomial_proof(positive, given)])
                    row = ["partial", part, by, _data(after), sorted(domain), roots]
                case (("+" | "*") as op, Unknown() as a, Unknown() as b):
                    row = [op, visit(a), visit(b)]
                case ("neg", Unknown() as a):
                    row = ["neg", visit(a)]
                case ("^", Unknown() as a, int() as power):
                    row = ["^", visit(a), power]
                case _:
                    raise NotWritten("the residual has no recorded arithmetic for a partial")
        index = len(rows)
        known[id(one)] = index
        rows.append(row)
        return index

    visit(formula)
    return rows


def _write_numbers(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    whole = _one_of(shown.given)
    rank = shown.matrix_rank
    needed: set[int] = set()
    record: dict[str, Any] = {}

    def matrix(rows: tuple[tuple[Unknown, ...], ...]) -> list[list[Any]]:
        written = []
        for row in rows:
            formulas = [table.formula(entry) for entry in row]
            needed.update(atom for formula in formulas for atom in _atoms_in(formula))
            written.append([_data(formula) for formula in formulas])
        return written

    if rank is not None:
        record = {
            "matrix": matrix(rank.matrix),
            "pivots": list(rank.pivots),
            "left_inverse": matrix(rank.left_inverse),
            "null_vectors": matrix(rank.null_vectors),
        }
    given_residuals: list[dict[str, list[Step]] | None] = []
    for i, premise in enumerate(shown.given if shown.rule == "numbers" else ()):
        if premise.of._has_partial:
            before = shown.given[:i]
            writer = _Writer(book, table, _one_of(before))
            trace = _partial_residual(writer, premise.of, before)
            given_residuals.append({"residual": trace, "steps": writer.steps})
        else:
            given_residuals.append(None)
    proofs, residuals = [], []
    for i, proof in enumerate(_proofs(shown)):
        writer = _Writer(book, table, whole)
        formula = proof.claim.of
        residuals.append(
            _partial_residual(writer, formula, proof.given) if formula._has_partial else None
        )
        proofs.append(writer.end(proof, needed if rank is not None and i == 0 else None))
    return {
        **({"matrix_rank": record} if rank is not None else {}),
        "proofs": proofs,
        **({"residuals": residuals} if any(row is not None for row in residuals) else {}),
        **({"given_residuals": given_residuals} if any(given_residuals) else {}),
    }


def _write_witness_terms(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the substitutions and the proofs of their obligations."""
    terms = [
        [table.name(_names[number]), _data(table.polynomial(term.top))]
        for number, term in shown.witness_terms.items()
    ]
    return {"terms": terms, **_write_numbers(book, table, shown)}


def _write_same_for_all(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """The statement inside, in the same atoms, and each number with its list. One that is shown
    has the formula of each, and the proofs that each has a value and that what is claimed of the
    numbers holds, from what is given of the lists alone (`_numbers_givens`).

    The witness of the statement inside gives the numbers no value: the second checker works each
    out from its formula there. With several claims (ADR 140), `inner` is a list of them, each
    with what one claim has beside `chosen`, all in the one table.
    """
    if shown.under_one_choice:
        bodies = [_one_claim(book, table, part) for part in shown.under_one_choice]
        _, chosen, fields = bodies[0][0]
        claims = [
            {"inner": record, **proof, **field_proof}
            for (record, _, _), proof, field_proof in bodies
        ]
        return {"inner": claims, "chosen": chosen, **({"chosen_fields": fields} if fields else {})}
    (record, chosen, fields), proof, field_proof = _one_claim(book, table, shown)
    picked: dict[str, Any] = {"chosen_fields": fields} if fields else {}
    return {"inner": record, "chosen": chosen, **proof, **picked, **field_proof}


def _one_claim(
    book: Book, table: _Table, shown: Shown
) -> tuple[tuple[dict[str, Any], list[Any], list[Any]], dict[str, Any], dict[str, Any]]:
    """One claim of `same_for_all`, written: the statement inside, with the numbers and fields
    as the file names them; the formulas and their proofs; and the witnesses and their proofs."""
    inner = shown.inner
    assert inner is not None
    if inner.everywhere:
        # Its proofs use what the statement inside takes for true at every point (ADR 121, 122).
        table.premises = inner.everywhere
    record = book.record(table, inner, tuple(claim for _, claim in shown.choice))
    about, _, _ = _numbers_givens(shown)
    of_lists = _premises_of_the_lists(shown)
    if "everywhere_defined" in record:
        # What is claimed of what is chosen has a value from what is given of the lists alone,
        # as its proofs are made from that alone (ADR 123). So has a premise of the lists, which
        # is said before what is chosen (ADR 157).
        record["everywhere_defined"] = [
            _defined(book, table, premise, about) if premise.claimed or index in of_lists else steps
            for index, (premise, steps) in enumerate(
                zip(inner.everywhere, record["everywhere_defined"], strict=True)
            )
        ]
    if of_lists:
        # And its example meets it from what is given of the lists alone (ADR 157).
        premises = [inner.everywhere[index] for index in of_lists]
        examples = _examples_of([p for p in inner.everywhere if not p.claimed])
        for index, (where, proofs) in zip(
            of_lists, _example_proofs(premises, about, examples), strict=True
        ):
            whole = _one_of([*about, *where])
            record["examples_shown"][index] = [
                {"partials": [_Writer(book, table, whole).end(one) for one in proof]}
                if isinstance(proof, list)
                else _Writer(book, table, whole).end(proof)
                for proof in proofs
            ]
    numbers = {table.name(_names[number]) for number, _ in shown.chosen}
    record["witness"] = [pair for pair in record["witness"] if pair[0] not in numbers]
    chosen = [
        [table.name(_names[number]), [table.name(_names[member]) for member in members]]
        for number, members in shown.chosen
    ]
    held = dict((id(one), others) for one, others in shown.fields_listed)
    for others in held.values():
        if any(other not in table._fields for other in others):
            raise NotWritten("a field in a list is not a field here")
    fields = [
        [
            table._fields[one],
            [
                *(table.name(_names[member]) for member in members),
                # The fields of its list, by name (ADR 157).
                *(table._fields[other] for other in held.get(id(one), ())),
            ],
            # A field said to be a polynomial (ADR 139).
            *(["polynomial"] if id(one) in shown.polynomial_fields else []),
        ]
        for one, members in shown.fields_chosen
    ]
    named = (record, chosen, fields)
    if shown.open:
        return named, {}, {}
    places = {id(claim): index for index, claim in enumerate(inner.given)}
    choice = [[_data(table.formula(formula)), places[id(claim)]] for formula, claim in shown.choice]

    def valued(formula: Unknown, given: Claim) -> list[Step]:
        """That the formula has a value, and so has each atom of the given that says it."""
        writer = _Writer(book, table, _one_of(about))
        written = table.formula(formula), table.formula(given.of)
        writer.let_exist({atom for one in written for atom in _atoms_in(one)}, about)
        return writer.steps

    # The second checker puts each formula in as it is written, where the prover may have
    # simplified it away, as in C k with C = 1/k. So each proof gives every formula a value too.
    formulas = {atom for formula, _ in shown.choice for atom in _atoms_in(table.formula(formula))}
    field_proof: dict[str, Any] = {}
    if fields:
        premises = list(inner.everywhere)
        where_at = [
            next(n for n, one in enumerate(premises) if one is premise)
            for _, premise in shown.field_choice
        ]
        field_proof = {
            "field_choice": [
                [_data(table.formula(witness)), place]
                for (witness, _), place in zip(shown.field_choice, where_at, strict=True)
            ],
            "field_claimed": [
                [
                    # A bound has a proof for each partial of the witness in its range (ADR 159).
                    {
                        "partials": [
                            _Writer(book, table, _one_of([*about, *where])).end(one, formulas)
                            for one in proof
                        ]
                    }
                    if isinstance(proof, tuple)
                    else _Writer(book, table, _one_of([*about, *where])).end(proof, formulas)
                    for proof in proofs
                ]
                for where, proofs in shown.field_proofs
            ],
        }
    proof = {
        "choice": choice,
        "defined": [valued(formula, given) for formula, given in shown.choice],
        "claimed": [
            _Writer(book, table, _one_of(about)).end(proof, formulas) for proof in _proofs(shown)
        ],
    }
    return named, proof, field_proof


def _write_point(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """A point witness is checked by evaluating its givens and goal again."""
    if shown.proofs:
        raise NotWritten(f"a point witness for `{shown.rule}` has no polynomial proof steps")
    if shown.rule == "refutes" and shown.refuted is None:
        raise NotWritten("a refutation does not name the statement it refutes")
    return {}


def _write_whether(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """A question names the statement of its side, which is written first, by its number."""
    if shown.asked is not None:
        return {"asked": _asked(book, table, shown.asked), "answer": _answer(book, table, shown)}
    if len(shown.parts) != 1 or shown.side not in ("yes", "no"):
        raise NotWritten("a question that is answered has one side, yes or no")
    return {"answer": {"side": shown.side, "statement": book.number(shown.parts[0])}}


def _asked(book: Book, table: _Table, asked: Shown) -> dict[str, Any]:
    """What a question about a motion asks: its `goes`, stated, in the question's atoms, with no
    proof and not open itself (ADR 132). Its names are the question's."""
    record = book.record(table, asked)
    del record["open"]
    return record


def _answer(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """The side of a question about a motion: an earlier `goes` for yes, and for no the point,
    the clock and the unknowns that are fresh there, in the atoms of the motion from the point,
    how each way fails, the `goes` from the point and the `lasts_for`."""
    if shown.side == "yes" and len(shown.parts) == 1:
        return {"side": "yes", "statement": book.number(shown.parts[0])}
    # Imported here: the words of motions import the prover, which imports this module.
    from totum.motions.questions import FailsAt

    failing = shown.failing
    if shown.side != "no" or len(shown.parts) != 2 or not isinstance(failing, FailsAt):
        raise NotWritten("a question about a motion answered no has a point and two sides")
    statement, lasting = (book.number(one) for one in shown.parts)
    there = book.tables[statement]

    def fresh(number: int) -> int:
        name = _names[number]
        if name.number not in there._names:
            raise NotWritten(f"the motion from the point does not speak of {name.text}")
        return there._names[name.number]

    fails = []
    for one in failing.fails:
        entry: dict[str, Any] = {"part": one.part, "form": one.form}
        if one.claim is not None:
            entry["claim"] = one.claim
        if one.moment is not None:
            entry["moment"] = one.moment
        if one.then is not None:
            entry["then"] = one.then
        if one.each:
            entry["each"] = [
                [table.name(_names[n]), _data(table.formula(of))] for n, of in one.each
            ]
        if one.deadline is not None:
            entry["deadline"] = _data(table.formula(one.deadline))
        if one.after is not None:
            entry["after"] = fresh(one.after)
        fails.append(entry)
    return {
        "side": "no",
        "point": [[table.name(_names[n]), str(value)] for n, value in failing.point],
        "clock": fresh(failing.clock),
        "fails": fails,
        "statement": statement,
        "lasting": lasting,
        **(
            {
                "sure": [
                    {"assumption": i, "part": j, "deadline": _data(table.formula(due))}
                    for i, j, due in failing.sure
                ]
            }
            if failing.sure
            else {}
        ),
    }


def _write_each_n(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """What holds for each n, how large n has to be, and which numbers change with n."""
    if shown.grows is None:
        raise NotWritten("a proof for each n does not say which number grows")
    whole = _one_of([*shown.given, *shown.each, *shown.large])
    proofs = [_Writer(book, table, whole).end(proof) for proof in _proofs(shown)]
    return {
        "proofs": proofs,
        "each": [table.claim(claim) for claim in shown.each],
        "large": [table.claim(claim) for claim in shown.large],
        "varies": sorted(table.name(_names[number]) for number in shown.varies),
        "grows": table.name(_names[shown.grows]),
    }


def _write_cases(book: Book, table: _Table, shown: Shown) -> dict[str, Any]:
    """Each side is given after the rest, so it is written as what must have a value by then."""
    if shown.on is None:
        raise NotWritten("a proof by cases does not say which comparison it is about")
    whole = _one_of(shown.given)
    proofs = [_Writer(book, table, whole).end(proof) for proof in _proofs(shown)]
    return {"on": table.claim(shown.on), "proofs": proofs}


def _write_finite_states(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the explicit graph and the claim made on it."""
    assert shown.finite_claim is not None
    graph, claim = shown.finite_claim
    return {"graph": graph, "finite_claim": claim}


def _write_gene_reaction(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the coding sequences, cited assignments and Boolean claim."""
    assert shown.gene_reaction is not None
    return {"gene_reaction": shown.gene_reaction}


def _write_production(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    assert shown.production is not None
    return {"production": shown.production}


def _write_linear_program(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the LP and its rational witness."""
    assert shown.linear_program is not None
    return {"linear_program": shown.linear_program}


def _write_finite_spectrum(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    """Write the finite spectrum or density certificate."""
    assert shown.finite_spectrum is not None
    return {"finite_spectrum": shown.finite_spectrum}


def _write_hopf(_book: Book, _table: _Table, shown: Shown) -> dict[str, Any]:
    """Write a Hopf bifurcation of a planar polynomial family."""
    assert shown.hopf is not None
    return {"hopf": shown.hopf}
