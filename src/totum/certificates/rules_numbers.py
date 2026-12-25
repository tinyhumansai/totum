"""The rules `numbers` and `partials`: claims about numbers, and about derivatives of fields.

`numbers` shows a claim from its givens by a proof gone through by `Run`. `partials` rebuilds the
residuals of derivative premises, with the chain rule and its domain, and the left inverse and
kernel identities of a matrix, whose goals are kept by their weight while the proofs are checked
against them (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence

from .atoms import Atom, _atoms_in
from .core import Claim, Json, Polynomial, Refused, _ask, _only
from .formulas import _SMOOTH, _change, _has_derivative_jet, _reachable, _wave_by_laws
from .placed import _lone_atom
from .polynomials import (
    _add,
    _ask_unknowns,
    _atom,
    _number,
    _polynomial,
    _power,
    _put_atoms,
    _times,
    _weight,
)
from .printing import _formula_in_words
from .statements import Statement
from .steps import Run
from .witnesses import _allow, _run, _shows
from .work import _keeping, _Kept


def _check_numbers(
    s: Statement, data: Json, before: Sequence[Statement], *, residuals: Json = None
) -> None:
    motion = (s.rates, s.fixed, s.start, s.throughout, s.goal)
    _ask(not any(motion), "what is said of numbers is not about a motion")
    _ask(len(data["proofs"]) == len(s.always), "each claim needs a proof")
    with _keeping() as kept:
        rank_goals: list[Polynomial] = []
        needed: set[int] = set()
        if "matrix_rank" in data:
            s.matrix_rank, rank_goals, needed = _matrix_rank_goals(
                s.atoms, data["matrix_rank"], kept
            )
        _ask(
            not rank_goals or len(rank_goals) == len(s.always), "each matrix product needs a proof"
        )
        traces = [None] * len(s.always) if residuals is None else residuals
        for i, ((kind, goal), steps, trace) in enumerate(
            zip(s.always, data["proofs"], traces, strict=True)
        ):
            run = _run(s, steps, before)
            _ask("moving" not in {step[0] for step in steps}, "nothing moves here")
            _allow(run, s.given)
            _shows(run, kind, goal)
            if trace is not None:
                s.partial_words.append(_read_residual(run, trace, kind, goal, s.given))
            elif residuals is not None:
                s.partial_words.append(f"{_formula_in_words(s.atoms, goal)} {kind} 0")

            if rank_goals:
                if i == 0:
                    _ask(needed <= run.exist, "a matrix rank operand may have no value")
                _ask(
                    kind == "==" and run.same(goal, rank_goals[i]),
                    "a proof shows another matrix product",
                )


def _check_partials(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Check the numeric proofs and independently rebuild the residuals they compare."""
    rows = data.get("residuals")
    premises = data.get("given_residuals")
    _ask(
        rows is None or (isinstance(rows, list) and len(rows) == len(s.always)),
        "a partial claim needs a residual with partial derivatives or an empty entry for each goal",
    )
    _ask(
        premises is None or (isinstance(premises, list) and len(premises) == len(s.given)),
        "each given has a residual or an empty entry",
    )
    _ask(
        any(rows or ()) or any(premises or ()),
        "a partial claim needs a residual with partial derivatives",
    )
    _check_given_residuals(s, premises, before)
    _check_numbers(s, data, before, residuals=rows)


def _check_given_residuals(s: Statement, rows: Json, before: Sequence[Statement]) -> None:
    """Rebuild a derivative premise using domain facts available before that premise."""
    for i, (kind, formula) in enumerate(s.given):
        row = rows[i] if rows is not None else None
        if row is None:
            _ask(
                not _has_derivative_jet(s.atoms, formula),
                "a field derivative premise needs a residual",
            )
            if rows is not None:
                s.given_words.append(f"{_formula_in_words(s.atoms, formula)} {kind} 0")
            continue
        _only(row, ("steps", "residual"), "a derivative premise has an unread field")
        earlier = s.given[:i]
        run = _run(s, row["steps"], before)
        _allow(run, earlier)
        s.given_words.append(
            _read_residual(run, row["residual"], kind, formula, earlier, premise=True)
        )
        # The residual equals the premise only up to what `run.same` sees as zero, such as
        # sqrt(p)^2 - p or x (1/x) - 1. An atom of the premise with no value before it would be
        # given one when the premise is taken whole, and the printed residual would not say so.
        _ask(
            _atoms_in(formula) <= run.exist,
            "a derivative premise uses what may have no value before it",
        )


def _read_residual(
    run: Run,
    rows: Json,
    kind: str,
    goal: Polynomial,
    given: Sequence[Claim],
    *,
    premise: bool = False,
) -> str:
    """Replay the arithmetic of a residual, including the chain rule and its domain."""
    _ask(isinstance(rows, list) and bool(rows), "a partial residual is a list of operations")
    known: list[tuple[Polynomial, str, int, set[int]]] = []
    expansions: dict[int, tuple[int, Polynomial, str]] = {}
    names: dict[int, str] = {}
    # Track which derivative steps a row depends on, including through arithmetic.
    plain, partial, evaluated = 0, 1, 2

    def earlier(index: Json) -> tuple[Polynomial, str, int, set[int]]:
        _ask(
            type(index) is int and 0 <= index < len(known),
            "a partial residual uses an earlier operation",
        )
        value, text, stage, domain = known[index]
        if len(text) > 180:
            names[index] = text
            text = f"[operation {index + 1}]"
        return value, text, stage, domain

    def defined(domain: Json) -> set[int]:
        _ask(
            isinstance(domain, list) and all(type(n) is int and n in run.exist for n in domain),
            "a partial residual uses what may have no value",
        )
        return set(domain)

    for row in rows:
        match row:
            case ["formula", value, domain]:
                result = run.read(value)
                domain = defined(domain)
                if premise:
                    _ask(
                        not _has_derivative_jet(run.atoms, result, *(_atom(n) for n in domain)),
                        "a field derivative in a premise must come from a partial operation",
                    )
                name, stage = _formula_in_words(run.atoms, result), plain
            case [
                ("first_order" | "first_order_from") as operation,
                source,
                domain,
                by,
                point,
                value,
                entries,
                proof,
                signs,
            ]:
                text = None
                source_domain: set[int] = set()
                if operation == "first_order_from":
                    source, text, stage, source_domain = earlier(source)
                    _ask(
                        stage == partial,
                        "a first_order source row must use partial derivatives only",
                    )
                else:
                    source = _polynomial(source, len(run.atoms))
                    _ask(
                        not _has_derivative_jet(run.atoms, source),
                        "a first_order source with a field derivative must be a "
                        "first_order_from row that follows its partial derivative",
                    )
                result, name, at_zero, expression = _read_first_order(
                    run,
                    given,
                    source,
                    domain,
                    by,
                    point,
                    value,
                    entries,
                    proof,
                    signs,
                    source_domain=source_domain,
                    source_text=text,
                )
                expansions[len(known)] = (by, at_zero, expression)
                stage, domain = evaluated, set()
            case [("first_order_sum" | "first_order_product") as op, a, b]:
                left, _, _, _ = earlier(a)
                right, _, _, _ = earlier(b)
                _ask(
                    a in expansions and b in expansions, "first_order arithmetic needs coefficients"
                )
                axis, at_left, u = expansions[a]
                other_axis, at_right, v = expansions[b]
                _ask(axis == other_axis, "first_order arithmetic needs the same axis")
                if op == "first_order_sum":
                    at_zero, result, sign = _add(at_left, at_right), _add(left, right), "+"
                else:
                    at_zero = _times(at_left, at_right)
                    result = _add(_times(at_left, right), _times(left, at_right))
                    sign = "*"

                def operand(index: int, text: str) -> str:
                    if len(text) > 180:
                        # The earlier operation already names the expansion of this operand.
                        earlier(index)
                        return f"source of [operation {index + 1}]"
                    return f"({text})"

                expression = f"{operand(a, u)} {sign} {operand(b, v)}"
                expansions[len(known)] = (axis, at_zero, expression)
                name = f"first_order({expression}, {run.atoms[axis].name})"
                stage, domain = evaluated, set()
            case ["first_order_value", index]:
                earlier(index)
                _ask(index in expansions, "first_order value needs a coefficient")
                axis, result, expression = expansions[index]
                name = f"({expression}) at {run.atoms[axis].name} = 0"
                stage, domain = evaluated, set()
            case ["partial", part, by, value, domain, root_facts]:
                source, text, source_stage, source_domain = earlier(part)
                _ask_unknowns(run.atoms, [by])
                domain = defined(domain)
                _ask(source_domain <= domain, "a partial derivative must retain its source domain")
                reach = _reachable(run.atoms, source, *(_atom(n) for n in domain))
                _ask(
                    all(run.atoms[n].kind in (*_SMOOTH, "jet") for n in reach),
                    "a partial derivative needs a smooth formula in real unknowns",
                )
                roots = sorted(n for n in reach if run.atoms[n].kind == "root")
                _ask(
                    isinstance(root_facts, list) and len(roots) == len(root_facts),
                    "a partial derivative needs every root to be strictly positive",
                )
                for root, (n, proof) in zip(roots, root_facts, strict=True):
                    sign, fact = run.fact(proof)
                    _ask(
                        type(n) is int
                        and n == root
                        and sign == ">"
                        and run.same(fact, run.atoms[root].of),
                        "a partial derivative needs every root to be strictly positive",
                    )
                needed: set[int] = set()
                rates = {by: _number(1)}
                derivative = _change(run.atoms, source, rates, needed)
                for n in sorted(source_domain - _atoms_in(source)):
                    if run.atoms[n].jet is not None:
                        _change(run.atoms, _atom(n), rates, needed)
                _ask(needed <= run.exist, "the partial derivative may have no value")
                result = run.read(value)
                _ask(run.same(result, derivative), "the partial derivative does not match")
                domain |= {n for n in needed if run.atoms[n].jet is not None}
                name = f"partial({text}, {run.atoms[by].name})"
                stage = max(partial, source_stage)
            case [("+" | "*") as op, a, b]:
                left, u, first, left_domain = earlier(a)
                right, v, second, right_domain = earlier(b)
                result = _add(left, right) if op == "+" else _times(left, right)
                domain = left_domain | right_domain
                name, stage = f"({u}) {op} ({v})", max(first, second)
            case ["neg", a]:
                value, text, stage, domain = earlier(a)
                result, name = _add({}, value, -1), f"-({text})"
            case ["^", a, power]:
                value, text, stage, domain = earlier(a)
                _ask(type(power) is int and power >= 0, "a residual power must be whole")
                result, name = _power(value, power), f"({text})^{power}"
            case _:
                raise Refused("a partial residual has an unknown operation")
        known.append((result, name, stage, domain))
    result, name, stage, _ = known[-1]
    _ask(stage != plain, "a partial residual must use a partial derivative")
    _ask(run.same(result, goal), "a partial residual does not match the comparison")
    comparison = f"{name} {kind} 0"
    if names:
        definitions = ", ".join(f"operation {n + 1} = {names[n]}" for n in sorted(names))
        comparison += f", where {definitions}"
    return comparison


def _read_first_order(
    run: Run,
    given: Sequence[Claim],
    source: Polynomial,
    domain: Json,
    by: Json,
    point: Json,
    written_result: Json,
    entries: Json,
    proof: Json,
    signs: Json,
    *,
    source_domain: set[int],
    source_text: str | None,
) -> tuple[Polynomial, str, Polynomial, str]:
    """Replay the derivative and bind its axis before checking the specialized domain."""
    atoms = run.atoms
    _ask_unknowns(atoms, [by])
    _ask(point == "0", "first_order evaluates at zero")
    axis = atoms[by]
    _ask(
        (axis.above is None or axis.above < 0)
        and (axis.below is None or axis.below > 0)
        and (axis.range is None or axis.range[0] < 0 < axis.range[1]),
        "first_order needs zero in the interior of the axis bounds",
    )
    _ask(
        isinstance(domain, list) and all(type(n) is int and 0 <= n < len(atoms) for n in domain),
        "a first_order source has invalid domain atoms",
    )
    _ask(source_domain <= set(domain), "a first_order derivative must retain its source domain")
    _ask(isinstance(signs, list), "first_order root denominator signs must be a list")
    root_signs = [(_polynomial(of, len(atoms)), fact) for of, fact in signs]
    reach = _reachable(atoms, source, *(_atom(n) for n in domain), *(of for of, _ in root_signs))
    _ask(
        all(atoms[n].kind in (*_SMOOTH, "jet") for n in reach),
        "first_order needs a smooth formula in real unknowns",
    )
    needed: set[int] = set()
    rates = {by: _number(1)}
    derivative = _change(atoms, source, rates, needed)
    for n in sorted(set(domain) - _atoms_in(source)):
        if atoms[n].jet is not None:
            _change(atoms, _atom(n), rates, needed)
    reach |= _reachable(atoms, derivative, *(_atom(n) for n in needed))
    _ask(
        all(atoms[n].kind in (*_SMOOTH, "jet") for n in reach),
        "first_order needs a smooth formula in real unknowns",
    )
    compounds = sorted(n for n in reach if atoms[n].kind not in ("unknown", "pi"))

    local = Run(atoms, run.statements).go(proof)
    _allow(local, [claim for claim in given if by not in _reachable(atoms, claim[1])])
    _ask(
        isinstance(entries, list) and len(entries) == len(compounds),
        "first_order must specialize each compound and its domain",
    )
    replacements: dict[int, Polynomial] = {by: {}}

    def sign(fact: Json, expression: Polynomial, strict: bool) -> None:
        kind, shown = local.fact(fact)
        _ask(
            (kind == ">" or (not strict and kind == ">=")) and local.same(shown, expression),
            "a first_order domain must hold at zero",
        )
        _ask(by not in _reachable(atoms, shown), "a first_order domain proof depends on its axis")

    for n, entry in zip(compounds, entries, strict=True):
        atom = atoms[n]
        size = 4 if atom.kind == "root" else 3 if atom.kind == "log" else 2
        _ask(
            isinstance(entry, list)
            and len(entry) == size
            and type(entry[0]) is int
            and entry[0] == n,
            "a first_order specialization is for the wrong atom",
        )
        value = local.read(entry[1])
        _ask(by not in _reachable(atoms, value), "a first_order value still depends on its axis")
        argument = _put_atoms(atom.of, replacements, keep=True)
        if atom.jet is not None:
            lone = _lone_atom(value)
            _ask(
                lone is not None
                and atoms[lone].name == atom.name
                and atoms[lone].jet == atom.jet
                and all(
                    local.same(actual, _put_atoms(original, replacements, keep=True))
                    for actual, original in zip(atoms[lone].members, atom.members, strict=True)
                ),
                "a first_order field application does not match at zero",
            )
        elif atom.kind == "inverse":
            _ask(
                local.same(_times(value, argument), _number(1)),
                "a first_order denominator may be zero at zero",
            )
        elif atom.kind == "root":
            sign(entry[2], argument, True)
            sign(entry[3], value, False)
            _ask(local.same(_times(value, value), argument), "a first_order root does not match")
        else:
            if atom.kind == "log":
                sign(entry[2], argument, True)
            lone = _lone_atom(value)
            same_atom = (
                lone is not None
                and atoms[lone].kind == atom.kind
                and local.same(atoms[lone].of, argument)
            )
            if atom.kind in ("sin", "cos"):
                wave = {} if local.same(argument, {}) else argument
                matches = same_atom or local.same(
                    value, _wave_by_laws(atoms, atom.kind, wave, budget=10)
                )
            else:
                folded = (
                    atom.kind == "exp" and local.same(argument, {}) and value == _number(1)
                ) or (atom.kind == "log" and local.same(argument, _number(1)) and not value)
                matches = same_atom or folded
            _ask(matches, "a first_order compound does not match at zero")
        replacements[n] = value
    for of, fact in root_signs:
        sign(fact, _put_atoms(of, replacements, keep=True), True)
    result = local.read(written_result)
    _ask(by not in _reachable(atoms, result), "a first_order result still depends on its axis")
    _ask(
        local.same(result, _put_atoms(derivative, replacements, keep=True)),
        "the first_order result does not match at zero",
    )
    at_zero = _put_atoms(source, replacements, keep=True)
    _ask(_atoms_in(at_zero) <= local.exist, "the first_order source may have no value at zero")
    run.exist.update(_atoms_in(result) | _atoms_in(at_zero))
    source_text = _formula_in_words(atoms, source) if source_text is None else source_text
    text = f"first_order({source_text}, {axis.name})"
    defined = [_formula_in_words(atoms, _atom(n)) for n in sorted(set(domain))]
    positive = [_formula_in_words(atoms, of) for of, _ in root_signs]
    obligations = [
        *(f"{part} is defined" for part in defined),
        *(f"{part} > 0" for part in positive),
    ]
    if obligations:
        text += f" (at zero: {', '.join(obligations)})"
    return result, text, at_zero, source_text


def _matrix_rank_goals(
    atoms: Sequence[Atom], data: Json, kept: _Kept
) -> tuple[tuple[list[list[Polynomial]], int], list[Polynomial], set[int]]:
    """Rebuild the left-inverse and kernel identities without doing row reduction. Each goal is
    kept in `kept` by its weight, for as long as the caller holds them."""
    _ask(
        isinstance(data, dict)
        and set(data) == {"matrix", "pivots", "left_inverse", "null_vectors"},
        "a formula rank witness has four fields",
    )
    source = data["matrix"]
    _ask(isinstance(source, list) and bool(source), "a matrix has at least one row")
    height = len(source)
    _ask(isinstance(source[0], list) and bool(source[0]), "a matrix has at least one column")
    width = len(source[0])
    needed: set[int] = set()

    def matrix(raw: Json, rows: int, columns: int) -> list[list[Polynomial]]:
        _ask(isinstance(raw, list) and len(raw) == rows, "a rank witness has the right row count")
        result = []
        for row in raw:
            _ask(
                isinstance(row, list) and len(row) == columns,
                "a rank witness has the right column count",
            )
            formulas = [_polynomial(entry, len(atoms)) for entry in row]
            needed.update(atom for formula in formulas for atom in _atoms_in(formula))
            result.append(formulas)
        return result

    pivots = data["pivots"]
    _ask(
        isinstance(pivots, list)
        and len(pivots) <= height
        and all(type(j) is int and 0 <= j < width for j in pivots)
        and len(set(pivots)) == len(pivots),
        "the pivot columns are distinct valid indices",
    )
    rank = len(pivots)
    source = matrix(source, height, width)
    left = matrix(data["left_inverse"], rank, height)
    basis = matrix(data["null_vectors"], width - rank, width)
    free = [j for j in range(width) if j not in pivots]
    _ask(
        all(
            v[column] == _number(int(i == j))
            for i, v in enumerate(basis)
            for j, column in enumerate(free)
        ),
        "the null vectors have identity coordinates and are independent",
    )

    def dot(a: list[Polynomial], b: list[Polynomial]) -> Polynomial:
        total: Polynomial = {}
        for x, y in zip(a, b, strict=True):
            total = _add(total, _times(x, y))
        return total

    goals = [
        _add(dot(row, [values[column] for values in source]), _number(-int(i == j)))
        for i, row in enumerate(left)
        for j, column in enumerate(pivots)
    ]
    for goal in goals:
        kept.add(_weight(goal))
    for v in basis:
        for row in source:
            goal = dot(row, v)
            kept.add(_weight(goal))
            goals.append(goal)
    return (source, rank), goals, needed
