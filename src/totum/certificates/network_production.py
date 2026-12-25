"""The rule `network_production`: what a metabolic network produces, and what a knockout loses.

Rebuilds the stoichiometry and the exchange bounds from the file, checks each linear program
(the intact one and the knockout) with its witness or Farkas ray, and writes the words that say
what was shown. The program has to have one row for each bound, which the file writes as its rows:
so their count is asked before any is rebuilt, as each has a number for every reaction and
exchange, and a few kilobytes of reactions would make millions of them (ADR 127). Each product and
sum of two numbers is charged to the current budget before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction
from itertools import pairwise

from .core import Json, _ask, _read_number
from .linear_programs import _check_linear_program_certificate
from .names import _quoted
from .printing import _number_text
from .rational import _dot
from .statements import Statement
from .work import _add_numbers


def _check_production_statement(s: Statement, data: Json, _before: Sequence[Statement]) -> None:
    _ask(
        not any(
            (s.atoms, s.given, s.start, s.throughout, s.goal, s.always, s.rates, s.fixed, s.endings)
        ),
        "a production claim uses its listed model alone",
    )
    s.explicit_words = _production_words(data["production"])


def _production_number(value: Json) -> Fraction:
    return _read_number(value, "a production certificate number must be an exact rational string")


def _production_names(data: Json) -> list[str]:
    _ask(
        isinstance(data, list)
        and all(type(name) is str and name.strip() for name in data)
        and data == sorted(set(data)),
        "production species names must be distinct and in order",
    )
    for name in data:
        _quoted(name, "name of a species")
    return list(data)


def _essentiality_words(data: Json) -> list[str]:
    _ask(
        set(data) == {"kind", "gene", "genes", "rules", "intact", "knockout"},
        "wrong fields in essentiality certificate",
    )
    gene, rules, intact, knockout = (data[key] for key in ("gene", "rules", "intact", "knockout"))
    _ask(
        type(gene) is str and bool(gene.strip()) and isinstance(rules, list),
        "invalid knockout gene or rules",
    )
    _ask(
        isinstance(intact, dict) and intact.get("kind") == "flux_bound",
        "essentiality needs an intact optimum",
    )
    _ask(
        isinstance(knockout, dict)
        and knockout.get("kind") in ("flux_bound", "flux_infeasible", "flux_forced"),
        "essentiality needs a knockout optimum, a Farkas ray, or a forced reaction",
    )
    genes = _production_names(data["genes"])
    _ask(gene in genes, "the knockout gene must be present")
    premises = _production_words(intact)
    if knockout["kind"] != "flux_forced":
        # Its words are discarded because every one of them is derived again from the checked
        # fields below: the knockout's matrix, bounds, and objective must be exactly the intact
        # ones minus the deleted reactions, and only the intact words state the premises. This
        # call only replays the LP witness, so a knockout with a false optimum or Farkas ray is
        # refused.
        _production_words(knockout)
    width = len(intact["matrix"][0])
    seen: set[int] = set()
    gene_set = set(genes)
    descriptions = []
    deleted = set()
    for entry in rules:
        _ask(
            isinstance(entry, list) and len(entry) == 2,
            "each rule needs a reaction and alternatives",
        )
        index, alternatives = entry
        _ask(
            type(index) is int and 0 <= index < width and index not in seen,
            "each rule must name a distinct ordinary reaction",
        )
        _ask(
            not seen or index > max(seen),
            "rules must be listed in increasing order of reaction",
        )
        seen.add(index)
        _ask(
            isinstance(alternatives, list)
            and bool(alternatives)
            and all(
                isinstance(part, list)
                and bool(part)
                and all(type(name) is str and name in gene_set for name in part)
                for part in alternatives
            ),
            "each rule needs nonempty alternatives of gene names",
        )
        _ask(
            alternatives == sorted(alternatives)
            and all(a != b for a, b in pairwise(alternatives))
            and all(part == sorted(set(part)) for part in alternatives),
            "the alternatives of a rule must be sorted, without repeats",
        )
        choices = " or ".join("(" + " and ".join(map(repr, part)) + ")" for part in alternatives)
        descriptions.append(f"reaction {index + 1} requires {choices}")
        if all(gene in part for part in alternatives):
            deleted.add(index)
    kept = [index for index in range(width) if index not in deleted]
    # A knockout sets each deleted flux to zero, so a deleted reaction that must run at a positive
    # minimum leaves no steady state. Dropping its column would also drop that minimum, so such a
    # knockout is lethal for this reason alone and no other witness may claim otherwise.
    forced = [
        index
        for index in sorted(deleted)
        if intact["reaction_bounds"][index][0] is not None
        and _production_number(intact["reaction_bounds"][index][0]) > 0
    ]
    if forced:
        _ask(
            knockout["kind"] == "flux_forced",
            "a deleted reaction must not have a positive lower bound unless the knockout is "
            "stated as forced",
        )
    value = _production_value(intact["program"])
    _ask(value > 0, "the intact objective must be positive")
    if knockout["kind"] == "flux_forced":
        _ask(
            set(knockout) == {"kind", "reaction"}
            and bool(forced)
            and type(knockout["reaction"]) is int
            and knockout["reaction"] == forced[0],
            "a forced knockout names the first deleted reaction with a positive lower bound",
        )
        lower = _production_number(intact["reaction_bounds"][forced[0]][0])
        outcome = (
            f"the knockout has no steady state because reaction {forced[0] + 1} is deleted "
            f"but must carry at least {_number_text(lower)} {intact['unit']}"
        )
    else:
        outcome = _knockout_outcome(intact, knockout, kept)
    removed = ", ".join(str(i + 1) for i in sorted(deleted)) or "none"
    return [
        *premises,
        "present genes: " + ", ".join(map(repr, genes)),
        *descriptions,
        f"deleting {gene!r} removes ordinary reactions: {removed}",
        f"for deletion of {gene!r} in medium {intact['medium']!r}, the intact objective "
        f"attains {_number_text(value)} {intact['unit']} and {outcome}",
    ]


def _knockout_outcome(intact: Json, knockout: Json, kept: list[int]) -> str:
    """Check a knockout's LP against the intact one without the deleted columns."""
    _ask(
        all(knockout[key] == intact[key] for key in ("medium", "exchanges", "species", "unit"))
        and knockout["matrix"] == [[row[i] for i in kept] for row in intact["matrix"]]
        and knockout["reaction_bounds"] == [intact["reaction_bounds"][i] for i in kept],
        "the knockout must remove exactly the disabled reaction columns and bounds",
    )
    indices = {old: new for new, old in enumerate(kept)}
    if knockout["kind"] == "flux_infeasible":
        return "the knockout has no steady state by a Farkas ray"
    expected = [
        [indices[key] if type(key) is int else key, coefficient]
        for key, coefficient in intact["formula"]
        if type(key) is str or key in indices
    ]
    _ask(knockout["formula"] == expected, "the knockout must retain the intact objective")
    remaining = _production_value(knockout["program"])
    _ask(remaining >= 0, "the knockout objective must be nonnegative")
    return f"the knockout objective attains {_number_text(remaining)} {intact['unit']}"


def _production_value(program: Json) -> Fraction:
    return _dot(
        (_production_number(c), _production_number(v))
        for c, v in zip(program["objective"], program["primal"], strict=True)
    )


def _network_words(
    names: list[str], matrix: list[list[int]], limits: list[str] | None = None
) -> list[str]:
    """The species, and each reaction as its column of the matrix: what it uses up -> what it
    makes. For a bounded claim, `limits` says how fast each reaction may run."""

    def side(column: Sequence[int], sign: int) -> str:
        parts = [
            ("" if abs(n) == 1 else f"{abs(n)} ") + repr(name)
            for name, n in zip(names, column, strict=True)
            if n * sign > 0
        ]
        return " + ".join(parts) or "nothing"

    words = [f"species: {', '.join(map(repr, names))}"]
    for i, column in enumerate(zip(*matrix, strict=True)):
        limit = "" if limits is None else f", {limits[i]}"
        words.append(f"reaction {i + 1}: {side(column, -1)} -> {side(column, 1)}{limit}")
    return words


def _production_words(data: Json) -> list[str]:
    """Check the witness and generate the conclusion from the replayed fields."""
    _ask(isinstance(data, dict), "a production certificate is an object")
    kind = data.get("kind")
    if kind == "essentiality":
        return _essentiality_words(data)
    _ask(
        kind
        in ("conservation", "weak_flux", "optimum", "infeasible", "flux_bound", "flux_infeasible"),
        "unknown production certificate form",
    )
    structural = kind in ("conservation", "weak_flux")
    _ask(
        set(data)
        == {"kind", "species", "matrix"}
        | (
            {"formula"}
            if kind == "flux_bound"
            else set()
            if kind == "flux_infeasible"
            else {"target"}
        )
        | (
            {"nutrients", "witness"}
            if structural
            else {"medium", "unit", "reaction_bounds", "exchanges", "rows", "program"}
        ),
        "wrong fields in production certificate",
    )
    names = _production_names(data["species"])
    target: str | None = data.get("target")
    _ask(
        kind in ("flux_bound", "flux_infeasible") or (type(target) is str and target in names),
        "the production target must be a listed species",
    )
    matrix = data["matrix"]
    _ask(
        bool(names)
        and isinstance(matrix, list)
        and len(matrix) == len(names)
        and all(isinstance(row, list) and all(type(x) is int for x in row) for row in matrix)
        and all(len(row) == len(matrix[0]) for row in matrix),
        "the internal stoichiometric matrix must have an integer row per species",
    )
    if structural:
        assert target is not None
        return _weak_production_words(data, names, matrix, target)
    return _bounded_production_words(data, names, matrix, target)


def _weak_production_words(
    data: Json, names: list[str], matrix: list[list[int]], target: str
) -> list[str]:
    nutrients = _production_names(data["nutrients"])
    _ask(set(nutrients) <= set(names), "nutrients must be listed species")
    witness = data["witness"]
    _ask(isinstance(witness, list), "a production witness must be a list")
    values = [_production_number(x) for x in witness]
    target_row = names.index(target)
    width = len(matrix[0])
    supplies = ", ".join(map(repr, nutrients)) or "no nutrients"
    if data["kind"] == "conservation":
        _ask(len(values) == len(names), "give one conservation weight per species")
        _ask(
            all(value >= 0 for value in values)
            and values[target_row] > 0
            and all(values[names.index(name)] == 0 for name in nutrients),
            "conservation weights must be nonnegative, positive at the target, "
            "and zero at nutrients",
        )
        _ask(
            all(
                _dot((value, coefficient) for value, coefficient in zip(values, col, strict=True))
                == 0
                for col in zip(*matrix, strict=True)
            ),
            "a conservation weight combination changes in a reaction",
        )
        pool = ", ".join(repr(name) for name, value in zip(names, values, strict=True) if value)
        return [
            *_network_words(names, matrix),
            f"{target!r} is not weakly producible from {supplies} by conservation of "
            f"a weighted pool of {pool}",
        ]
    _ask(len(values) == width + len(nutrients), "give a flux per reaction and nutrient")
    intake = dict(zip(nutrients, values[width:], strict=True))
    _ask(all(value >= 0 for value in intake.values()), "a nutrient input is negative")
    for name, row in zip(names, matrix, strict=True):
        net = _add_numbers(
            _dot((x, v) for x, v in zip(row, values[:width], strict=True)),
            intake.get(name, 0),
        )
        _ask(net >= int(name == target), "the weak flux fails the net production requirements")
    return [
        *_network_words(names, matrix),
        f"{target!r} is weakly producible from {supplies} by a reversible flux witness",
    ]


def _bounded_production_words(
    data: Json, names: list[str], matrix: list[list[int]], target: str | None
) -> list[str]:
    medium, unit = data["medium"], data["unit"]
    _ask(type(medium) is str and bool(medium.strip()), "give the medium a name")
    _quoted(medium, "name of the medium")
    _ask(unit in ("mol/s", "mol/kg/s"), "give the flux unit")
    exchanges = data["exchanges"]
    _ask(
        isinstance(exchanges, list)
        and all(isinstance(item, list) and len(item) == 3 for item in exchanges),
        "each exchange gives a species and two limits",
    )
    boundary = _production_names([item[0] for item in exchanges])
    _ask(set(boundary) <= set(names), "exchanges must name listed species")
    outside = {name: (_production_number(lo), _production_number(hi)) for name, lo, hi in exchanges}
    _ask(
        all(lo >= 0 and hi >= 0 for lo, hi in outside.values()),
        "exchange magnitudes are nonnegative",
    )
    if target is not None:
        boundary = sorted(set(boundary) | {target})
    reactions = len(matrix[0])
    width = reactions + 2 * len(boundary)
    program = data["program"]
    costs, constraints, variables, value = _check_linear_program_certificate(program)
    kind = {"flux_bound": "optimum", "flux_infeasible": "infeasible"}.get(
        data["kind"], data["kind"]
    )
    _ask(program["kind"] == kind and variables == width, "the LP form or width differs")

    def unit_row(index: int, sign: int = 1) -> tuple[Fraction, ...]:
        return tuple(Fraction(sign if i == index else 0) for i in range(width))

    limits = data["reaction_bounds"]
    _ask(
        isinstance(limits, list)
        and len(limits) == reactions
        and all(isinstance(pair, list) and len(pair) == 2 for pair in limits),
        "give two bound entries per reaction",
    )
    read: list[tuple[Fraction, Fraction | None]] = []
    for lower, upper in limits:
        lo = Fraction(0) if lower is None else _production_number(lower)
        hi = None if upper is None else _production_number(upper)
        _ask(
            lo >= 0 and (hi is None or hi >= lo),
            "ordinary flux bounds must be ordered and nonnegative",
        )
        read.append((lo, hi))
    # Two rows for each species, one for each bound that a reaction has, and one or two for each
    # exchange: the program's rows have to be these, so any other count is refused here, with the
    # words that the comparison below would give, before a row is made.
    count = 2 * len(names) + sum(lower is not None for lower, _ in limits)
    count += sum(hi is not None for _, hi in read)
    count += len(boundary) + sum(name in outside for name in boundary)
    _ask(len(constraints) == count, _ROWS_DIFFER)
    expected: list[tuple[tuple[Fraction, ...], Fraction]] = []
    provenance: list[list[str | int]] = []
    for name, internal in zip(names, matrix, strict=True):
        row = tuple(map(Fraction, internal)) + tuple(
            x for item in boundary for x in (-Fraction(item == name), Fraction(item == name))
        )
        expected.extend([(row, Fraction(0)), (tuple(-x for x in row), Fraction(0))])
        provenance.extend([["balance+", name], ["balance-", name]])
    required: dict[int, str] = {}
    runs: list[str] = []
    for i, ((lower, _), (lo, hi)) in enumerate(zip(limits, read, strict=True)):
        bounds = [f"at least {_number_text(lo)} {unit}"] if lower is not None else []
        bounds += [f"at most {_number_text(hi)} {unit}"] if hi is not None else []
        runs.append(" ".join(["runs forward", *bounds[:1], *(f"and {b}" for b in bounds[1:])]))
        if lower is not None:
            if lo > 0:
                required[len(expected)] = (
                    f"reaction {i + 1} requires at least {_number_text(lo)} {unit}"
                )
            expected.append((unit_row(i, -1), -lo))
            provenance.append(["lower", i])
        if hi is not None:
            expected.append((unit_row(i), hi))
            provenance.append(["upper", i])
    exchanged: list[str] = []
    for i, name in enumerate(boundary):
        index = reactions + 2 * i
        if name in outside:
            uptake, secretion = outside[name]
            expected.append((unit_row(index), secretion))
            provenance.append(["secretion", name])
            given_off = f"at most {_number_text(secretion)} {unit}"
        else:
            uptake = Fraction(0)
            given_off = "without limit"
        expected.append((unit_row(index + 1), uptake))
        provenance.append(["uptake", name])
        exchanged.append(
            f"in medium {medium!r}, {name!r} is taken up at most {_number_text(uptake)} {unit} "
            f"and given off {given_off}"
        )
    premises = [
        *_network_words(names, matrix, runs),
        *(exchanged or [f"in medium {medium!r}, nothing is exchanged"]),
    ]
    _ask(
        isinstance(data["rows"], list)
        and all(
            isinstance(row, list) and len(row) == 2 and type(row[1]) in (str, int)
            for row in data["rows"]
        )
        and data["rows"] == provenance
        and constraints == expected,
        _ROWS_DIFFER,
    )
    if data["kind"] == "flux_infeasible":
        return [*premises, f"a Farkas ray rules out steady state in medium {medium!r}"]
    if target is None:
        return [
            *premises,
            *_flux_bound_words(data["formula"], reactions, boundary, costs, value, medium, unit),
        ]
    if value is None:
        used = [
            reason for i, reason in required.items() if _production_number(program["ray"][i]) > 0
        ]
        _ask(bool(used), "a Farkas proof must use a positive reaction lower bound")
        return [
            *premises,
            f"for {target!r} in medium {medium!r}, a Farkas ray rules out steady state "
            f"under the declared constraints ({'; '.join(used)})",
        ]
    output = reactions + 2 * boundary.index(target)
    _ask(
        costs
        == tuple(a + b for a, b in zip(unit_row(output), unit_row(output + 1, -1), strict=True)),
        "the LP objective must be the target's signed net export",
    )
    _ask(value <= 0, "the production optimum allows positive export")
    return [
        *premises,
        f"a primal and dual witness bounds steady-state production of {target!r} "
        f"in medium {medium!r} above by {_number_text(value)} {unit}",
    ]


_ROWS_DIFFER = "LP rows or their reaction provenance differ from the stated network constraints"


def _flux_bound_words(
    formula: Json,
    reactions: int,
    boundary: list[str],
    costs: tuple[Fraction, ...],
    value: Fraction | None,
    medium: str,
    unit: str,
) -> list[str]:
    _ask(isinstance(formula, list), "a flux formula lists coordinates and coefficients")
    expected = [Fraction(0)] * len(costs)
    seen: set[int | str] = set()
    terms = []
    for term in formula:
        _ask(isinstance(term, list) and len(term) == 2, "give a coordinate and coefficient")
        coordinate, raw = term
        _ask(
            (type(coordinate) is int and 0 <= coordinate < reactions)
            or (type(coordinate) is str and coordinate in boundary),
            "a flux coordinate must name an ordinary reaction or a declared exchange",
        )
        _ask(coordinate not in seen, "each flux coordinate occurs once")
        seen.add(coordinate)
        coefficient = _production_number(raw)
        if type(coordinate) is int:
            expected[coordinate] = coefficient
            label = f"reaction {coordinate + 1}"
        else:
            index = reactions + 2 * boundary.index(coordinate)
            expected[index : index + 2] = [coefficient, -coefficient]
            label = f"{coordinate!r} exchange"
        if coefficient:
            terms.append(f"({_number_text(coefficient)}) * {label}")
    _ask(tuple(expected) == costs, "the LP objective differs from the flux formula")
    expression = " + ".join(terms) or "0"
    shown = str(value) if value is None else _number_text(value)
    return [f"in medium {medium!r}, the steady-state maximum of {expression} is {shown} {unit}"]
