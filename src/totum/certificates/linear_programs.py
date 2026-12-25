"""Linear programs: a primal and dual witness, or a Farkas ray, with exact arithmetic.

`check_linear_program_certificate` reads a serialized witness. The rule `linear_program` uses it
inside a statement. Each number is read by the reader of every number of the file
(`core._read_number`), and the work of a check is bounded by the rows that the file writes: the
number of variables is the width of each row, and a ray with no row to weigh is refused at once.
Each product and sum of two numbers is charged to the current budget before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction

from .core import Json, Refused, _ask, _read_number
from .printing import _number_text
from .rational import _dot
from .statements import Statement
from .work import bounded_by_size


@bounded_by_size
def check_linear_program_certificate(data: object) -> bool:
    """Check a serialized primal/dual or Farkas witness using only exact arithmetic."""
    try:
        _check_linear_program_certificate(data)
    except Refused, ValueError, TypeError, KeyError, IndexError, ZeroDivisionError:
        return False
    return True


def _check_linear_statement(s: Statement, data: Json, _before: Sequence[Statement]) -> None:
    _ask(
        not any((s.atoms, s.given, s.start, s.throughout, s.goal, s.always, s.rates, s.fixed)),
        "a linear-program claim uses its listed constraints alone",
    )
    objective, constraints, variables, value = _check_linear_program_certificate(
        data["linear_program"]
    )

    def coefficients(row: Sequence[Fraction]) -> str:
        return "(" + ", ".join(map(_number_text, row)) + ")"

    s.explicit_words = [
        f"linear program with {variables} nonnegative variables",
        *(
            f"constraint: {coefficients(row)} dot x <= {_number_text(bound)}"
            for row, bound in constraints
        ),
        "so, no point meets the constraints"
        if value is None
        else f"so, the maximum of {coefficients(objective)} dot x is {_number_text(value)}",
    ]


def _check_linear_program_certificate(
    data: object,
) -> tuple[tuple[Fraction, ...], list[tuple[tuple[Fraction, ...], Fraction]], int, Fraction | None]:
    _ask(isinstance(data, dict), "an LP certificate is an object")
    assert isinstance(data, dict)
    kind = data.get("kind")
    _ask(kind in ("optimum", "infeasible"), "an LP certificate has an unknown kind")
    words = (
        {"kind", "constraints", "primal", "dual", "objective"}
        if kind == "optimum"
        else {"kind", "constraints", "ray", "variables"}
    )
    _ask(set(data) == words, "an LP certificate has missing or unknown fields")
    constraints = data["constraints"]
    _ask(isinstance(constraints, list), "constraints are a list")

    def number(value: object) -> Fraction:
        return _read_number(value, "an LP number is exact", integers=True)

    def vector(value: object, length: int | None = None) -> tuple[Fraction, ...]:
        _ask(isinstance(value, list), "an LP vector is a list")
        assert isinstance(value, list)
        result = tuple(number(part) for part in value)
        _ask(length is None or len(result) == length, "an LP vector has the wrong length")
        return result

    objective = vector(data["objective"]) if kind == "optimum" else ()
    variables = len(objective) if kind == "optimum" else data["variables"]
    _ask(type(variables) is int and variables >= 0, "the variable count is nonnegative")
    rows: list[tuple[Fraction, ...]] = []
    bounds: list[Fraction] = []
    for row in constraints:
        _ask(isinstance(row, list) and len(row) == 2, "a constraint has coefficients and a bound")
        assert isinstance(row, list)
        rows.append(vector(row[0], variables))
        bounds.append(number(row[1]))
    if kind == "optimum":
        primal, dual = vector(data["primal"], variables), vector(data["dual"], len(rows))
        _ask(all(v >= 0 for v in (*primal, *dual)), "a primal or dual value is negative")
        _ask(
            all(
                _dot((a, x) for a, x in zip(row, primal, strict=True)) <= b
                for row, b in zip(rows, bounds, strict=True)
            ),
            "the primal point violates a constraint",
        )
        _ask(
            all(
                _dot((dual[i], rows[i][j]) for i in range(len(rows))) >= objective[j]
                for j in range(variables)
            ),
            "the dual does not bound the objective",
        )
        value = _dot((a, x) for a, x in zip(objective, primal, strict=True))
        _ask(
            value == _dot((y, b) for y, b in zip(dual, bounds, strict=True)),
            "the primal and dual values differ",
        )
    else:
        ray = vector(data["ray"], len(rows))
        _ask(all(v >= 0 for v in ray), "a Farkas weight is negative")
        # The number of variables is the width of each row, and with no row it is written alone:
        # then each sum below is 0, and the ray contradicts no bound. That is said at once, with
        # the words it would get, and not after a sum for each of a count that nothing bounds.
        _ask(bool(rows), "the Farkas ray does not contradict the bounds")
        _ask(
            all(
                _dot((ray[i], rows[i][j]) for i in range(len(rows))) >= 0 for j in range(variables)
            ),
            "the Farkas ray has a negative coefficient",
        )
        _ask(
            _dot((y, b) for y, b in zip(ray, bounds, strict=True)) < 0,
            "the Farkas ray does not contradict the bounds",
        )
        value = None
    return objective, list(zip(rows, bounds, strict=True)), variables, value
