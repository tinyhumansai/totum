"""A motion: unknowns that change at rates, and the fixed points of those rates.

`Motion` is a named set of states and their rates. `motion(...)` makes one from pairs of an
unknown and its rate. `Motion.equilibrium` derives a coordinate of the unique point where all the
rates are zero, when that point is provably unique (`_motion_equilibrium`, and
`_coupled_motion_equilibrium` for affine rates). `_rates` reads the rates that every word takes,
`change` is the rate of a formula along them, and `_taken_as_fixed` and `_said_of_fixed` say what a
claim about a motion takes as not moving.
"""

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from types import NotImplementedType

from totum.certificates.atoms import _at_least
from totum.errors import ChemError
from totum.prover.core.cases import _a_case, _spoken
from totum.prover.core.claims import Claim
from totum.prover.core.domains import _is_defined
from totum.prover.core.state import _Name, _now
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_plain,
    _is_plain_zero,
    _mentions,
    _parts_of,
    _unknowns_in,
    _wholes_in,
)
from totum.prover.polynomials import Monomial


@dataclass(frozen=True)
class Motion:
    """A named set of states and their rates of change.

    The rates are formulas in the states and any fixed parameters. Adding motions sums rates for
    shared states and keeps rates for distinct states. The same value can be passed to `lasts`,
    `happens`, `settles`, and the other words that take rates. For affine rates in at most six
    states, `equilibrium(state)` derives that coordinate of the unique point where every rate is
    zero, when the rate matrix is provably nonsingular.
    """

    rates: tuple[tuple[Unknown, Unknown], ...]

    @property
    def states(self) -> tuple[Unknown, ...]:
        """The unknowns that have rates in this motion."""
        return tuple(state for state, _ in self.rates)

    def equilibrium(self, state: Unknown) -> Unknown:
        """Derive one coordinate of a unique affine equilibrium, if it exists."""
        return _motion_equilibrium(self, state)

    def __add__(self, other: object) -> Motion | NotImplementedType:
        """Combine motions by adding rates of shared states."""
        if not isinstance(other, Motion):
            return NotImplemented
        rates: dict[int, tuple[Unknown, Unknown]] = {}
        for state, rate in (*self.rates, *other.rates):
            name = _alone(state)
            if name is None:
                raise ChemError(f"a motion can only combine rates for one state, not {state!r}")
            previous = rates.get(name.number)
            rates[name.number] = (state, rate if previous is None else previous[1] + rate)
        return motion(tuple(rates.values()))


def motion(rates: object) -> Motion:
    """Name a motion once, then use it wherever a rate list is accepted.

    `rates` has the same pairs as `lasts`, such as `motion([(x, k * (total - x) - d * x)])`.
    Add motion values with `+` to sum rates for shared states and keep rates for distinct states.
    The states and rates are checked when the motion is made or combined. Its equilibrium can be
    derived when a state has one affine rate, as `motion.equilibrium(x)`.
    """
    pairs = list(rates) if isinstance(rates, list | tuple) else [rates]
    changing = _rates(pairs)
    kept: list[tuple[Unknown, Unknown]] = []
    for pair in pairs:
        if isinstance(pair, tuple) and len(pair) == 2 and isinstance(pair[0], Unknown):
            name = _alone(pair[0])
            if name is not None:
                kept.append((pair[0], changing[name.number]))
    return Motion(tuple(kept))


def _motion_equilibrium(moving: Motion, state: Unknown) -> Unknown:
    """Solve affine motion rates for their zero, keeping all parameters exact."""
    name = _alone(state)
    if name is None:
        raise ChemError(f"an equilibrium needs one state unknown, not {state!r}")
    state_numbers = set()
    for variable, _ in moving.rates:
        variable_name = _alone(variable)
        if variable_name is not None:
            state_numbers.add(variable_name.number)
    if name.number not in state_numbers:
        raise ChemError(f"'{state}' is not a state in this motion")
    if len(state_numbers) > 1:
        return _coupled_motion_equilibrium(moving, name.number)
    rate = None
    for variable, candidate in moving.rates:
        variable_name = _alone(variable)
        if variable_name is not None and variable_name.number == name.number:
            rate = candidate
            break
    assert rate is not None
    if rate.below:
        raise ChemError(
            f"cannot derive an equilibrium from '{rate}', which has a denominator; "
            "use an affine rate"
        )
    constant: dict[Monomial, Fraction] = {}
    slope: dict[Monomial, Fraction] = {}
    changing: set[int] = set()
    for variable, _ in moving.rates:
        variable_name = _alone(variable)
        if variable_name is not None:
            changing.add(variable_name.number)
    for monomial, coefficient in rate.top.items():
        powers = dict(monomial)
        power = powers.pop(name.number, 0)
        if power not in (0, 1):
            raise ChemError(f"cannot derive an equilibrium from nonlinear rate '{rate}'")
        if changing & powers.keys():
            raise ChemError(
                f"cannot derive an equilibrium for '{state}' while its rate depends on "
                "another state"
            )
        if power:
            slope[tuple(sorted(powers.items()))] = coefficient
        else:
            constant[monomial] = coefficient
    if not slope:
        raise ChemError(f"the rate of '{state}' is constant, so it has no unique equilibrium")
    slope_unit = tuple(a - b for a, b in zip(rate.dimension, state.dimension, strict=True))
    intercept = Unknown(constant, {}, rate.dimension)
    gradient = Unknown(slope, {}, slope_unit)
    if _mentions(intercept, changing) or _mentions(gradient, changing):
        raise ChemError(
            f"cannot derive an equilibrium for '{state}' while a rate coefficient depends "
            "on a changing state"
        )
    try:
        return -intercept / gradient
    except ChemError as error:
        raise ChemError(
            f"cannot derive an equilibrium because the rate's slope '{gradient}' may be zero"
        ) from error


def _coupled_motion_equilibrium(moving: Motion, requested: int) -> Unknown:
    """Solve and check a small affine system of rates with Cramer's rule."""
    from totum.algebra.vectors import Matrix, det

    states = [_alone(state) for state, _ in moving.rates]
    if any(state is None for state in states):
        raise ChemError("a coupled equilibrium needs one unknown per motion state")
    names = [state.number for state in states if state is not None]
    if len(names) != len(set(names)):
        raise ChemError("cannot derive a coupled equilibrium from repeated state rates")
    if len(names) > 6:
        raise ChemError("cannot derive a coupled equilibrium for more than 6 states")
    by_state = {number: column for column, number in enumerate(names)}
    rows: list[list[Unknown]] = []
    constants: list[Unknown] = []
    for state, rate in moving.rates:
        if not _is_plain(rate):
            raise ChemError(
                f"cannot derive a coupled equilibrium from non-polynomial rate '{rate}'"
            )
        state_name = _alone(state)
        assert state_name is not None
        constant: dict[Monomial, Fraction] = {}
        coefficients: list[dict[Monomial, Fraction]] = [{} for _ in names]
        for monomial, coefficient in rate.top.items():
            powers = dict(monomial)
            present = [(number, powers.pop(number)) for number in names if number in powers]
            if len(present) > 1 or (present and present[0][1] != 1):
                raise ChemError(f"cannot derive a coupled equilibrium from nonlinear rate '{rate}'")
            if present:
                number, _ = present[0]
                reduced = tuple(sorted(powers.items()))
                column = by_state[number]
                coefficients[column][reduced] = (
                    coefficients[column].get(reduced, Fraction(0)) + coefficient
                )
            else:
                constant[monomial] = coefficient
        intercept = Unknown(constant, {}, rate.dimension)
        if _mentions(intercept, names):
            raise ChemError(
                f"cannot derive a coupled equilibrium for '{state}': a rate coefficient depends "
                "on a changing state"
            )
        constants.append(-intercept)
        row = []
        for coefficient_terms, (variable, _) in zip(coefficients, moving.rates, strict=True):
            value = Unknown(
                coefficient_terms,
                {},
                tuple(a - b for a, b in zip(rate.dimension, variable.dimension, strict=True)),
            )
            if _mentions(value, names):
                raise ChemError(
                    f"cannot derive a coupled equilibrium for '{state}': a rate coefficient "
                    "depends on a changing state"
                )
            row.append(value)
        rows.append(row)
    determinant = det(Matrix(rows))
    solutions: list[Unknown] = []
    for column, (state, _) in enumerate(moving.rates):
        replaced = [
            [*row[:column], constant, *row[column + 1 :]]
            for row, constant in zip(rows, constants, strict=True)
        ]
        try:
            value = det(Matrix(replaced)) / determinant
        except ChemError as error:
            raise ChemError(
                "cannot derive a coupled equilibrium because its rate matrix may be singular"
            ) from error
        if value.dimension != state.dimension and not _is_plain_zero(value):
            raise ChemError(
                f"cannot derive a coupled equilibrium for '{state}': the units do not match"
            )
        solutions.append(value)
    substitutions = dict(zip(names, solutions, strict=True))
    for _, rate in moving.rates:
        residual = _replaced(rate, substitutions)
        if residual.top or not _is_defined(residual):
            raise ChemError(
                f"cannot verify the coupled equilibrium: '{rate}' does not vanish there"
            )
    return solutions[by_state[requested]]


def _rates(rates: object, said: bool = False) -> dict[int, Unknown]:
    """The rate of each unknown, by its number. A tangent whose derivatives in the start are said
    (ADR 155) has the rates of its motion alone, and only a stated `goes` or `tells`, which say what
    its derivatives are, takes it (`said`): any other word would read its derivatives as fixed."""
    found = {}
    if getattr(rates, "said", False) is True and not said:
        raise ChemError(
            "derivatives in the start that are said are only for a stated goes or tells: put it "
            "inside `stated`, or leave out said=True to have them worked out"
        )
    if isinstance(rates, Motion):
        rates = rates.rates
    pairs = list(rates) if isinstance(rates, list | tuple) else [rates]
    time = None
    for pair in pairs:
        if not isinstance(pair, tuple) or len(pair) != 2 or not isinstance(pair[0], Unknown):
            raise ChemError("say how each unknown changes as pairs, such as [(place, speed)]")
        one, rate = pair[0], _formula(pair[1], partials=True)
        one._without_partial("give a rate to")
        if rate is not None and rate._has_partial:
            rate = _as_formula_in_jets(rate)
        name = _alone(one)
        if rate is None or name is None:
            raise ChemError(f"only a single unknown has a rate of its own, and not {one}")
        if name.trig is not None:
            raise ChemError(
                f"give the rate of the angle whose wave {one} is, and not of the wave itself"
            )
        if name.analytic is not None:
            raise ChemError(f"give a rate for the argument of {one}, not for the function itself")
        if name.pi_symbol or name.whole or name.whole_turn:
            raise ChemError(f"{one} is a fixed number, and has no rate")
        if name.number in found:
            raise ChemError(f"{one} has two rates")
        _ask_one_motion(rate)
        if not _is_plain_zero(rate):
            unit = tuple(a - b for a, b in zip(one.dimension, rate.dimension, strict=True))
            if time not in (None, unit):
                raise ChemError(f"the rate of {one} is for another unit of time than the others")
            time = unit
        found[name.number] = rate
    return found


def _ask_one_motion(rate: Unknown) -> None:
    """Refuse a field in a rate whose derivative there would be above its order.

    With each jet in the rates one order below its field's, the rates are continuously
    differentiable, and there is one motion from each start. `certificates/` asks the same.
    """
    for name in _all_names_in(*_parts_of(rate)):
        jet = name.jet
        if jet is not None and not _at_least(jet.field._order, sum(jet.index) + 1):
            raise ChemError(
                f"field {jet.field._name} is in a rate with derivatives of order {sum(jet.index)}, "
                f"so it needs order {sum(jet.index) + 1} for the motion from a start to be one: "
                "declare it so"
            )


def _as_formula_in_jets(rate: Unknown) -> Unknown:
    """A rate made with `partial`, as the formula in field jets that it is.

    In a motion a jet is an atom of its own: its index says which derivative it is, at which
    arguments. So a rate needs no record of how it was made, and none is kept: what it is made of,
    and so what has to have a value for it to have one, is kept in `needs`.
    """
    return Unknown(
        rate.top,
        rate.below,
        rate.dimension,
        rate.never_negative,
        rate.pieces,
        rate.everywhere,
        rate.needs,
    )


def _taken_as_fixed(
    changing: Mapping[int, Unknown], followed: Sequence[Unknown], seen: Sequence[Unknown]
) -> list[_Name]:
    """The unknowns that have no rate, and have to be fixed for a claim about motion to hold.

    `followed` holds the formulas whose change is worked out, and a rate that has to be fixed. An
    unknown in them without a rate counts as one that never changes. So does one that something is
    given about, or that is `above` a number, as that is used at every moment.

    Any other is only in the rates, or in what is `seen` at one moment at a time. Each step of the
    proof is about one moment, and takes the unknown for any number that fits what is said of that
    moment. So it may be another number at the next, and the claim covers that.

    A whole unknown is fixed wherever it is: it has no rate (`_rates` refuses one), so a proof takes
    it for a number that does not change, and the words of the statement have to say so.
    """
    # An unknown may be in what is given and nowhere else, and still lend the proof its bound.
    given = [claim.of for claim in _now.given if not _mentions(claim.of, changing)]
    # What holds at every point is one claim for all of the motion, so it is about what is fixed,
    # beside its points, which are any numbers.
    premises = [one for premise in _now.everywhere for one in premise.formulas()]
    points = {name.number for premise in _now.everywhere for name in premise.at}
    everything = [*changing.values(), *followed, *seen, *given, *premises]
    given_about = {one.number for one in _unknowns_in([*given, *premises])}
    matters = {one.number for one in _unknowns_in(followed)} | given_about
    return [
        one
        for one in _unknowns_in(everything)
        if one.number not in changing
        and one.number not in points
        and (one.number in matters or one.above is not None)
    ] + _wholes_in(everything)


def _said_of_fixed(names: Iterable[_Name]) -> list[str]:
    """How the evidence lists the unknowns that are taken as fixed."""
    still = sorted({one.text for one in names})
    return ["taken as fixed, having no rate: " + ", ".join(still)] if still else []


def change(formula: object, rates: object) -> Unknown:
    """How fast a formula changes, if each unknown changes at the rate that is given for it.

    `rates` is a list of pairs, such as `[(place, speed), (speed, force / mass)]`. An unknown that
    is not in it stays the same.
    """
    value = _formula(formula, partials=True)
    if value is None:
        raise ChemError(f"change takes a formula, not {formula!r}")
    value._without_partial("take the directional rate of")
    return value.change(_rates(rates))


def _not_at_each_moment(what: str, claim: Claim) -> ChemError:
    case = _a_case([*_now.given, claim.opposite()])
    return ChemError(f"cannot show {what}" + (f"; it fails for {_spoken(case)}" if case else ""))
