"""The fact database and the search for proofs: what is known of a name, and a proof of `N > 0`.

A proof of `N > 0` is a list of parts that add up to N, each a product of things known to be at or
above zero. `_known` collects those facts from what is given, from what each name is, and from the
laws of `e` and the log. `_searched` finds the list with a linear program, `_shown` runs the
searches in order, and `_adds_up` (in `unknowns.py`) multiplies the list out and compares it. So a
fault in the search can lose a proof, but not make a false one. The facts and the search are one
module because each uses the other: a fact about a log asks for a proof of what it needs.
"""

import itertools
from collections.abc import Callable, Iterator, Mapping, Sequence
from fractions import Fraction
from math import isqrt, lcm

from totum.certificates.polynomials import _square_root
from totum.errors import ChemError
from totum.prover.core.arithmetic import _has_waves, _Key, _multiply, _reduce_waves, _written_out
from totum.prover.core.cases import _HIGH_DEGREE, _a_case, _Case, _cases, _value
from totum.prover.core.signs import _found_no_sign, _remembered
from totum.prover.core.state import _PLAIN, _exps, _logs, _Name, _names, _now
from totum.prover.core.unknowns import (
    Unknown,
    _adds_up,
    _all_names_in,
    _expanded,
    _in_parts,
    _key,
    _named,
    _names_in,
    _one,
    _rational_log_facts,
    _text,
)
from totum.prover.polynomials import (
    ONE,
    Monomial,
    Polynomial,
    add,
    constant,
    over,
    solve_nonnegative,
    times,
)
from totum.prover.proofs import (
    ByRoot,
    FromCircle,
    FromLaw,
    FromName,
    FromWhole,
    NotZero,
    PolynomialProof,
    Sum,
    _Fact,
    _Part,
)

_COLUMNS = 600
"""The most products that one search looks at. More would take minutes and seldom help."""


_NEAR_PI = Fraction(333, 106), Fraction(355, 113)
"""Bounds of pi with short numbers, each less than 10^-4 from it."""


def _bounds_of_pi(name: _Name, exactly: bool) -> list[_Fact]:
    """The two bounds of the exact angle pi: the checker's own, or `_NEAR_PI`, shown from them."""
    from totum.certificates.intervals import _pi_bounds

    alone: Polynomial = {((name.number, 1),): Fraction(1)}
    facts = []
    for end, near, sign, says in zip(
        _pi_bounds(), _NEAR_PI, (1, -1), ("pi lower", "pi upper"), strict=True
    ):
        fact = _Fact(add({}, add(alone, constant(end), -1), sign), True, FromName(name, says))
        if not exactly:
            parts: list[_Part] = [(Fraction(1), (fact,), ()), (sign * (end - near), (), ())]
            of = add({}, add(alone, constant(near), -1), sign)
            fact = _Fact(of, True, Sum(of, True, parts))
        facts.append(fact)
    return facts


def _known(
    *about: Polynomial, split: bool = False, helped: bool = False, quick: bool = False
) -> list[_Fact]:
    """All that is given, and what the names in it and in `about` say of themselves.

    With `helped`, the first of `about` is the goal of a search that found nothing, and it has e
    to a power or a log. Then the names that the laws of e and log need are made and are here too,
    and the order of two powers is looked for where it is not given word for word.

    In a claim's second run, a `quick` search has two bounds of the exact angle pi too. They are the
    checker's own for a goal about pi alone. Those have numbers of 40 digits, which make a search
    among many products slow, so another goal gets bounds with short numbers (ADR 135).
    """
    from totum.prover.finite_sets import _least_facts
    from totum.prover.integrals.records import _apart, _between_shown
    from totum.prover.integrals.windows import _window_facts

    facts = []
    for claim in _now.given:
        facts += claim.facts(split)
    facts += _whole_facts(facts)
    given_facts = facts[:]
    names = _all_names_in(*about, *(fact.of for fact in facts))
    if helped:
        names = [*names, *_names_that_help(names, about[0], [fact.of for fact in facts])]
    circled: set[frozenset[int]] = set()
    systems: set[int] = set()
    for name in names:
        alone: Polynomial = {((name.number, 1),): Fraction(1)}
        if name.trig is not None and name.partner is not None:
            # Either wave of the angle may be the one that a claim is about, so the circle is
            # offered from both, and once for the pair.
            other = _names[name.partner]
            pair = frozenset((name.number, other.number))
            if pair not in circled:
                circled.add(pair)
                sine, cosine = (name, other) if name.trig == "sin" else (other, name)
                circle = add(
                    {((sine.number, 2),): Fraction(1), ((cosine.number, 2),): Fraction(1)},
                    constant(1),
                    -1,
                )
                facts.append(_Fact(circle, False, FromCircle(sine, cosine)))
                # The other side of the circle is what meets a claim that has only one wave,
                # such as 1 - cos^2 >= 0, which is 1 - sin^2 - cos^2 plus sin^2.
                facts.append(_Fact(add({}, circle, -1), False, FromCircle(sine, cosine)))
                # A square is not below zero, so either wave may be used to meet a circle
                # claim that is written with only the other one, such as 1 - cos^2 >= 0.
                for wave in (sine, cosine):
                    squared: Polynomial = {((wave.number, 2),): Fraction(1)}
                    alone_wave: Polynomial = {((wave.number, 1),): Fraction(1)}
                    part: _Part = (Fraction(1), (), (alone_wave,))
                    facts.append(_Fact(squared, False, Sum(squared, False, [part])))
        elif name.square is not None:
            facts.append(_Fact(alone, False, FromName(name, "sign")))
        elif name.inverse is not None:
            facts.append(_Fact(alone, True, FromName(name, "sign")))
            same = add(_multiply(alone, name.inverse), constant(1), -1)
            facts.append(_Fact(same, False, FromName(name, "one")))
            facts.append(_Fact(add({}, same, -1), False, FromName(name, "one turned")))
        elif name.integral is not None and name.integral.opaque:
            continue  # A window has no value of its own, and the window rule is below.
        elif name.integral is not None and not _apart(name.integral, facts):
            continue  # The ends are not known to differ, so the rule of parts says nothing yet.
        elif name.integral is not None and not _between_shown(name.integral):
            continue  # Not all of it is shown to have a value between its ends, as given here.
        elif name.exp is not None:
            # e to any power is above zero, and not below one more than the power.
            facts.append(_Fact(alone, True, FromName(name, "sign")))
            gap = add(add(alone, constant(-1)), name.exp, -1)
            facts.append(_Fact(gap, False, FromName(name, "exp bound")))
        elif name.pi_symbol:
            facts.append(_Fact(alone, True, FromName(name, "pi sign")))
            _now.met_pi = True
            if _now.pi_bounds and quick:
                facts += _bounds_of_pi(name, exactly=_all_names_in(about[0]) == [name])
        elif name.complex_rule is not None:
            rule = name.complex_rule
            equations = [
                add(_multiply(alone, _in_parts(factor)), _in_parts(result), -1)
                for factor, result in rule.equations
            ]
            if rule.norm is not None and name.complex_partner is not None:
                norm: Polynomial = {
                    ((name.number, 2),): Fraction(1),
                    ((name.complex_partner, 2),): Fraction(1),
                }
                equations.append(add(norm, _in_parts(rule.norm), -1))
            for index, gap in enumerate(equations):
                facts.append(_Fact(gap, False, FromName(name, "complex equation", index)))
                facts.append(
                    _Fact(add({}, gap, -1), False, FromName(name, "complex equation turned", index))
                )
        elif name.analytic == "gamma":
            facts.append(_Fact(alone, True, FromName(name, "gamma sign")))
        elif name.log is not None:
            # The log of x is not above x - 1. It has a value only where x is above zero.
            gap = add(add(name.log, constant(-1)), alone, -1)
            facts.append(_Fact(gap, False, FromName(name, "log bound")))
        elif name.integral is not None:
            # The fundamental theorem makes the integral its antiderivative at the ends.
            gap = add(alone, name.integral.value, -1)
            facts.append(_Fact(gap, False, FromName(name, "integral")))
            facts.append(_Fact(add({}, gap, -1), False, FromName(name, "integral turned")))
        elif name.box_root is not None:
            root = name.box_root
            low, high = root.bounds[root.numbers.index(name.number)]
            facts.extend(
                (
                    _Fact(add(alone, constant(low), -1), True, FromName(name, "box lower")),
                    _Fact(add(constant(high), alone, -1), True, FromName(name, "box upper")),
                )
            )
            if root.numbers[0] not in systems:
                systems.add(root.numbers[0])
                for index, equation in enumerate(root.equations):
                    facts.extend(
                        (
                            _Fact(equation, False, FromName(name, "box equation", index)),
                            _Fact(
                                add({}, equation, -1),
                                False,
                                FromName(name, "box equation turned", index),
                            ),
                        )
                    )
        elif name.least is not None:
            facts.extend(_least_facts(name, alone))
        elif name.above is not None and name.number not in _now.moving:
            over_bound = add(alone, constant(name.above), -1)
            facts.append(_Fact(over_bound, True, FromName(name, "bound")))
            if name.above > 0:
                facts.append(_Fact(alone, True, FromName(name, "sign")))
        if name.below is not None and name.number not in _now.moving:
            gap = add(constant(name.below), alone, -1)
            facts.append(_Fact(gap, True, FromName(name, "below bound")))
        if name.between is not None and name.number not in _now.moving:
            low, high = name.between
            facts.append(
                _Fact(add(alone, constant(low), -1), False, FromName(name, "between lower"))
            )
            facts.append(
                _Fact(add(constant(high), alone, -1), False, FromName(name, "between upper"))
            )
    # The order of two powers may need the sign of a name, as x > 0 from x > 1.
    laws = _laws_of_e_and_log(
        names, about[0] if about else {}, given_facts, _with_signs(facts) if helped else None
    )
    return facts + _window_facts(names, facts) + laws + _gamma_signs(names, facts)


def _whole_facts(facts: Sequence[_Fact]) -> list[_Fact]:
    """`P - 1 >= 0` for each fact `P > 0` in which P is a whole number.

    P is one if each of its numbers is whole and each name in it is a whole unknown (not the angle
    of a whole turn): sums and products of whole numbers are whole. The checker's step `whole` asks
    the same of P (ADR 39), and works out `P - 1` itself.
    """
    found = []
    for fact in facts:
        if fact.strict and fact.of and _is_whole(fact.of):
            found.append(_Fact(add(fact.of, constant(-1)), False, FromWhole(fact)))
    return found


def _is_whole(formula: Polynomial) -> bool:
    """Whether a polynomial is a whole number at every value of its names.

    The angle of a whole turn is not such a name, and is not marked whole; it is left out here in
    case it ever is, as `2 pi k` is no whole number.
    """
    return all(number.denominator == 1 for number in formula.values()) and all(
        _names[name].whole and not _names[name].whole_turn
        for monomial in formula
        for name, _ in monomial
    )


def _gamma_signs(names: Sequence[_Name], facts: list[_Fact]) -> list[_Fact]:
    """A supporting tangent of strictly convex Gamma has the sign given by its secant."""
    found = []
    for name in names:
        if name.analytic != "gamma_prime":
            continue
        assert name.analytic_of is not None
        for gap, direction, sign in (
            (add(name.analytic_of, constant(2), -1), "gamma increasing", 1),
            (add(constant(1), name.analytic_of, -1), "gamma decreasing", -1),
        ):
            parts = _searched(gap, False, (), facts, sorted(gap), quick=True)
            if parts is not None:
                bound = _Fact(gap, False, Sum(gap, False, parts))
                found.append(
                    _Fact(
                        add({}, _one(name), sign), True, FromLaw(direction, (name,), False, bound)
                    )
                )
    return found


def _exponential_bounds(
    exps: Sequence[_Name],
    goal: Polynomial,
    given: Sequence[_Fact],
    known: Sequence[_Fact] | None,
    cases: Sequence[_Case],
) -> list[_Fact]:
    """Offer the strict tangent, quadratic Taylor, and midpoint bounds for e."""
    relevant = {name.number for name in _names_in(goal)}
    powers = {
        _key(name.exp or {}): name for name in exps if name.number in relevant or not name.exp
    }
    found: list[_Fact] = []
    for name in powers.values():
        argument = name.exp or {}
        if not argument:
            continue
        opposite = add({}, argument, -1)
        square = _written_out(_multiply(argument, argument))
        tangent = add(add(_one(name), constant(-1)), argument, -1)
        orders = [fact for fact in given if fact.of in (argument, opposite, square)]
        if known is not None:
            for formula in (argument, opposite):
                if not any(fact.of == formula for fact in orders):
                    orders += _order(formula, known, cases)
        for fact in orders:
            if fact.strict:
                found.append(_Fact(tangent, True, FromLaw("exp strict", (name,), fact=fact)))
            if fact.of == argument:
                quadratic = add(tangent, square, Fraction(-1, 2))
                found.append(_Fact(quadratic, False, FromLaw("exp quadratic", (name,), fact=fact)))

    for left, right in itertools.combinations(powers.values(), 2):
        midpoint = add(add({}, left.exp or {}, Fraction(1, 2)), right.exp or {}, Fraction(1, 2))
        middle = powers.get(_key(midpoint))
        if middle is not None and middle.number in relevant:
            gap = add(add(_one(left), _one(right)), _one(middle), -2)
            found.append(_Fact(gap, False, FromLaw("exp midpoint", (left, right, middle))))
    return found


def _laws_of_e_and_log(
    names: Sequence[_Name],
    goal: Polynomial,
    given: Sequence[_Fact],
    known: Sequence[_Fact] | None = None,
) -> list[_Fact]:
    """What the laws of e and log say of the names that are here, and of what is given.

    Each names the step of the checker that shows it, and the checker does not take it from here.
    A larger power gives a larger e, and a larger number a larger log. That one is larger is taken
    from what is given, word for word. With `known`, it is also looked for with those facts.
    """
    exps = [name for name in names if name.exp is not None]
    logs = [name for name in names if name.log is not None]
    cases = _cases_for_orders([*exps, *logs], known) if known is not None else []
    found = _exponential_bounds(exps, goal, given, known, cases)

    def equal(gap: Polynomial, says: str, *of: _Name) -> None:
        found.append(_Fact(gap, False, FromLaw(says, of)))
        found.append(_Fact(add({}, gap, -1), False, FromLaw(says, of, True)))

    for power in exps:
        if not power.exp:
            equal(add(_one(power), constant(1), -1), "exp zero", power)
    # e to the power 0 is 1, which the step above says. Its products say nothing more.
    for first, second in itertools.combinations_with_replacement([e for e in exps if e.exp], 2):
        both = add(first.exp or {}, second.exp or {})
        if not both:
            found += _opposite_powers(first, second)
        for whole in exps:
            if whole.exp == both:
                gap = add(_one(whole), _multiply(_one(first), _one(second)), -1)
                found += [_Fact(gap, False, FromLaw("exp add", (whole, first, second)))]
                found += [
                    _Fact(add({}, gap, -1), False, FromLaw("exp add", (whole, first, second), True))
                ]
    if known is not None:
        for power in exps:
            found += _e_to_logs(power)
    for power in exps:
        for number in logs:
            if power.exp == _one(number):  # e^(log x) is x.
                equal(add(_one(power), number.log or {}, -1), "exp log", power, number)
            if number.log == _one(power):  # log(e^x) is x.
                equal(add(_one(number), power.exp or {}, -1), "log exp", number, power)
    for kind, named in (("exp", exps), ("log", logs)):
        for high, low in itertools.permutations(named, 2):
            gap = add(getattr(high, kind), getattr(low, kind), -1)
            orders = [fact for fact in given if fact.of == gap]
            if not orders and known is not None:
                # The order of two numbers may rest on the laws of e that were found above.
                orders = _order(gap, [*known, *found] if kind == "log" else known, cases)
            for fact in orders:
                # The power (or number) of one is above that of the other, so it is above it.
                one = add(_one(high), _one(low), -1)
                above = _Fact(one, fact.strict, FromLaw(f"{kind} mono", (high, low), False, fact))
                found.append(above)
                if kind == "log" and known is not None:
                    found += _as_powers(above, high, low)
    return found


def _as_powers(above: _Fact, high: _Name, low: _Name) -> list[_Fact]:
    """That one log is above another, with the power written for each that is the log of e to it.

    `log(e^p) >= log(x)` says `p >= log(x)`, as the log of e to a power is that power. A search
    would take a round for each of the two, and this takes none.
    """
    steps = [above]
    said = above.of
    for name, turned in ((high, True), (low, False)):
        power = _names[next(iter(name.log or {}))[0][0]] if _is_log_of_e(name) else None
        if power is not None:
            # log(e^p) - p is zero. Add it for the lower one, and take it away for the higher.
            gap = add(_one(name), power.exp or {}, -1)
            sign = -1 if turned else 1
            steps.append(
                _Fact(add({}, gap, sign), False, FromLaw("log exp", (name, power), turned))
            )
            said = add(said, gap, sign)
    if len(steps) == 1:
        return []
    parts: list[_Part] = [(Fraction(1), (step,), ()) for step in steps]
    if not _adds_up(said, above.strict, parts, steps):
        return []
    return [_Fact(said, above.strict, Sum(said, above.strict, parts))]


def _is_log_of_e(name: _Name) -> bool:
    """Whether this is the log of e to a power, and of nothing more."""
    number = name.log or {}
    if len(number) != 1:
        return False
    [(monomial, count)] = number.items()
    alone = len(monomial) == 1 and monomial[0][1] == 1 and count == 1
    return alone and _names[monomial[0][0]].exp is not None


def _cases_for_orders(names: Sequence[_Name], known: Sequence[_Fact]) -> list[_Case]:
    """A few cases that meet what is given, with a number for all that these names are made of.

    A name that a fact holds above zero, or below it, is only tried there.
    """
    about = [formula for name in names for formula in (name.exp, name.log) if formula]
    signs: dict[int, int] = {}
    for fact in known:
        monomial = next(iter(fact.of), ONE)
        if fact.strict and len(fact.of) == 1 and len(monomial) == 1 and monomial[0][1] == 1:
            signs[monomial[0][0]] = 1 if fact.of[monomial] > 0 else -1
    return list(itertools.islice(_cases(_now.given, 400, about, signs), _ORDER_CASES))


def _order(gap: Polynomial, known: Sequence[_Fact], cases: Sequence[_Case]) -> list[_Fact]:
    """That the gap is above zero, or not below it, with its proof, if a short search finds one.

    Most pairs of powers are in no order at all, and a search that finds nothing is the slowest.
    So the gap is first worked out in each of the cases, which meet what is given. If it is below
    zero in one, there is no proof to look for. With no case to try, none is looked for either.
    """
    if not gap or not cases:
        return []
    formula, strictly = Unknown(gap, {}, _PLAIN), True
    for case in cases:
        try:
            value = _value(formula, case)
            if value < 0:
                return []
            strictly = strictly and bool(value > 0)
        except ChemError:
            strictly = False  # It has no value there, or none that can be told from zero.
    for strict in (True, False) if strictly else (False,):
        parts = _searched(gap, strict, (), list(known), sorted(gap), quick=True)
        if parts is not None:
            return [_Fact(gap, strict, Sum(gap, strict, parts))]
    return []


def _in_logs(power: Polynomial) -> tuple[list[_Name], Polynomial]:
    """The logs that are alone in a term of a power, each as often as its number, and the rest.

    `2 log(x) + log(y) + z` has `log(x)` twice and `log(y)` once, and the rest is `z`. A log with
    a number that is not whole and above zero is left in the rest.
    """
    logs: list[_Name] = []
    rest = dict(power)
    for monomial, number in sorted(power.items()):
        name = _log_alone(monomial)
        if name is not None and number > 0 and number.denominator == 1:
            del rest[monomial]
            logs += [name] * int(number)
    return logs, rest


def _e_to_logs(whole: _Name) -> list[_Fact]:
    """That e to a sum of logs is the product of what they are logs of, with its proof.

    `e^(log x + log y)` is `x y`. It follows from the law of sums, once for each log, and from
    `e^(log x) = x`. A search finds that too, a step at a time, and gives up before the end where
    there are many steps. Here the steps are added up, as they are known: with `w` for e to the
    sum so far, `p` for e to the next log, and `v` for what that log is of, each `w' - w p` and
    each `p - v` is zero, and each is taken times what the others leave of the product.
    """
    logs, rest = _in_logs(whole.exp or {})
    if not logs or (len(logs) == 1 and not rest):
        return []
    parts = [(_e_to(_one(log)), log.log or {}, log) for log in logs]
    values = [value for _, value, _ in parts]
    names = [name for name, _, _ in parts]
    if rest:
        names.append(_e_to(rest))
        values.append(_one(names[-1]))
    zero: list[tuple[_Fact, _Fact, Polynomial]] = []
    """Each formula that is zero, as it is and turned, and what it is taken times."""

    def after(index: int) -> Polynomial:
        left = constant(1)
        for name in names[index + 1 :]:
            left = _multiply(left, _one(name))
        return left

    so_far, before = names[0], constant(1)
    power: Polynomial = names[0].exp or {}
    for index, name in enumerate(names):
        if index:
            power = add(power, name.exp or {})
            longer = _e_to(power)
            gap = add(_one(longer), _multiply(_one(so_far), _one(name)), -1)
            three = (longer, so_far, name)
            zero.append(
                (
                    _Fact(gap, False, FromLaw("exp add", three)),
                    _Fact(add({}, gap, -1), False, FromLaw("exp add", three, True)),
                    after(index),
                )
            )
            so_far = longer
        if index < len(parts):
            gap = add(_one(name), values[index], -1)
            two = (name, parts[index][2])
            zero.append(
                (
                    _Fact(gap, False, FromLaw("exp log", two)),
                    _Fact(add({}, gap, -1), False, FromLaw("exp log", two, True)),
                    _multiply(before, after(index)),
                )
            )
        # A root times itself is written as what it is the root of, as it is in every formula.
        before = _written_out(_multiply(before, values[index]))
    is_product = add(_one(whole), before, -1)
    found: list[_Fact] = []
    for turned in (False, True):
        of_sum = add({}, is_product, -1 if turned else 1)
        proof: list[_Part] = []
        for as_is, other, times_what in zero:
            first, second = (other, as_is) if turned else (as_is, other)
            if times_what == constant(1):
                proof.append((Fraction(1), (first,), ()))
            else:
                # With e >= 0 and - e >= 0, e q is (e (q + 1)^2 + (- e) (q - 1)^2) / 4.
                proof.append((Fraction(1, 4), (first,), (add(times_what, constant(1)),)))
                proof.append((Fraction(1, 4), (second,), (add(times_what, constant(1), -1),)))
        steps = [fact for pair in zero for fact in pair[:2]]
        if _adds_up(of_sum, False, proof, steps):
            found.append(_Fact(of_sum, False, Sum(of_sum, False, proof)))
    return found


_ORDER_CASES = 12
"""The cases that the order of two powers is held against, before a search for its proof."""


_HELPERS = 12
"""The most names that are made to help one search, so that the laws between them stay few."""


_LOG_TERMS = 6
"""The most logs on the two sides of a goal, counted with their numbers, for e to each side."""


def _e_to(power: Polynomial) -> _Name:
    """The name of e to a power, which is made here if no formula had it yet."""
    if not power:
        return _e_to_zero()
    one = _exps.get(_key(power))
    if one is None:
        one = _named(f"exp({_text(power)})", _PLAIN, exp=power, arg=Unknown(power, {}, _PLAIN))
        _exps[_key(power)] = one
    return one


def _log_of_e(power: _Name) -> _Name:
    """The name of the log of e to a power. It has a value, as e to any power is above zero."""
    number = _one(power)
    one = _logs.get(_key(number))
    if one is None:
        one = _named(f"log({_text(number)})", _PLAIN, log=number, arg=Unknown(number, {}, _PLAIN))
        _logs[_key(number)] = one
    return one


def _log_alone(monomial: Monomial) -> _Name | None:
    """The log that is this term, if the term is one log and nothing more."""
    if len(monomial) != 1 or monomial[0][1] != 1:
        return None
    name = _names[monomial[0][0]]
    return name if name.log is not None else None


def _names_that_help(
    names: Sequence[_Name], goal: Polynomial, given: Sequence[Polynomial]
) -> list[_Name]:
    """Names that no formula here has, and that a law of e and log needs to say something.

    A law is a step between names: e to a sum is a product, of three names, and a larger power
    gives a larger e, of two. So a claim with one name of the three has no law. These are made:

    - e to the power 0, which is 1, so that e to a power can be held against 1;
    - e to each log, which is what the log is of;
    - e to the opposite power, beside e to a power that has a log alone with a number below zero,
      as `e^(-2 log x)` is one over `e^(2 log x)`, and that is `x^2`;
    - the log of e to the power 0, which is 0, beside the log of a number, so that the two are in
      the order of the number and 1;
    - e to each side of the goal, where the goal has a log alone in a term, and the log of each.
      The log of e to a side is that side, and the two are in the order of what they are logs of;
    - e to the sum of the powers, for each product of e to some powers.

    Each is the name of a number that there is: e to any power has a value, and so does the log
    of it. Nothing is taken to hold of them but what the steps of the checker say.
    """
    exps = [name for name in names if name.exp is not None]
    logs = [name for name in names if name.log is not None]
    if not exps and not logs:
        return []
    have = {name.number for name in names}
    found: dict[int, _Name] = {}

    def take(name: _Name) -> _Name:
        if name.number not in have and len(found) < _HELPERS:
            found[name.number] = name
        return name

    take(_e_to_zero())
    for name in logs:
        take(_e_to(_one(name)))
    for name in exps:
        opposite = add({}, name.exp or {}, -1)
        if _in_logs(opposite)[0]:
            take(_e_to(opposite))
    if any(set(name.log or {}) == {ONE} for name in logs):
        # The log of a number is above zero, or below it, as the number is above 1, or below it.
        take(_log_of_e(_e_to_zero()))
    for side in _sides(goal):
        logs_of_side, rest = _in_logs(side)
        parts = [_e_to(_one(log)) for log in logs_of_side]
        if rest:
            parts.append(take(_e_to(rest)))
        if len(parts) == 1 and not rest:
            continue  # The side is one log, which is in the goal.
        take(_log_of_e(_e_to_sum(parts, take)))
    for formula in (goal, *given):
        for monomial in formula:
            powers = [_names[x] for x, n in monomial for _ in range(n) if _names[x].exp is not None]
            if len(powers) > 1:
                _e_to_sum(powers, take)
    return list(found.values())


def _e_to_sum(parts: Sequence[_Name], take: Callable[[_Name], _Name]) -> _Name:
    """e to the sum of the powers of these, with each sum on the way there, one part at a time."""
    power: Polynomial = {}
    whole = take(_e_to_zero())
    for part in parts:
        power = add(power, part.exp or {})
        whole = take(_e_to(power))
    return whole


def _sides(goal: Polynomial) -> list[Polynomial]:
    """The goal as one side less another, if a term of it is a log alone, with whole logs.

    `log(x y) - log(x) - log(y)` has the sides `log(x y)` and `log(x) + log(y)`. The goal is
    first made a whole number of each log, as e to half a log is not made from e to the log.
    """
    logs = [number for monomial, number in goal.items() if _log_alone(monomial) is not None]
    if not logs:
        return []
    scale = lcm(*(number.denominator for number in logs))
    if sum(abs(number) * scale for number in logs) > _LOG_TERMS:
        return []
    up = {monomial: number * scale for monomial, number in goal.items() if number > 0}
    down = {monomial: -number * scale for monomial, number in goal.items() if number < 0}
    return [up, down]


def _has_e_or_log(*formulas: Polynomial) -> bool:
    """Whether e to a power or a log is in one of these."""
    return any(name.exp is not None or name.log is not None for name in _all_names_in(*formulas))


def _e_to_zero() -> _Name:
    """The name of e to the power 0, which no formula has: `exp` of 0 is written as the number 1.

    It is only for a proof to go through. The checker has it as any other e to a power, and has
    a step that says that it is 1.
    """
    one = _exps.get(_key({}))
    if one is None:
        one = _named("exp(0)", _PLAIN, exp={}, arg=Unknown({}, {}, _PLAIN))
        _exps[_key({})] = one
    return one


def _opposite_powers(first: _Name, second: _Name) -> list[_Fact]:
    """That e to a power times e to the opposite power is 1, as two facts, each with its proof.

    The powers add up to 0. So the product is e to the power 0, by the law of sums, and that is
    1. The claim has no e to the power 0 for the law to be about, so it is named here, and each
    fact is the sum of the two steps, in which that name cancels.
    """
    zero = _e_to_zero()
    product = _multiply(_one(first), _one(second))
    is_product = add(_one(zero), product, -1)
    is_one = add(_one(zero), constant(1), -1)
    found: list[_Fact] = []
    for turned in (False, True):
        sign = -1 if turned else 1
        steps = [
            _Fact(
                add({}, is_product, -sign),
                False,
                FromLaw("exp add", (zero, first, second), not turned),
            ),
            _Fact(add({}, is_one, sign), False, FromLaw("exp zero", (zero,), turned)),
        ]
        of = add({}, add(product, constant(1), -1), sign)
        parts: list[_Part] = [(Fraction(1), (step,), ()) for step in steps]
        if _adds_up(of, False, parts, steps):
            found.append(_Fact(of, False, Sum(of, False, parts)))
    return found


def _shown(
    goal: Polynomial,
    strict: bool,
    hints: Sequence[Polynomial] = (),
    split: bool = False,
    quick: bool = False,
) -> PolynomialProof | None:
    """A proof that the goal is above zero, or at least not below it, if one was found.

    With `split`, what is given is used as `_in_parts` writes it. A `quick` search tries only sums
    of facts, each times a product of names.
    """
    from totum.prover.finite_sets import _by_least, _least_alone

    goal, hints = _written_out(goal), [_written_out(hint) for hint in hints]
    if set(goal) <= {ONE}:
        return _plainly(goal, strict)
    if len(goal) > 1 and _fails_somewhere(goal):
        return None  # Nothing can show it, and a search that fails takes the longest.
    if not split and _least_alone(goal) is not None:
        # `least + rest` is above zero just where each member plus `rest` is. So if one is not
        # shown there is nothing more to look for, and the search for the least itself is slow.
        return _by_least(goal, strict, hints, quick)
    found: PolynomialProof | None = _found(goal, strict, hints, split, quick)
    if found or split or quick:
        return found
    for root in _names_in(goal):
        # A goal a + b r, with r a root. If a >= 0 and a^2 > b^2 r^2, then a > |b r|. If b >= 0 and
        # b^2 r^2 > a^2, then b r > |a|. The goal is above zero in either case.
        part = {m: number for m, number in goal.items() if root.number in dict(m)}
        if root.square is None or len(part) == len(goal):
            continue
        rest = add(goal, part, -1)
        gap = _written_out(add(_multiply(rest, rest), _multiply(part, part), -1))
        for larger, by in ((rest, gap), (part, add({}, gap, -1))):
            first = _found(larger, False, hints)
            second = _found(by, strict, hints) if first else None
            if first and second:
                return ByRoot(goal, strict, first, second)
    return None if strict else _as_a_square(goal)


def _as_a_square(goal: Polynomial) -> Sum | None:
    """That a goal written as q * q is not below zero, as what `abs` takes the root of is: one part,
    q squared, if it is one (`polynomials._square_root`, as the second checker reads a square).

    It is asked only where the search above finds nothing, so that each goal it shows keeps the
    proof it had. The search finds none for some squares of many terms, such as of g1 - g2 with g1
    and g2 sums of two squares or more, which is under the root of the less of two squared
    distances in the plane, (g1 + g2 - |g1 - g2|) / 2. The second checker takes the sum as any
    other: q times q, less the goal, is 0.
    """
    root = _square_root(dict(goal))
    return None if root is None else Sum(goal, False, [(Fraction(1), (), (root,))])


def _plainly(goal: Polynomial, strict: bool) -> Sum | None:
    """A proof about a number that is written out."""
    number = goal.get(ONE, Fraction(0))
    if number > 0:
        return Sum(goal, strict, [(number, (), ())])
    return None if number or strict else Sum(goal, strict, [])


def _found(
    goal: Polynomial,
    strict: bool,
    hints: Sequence[Polynomial],
    split: bool = False,
    quick: bool = False,
) -> Sum | None:
    """Facts and squares that add up to the goal, if the search found them."""
    if set(goal) <= {ONE}:
        return _plainly(goal, strict)
    known = _with_signs(_known(goal, *hints, split=split, quick=quick))
    # A goal of high degree that has waves is a wave of a multiple, or a product of waves. Even
    # the quick search is long for it, so the bounds of the waves that it is a sum of come first.
    high = _degree(goal) >= _HIGH_DEGREE
    bounds = _bounds_of_harmonics(goal) if high and _has_waves(goal) else []
    parts = _by_bounds(goal, strict, bounds) if bounds else None
    if parts is None:
        parts = _searched(goal, strict, hints, known, sorted(goal), quick=True)
    if parts is None:
        parts = _beside_squares(goal, strict, hints, known)
    if parts is None and _has_waves(goal):
        bounds = bounds or _bounds_of_harmonics(goal)
        parts = None if high or not bounds else _by_bounds(goal, strict, bounds)
        if parts is None and bounds:
            known = [*known, *bounds]
            parts = _searched(goal, strict, hints, known, sorted(goal), quick=True)
    if parts is None and _has_e_or_log(goal, *hints, *(fact.of for fact in known)):
        # A law of e and log may need a name that is not here. The names are made only now, so a
        # claim that was shown without them is shown as before.
        helped = _with_signs(_known(goal, *hints, split=split, helped=True, quick=quick))
        parts = _searched(goal, strict, hints, helped, sorted(goal), quick=True)
        if parts is None:
            enclosures = _rational_log_facts(goal, *hints, *(fact.of for fact in known))
            if enclosures:
                parts = _searched(
                    goal, strict, hints, [*helped, *enclosures], sorted(goal), quick=True
                )
    if parts is not None:
        return Sum(goal, strict, parts)
    alone = _one_fact(goal, strict, known)
    if alone is not None:
        return alone
    # Suppose that it is not so. If what is known then adds up to 0 > 0, it is.
    against = _Fact(add({}, goal, -1), not strict)
    start = sorted(set(goal).union(*(fact.of for fact in known)))
    if quick:
        parts = _searched({}, True, hints, [against, *known], start, quick=True)
        return None if parts is None else Sum(goal, strict, parts, against)
    before = _now.not_found if _now.met_pi else None
    asked = None if before is None else _asked(goal, strict, hints, known)
    if before is not None and _now.pi_bounds and asked in before:
        return None  # The first run of the claim looked for the same, and did not find it.
    found = _found_at_length(goal, strict, hints, known, against)
    if before is not None and asked is not None and found is None:
        before.add(asked)
    return found


def _asked(
    goal: Polynomial, strict: bool, hints: Sequence[Polynomial], known: Sequence[_Fact]
) -> tuple[object, ...]:
    """All that a long search starts from, to see whether it was made before."""
    return (
        tuple(sorted(goal.items())),
        strict,
        tuple(tuple(sorted(hint.items())) for hint in hints),
        tuple((tuple(sorted(fact.of.items())), fact.strict) for fact in known),
    )


def _found_at_length(
    goal: Polynomial,
    strict: bool,
    hints: Sequence[Polynomial],
    known: list[_Fact],
    against: _Fact,
) -> Sum | None:
    """What a long search finds, once a quick one found nothing: products of all that is known."""
    for near in _nearest_first(goal, known):
        parts = _searched(goal, strict, hints, near, sorted(goal))
        if parts is not None:
            return Sum(goal, strict, parts)
        wider = set(goal).union(*(fact.of for fact in near))
        wider |= {times(a, b) for a in goal for b in wider}
        parts = _searched({}, True, hints, [against, *near], sorted(wider))
        if parts is not None:
            return Sum(goal, strict, parts, against)
    return _found_by_products(goal, strict, hints, known, against)


def _one_fact(goal: Polynomial, strict: bool, known: list[_Fact]) -> Sum | None:
    """The goal, if it is a known fact times a number above zero.

    A search over the terms of a long goal may give up before it tries the fact alone. It is tried
    after the quick searches, so that what they find is found as before.
    """
    first = min(goal)
    for fact in known:
        if set(fact.of) != set(goal) or (strict and not fact.strict):
            continue
        share = goal[first] / fact.of[first]
        part: _Part = (share, (fact,), ())
        if share > 0 and _adds_up(goal, strict, [part], known):
            return Sum(goal, strict, [part])
    return None


_HARMONICS = 16
"""The most angles whose waves are given bounds for one search."""


_Harmonic = tuple[tuple[int, int], ...]
"""An angle as whole multiples of the angles of some sines: `((s, 2), (t, -1))` is `2 a - b`."""


_Waves = dict[_Harmonic, tuple[Fraction, Fraction]]
"""A sum of waves: for each angle, how much of its cosine there is, and how much of its sine."""


def _harmonics(goal: Polynomial) -> list[_Harmonic]:
    """The angles whose waves add up to the goal, as a product of waves is a sum of waves.

    `cos a cos b` is half of `cos(a - b) + cos(a + b)`, and so on, so a goal that is made of the
    waves of `u` is a sum of the waves of `u`, `2 u`, and so on, each times a number. This finds
    which of them it has, and writes the goal in no other way: the angles are for choosing facts.
    """
    sums: dict[Monomial, _Waves] = {}
    for monomial, number in goal.items():
        waves: _Waves = {(): (number, Fraction(0))}
        for atom, power in monomial:
            name = _names[atom]
            if name.trig is None or name.partner is None:
                continue
            for _ in range(power):
                waves = _times_a_wave(
                    waves, atom if name.trig == "sin" else name.partner, name.trig
                )
        rest = tuple(one for one in monomial if _names[one[0]].trig is None)
        total = sums.setdefault(rest, {})
        for angle, (cosine, sine) in waves.items():
            was = total.get(angle, (Fraction(0), Fraction(0)))
            total[angle] = (was[0] + cosine, was[1] + sine)
    found = {
        angle for total in sums.values() for angle, much in total.items() if angle and any(much)
    }
    return sorted(found, key=lambda angle: (sum(abs(count) for _, count in angle), angle))[
        :_HARMONICS
    ]


def _times_a_wave(waves: _Waves, sine: int, kind: str) -> _Waves:
    """A sum of waves times the sine or the cosine of one more angle, named by its sine.

    With h for an angle of the sum and t for the new one: `cos h cos t` is half of
    `cos(h + t) + cos(h - t)`, `sin h cos t` is half of `sin(h + t) + sin(h - t)`, `cos h sin t`
    is half of `sin(h + t) - sin(h - t)`, and `sin h sin t` is half of `cos(h - t) - cos(h + t)`.
    """
    made: _Waves = {}
    half = Fraction(1, 2)
    for angle, (cosine, sine_of) in waves.items():
        for by in (1, -1):
            counts = dict(angle)
            counts[sine] = counts.get(sine, 0) + by
            kept = sorted((one, count) for one, count in counts.items() if count)
            # An angle is kept with its first count above zero. The cosine of its opposite is
            # the same, and the sine is turned.
            sign = -1 if kept and kept[0][1] < 0 else 1
            turned = tuple((one, sign * count) for one, count in kept)
            if kind == "cos":
                more = (half * cosine, half * sign * sine_of)
            else:
                more = (-half * by * sine_of, half * by * sign * cosine)
            was = made.get(turned, (Fraction(0), Fraction(0)))
            made[turned] = (was[0] + more[0], was[1] + more[1])
    return made


def _bounds_of_harmonics(goal: Polynomial) -> list[_Fact]:
    """What the circle says of each wave that the goal is a sum of, as facts.

    A wave of `2 u` is written as a polynomial in the waves of `u`, so it has no circle of its
    own for the search to use. With S and C for the sine and cosine of an angle that the goal
    has a wave of, `S^2 + C^2` is still 1, by the circles of the angles that it is made of. So
    `1 - S` is `(1 - S)^2 / 2 + C^2 / 2`. Each fact here has those two squares as its proof, and
    is only made if they add up to it.
    """
    made: list[_Fact] = []
    one, half = constant(1), Fraction(1, 2)
    for angle in _harmonics(goal):
        sine: Polynomial = {}
        cosine: Polynomial = one
        for atom, count in angle:
            partner = _names[atom].partner
            assert partner is not None
            step_sine: Polynomial = {((atom, 1),): Fraction(1 if count > 0 else -1)}
            step_cosine: Polynomial = {((partner, 1),): Fraction(1)}
            for _ in range(abs(count)):
                sine, cosine = (
                    _reduce_waves(add(_multiply(sine, step_cosine), _multiply(cosine, step_sine))),
                    _reduce_waves(
                        add(_multiply(cosine, step_cosine), _multiply(sine, step_sine), -1)
                    ),
                )
        for wave, other in ((sine, cosine), (cosine, sine)):
            for sign in (1, -1):
                of = _written_out(add(one, wave, -sign))
                parts: list[_Part] = [(half, (), (of,)), (half, (), (other,))]
                if of and _adds_up(of, False, parts, []):
                    made.append(_Fact(of, False, Sum(of, False, parts)))
    return made


def _by_bounds(goal: Polynomial, strict: bool, bounds: list[_Fact]) -> list[_Part] | None:
    """Some of each bound, and a number, that add up to the goal, if there are such.

    This multiplies nothing, so it is quick for a goal of any degree.
    """
    parts: list[_Part] = [(Fraction(1), (fact,), ()) for fact in bounds]
    parts.append((Fraction(1), (), ()))
    asked = [False] * len(bounds) + [strict]
    shares = _shares([_expanded(part) for part in parts], goal, asked)
    if shares is None:
        return None
    proof = [(share, part[1], part[2]) for share, part in zip(shares, parts, strict=True) if share]
    return proof if _adds_up(goal, strict, proof, bounds) else None


_PRODUCTS = 160
"""The most facts that products of given facts add to one search."""


_FACTORS = 10
"""The most given facts that are multiplied together, the ones nearest the goal first."""


def _found_by_products(
    goal: Polynomial,
    strict: bool,
    hints: Sequence[Polynomial],
    known: list[_Fact],
    against: _Fact,
) -> Sum | None:
    """The same search, with the products of given facts as more facts, and the squares as hints.

    This is the last try, after all else failed. Only hints are added: each product is a fact with
    a proof of its own, which is a part made of the facts that it is the product of. So whatever
    is found adds up as any other proof does, and nothing is taken to be so without it.
    """
    direct = _products(goal, known)
    squares = [*hints, goal, *(fact.of for fact in _nearest(goal, known)[:_FACTORS])]
    if direct:
        parts = _searched(goal, strict, squares, [*known, *direct], sorted(goal), quick=True)
        if parts is not None:
            return Sum(goal, strict, parts)
    # Suppose that it is not so: then the negation is one more fact to multiply with.
    negated = _products(goal, [against, *known])
    if negated:
        start = sorted(set(goal).union(*(fact.of for fact in known)))
        wide = [against, *known, *negated]
        parts = _searched({}, True, squares, wide, start, quick=True)
        if parts is not None:
            return Sum(goal, strict, parts, against)
    return None


def _nearest(goal: Polynomial, known: list[_Fact]) -> list[_Fact]:
    """The facts that are about more than a name's sign, those about the goal's names first."""
    names = {name.number for name in _names_in(goal)}
    many = [fact for fact in known if fact.of and not _is_a_sign(fact)]
    unique = {_key(fact.of): fact for fact in reversed(many)}
    return sorted(
        unique.values(),
        key=lambda fact: (
            -len(names & {name.number for name in _names_in(fact.of)}),
            len(fact.of),
        ),
    )


def _is_a_sign(fact: _Fact) -> bool:
    """Whether the fact says no more than that a name is above zero, or below it."""
    monomial = next(iter(fact.of), ONE)
    return len(fact.of) == 1 and len(monomial) == 1 and monomial[0][1] == 1


def _products(goal: Polynomial, known: list[_Fact]) -> list[_Fact]:
    """Facts that say that a product of two to four given facts is above zero, or not below it.

    A product of strict facts is strict. Those of more than the degree of the goal are left out,
    as the search multiplies only by names after this. Each fact has the part that it is as its
    proof, so it is as sure as the facts that it is made of.
    """
    factors = _nearest(goal, known)[:_FACTORS]
    reach = max(_degree(goal), max((_degree(fact.of) for fact in factors), default=0))
    made: list[_Fact] = []
    seen = {_key(fact.of) for fact in known}

    def multiply(*of: _Fact) -> _Fact | None:
        poly = _written_out(_expanded((Fraction(1), of, ())))
        if not poly or _degree(poly) > reach or _key(poly) in seen:
            return None
        seen.add(_key(poly))
        strict = all(fact.strict for fact in of)
        part: _Part = (Fraction(1), of, ())
        return _Fact(poly, strict, Sum(poly, strict, [part]))

    pairs: list[_Fact] = []
    for left, right in itertools.combinations_with_replacement(factors, 2):
        if (one := multiply(left, right)) is not None:
            pairs.append(one)
    made += pairs
    for left, right in itertools.product(factors, pairs):
        if len(made) < _PRODUCTS and (one := multiply(left, right)) is not None:
            made.append(one)
    for left, right in itertools.combinations_with_replacement(pairs, 2):
        if len(made) < _PRODUCTS and (one := multiply(left, right)) is not None:
            made.append(one)
    return made[:_PRODUCTS]


_SHARES = 120
"""The most monomials that a share g in `_found_but_for` is made of."""


def _found_but_for(goal: Polynomial, by: Polynomial) -> Polynomial | None:
    """A polynomial g such that the goal is at least g times `by` in every case open now, if found.

    The search looks for g as it does for the parts: each monomial of g is one more column, with a
    number of either sign. So it tries a g with no more than `_SHARES` monomials, of degree up to
    that of the goal less that of `by`, and with the names in either.
    """
    goal, by = _written_out(goal), _written_out(by)
    if not goal:
        return {}
    names = sorted({name.number for name in _names_in(goal, by)})
    degree = max(_degree(goal) - _degree(by), 0)
    monomials: list[Monomial] = [ONE]
    for _ in range(degree):
        grown = {times(m, ((x, 1),)) for m in monomials for x in names}
        monomials = sorted(set(monomials) | grown, key=lambda m: (_degree({m: Fraction(1)}), m))
    monomials = monomials[:_SHARES]
    known = _with_signs(_known(goal, by))
    for quick in (True, False):
        for near in [known] if quick else _nearest_first(goal, known):
            wanted = sorted(goal)
            found = _searched_but_for(goal, False, (), near, wanted, quick, (by, monomials))
            if found is not None:
                return found[1]
    return None


def _degree(a: Polynomial) -> int:
    return max((sum(n for _, n in monomial) for monomial in a), default=0)


def _beside_squares(
    goal: Polynomial, strict: bool, hints: Sequence[Polynomial], known: list[_Fact]
) -> list[_Part] | None:
    """The squares that completing the square finds in the goal, and parts that add up to the rest.

    The search itself offers squares of two terms only, and (x + y + z)^2 is no sum of those. A
    number in the goal may belong in the squares, as in (x + 1)^2, or beside them, as in x^2 + 1.
    So it goes into all of them at first, and then into one fewer at each try.
    """
    tried: list[list[tuple[Fraction, Polynomial]]] = []
    for numbered in range(len(_completed(goal, len(goal))), -1, -1):
        found = _completed(goal, numbered)
        if not found or found in tried:
            continue
        tried.append(found)
        squares: list[_Part] = [(size, (), (one,)) for size, one in found]
        rest = goal
        for part in squares:
            rest = add(rest, _expanded(part), -1)
        if set(rest) <= {ONE}:
            plain = _plainly(rest, strict)
            tail = None if plain is None else list(plain.parts)
        else:
            tail = _searched(rest, strict, hints, known, sorted(rest), quick=True)
        if tail is not None and _adds_up(goal, strict, [*squares, *tail], known):
            return [*squares, *tail]
    return None


def _completed(goal: Polynomial, numbered: int) -> list[tuple[Fraction, Polynomial]]:
    """Sums whose squares may be in the goal, each with how many times, by completing the square.

    The goal is read as a table over the roots of its squares: the term 2 a b is in row a, column
    b, and in row b, column a. Taking a row out as d (a + ...)^2 leaves a smaller table. Only the
    first `numbered` of the sums have a number in them. Nobody has to trust this: whoever asks
    takes the squares from the goal and sees what is left.
    """
    roots = sorted(
        (
            tuple((x, n // 2) for x, n in monomial)
            for monomial, number in goal.items()
            if number > 0 and all(n % 2 == 0 for _, n in monomial)
        ),
        key=lambda root: (
            root == ONE,
            root,
        ),  # A number goes last: what is left of it is above zero.
    )
    table = {(k, k): goal[times(root, root)] for k, root in enumerate(roots)}
    placed = {times(root, root) for root in roots}
    for i, j in itertools.combinations(range(len(roots)), 2):
        term = times(roots[i], roots[j])
        if term in goal and term not in placed:  # What two pairs make goes to the first pair.
            placed.add(term)
            table[i, j] = table[j, i] = goal[term] / 2
    found: list[tuple[Fraction, Polynomial]] = []
    for k in range(len(roots)):
        size = table[k, k]
        if size <= 0:
            continue
        row = {
            j: table[k, j] / size
            for j in range(len(roots))
            if j != k and table.get((k, j)) and (roots[j] != ONE or len(found) < numbered)
        }
        if not row:
            continue
        found.append((size, {roots[k]: Fraction(1), **{roots[j]: n for j, n in row.items()}}))
        for (i, a), (j, b) in itertools.product(row.items(), repeat=2):
            table[i, j] = table.get((i, j), Fraction(0)) - a * b * size
        for j in row:
            del table[k, j], table[j, k]
    return found


def _nearest_first(goal: Polynomial, known: list[_Fact]) -> Iterator[list[_Fact]]:
    """The facts about nothing but the names in the goal, then those one step further, then all."""
    names = {name.number for name in _names_in(goal)}
    before = -1
    for _ in range(2):
        near = [f for f in known if {name.number for name in _names_in(f.of)} <= names]
        if len(near) not in (before, len(known)):
            yield near
        before = len(near)
        for fact in known:
            about = {name.number for name in _names_in(fact.of)}
            if about & names:
                names = names | about
    yield known


def _with_signs(known: list[_Fact]) -> list[_Fact]:
    """The same facts, and the sign of a name where that follows, as x > 0 from x > y and y > 0.

    A product of names can then be multiplied into any fact, which is what most proofs need.
    """
    signed = {next(iter(fact.of)) for fact in known if len(fact.of) == 1 and fact.strict}
    found = list(known)
    for _ in range(2):  # What follows for one name can be what another one needs.
        for fact in known:
            for monomial, number in fact.of.items():
                alone = len(monomial) == 1 and monomial[0][1] == 1
                if alone and len(fact.of) > 1 and monomial not in signed:
                    goal = {monomial: Fraction(1 if number > 0 else -1)}
                    parts = _searched(goal, True, (), found, [monomial], quick=True)
                    if parts is not None:
                        signed.add(monomial)
                        found.append(_Fact(goal, True, Sum(goal, True, parts)))
    return found


def _searched(
    goal: Polynomial,
    strict: bool,
    hints: Sequence[Polynomial],
    known: list[_Fact],
    wanted: list[Monomial],
    quick: bool = False,
) -> list[_Part] | None:
    """Look for parts that add up to the goal, starting from products that have `wanted` in them."""
    found = _searched_but_for(goal, strict, hints, known, wanted, quick)
    return None if found is None else found[0]


def _searched_but_for(
    goal: Polynomial,
    strict: bool,
    hints: Sequence[Polynomial],
    known: list[_Fact],
    wanted: list[Monomial],
    quick: bool = False,
    free: tuple[Polynomial, Sequence[Monomial]] = ({}, ()),
) -> tuple[list[_Part], Polynomial] | None:
    """As `_searched`, and with `free` as a polynomial p and some monomials, also g.

    Then the goal may also take p times each monomial, with a number of either sign. The parts show
    that the goal is at least g times p, with g the sum of those monomials, each times its number.

    A column of the linear program is one part, or two that only help together.
    """
    by, monomials = free
    extra = [_written_out(_multiply(by, {m: Fraction(1)})) for m in monomials] if by else []
    extra += [add({}, column, -1) for column in extra]
    signs: dict[int, _Fact] = {}
    """For each name with a known sign, the fact that says so: x > 0, or - x >= 0."""
    others = []
    for fact in known:
        monomial = next(iter(fact.of), ONE)
        if len(fact.of) != 1 or len(monomial) != 1 or monomial[0][1] != 1:
            others.append(fact)
        elif monomial[0][0] not in signs:
            signs[monomial[0][0]] = fact
        elif (fact.of[monomial] > 0) != (signs[monomial[0][0]].of[monomial] > 0):
            others.append(fact)  # Not above zero and not below it either: it is zero.
        elif fact.strict:
            signs[monomial[0][0]] = fact
    opposites = _opposites(known)

    def share(monomial: Monomial) -> tuple[tuple[_Fact, ...], tuple[Polynomial, ...]] | None:
        """A product of powers as facts and squares, or `None` if its sign is not known."""
        facts: list[_Fact] = []
        squares: list[Polynomial] = []
        for x, n in monomial:
            if x in signs:
                facts += [signs[x]] * n
            elif n % 2 == 0:
                squares.append({((x, n // 2),): Fraction(1)})
            else:
                return None
        return tuple(facts), tuple(squares)

    bases: list[tuple[tuple[_Fact, ...], tuple[Polynomial, ...]]] = [((), ())]
    bases += [((fact,), ()) for fact in others] + [((), (hint,)) for hint in hints]
    single = bases[:]
    bases += [((a, b), ()) for a, b in itertools.combinations_with_replacement(others, 2)]
    parts: list[tuple[_Part, ...]] = []
    columns: list[Polynomial] = []
    strictly: list[bool] = []
    seen: set[_Key] = set()

    def offer(*together: _Part) -> None:
        column: Polynomial = {}
        for part in together:
            column = add(column, _expanded(part))
        key = _key(column)
        above = len(together) == 1 and _is_above(together[0])
        if column and len(columns) < _COLUMNS and (key not in seen or above):
            seen.add(key)
            parts.append(together)
            columns.append(column)
            strictly.append(above)

    for attempt in range(2 if quick else 3):
        for left, right in itertools.combinations(wanted, 2):
            for one in _squares_between(left, right, goal, signs):
                found = share(one[0])
                if found:
                    offer((Fraction(1), found[0], (*found[1], one[1])))
        for facts, squares in bases if attempt and not quick else single:
            shape = _expanded((Fraction(1), facts, squares))
            for monomial, piece in itertools.product(wanted, shape):
                rest = over(monomial, piece)
                found = None if rest is None else share(rest)
                if found:
                    offer((Fraction(1), facts + found[0], squares + found[1]))
                elif rest is not None and len(facts) == 1 and id(facts[0]) in opposites:
                    # What is zero may be times anything, whatever its sign. With e >= 0 and
                    # - e >= 0, e m is (e (m + 1)^2 + (- e) (m - 1)^2) / 4.
                    raised: Polynomial = {rest: Fraction(1), ONE: Fraction(1)}
                    lowered: Polynomial = {rest: Fraction(1), ONE: Fraction(-1)}
                    offer(
                        (Fraction(1, 4), facts, (raised,)),
                        (Fraction(1, 4), (opposites[id(facts[0])],), (lowered,)),
                    )
        asked = (strictly if strict else [False] * len(parts)) + [False] * len(extra)
        shares = _shares(columns + extra, goal, asked)
        if shares is not None:
            mine, theirs = shares[: len(parts)], shares[len(parts) :]
            proof = [
                (c * part[0], part[1], part[2])
                for c, together in zip(mine, parts, strict=True)
                if c
                for part in together
            ]
            half = len(theirs) // 2
            g = {m: c - d for m, c, d in zip(monomials, theirs[:half], theirs[half:], strict=True)}
            g = {m: c for m, c in g.items() if c}
            if _adds_up(goal, strict, proof, known, (g, by)):
                return proof, g
        further = sorted(set(wanted).union(*columns, *extra))
        # The first round has each fact once. Pairs of facts come after it, and can be all it takes.
        pairs_next = not quick and not attempt and len(bases) > len(single)
        if (further == wanted and not pairs_next) or len(columns) >= _COLUMNS:
            return None
        wanted = further
    return None


def _is_above(part: _Part) -> bool:
    """Whether the part is above zero, and not only not below it."""
    return not part[2] and all(fact.strict for fact in part[1])


def _opposites(known: list[_Fact]) -> dict[int, _Fact]:
    """For each fact e >= 0 that comes with - e >= 0, by its `id`, that other fact. So e is zero."""
    by_key = {_key(fact.of): fact for fact in known if not fact.strict}
    found = {}
    for fact in by_key.values():
        other = by_key.get(_key(add({}, fact.of, -1)))
        if other is not None:
            found[id(fact)] = other
    return found


def _shares(
    columns: list[Polynomial], goal: Polynomial, strictly: list[bool]
) -> list[Fraction] | None:
    """How much of each column adds up to the goal, with some of what is above zero if asked."""
    if goal:
        return solve_nonnegative(columns, goal, strictly)
    # Nothing at all adds up to nothing, so ask for one in all of what is above zero.
    count: Monomial = ((-1, 1),)
    marked = [
        {**column, count: Fraction(1)} if above else column
        for column, above in zip(columns, strictly, strict=True)
    ]
    return solve_nonnegative(marked, {count: Fraction(1)}, [False] * len(columns))


def _squares_between(
    left: Monomial, right: Monomial, goal: Polynomial, signs: Mapping[int, _Fact]
) -> Iterator[tuple[Monomial, Polynomial]]:
    """Squares of differences that have these two as their ends, each with what it is times."""
    odd = []
    for monomial in (left, right):
        odd.append(tuple((x, 1) for x, n in monomial if n % 2))
    if odd[0] != odd[1] or any(x not in signs for x, _ in odd[0]):
        return
    roots = []
    for monomial in (left, right):
        roots.append(tuple((x, n // 2) for x, n in monomial if n // 2))
    sizes = {Fraction(1)}
    a, b = goal.get(left, Fraction(0)), goal.get(right, Fraction(0))
    if a > 0 and b > 0:
        ratio = b / a
        size = Fraction(isqrt(ratio.numerator), isqrt(ratio.denominator))
        if size**2 == ratio:
            sizes.add(size)
    for size in sorted(sizes):
        for sign in (1, -1):
            yield odd[0], {roots[0]: Fraction(1), roots[1]: sign * size}


def _sign(a: Polynomial) -> int:
    """1 if it is above zero in every case, -1 if it is below, and 0 if neither was shown. While a
    definition is built, the answer is kept (`signs.py`)."""
    return _remembered("sign", a, _sign_afresh)


def _sign_afresh(a: Polynomial) -> int:
    """The sign that a search made now shows, or 0."""
    found = _signed(a)
    return found.sign if found else 0


def _signed(a: Polynomial) -> NotZero | None:
    """Why it is above zero in every case, or below it in every case. A search that found no sign,
    with all as it is now, is not made again (`signs.py`)."""
    if _found_no_sign(a):
        return None
    negative = add({}, a, -1)
    for claim in _now.given:
        if a and claim.kind == ">" and claim.of.top in (a, negative):
            [fact] = claim.facts()
            sign = 1 if claim.of.top == a else -1
            return NotZero(a, sign, Sum(fact.of, True, [(Fraction(1), (fact,), ())]))
    root = _root_alone(a)
    above = None if root is None else _root_above(a, root)
    if above is not None:
        return NotZero(a, 1, above)
    by = _shown(a, True)
    if by:
        return NotZero(a, 1, by)
    by = _shown(negative, True)
    return NotZero(a, -1, by) if by else None


def _root_alone(a: Polynomial) -> _Name | None:
    """The root that the polynomial is, once, with nothing else: `sqrt(x)`, not `2 sqrt(x)`."""
    if len(a) != 1:
        return None
    [(monomial, number)] = a.items()
    if number != 1 or len(monomial) != 1 or monomial[0][1] != 1:
        return None
    name = _names[monomial[0][0]]
    return name if name.square is not None else None


def _root_above(a: Polynomial, root: _Name) -> Sum | None:
    """That a root r of R is above zero, if R is shown to be: suppose r is not, so - r >= 0; with
    r >= 0, r times - r is - R >= 0, and with R > 0 that adds up to 0 > 0.

    The general search finds that proof only in its last and widest round, as no written-out
    polynomial has r^2 in it, and there it is one product among hundreds, which often do not all
    fit: so it failed for seconds where R > 0 was given word for word. The sign of R is asked as
    any sign is (`_sign`), so that inside a definition a search that found none is not made again.
    """
    assert root.square is not None
    found: list[NotZero | None] = []

    def search(square: Polynomial) -> int:
        found.append(_signed(square))
        return found[0].sign if found[0] else 0

    if _remembered("sign", root.square, search) <= 0:
        return None
    # A kept answer has no proof with it (`signs.py`), so the search that found it is made again.
    inner = found[0] if found else _signed(root.square)
    if inner is None or not isinstance(inner.by, Sum):
        return None
    radicand = _Fact(inner.by.goal, True, inner.by)
    sign = _Fact(a, False, FromName(root, "sign"))
    against = _Fact(add({}, a, -1), False)
    parts: list[_Part] = [(Fraction(1), (sign, against), ()), (Fraction(1), (radicand,), ())]
    if not _adds_up({}, True, parts, [sign, against, radicand]):
        return None
    return Sum(a, True, parts, against)


def _is_not_zero(a: Polynomial) -> bool:
    """Whether it is shown not to be zero, which is less than to know its sign. While a definition
    is built, the answer is kept (`signs.py`)."""
    return bool(_remembered("not zero", a, lambda b: int(_not_zero(b) is not None)))


def _not_zero(a: Polynomial) -> NotZero | None:
    """Why it is not zero in any case."""
    a = _written_out(a)
    if not a:
        return None
    found = _signed(a)
    if found:
        return found
    for claim in _now.given:
        top = _written_out(claim.of.top)
        same = claim.kind == "!=" and set(top) == set(a)
        if same and len({top[m] / a[m] for m in a}) == 1:
            return NotZero(a, claim=claim)
    if len(a) > 1:
        return None
    [monomial] = a
    if len(monomial) == 1 and monomial[0][1] == 1:
        square = _names[monomial[0][0]].square
        inner = None if square is None else _not_zero(square)
        return NotZero(a, root_of=inner) if inner else None
    factors = [_not_zero({((x, 1),): Fraction(1)}) for x, _ in monomial]
    shown = tuple(one for one in factors if one)
    return NotZero(a, factors=shown) if len(shown) == len(factors) else None


def _fails_somewhere(goal: Polynomial) -> bool:
    """Whether one of a few cases that meet what is given has the goal below zero."""
    # Imported here, not at the top: `claims.py` imports this module.
    from totum.prover.core.claims import Claim

    below = Claim(Unknown(add({}, goal, -1), {}, _PLAIN), ">")
    return _a_case([*_now.given, below], 20) is not None
