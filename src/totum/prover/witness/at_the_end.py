"""What the second checker makes of a step about numbers that a motion defines (ADR 134).

`ends`, `at_end` and a derivative put the arguments and the numbers in claims of other statements.
The prover writes the result in a form of its own, and the second checker makes it again atom by
atom: at x1 = 1 / b, the prover writes one over x + x1 as b over b x + 1, and the checker as one
over x + 1 / b. Two such forms of a polynomial or of a division are compared exactly. But a root, a
log, a wave or e to a power of one form is another atom than that of the other form, and no rule
says that the two are the same.

So this module makes each formula of a step with the checker's own function. The writer uses it to
put the checker's atoms in the table, and `motions/follows.py` to see, before a claim is shown,
which facts the checker reads as the prover does. No other fact is used.
"""

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from totum.certificates.extremes import _rates_needed
from totum.certificates.follows import _VALUE_KINDS, _time, _values_needed
from totum.certificates.formulas import _change, _vanishes
from totum.certificates.polynomials import _add, _times
from totum.certificates.statements import Definition
from totum.errors import ChemError
from totum.prover.core.claims import Claim
from totum.prover.core.state import _Name, _names
from totum.prover.core.unknowns import Unknown
from totum.prover.motion import Shown
from totum.prover.witness.table import (
    _ONE,
    NotWritten,
    Polynomial,
    _alone,
    _definition_of,
    _Table,
)

Tables = Callable[[Shown], _Table]
"""The table of a statement that a step cites."""


@dataclass(frozen=True)
class _Made:
    """What the checker makes of `ends` or `at_end`."""

    facts: list[Polynomial]
    """The facts of the step, in the order of `step.facts`."""
    asked: list[tuple[Claim, Polynomial]]
    """Each claim that was shown for the step, and the formula that the checker compares it with."""


def _written(table: _Table, definition: Any) -> Definition:
    index = table.definition(definition)
    return _definition_of(table.follows()[index], len(table.atoms))


def _end_as_made(step: Any, table: _Table, tables: Tables) -> _Made:
    """The facts of `ends` or `at_end`, and what was shown for it, as the checker makes them."""
    from totum.prover.motions.follows import EndsStep

    d = step.definition
    written = _written(table, d)
    at = [table.formula(one) for one in step.at]
    args = dict(zip(d.arguments, at, strict=True))
    end = {x: table.formula(d._entry(k, None, step.at)) for k, x in enumerate(d.unknowns)}

    def there(
        shown: Shown, claims: Sequence[Unknown], put: Mapping[_Name, Polynomial]
    ) -> list[Polynomial]:
        other = tables(shown)
        formulas = [other.formula(one) for one in claims]
        by = {other._names[x.number]: of for x, of in put.items() if x.number in other._names}
        return [table.carried(other.atoms, formula, by) for formula in formulas]

    first = there(step.first, [claim.of for claim in step.first.given], args)
    asked = [(proof.claim, of) for proof, of in zip(step.first_given, first, strict=True)]
    facts = there(step.first, [claim.of for claim in step.first.goal], {**args, **end})
    if not isinstance(step, EndsStep):
        return _Made(facts, asked)
    here = dict(zip(written.arguments, at, strict=True))
    starts = {n: table.carried(table.atoms, written.begins(n), here) for n in written.unknowns}
    level = table.carried(table.atoms, written.until, {**here, **starts})
    asked.append((step.below.claim, _add({}, level, -1)))
    goes = step.goes
    assert goes.stretch is not None
    given = there(goes, [claim.of for claim in goes.given], args)
    asked += [(proof.claim, of) for proof, of in zip(step.goes_given, given, strict=True)]
    [deadline] = there(goes, [goes.stretch.until], args)
    start = {x: starts[n] for x, n in zip(d.unknowns, written.unknowns, strict=True)}
    begins = there(goes, [claim.of for claim in goes.start[1:]], {**args, **start})
    asked += [(proof.claim, of) for proof, of in zip(step.begins, begins, strict=True)]
    clock = end[d.clock]
    return _Made([clock, _add(deadline, clock, -1), *facts], asked)


def _window_as_made(step: Any, table: _Table, tables: Tables) -> _Made:
    """The facts of `over` or `inside`, and what was shown for them, as the checker makes them
    (`certificates/extremes.py`, ADR 148)."""
    from totum.prover.motions.extremes import OverStep

    d, k = step.definition, step.place
    written = _written(table, d)
    at = [table.formula(one) for one in step.at]
    here = dict(zip(written.arguments, at, strict=True))
    starts = {n: table.carried(table.atoms, written.begins(n), here) for n in written.unknowns}
    other = tables(step.cited)

    def there(claims: Sequence[Unknown], put: Mapping[int, Polynomial]) -> list[Polynomial]:
        # Its formulas first: then its table has a name for each unknown that they speak of.
        formulas = [other.formula(one) for one in claims]
        by = {}
        for n, x in zip(
            (*written.unknowns, *written.arguments), (*d.unknowns, *d.arguments), strict=True
        ):
            if x.number in other._names and n in put:
                by[other._names[x.number]] = put[n]
        return [table.carried(other.atoms, formula, by) for formula in formulas]

    asked = list(
        zip(
            [proof.claim for proof in step.given],
            there([claim.of for claim in step.cited.given], here),
            strict=True,
        )
    )
    cited = step.cited.start if isinstance(step, OverStep) else step.cited.start[1:]
    asked += zip(
        [proof.claim for proof in step.begins],
        there([claim.of for claim in cited], {**here, **starts}),
        strict=True,
    )
    extreme = written.extremes[k]
    sigma = 1 if extreme.least else -1
    own = {n: _alone(table.name(x)) for n, x in zip(written.unknowns, d.unknowns, strict=True)}
    own |= {n: _alone(table.name(x)) for n, x in zip(written.arguments, d.arguments, strict=True)}
    claims = step.cited.always if isinstance(step, OverStep) else step.cited.goal
    [p] = there([claims[step.which].of], own)
    sign = -sigma if isinstance(step, OverStep) else sigma
    c = table.carried(table.atoms, _add(extreme.formula, p, sign), here)
    m = _alone(table.name(_alone_name(step)))
    time = table.carried(table.atoms, _time(written), here)
    if isinstance(step, OverStep):
        asked.append((step.window.claim, time))
        at_start = table.carried(table.atoms, extreme.formula, {**here, **starts})
        facts = [
            _add({}, _add(m, c, -1), sigma),
            _add({}, _add(at_start, m, -1), sigma),
        ]
        return _Made(facts, asked)
    assert step.cited.stretch is not None
    [deadline] = there([step.cited.stretch.until], {**here, **starts})
    asked.append((step.late.claim, _add(time, deadline, -1)))
    return _Made([_add({}, _add(c, m, -1), sigma)], asked)


def _alone_name(step: Any) -> _Name:
    """The name of the least or greatest that a step is about."""
    m = step.definition._extreme_entry(step.place, step.at)
    [(monomial, _)] = m.top.items()
    found: _Name = _names[monomial[0][0]]
    return found


def _rate_values(step: Any, table: _Table) -> list[int]:
    """`rates` of `over`: for each atom that the second checker lists (`_rates_needed`), which
    claim that the prover showed (`OverStep.rates`) says that it has a value at the start."""
    written = _written(table, step.definition)
    here = dict(zip(written.arguments, (table.formula(one) for one in step.at), strict=True))
    starts = {n: table.carried(table.atoms, written.begins(n), here) for n in written.unknowns}
    found = []
    for atom in _rates_needed(table.atoms, written):
        one = table.atoms[atom]
        wanted = table.carried(table.atoms, one.of, {**here, **starts})
        which = next(
            (
                n
                for n, (claim, _) in enumerate(step.rates)
                if claim.kind in _VALUE_KINDS[one.kind] and _alike(table, claim, wanted)
            ),
            None,
        )
        if which is None:
            raise NotWritten("no proof was found that the rates have a value at the start")
        found.append(which)
    return found


_NEEDS_TANGENTS = "a derivative in an argument needs the derivatives of the motion in it: give them"
"""The second checker's words (`follows._check_definitions`) for a first derivative with no
tangents in its argument where a fact of it would be written (ADR 155)."""


def _jet_as_made(name: _Name, table: _Table) -> Polynomial:
    """The fact of a derivative, as the checker makes it (`follow_steps._jet`)."""
    applied = name.follow
    assert applied is not None and isinstance(applied.by, int)
    d, i = applied.definition, applied.by
    written = _written(table, d)
    put = {
        n: table.formula(one) for n, one in zip(written.arguments, applied.arguments, strict=True)
    }
    for k, n in enumerate(written.unknowns):
        put[n] = table.formula(d._entry(k, None, applied.arguments))
    assert applied.unknown is not None
    x = written.unknowns[applied.unknown]
    tangents = {y: w for y, j, w in written.tangents if j == i}
    if not tangents:
        # Said with no tangents (ADR 155): no step gives it a value, so no fact of it is written.
        raise ChemError(_NEEDS_TANGENTS)
    jet = _alone(table.name(name))
    if x == written.clock:
        base = {y: written.rate(y) for y in written.base()}
        along = {**{y: _alone(w) for y, w in tangents.items()}, written.arguments[i]: _ONE}
        crossing, moves = (
            table.carried(table.atoms, _change(table.atoms, written.until, by, set()), put)
            for by in (base, along)
        )
        return _add(_times(jet, crossing), moves)
    moment = table.formula(d._entry(d.unknowns.index(d.clock), i, applied.arguments))
    rate = table.carried(table.atoms, written.rate(x), put)
    return _add(_add(jet, put[tangents[x]], -1), _times(rate, moment), -1)


def _start_values(step: Any, table: _Table) -> list[int]:
    """`values` of `ends`: for each atom that the second checker lists (ADR 126), which of the
    claims that the prover showed (`EndsStep.values`) says that it has a value.

    The list is the checker's own (`_values_needed`), of the definition as it is written here. Each
    claim is about what the atom is of, with the arguments put in.
    """
    written = _written(table, step.definition)
    needed = _values_needed(table.atoms, written)
    put = dict(zip(written.arguments, (table.formula(one) for one in step.at), strict=True))
    found = []
    for atom in needed:
        one = table.atoms[atom]
        wanted = table.carried(table.atoms, one.of, put)
        which = next(
            (
                n
                for n, (claim, _) in enumerate(step.values)
                if claim.kind in _VALUE_KINDS[one.kind] and _alike(table, claim, wanted)
            ),
            None,
        )
        if which is None:
            raise NotWritten("no proof was found that the start has a value at these arguments")
        found.append(which)
    return found


def _alike(table: _Table, claim: Claim, made: Polynomial) -> bool:
    """Whether the checker takes a claim for what it makes itself (`Run.same`)."""
    return _vanishes(table.atoms, _add(table.formula(claim.of), made, -1))


def _read_alike(step: Any) -> list[bool]:
    """Whether the checker reads each fact of a step as the prover does. Refuses a step that the
    checker refuses, as something shown for it is not what the checker asks for."""
    from totum.prover.motions.extremes import InsideStep, OverStep
    from totum.prover.motions.follows import EndsStep, JetStep

    table, others = _Table(), dict[int, _Table]()
    # The prover's formulas come first, as in a file: the checker's form then finds their atoms,
    # and only what is not among them is put in beside them.
    for claim in step.facts:
        table.formula(claim.of)
    if isinstance(step, JetStep):
        [claim] = step.facts
        return [_alike(table, claim, _jet_as_made(step.name, table))]
    if isinstance(step, OverStep | InsideStep):
        return _window_alike(step, table, others)
    asked = [proof.claim for proof in step.first_given]
    if isinstance(step, EndsStep):
        asked += [proof.claim for proof in (*step.goes_given, *step.begins, step.below)]
        asked += [claim for claim, _ in step.values]
    for claim in asked:
        table.formula(claim.of)
    made = _end_as_made(step, table, lambda shown: others.setdefault(id(shown), _Table()))
    for claim, of in made.asked:
        if not _alike(table, claim, of):
            raise ChemError(_not_alike(claim))
    if isinstance(step, EndsStep):
        _start_values(step, table)
    return [_alike(table, claim, of) for claim, of in zip(step.facts, made.facts, strict=True)]


def _window_alike(step: Any, table: _Table, others: dict[int, _Table]) -> list[bool]:
    """`_read_alike` of `over` or `inside` (ADR 148)."""
    from totum.prover.motions.extremes import OverStep

    asked = [proof.claim for proof in (*step.given, *step.begins)]
    if isinstance(step, OverStep):
        asked += [step.window.claim, *(claim for claim, _ in (*step.values, *step.rates))]
    else:
        asked.append(step.late.claim)
    for claim in asked:
        table.formula(claim.of)
    made = _window_as_made(step, table, lambda shown: others.setdefault(id(shown), _Table()))
    for claim, of in made.asked:
        if not _alike(table, claim, of):
            raise ChemError(_not_alike(claim))
    if isinstance(step, OverStep):
        _start_values(step, table)
        _rate_values(step, table)
    return [_alike(table, claim, of) for claim, of in zip(step.facts, made.facts, strict=True)]


def _not_alike(claim: Claim) -> str:
    """Why a claim at these arguments is not used, and what to do."""
    return (
        f"the second checker writes '{claim}' in another way at these arguments, and has no rule "
        "that the two are the same: show this for plain unknowns, and put the arguments in with "
        "theorem.where([(a, ...)]), which takes none that is in the angle of a wave"
    )
