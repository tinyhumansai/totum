"""Going through one proof from its end, and writing each fact before whatever uses it.

`_Writer` keeps the steps of one proof at one moment. A fact is written once, however many parts
of the proof rest on it, and what a rule needs is written first. This module has the writing of
each kind of proof (a sum of products, a root, a use of a claim, a theorem, a window, or a law, an
integral, an increase along a motion, an exact witness), `_Inside` for a proof at any point between
two ends, and the small helpers that the writers of statements share.
"""

from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from fractions import Fraction
from typing import TYPE_CHECKING, Any

from totum.certificates.atoms import _COMPLEX_GAMMA, _atoms_in, _jet_dependencies
from totum.certificates.claimed_values import _valued
from totum.certificates.formulas import _change, _reachable, _window_parts
from totum.certificates.placed import _total_integral
from totum.certificates.points import _RUNS_HERE
from totum.certificates.polynomials import _made_of, _power, _times
from totum.certificates.steps import _USED_WITH_PREMISES
from totum.prover.core.arithmetic import _written_out
from totum.prover.core.claims import Claim
from totum.prover.core.placement import _itself, _number_conclusions, _number_premises
from totum.prover.core.premises import Premise, _about_what_runs
from totum.prover.core.search import _not_zero, _shown
from totum.prover.core.state import _Name, _names, _now
from totum.prover.core.substitution import _one_put_in, _put_in
from totum.prover.core.unknowns import Unknown, _all_names_in, _is_unknown, _key, _mentions
from totum.prover.integrals.records import _between_given, _ends_gap, _ordered_ends
from totum.prover.intervals import Increase
from totum.prover.motion import Shown
from totum.prover.proofs import (
    AtPoint,
    ByLeast,
    ByRates,
    ByRoot,
    Ended,
    FromCircle,
    FromClaim,
    FromLaw,
    FromName,
    FromWhole,
    FromWindow,
    Kept,
    NotZero,
    PolynomialProof,
    Proof,
    Sum,
    Use,
    _Fact,
    _Part,
)
from totum.prover.witness.at_the_end import (
    _alone_name,
    _end_as_made,
    _jet_as_made,
    _rate_values,
    _start_values,
    _window_as_made,
)
from totum.prover.witness.table import (
    _ONE,
    NotWritten,
    Polynomial,
    Step,
    _alone,
    _data,
    _digits_of,
    _Table,
)

if TYPE_CHECKING:
    from totum.prover.witness.book import Book


class _Writer:
    """The steps of one proof, at one moment. `whole` says which claims may be taken as they are."""

    def __init__(
        self,
        book: Book,
        table: _Table,
        whole: Callable[[Claim], bool],
        moving: frozenset[int] = frozenset(),
        moves: set[int] | None = None,
    ) -> None:
        self.book, self.table, self.whole, self.moving = book, table, whole, moving
        self.moves = moves or set()
        self.steps: list[Step] = []
        self.count = 0
        self.exist: set[int] = set()
        self.claims: dict[int, int] = {}
        self.proofs: dict[int, int] = {}
        self.signs: dict[tuple[int, str], int] = {}
        self.keep: list[object] = []
        """What the numbers in the tables above are the `id` of, so that none is used again."""
        self.runners: frozenset[int] = frozenset()
        """The names that run around this proof: in a proof for any one number between two ends,
        that number, and that of each such proof around it. No premise about one is read here."""

    def add(self, *step: Any) -> int:
        """Write a step that adds one fact, and give the number of that fact."""
        self.steps.append(list(step))
        self.count += 1
        return self.count - 1

    @contextmanager
    def within(self, given: Sequence[Claim]) -> Iterator[None]:
        """Ask the prover with this much given."""
        before, moving = _now.given[:], _now.moving
        _now.given[:], _now.moving = given, self.moving
        try:
            yield
        finally:
            _now.given[:], _now.moving = before, moving

    # --- What has a value. ---

    def let_exist(self, atoms: set[int], given: Sequence[Claim]) -> None:
        """Show that each of these atoms has a value."""
        for atom in sorted(atoms):
            if not self.make_exist(atom, given):
                raise NotWritten("no proof was found that a part of a formula has a value")

    def make_exist(self, atom: int, given: Sequence[Claim]) -> bool:
        """Show that one atom has a value, if that can be done."""
        one = self.table.atoms[atom]
        if one.kind in ("unknown", "open", "box_root") or atom in self.exist:
            return True
        if one.kind == "follow":
            # It has a value only by the step that gives it one, such as `ends` (ADR 119), or as
            # it is in the rates of the motion, which has them at every moment.
            if atom in self._closed(self.moves):
                self.steps.append(["moving"])
                self.exist |= self._closed(self.moves)
                return True
            made_of = self.table.made_of[atom]
            for claim in given:
                step = claim.shown_by
                used = isinstance(step, Use) and atom in _atoms_in(self.table.formula(claim.of))
                if used or (isinstance(step, Ended) and made_of.number in step.valued):
                    self.claim(claim, given)
                    return atom in self.exist
            return False
        if one.kind == "integral" and one.opaque:
            self.let_exist(set(_window_parts(one)), given)
            self.exist.add(atom)
            return True
        if one.kind == "integral":
            self.integral_step(atom, given)
            return True
        if one.kind == "least":
            self.least_step(atom, 0, given)
            return True
        if one.kind in ("pi", "whole", "whole_turn"):
            self.exist.add(atom)
            return True
        if one.kind in _COMPLEX_GAMMA:
            reasons = self.complex_gamma_reasons(atom, given)
            self.add("complex_gamma_value", atom, reasons)
            self.exist.add(atom)
            return True
        if one.kind in ("sin", "cos", "atan", "erf_integral", "jet") or (
            one.bound is not None and one.bound.total
        ):
            # A bound of polynomials in jets has a value where its members have one, as a jet
            # has (ADR 147).
            by_members = one.kind == "jet" or one.bound is not None
            parts = _jet_dependencies(one) if by_members else _atoms_in(one.of)
            if not all(self.make_exist(part, given) for part in sorted(parts)):
                return False
            self.exist.add(atom)
            return True
        if one.kind == "partials":
            # Any other has a value only by a step that gives it one, as `all_partials`.
            return False
        if not all(self.make_exist(part, given) for part in sorted(_atoms_in(one.of))):
            return False
        if one.kind == "exp":
            # e to a power has a value wherever the power does, and is above zero there.
            self.signs[atom, "exp"] = self.add("exp", atom)
            self.exist.add(atom)
            return True
        moves = atom in self._closed(self.moves)
        # In a motion, all that is in the rates has a value. So a long search for why is only for
        # what they do not have, and for what is given just so, which says more.
        why = self.why_it_exists(atom, given) if not moves or self._is_given(atom, given) else None
        if why is None and moves:
            self.steps.append(["moving"])
            self.exist |= self._closed(self.moves)
            return True
        if why is None:
            return self.had_a_value(atom, given)
        fact = self.add("exists", atom, why)
        self.exist.add(atom)
        if one.kind == "root":
            self.signs[atom, "root"] = fact
        if one.kind == "log":
            self.signs[atom, "log"] = fact
        return True

    def had_a_value(self, atom: int, given: Sequence[Claim]) -> bool:
        """Take the fact of `ends`, `at_end` or a derivative that gives a root, a log, or one over
        something its value, if one of those given does (ADR 134)."""
        for claim in given:
            step = claim.shown_by
            if (
                isinstance(step, Ended)
                and step.defined
                and atom in self._closed(_atoms_in(self.table.formula(claim.of)))
            ):
                self.claim(claim, given)
                return atom in self.exist
        return False

    def complex_gamma_reasons(self, atom: int, given: Sequence[Claim]) -> list[int]:
        """Write the domain proof for each argument of a complex Gamma rule."""
        rule = self.table.made_of[atom].complex_rule
        for arg in self.table.atoms[atom].members:
            self.let_exist(_atoms_in(arg), given)
        reasons = []
        for condition in rule.conditions:
            with self.within(given):
                proof = condition.proof()
            if proof is None:
                raise NotWritten("a complex Gamma condition was not proved")
            reasons.append(self.proof(proof))
        return reasons

    def _is_given(self, atom: int, given: Sequence[Claim]) -> bool:
        """Whether a claim is about just what an atom is a root of, or one over, up to a number."""
        of = self.table.atoms[atom].of
        for claim in given:
            one = self.table.formula(claim.of)
            if one.keys() == of.keys() and len({one[m] / of[m] for m in of}) == 1:
                return True
        return False

    def _closed(self, atoms: set[int]) -> set[int]:
        found, waiting = set(), list(atoms)
        while waiting:
            atom = waiting.pop()
            if atom not in found:
                found.add(atom)
                one = self.table.atoms[atom]
                if one.kind == "integral":
                    waiting += [*_atoms_in(one.value), *(_window_parts(one) if one.opaque else [])]
                elif one.kind in (*_COMPLEX_GAMMA, "jet", "follow", "partials"):
                    waiting += [part for arg in one.members for part in _atoms_in(arg)]
                else:
                    waiting += _atoms_in(one.of)
        return found

    def why_it_exists(self, atom: int, given: Sequence[Claim]) -> int | None:
        """A fact that gives an atom its value: what is under a root, or is divided by."""
        given = self.without(atom, given)
        made_of = self.table.made_of[atom]
        if self.table.atoms[atom].kind in ("gamma", "gamma_prime"):
            with self.within(given):
                found = _shown(made_of.analytic_of, True)
            return self.polynomial_proof(found, given) if found else None
        if self.table.atoms[atom].kind == "log":
            # A log has a value where what it is the log of is above zero.
            with self.within(given):
                found = _shown(made_of.log, True)
            return self.polynomial_proof(found, given) if found else None
        if self.table.atoms[atom].kind == "root":
            with self.within(given):
                found = _shown(made_of.square, False, made_of.squares)
            return self.polynomial_proof(found, given) if found else None
        base, squared = made_of
        if squared is not None:
            return self.positive(atom, given)
        with self.within(given):
            why = _not_zero(base)
        return self.not_zero(why, given) if why else None

    def without(self, atom: int, given: Sequence[Claim]) -> list[Claim]:
        """The claims that have a value whether an atom has one or not. Only those can show that."""
        return [
            claim
            for claim in given
            if atom not in self._closed(_atoms_in(self.table.formula(claim.of)))
        ]

    def positive(self, atom: int, given: Sequence[Claim]) -> int | None:
        """That what an atom is one over is above zero."""
        if (atom, "base") not in self.signs:
            base, squared = self.table.made_of[atom]
            everything, given = given, self.without(atom, given)
            with self.within(given):
                found = _shown(base, True)
                why = _not_zero(squared) if not found and squared is not None else None
            if found:
                fact = self.polynomial_proof(found, given)
            elif why:
                fact = self.add("square", self.not_zero(why, given))
            else:
                ended = self.sign_at_the_end(base, everything)
                if ended is None:
                    return None
                fact = ended
            self.signs[atom, "base"] = fact
        return self.signs[atom, "base"]

    def sign_at_the_end(self, base: Polynomial, given: Sequence[Claim]) -> int | None:
        """That a divisor of a fact of `ends`, `at_end` or a derivative is above zero, by the proof
        that the step keeps for it, if one of them has it (ADR 134)."""
        for claim in given:
            if isinstance(claim.shown_by, Ended):
                proof = claim.shown_by.signs.get(_key(base))
                if proof is not None:
                    return self.polynomial_proof(proof, given)
        return None

    def above_zero(self, atom: int, power: int, given: Sequence[Claim]) -> list[int]:
        """Facts whose product is a power of one over something, and that are all above zero."""
        self.let_exist(_atoms_in(_alone(atom)), given)
        base = self.positive(atom, given)
        if base is not None:
            if (atom, "inverse") not in self.signs:
                parts = [["1", [-1, base], []], ["1", [], []]]
                self.signs[atom, "inverse"] = self.add("absurd", ">", _data(_alone(atom)), parts)
            return [self.signs[atom, "inverse"]] * power
        if power % 2:
            raise NotWritten("no proof was found of the sign of what a formula is divided by")
        if (atom, "inverse square") not in self.signs:
            self.signs[atom, "inverse square"] = self.add("square", self.inverse_not_zero(atom))
        return [self.signs[atom, "inverse square"]] * (power // 2)

    def inverse_not_zero(self, atom: int) -> int:
        """That one over something is not zero, as the product of the two is 1."""
        one = self.add("sum", ">", _data(_ONE), [["1", [], []]])
        return self.add("nonzero", _data(_alone(atom)), _data(self.table.atoms[atom].of), one)

    def integral_step(self, atom: int, given: Sequence[Claim]) -> int:
        """The fundamental theorem for one integral: it is its antiderivative at the ends."""
        if (atom, "integral") not in self.signs:
            one = self.table.atoms[atom]
            needed = _atoms_in(one.value)
            if not one.between:
                # With a log, a root, or a division, these have a value only between the ends.
                needed |= _atoms_in(one.of) | _atoms_in(one.antiderivative)
            for poly in (*one.rates.values(), *one.at_from.values(), *one.at_to.values()):
                needed |= _atoms_in(poly)
            self.let_exist(needed, given)
            made = self.table.made_of[atom]
            if one.against is not None and set(one.rates) != {one.by}:
                # An unknown changes along it, so its two ends have to be shown to differ.
                gap = _ends_gap(made.integral)
                with self.within(given):
                    found = _shown(gap, True) or _shown({m: -c for m, c in gap.items()}, True)
                if not found:
                    raise NotWritten("no proof was found that the ends of an integral differ")
                apart = self.polynomial_proof(found, given)
                self.signs[atom, "integral"] = self.add("integral", atom, apart)
            elif one.between:
                self.signs[atom, "integral"] = self.add(
                    "integral", atom, *self.between_ends(atom, given)
                )
            else:
                self.signs[atom, "integral"] = self.add("integral", atom)
            self.exist.add(atom)
        return self.signs[atom, "integral"]

    def between_ends(self, atom: int, given: Sequence[Claim]) -> tuple[int, list[Step]]:
        """For an integral with a log, a root, or a division: that its ends are in order, and a
        proof that all of it has a value for any one number of its parameter between them.

        That proof is written apart, as the one inside `increases` is. It begins with where the
        parameter is, and takes from the facts around it only what says nothing of the parameter.
        """
        one, made = self.table.atoms[atom], self.table.made_of[atom].integral
        with self.within(given):
            ends = _ordered_ends(made)
            if ends is None:
                raise NotWritten("no proof was found that the ends of an integral are in order")
            low, high = ends
            way = 1 if low is made.at_from[made.by.number] else -1
            gap = {m: way * c for m, c in _ends_gap(made).items()}
            found = _shown(gap, False, quick=True)
            assert found is not None
            between = _between_given(made, low, high)
        ordered = self.polynomial_proof(found, given)
        inside = _Inside(self, made.by.number, (between[0], between[1]), between[2:], given)
        needed: set[int] = set()
        _change(self.table.atoms, one.antiderivative, one.rates, needed)
        needed |= _made_of(self.table.atoms, one.of, one.antiderivative)
        inside.let_exist(needed, between)
        return ordered, inside.steps

    def least_step(self, atom: int, which: int, given: Sequence[Claim]) -> int:
        """What a least is, as one fact: not above one member, or the product of the gaps is 0."""
        if (atom, f"least {which}") not in self.signs:
            one = self.table.atoms[atom]
            self.let_exist({a for member in one.members for a in _atoms_in(member)}, given)
            self.signs[atom, f"least {which}"] = self.add("least", atom, which)
            self.exist.add(atom)
        return self.signs[atom, f"least {which}"]

    def base_above_zero(self, atom: int, power: int, given: Sequence[Claim]) -> list[int]:
        """Facts whose product is a power of what an atom is one over, all above zero."""
        base = self.positive(atom, given)
        if base is not None:
            return [base] * power
        if power % 2:
            raise NotWritten("no proof was found of the sign of what a formula is divided by")
        if (atom, "base square") not in self.signs:
            with self.within(given):
                why = _not_zero(self.table.made_of[atom][0])
            if why is None:
                raise NotWritten("no proof was found that a formula does not divide by zero")
            self.signs[atom, "base square"] = self.add("square", self.not_zero(why, given))
        return [self.signs[atom, "base square"]] * (power // 2)

    # --- Claims. ---

    def claim(self, claim: Claim, given: Sequence[Claim]) -> int:
        """The fact that a claim among those given is true."""
        if id(claim) in self.claims:
            return self.claims[id(claim)]
        if isinstance(claim.shown_by, Proof):
            fact = self.proof(claim.shown_by)
        elif isinstance(claim.shown_by, Use):
            fact = self.use(claim.shown_by, self._before(claim, given))
            # What it says has a value here, and so has each number that a motion defines in it.
            formula = self.table.formula(claim.of)
            self.exist |= {a for a in _atoms_in(formula) if self.table.atoms[a].kind == "follow"}
        elif isinstance(claim.shown_by, Kept):
            fact = self.kept(claim, claim.shown_by, given)
        elif isinstance(claim.shown_by, ByRates):
            fact = self.by_rates(claim)
        elif isinstance(claim.shown_by, AtPoint):
            fact = self.at_point(claim.shown_by, given, claim)
        elif isinstance(claim.shown_by, Ended):
            fact = self.ended(claim.shown_by, given)
        else:
            fact = self._taken(claim, self._before(claim, given))
        self.claims[id(claim)] = fact
        self.keep.append(claim)
        return fact

    def ended(self, why: Ended, given: Sequence[Claim]) -> int:
        """A fact of `ends`, `at_end`, or of a derivative: the step is written once (ADR 119)."""
        # Imported here: the steps are records of `motions/follows.py`, which uses the prover.
        from totum.prover.motions.extremes import InsideStep, OverStep
        from totum.prover.motions.follows import AtEndStep, EndsStep, JetStep

        step = why.step
        if id(step) not in self.proofs:
            # What the step rests on was given before its first fact, and does not lean on it.
            place = next((n for n, one in enumerate(given) if _of_step(one, step)), len(given))
            given = given[:place]
            if isinstance(step, JetStep):
                for one in step.after:
                    self.claim(one, given)
                first = self.add("jet", self.table.name(step.name))
                for claim in step.facts:
                    self.table.formula(claim.of)
                # The derivative has a value, and so has each atom of its fact as the checker
                # makes it, as for `ends`: a log there may have one by nothing else (ADR 134).
                made = _jet_as_made(step.name, self.table)
                self.exist |= _reachable(self.table.atoms, made) | {self.table.name(step.name)}
            elif isinstance(step, OverStep | InsideStep):
                if isinstance(step, InsideStep):
                    for one in step.after:
                        self.claim(one, given)
                first = self.window_step(step, given)
            else:
                assert isinstance(step, EndsStep | AtEndStep)
                first = self.end_step(step, given)
            self.proofs[id(step)] = first
            self.keep.append(step)
        return self.proofs[id(step)] + why.which

    def end_step(self, step: Any, given: Sequence[Claim]) -> int:
        """Write `ends` or `at_end`, after the facts that it needs, and give its first fact."""
        from totum.prover.motions.follows import EndsStep

        d = step.definition
        index = self.table.definition(d)
        at = [self.table.formula(one) for one in step.at]
        self.let_exist({atom for one in at for atom in _atoms_in(one)}, given)

        def names(shown: Shown) -> tuple[int, list[int | None]]:
            number = self.book.number(shown)
            table = self.book.tables[number]
            own = (*d.unknowns, *d.arguments)
            return number, [table._names.get(one.number) for one in own]

        first, first_names = names(step.first)
        first_given = [self.proof(one) for one in step.first_given]
        if isinstance(step, EndsStep):
            goes, goes_names = names(step.goes)
            goes_given = [self.proof(one) for one in step.goes_given]
            begins = [self.proof(one) for one in step.begins]
            below = self.proof(step.below)
            values = [self.proof(step.values[n][1]) for n in _start_values(step, self.table)]
        # Every number at the end is an atom here, and so is each atom of what is said of them.
        for k in range(len(d.unknowns)):
            self.table.formula(d._entry(k, None, step.at))
        for claim in step.facts:
            self.table.formula(claim.of)
        if isinstance(step, EndsStep):
            # And each atom of the start of each unknown at the arguments, which the checker
            # works out whole, also where no fact has it: z - sqrt(k2) is 0 at a start sqrt(k2).
            for value in step.starts:
                self.table.formula(value)
        data = [_data(one) for one in at]
        if isinstance(step, EndsStep):
            self.steps.append(
                [
                    *("ends", index, data, first, first_names, first_given),
                    *(goes, goes_names, goes_given, begins, below),
                    *([values] if values else []),
                ]
            )
        else:
            self.steps.append(["at_end", index, data, first, first_names, first_given])
        start = self.count
        self.count += len(step.facts)
        for k in range(len(d.unknowns)):
            self.exist.add(self.table.name(_names[_alone_number(d._entry(k, None, step.at))]))
        made = _end_as_made(
            step, self.table, lambda shown: self.book.tables[self.book.number(shown)]
        )
        for formula in made.facts:
            self.exist |= _reachable(self.table.atoms, formula)
        return start

    def window_step(self, step: Any, given: Sequence[Claim]) -> int:
        """Write `over` or `inside` (ADR 148), after the facts that it needs, and give its first
        fact."""
        from totum.prover.motions.extremes import OverStep

        d = step.definition
        index = self.table.definition(d)
        at = [self.table.formula(one) for one in step.at]
        self.let_exist({atom for one in at for atom in _atoms_in(one)}, given)
        cited = self.book.number(step.cited)
        table = self.book.tables[cited]
        names = [table._names.get(one.number) for one in (*d.unknowns, *d.arguments)]
        shown_given = [self.proof(one) for one in step.given]
        begins = [self.proof(one) for one in step.begins]
        bound = _alone_name(step)
        self.table.name(bound)
        for claim in step.facts:
            self.table.formula(claim.of)
        # Each atom of the start of each unknown at the arguments, which the checker works out
        # whole, also where no fact has it.
        for value in step.starts:
            self.table.formula(value)
        data = [_data(one) for one in at]
        head = [index, step.place, data, cited, names, shown_given, begins, step.which]
        if isinstance(step, OverStep):
            window = self.proof(step.window)
            values = [self.proof(step.values[n][1]) for n in _start_values(step, self.table)]
            rates = [self.proof(step.rates[n][1]) for n in _rate_values(step, self.table)]
            record = ["over", *head, window, values or None, rates]
        else:
            record = ["inside", *head, self.proof(step.late)]
        made = _window_as_made(
            step, self.table, lambda shown: self.book.tables[self.book.number(shown)]
        )
        # The other side c(A), as the checker makes it, has a value before the step: it is made
        # of the arguments alone, and the step gives a value to the number alone.
        number = self.table.name(bound)
        self.let_exist(_atoms_in(made.facts[0]) - {number}, given)
        self.steps.append(record)
        start = self.count
        self.count += len(step.facts)
        self.exist.add(number)
        for formula in made.facts:
            self.exist |= _reachable(self.table.atoms, formula)
        return start

    def at_point(self, at: AtPoint, given: Sequence[Claim], claim: Claim) -> int:
        """A premise at every point, at one point: with formulas for its points, all at once.

        The instance is a fact only once each of its atoms has a value. A jet has one where its
        arguments have; e to a power of fixed numbers in it (ADR 123) is shown to have one first.
        """
        assert isinstance(at.premise, Premise)
        if _about_what_runs(at.premise, at.which, self.runners):
            # The search puts in no such premise (`premises._at_point`); this is so for any other
            # way.
            raise NotWritten(_RUNS_HERE)
        number = next(n for n, one in enumerate(self.table.premises) if one is at.premise)
        values = [self.table.formula(value) for value in at.at]
        self.let_exist({atom for value in values for atom in _atoms_in(value)}, given)
        made = _atoms_in(self.table.formula(claim.of))
        self.let_exist({atom for atom in made if self.table.atoms[atom].kind != "jet"}, given)
        whys = [self.proof(proof) for proof in at.where]
        # The jets of the premise, differentiated, are atoms of the statement, as the checker asks.
        self.table.formula(at.derived)
        data = [_data(value) for value in values]
        if at.axes:
            axes = [self.table.name(axis) for axis in at.axes]
            return self.add("differentiated", number, at.which, axes, data, whys)
        return self.add("at_point", number, at.which, data, whys)

    def by_rates(self, claim: Claim) -> int:
        """That something is not zero, as it times one over it is 1, and a rate has the latter."""
        base = self.table.inverse(claim.of.top)
        if base not in self.exist:
            self.steps.append(["moving"])
            self.exist |= self._closed(self.moves)
        one = self.add("sum", ">", _data(_ONE), [["1", [], []]])
        return self.add("nonzero", _data(self.table.formula(claim.of)), _data(_alone(base)), one)

    def _before(self, claim: Claim, given: Sequence[Claim]) -> list[Claim]:
        """What was given before a claim. Only that may show that the claim has a value."""
        for n, one in enumerate(given):
            if one is claim:
                return list(given[:n])
        raise NotWritten(f"'{claim}' is used and was never given")

    def _taken(self, claim: Claim, before: Sequence[Claim]) -> int:
        formula = self.table.formula(claim.of)
        whole = not all(self.make_exist(atom, before) for atom in sorted(_atoms_in(formula)))
        if whole and not self.whole(claim):
            raise NotWritten(f"no proof was found that '{claim}' has a value")
        fact = self.add("given", claim.kind, _data(formula), whole)
        if whole:
            self.exist |= self._closed(_atoms_in(formula))
        return fact

    def fact(self, fact: _Fact, given: Sequence[Claim]) -> int:
        """One of the facts that a sum is made of."""
        if id(fact) in self.proofs:
            return self.proofs[id(fact)]
        why = fact.why
        if isinstance(why, Sum):
            found = self.polynomial_proof(why, given)
        elif isinstance(why, FromCircle):
            # The checker knows the circle itself, so no parts are needed.
            formula = self.table.polynomial(fact.of)
            self.let_exist(_atoms_in(formula), given)
            found = self.add("sum", "==", _data(formula), [])
        elif isinstance(why, FromClaim):
            found = self._from_claim(fact, why, given)
        elif isinstance(why, FromName):
            found = self._from_name(fact, why, given)
        elif isinstance(why, FromWindow):
            found = self._from_window(fact, why, given)
        elif isinstance(why, FromWhole):
            found = self._from_whole(why, given)
        elif isinstance(why, FromLaw):
            found = self._from_law(fact, why, given)
        else:
            raise NotWritten("a fact does not say where it is from")
        self.proofs[id(fact)] = found
        self.keep.append(fact)
        return found

    def _from_claim(self, fact: _Fact, why: FromClaim, given: Sequence[Claim]) -> int:
        known = self.claim(why.claim, given)
        twice = 1
        if why.claim.kind == "!=":  # The fact is about its square, which is above zero.
            known, twice = self.add("square", known), 2
        facts = [known]
        if not why.split:
            for key, power in why.claim.of.below.items():
                facts += self.base_above_zero(self.table.inverse(key.base), twice * power, given)
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        kind = ">" if fact.strict else ">="
        return self.add("sum", kind, _data(formula), [["-1" if why.turned else "1", facts, []]])

    def _from_whole(self, why: FromWhole, given: Sequence[Claim]) -> int:
        """`P - 1 >= 0` from `P > 0`, for a whole number P: the checker's step `whole` (ADR 39)."""
        above = self.fact(why.above, given)
        formula = self.table.polynomial(why.above.of)
        self.let_exist(_atoms_in(formula), given)
        return self.add("whole", _data(formula), above)

    def _from_window(self, fact: _Fact, why: FromWindow, given: Sequence[Claim]) -> int:
        """The window rule: the three orders of the ends are facts, or the same formula twice."""
        inner, outer = self.table.name(why.inner), self.table.name(why.outer)
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        orders = []
        for premise in why.premises:
            if premise is None:
                orders.append(self.add("sum", ">=", _data({}), []))
            else:
                orders.append(self.fact(premise, given))
        return self.add("window", inner, outer, *orders)

    def _from_law(self, fact: _Fact, why: FromLaw, given: Sequence[Claim]) -> int:
        """A law of e and log. Each has a step in the checker, which works out what it says."""
        atoms = [self.table.name(one) for one in why.names]
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        steps = {
            "exp add": "exp_add",
            "exp zero": "exp_zero",
            "exp log": "exp_log",
            "log exp": "log_exp",
        }
        if why.says in ("gamma increasing", "gamma decreasing"):
            assert why.fact is not None
            return self.add(
                "gamma_prime_sign",
                atoms[0],
                self.fact(why.fact, given),
                why.says == "gamma increasing",
            )
        if why.fact is not None:
            return self.add(why.says.replace(" ", "_"), *atoms, self.fact(why.fact, given))
        if why.says == "exp midpoint":
            return self.add("exp_midpoint", *atoms)
        same = self.add(steps[why.says], *atoms)
        return self.add("sum", ">=", _data(formula), [["-1" if why.turned else "1", [same], []]])

    def _from_name(self, fact: _Fact, why: FromName, given: Sequence[Claim]) -> int:
        atom = self.table.name(why.name)
        formula = self.table.polynomial(fact.of)
        self.let_exist(_atoms_in(formula), given)
        if why.says in ("box lower", "box upper"):
            return self.add("box_bound", atom, why.says == "box upper")
        if why.says in ("box equation", "box equation turned"):
            root = why.name.box_root
            assert root is not None
            coordinates = [self.table.name(_names[n]) for n in root.numbers]
            same = self.add("box_equation", coordinates, why.index)
            sign = "1" if why.says == "box equation" else "-1"
            return self.add("sum", ">=", _data(formula), [[sign, [same], []]])
        if why.says in ("complex equation", "complex equation turned"):
            rule = why.name.complex_rule
            assert rule is not None
            for dependency in rule.dependencies:
                self.let_exist(_atoms_in(self.table.formula(dependency)), given)
            reasons = self.complex_gamma_reasons(atom, given)
            same = self.add("complex_gamma_equation", atom, why.index, reasons)
            sign = "1" if why.says == "complex equation" else "-1"
            return self.add("sum", ">=", _data(formula), [[sign, [same], []]])
        if why.says in ("integral", "integral turned"):
            same = self.integral_step(atom, given)
            number = "1" if why.says == "integral" else "-1"
            return self.add("sum", ">=", _data(formula), [[number, [same], []]])
        if why.says in ("least", "least turned"):
            same = self.least_step(atom, why.index, given)
            number = "1" if why.says == "least" else "-1"
            return self.add("sum", ">=", _data(formula), [[number, [same], []]])
        if why.says in ("one", "one turned"):
            return self.add("sum", ">=", _data(formula), [])
        if why.name.exp is not None:
            if why.says == "sign":
                if (atom, "exp") not in self.signs:
                    # It has a value as the motion gives it one, and is above zero for all that.
                    self.signs[atom, "exp"] = self.add("exp", atom)
                return self.signs[atom, "exp"]
            return self.add("exp_bound", atom)
        if why.says == "pi sign":
            return self.add("pi_positive", atom)
        if why.says in ("pi lower", "pi upper"):
            if (atom, why.says) not in self.signs:
                side = why.says.removeprefix("pi ")
                self.signs[atom, why.says] = self.add("pi_between", atom, side)
            return self.signs[atom, why.says]
        if why.says == "gamma sign":
            return self.add("gamma_positive", atom)
        if why.name.log is not None:
            if why.says in ("log lower", "log upper"):
                lower = why.says == "log lower"
                endpoint = fact.of.get((), Fraction(0))
                return self.add(
                    "log_enclosure",
                    atom,
                    "lower" if lower else "upper",
                    str(-endpoint if lower else endpoint),
                )
            return self.add("log_bound", atom)
        if why.name.inverse is not None:
            [found] = self.above_zero(atom, 1, given)
            return found
        if why.name.square is not None:
            if (atom, "root") not in self.signs:
                # It was taken to have a value. Then what it is the root of is its square.
                of = self.table.atoms[atom].of
                square = self.add("sum", ">=", _data(of), [["1", [], [_data(_alone(atom))]]])
                self.signs[atom, "root"] = self.add("exists", atom, square)
            return self.signs[atom, "root"]
        if why.says == "below bound":
            return self.add("below", atom)
        if why.says.startswith("between"):
            return self.add("between_bound", atom, 0 if why.says.endswith("lower") else 1)
        bound = self.add("above", atom)
        if why.says == "bound":
            return bound
        parts = [["1", [bound], []], [str(why.name.above), [], []]]
        return self.add("sum", ">", _data(formula), parts)

    # --- Proofs. ---

    def polynomial_proof(self, proof: PolynomialProof, given: Sequence[Claim]) -> int:
        """That a polynomial is above zero, or not below it."""
        if id(proof) in self.proofs:
            return self.proofs[id(proof)]
        goal, kind = self.table.polynomial(proof.goal), ">" if proof.strict else ">="
        self.let_exist(_atoms_in(goal), given)
        if isinstance(proof, ByLeast):
            members = [self.polynomial_proof(one, given) for one in proof.members]
            atom = self.table.name(proof.name)
            self.let_exist({atom}, given)
            found = self.add("lower", kind, _data(goal), atom, members)
        elif isinstance(proof, ByRoot):
            larger = self.polynomial_proof(proof.larger, given)
            gap = self.polynomial_proof(proof.gap, given)
            # With goal = a + b, t = -goal, and a the larger: t^2 + 2 t a + (a^2 - b^2) is 0.
            parts = [["1", [-1, -1], []], ["2", [-1, larger], []], ["1", [gap], []]]
            found = self.add("absurd", kind, _data(goal), parts)
        else:
            written = [self._part(part, proof.against, given) for part in proof.parts]
            word = "sum" if proof.against is None else "absurd"
            found = self.add(word, kind, _data(goal), written)
        self.proofs[id(proof)] = found
        self.keep.append(proof)
        return found

    def _part(self, part: _Part, against: _Fact | None, given: Sequence[Claim]) -> list[Any]:
        number, facts, squares = part
        roots = [self.table.polynomial(one) for one in squares]
        for one in roots:
            self.let_exist(_atoms_in(one), given)
        known = [
            -1 if one is against else self.fact(one, given)
            for one in self._unpacked(facts, against)
        ]
        return [str(number), known, [_data(one) for one in roots]]

    def _unpacked(self, facts: Sequence[_Fact], against: _Fact | None) -> list[_Fact]:
        """The facts of a part, where a product that has `against` in it is put as its factors.

        `against` is only a fact in the proof that it is not so. A product of it with others is
        a part in that proof, and its factors are what the checker takes, so a product that has
        it is not a fact of its own.
        """
        found: list[_Fact] = []
        for one in facts:
            why = one.why
            if (
                against is not None
                and isinstance(why, Sum)
                and why.against is None
                and len(why.parts) == 1
                and why.parts[0][0] == 1
                and not why.parts[0][2]
                and self._has(why.parts[0][1], against)
            ):
                found += self._unpacked(why.parts[0][1], against)
            else:
                found.append(one)
        return found

    def _has(self, facts: Sequence[_Fact], against: _Fact) -> bool:
        """Whether `against` is one of these facts, or a factor of a product among them."""
        for one in facts:
            why = one.why
            if one is against:
                return True
            if (
                isinstance(why, Sum)
                and len(why.parts) == 1
                and not why.parts[0][2]
                and self._has(why.parts[0][1], against)
            ):
                return True
        return False

    def not_zero(self, why: NotZero, given: Sequence[Claim]) -> int:
        """That a polynomial is not zero."""
        goal = self.table.polynomial(why.of)
        self.let_exist(_atoms_in(goal), given)
        if why.by is not None:
            shown = self.polynomial_proof(why.by, given)
            return self.add("nonzero", _data(goal), _data({(): Fraction(why.sign)}), shown)
        if why.claim is not None:
            known = self.claim(why.claim, given)
            monomial = next(iter(goal))
            # The claim is a multiple of it, over what the claim is divided by.
            times = self.table.polynomial(_written_out(why.claim.of.top))
            part: Polynomial = {(): times[monomial] / goal[monomial]}
            for key, power in why.claim.of.below.items():
                part = _times(part, _power(_alone(self.table.inverse(key.base)), power))
            return self.add("nonzero", _data(goal), _data(part), known)
        if why.root_of is not None:
            inside = self.not_zero(why.root_of, given)
            # With a goal of c r, for a root r, that is c r times r / c.
            [(monomial, number)] = goal.items()
            return self.add("nonzero", _data(goal), _data({monomial: 1 / number}), inside)
        [(monomial, number)] = why.of.items()
        one = self.add("sum", ">", _data(_ONE), [["1", [], []]])
        known_numbers = [self.add("nonzero", _data({(): number}), _data({(): 1 / number}), one)]
        for factor, (_, power) in zip(why.factors, monomial, strict=True):
            known_numbers += [self.not_zero(factor, given)] * power
        return self.add("factors", _data(goal), known_numbers)

    def increase(self, proof: Increase) -> int:
        """That a polynomial does not fall between two ends, as its rate does not fall below zero.

        The proof of the rate is written apart, in a run that begins with two facts: that the
        runner is not below the start and not above the end. Of the facts around it, it takes only
        those that say nothing of the runner, with the step `import`.
        """
        assert proof.variable is not None and proof.start is not None and proof.end is not None
        assert proof.of is not None and proof.ordered is not None and proof.inner is not None
        assert proof.seeds is not None
        ordered = self.proof(proof.ordered)
        assert proof.seeds is not None
        runner_name = _runner_number(proof.variable)
        inside = _Inside(self, runner_name, proof.seeds, proof.outside, proof.given)
        steps = inside.end(proof.inner, self._valued_inside(proof))
        runner = self.table.name(_names[_runner_number(proof.variable)])
        # A wave at an end may be made from the two waves of another angle, and the circle can
        # leave only one of them in what is claimed. The second checker needs both in the list.
        for name in _all_names_in(proof.claim.of.top):
            if name.trig is not None and name.partner is not None:
                self.table.name(_names[name.partner])
        return self.add(
            "increases",
            runner,
            _data(self.table.formula(proof.start)),
            _data(self.table.formula(proof.end)),
            _data(self.table.formula(proof.of)),
            ordered,
            steps,
            proof.strict,
        )

    def _valued_inside(self, proof: Increase) -> set[int]:
        """The atoms that the proof of a rate gives a value, though the rate may not name them.

        The second checker asks that every atom of the formula has a value at each point between
        the ends. A root and one over something are in their own rates, so the proof of the rate
        gives them one. e to a power and a log may not be: the rate of `log(u b) - log(u)` is zero.
        And the rate of a log that changes is over what it is the log of, so the checker looks for
        the atom of one over that, whether the prover wrote the rate with it or not.
        """
        assert proof.of is not None
        runner = _runner_number(proof.variable)
        names = _all_names_in(proof.of.top, *(key.base for key in proof.of.below))
        if not any(
            name.exp is not None or name.log is not None or name.analytic is not None
            for name in names
        ):
            return set()
        needed = set(_atoms_in(self.table.formula(proof.of)))
        for name in names:
            if name.log is not None and name.arg is not None and _mentions(name.arg, {runner}):
                needed.add(self.table.inverse(name.log))
        return needed

    def proof(self, proof: Proof) -> int:
        """A whole proof of a claim, whose formula is its top times one over what is below."""
        if id(proof) in self.proofs:
            return self.proofs[id(proof)]
        given, claim = proof.given, proof.claim
        formula = self.table.formula(claim.of)
        self.let_exist(_atoms_in(formula), given)
        below = [(self.table.inverse(key.base), power) for key, power in claim.of.below.items()]
        if isinstance(proof, Increase):
            found = self.increase(proof)
        elif isinstance(proof.by, NotZero):
            factors = [self.not_zero(proof.by, given)]
            for atom, power in below:
                factors += [self.inverse_not_zero(atom)] * power
            found = self.add("factors", _data(formula), factors)
        elif not proof.by:
            found = self.add("sum", "==", _data(formula), [])
        else:
            facts = [self.polynomial_proof(one, given) for one in proof.by]
            if claim.kind == "==":
                goal = self.table.polynomial(proof.by[0].goal)
                facts = [self.add("equal", _data(goal), *facts)]
            if not proof.split:
                for atom, power in below:
                    facts += self.above_zero(atom, power, given)
            found = self.add("sum", claim.kind, _data(formula), [["1", facts, []]])
        self.proofs[id(proof)] = found
        self.keep.append(proof)
        return found

    def end(self, proof: Proof, needed: set[int] | None = None) -> list[Step]:
        """All steps of a proof that ends with its claim, in which these atoms too have a value."""
        self.let_exist(needed or set(), proof.given)
        fact = self.proof(proof)
        if fact != self.count - 1:
            formula = _data(self.table.formula(proof.claim.of))
            if proof.claim.kind == "!=":
                self.add("nonzero", formula, _data(_ONE), fact)
            else:
                self.add("sum", proof.claim.kind, formula, [["1", [fact], []]])
        return self.steps

    # --- Other statements. ---

    def use(self, use: Use, given: Sequence[Claim]) -> int:
        """What a theorem about numbers says here, if it takes no premise at every point."""
        if use.shown.everywhere:
            raise NotWritten(_USED_WITH_PREMISES)
        number = self.book.number(use.shown)
        table = self.book.tables[number]
        needs = [self.proof(one) for one in use.needs]
        needed = [
            table.formula(claim.of)
            for claim in (*_number_premises(use.shown), _number_conclusions(use.shown)[use.which])
        ]
        into = self.into(table, needed, use.by, given)
        return self.add("use", number, use.which, into, needs, self.bounds(table, use.bounds))

    def kept(self, claim: Claim, kept: Kept, given: Sequence[Claim]) -> int:
        """What an earlier induction over the same steps keeps, at the start, now, or next."""
        # The checker takes what they need only from before the first fact that one keeps.
        for one in given:
            if isinstance(one.shown_by, Kept):
                for need in one.shown_by.needs:
                    self.proof(need)
        number = self.book.number(kept.shown)
        table = self.book.tables[number]
        names = [
            self.table.name(made_of) if table.atoms[atom].kind == "unknown" else None
            for atom, made_of in enumerate(table.made_of)
        ]
        self.let_exist(_atoms_in(self.table.formula(claim.of)), self._before(claim, given))
        needs = [self.proof(one) for one in kept.needs]
        half = len(kept.shown.given)
        return self.add("kept", number, kept.which, kept.at, names, needs[:half], needs[half:])

    def bounds(self, table: _Table, shown: Mapping[int, Proof]) -> list[list[int]]:
        """That each unknown with a bound there is above it here, where it has one."""
        found = []
        for atom, made_of in enumerate(table.made_of):
            if table.atoms[atom].kind == "unknown" and table.atoms[atom].above is not None:
                if made_of.number in shown:
                    found.append([atom, self.proof(shown[made_of.number])])
                elif made_of.number not in self.moving:
                    found.append([atom, self.add("above", self.table.name(made_of))])
        return found

    def into(
        self,
        table: _Table,
        needed: Sequence[Polynomial],
        by: Mapping[int, Unknown],
        given: Sequence[Claim],
        *,
        motion: bool = False,
    ) -> list[Any]:
        """For each atom there, what stands for it here.

        With `motion`, the statement there is about a motion, and a field's jet there stands for
        the same jet at the arguments put in, as the checker asks (`Placed`).
        """
        wanted: set[int] = set()
        waiting = [atom for one in needed for atom in _atoms_in(one)]
        waiting.extend(n for n, atom in enumerate(table.atoms) if atom.above is not None)
        while waiting:
            atom = waiting.pop()
            if atom in wanted:
                continue
            wanted.add(atom)
            one = table.atoms[atom]
            if one.kind in (*_COMPLEX_GAMMA, "follow") or (motion and one.jet is not None):
                waiting.extend(part for arg in one.members for part in _atoms_in(arg))
            else:
                parts = one.value if one.kind == "integral" and _total_integral(one) else one.of
                waiting.extend(_atoms_in(parts))
        found: list[Any] = []
        for atom, made_of in enumerate(table.made_of):
            if atom not in wanted:
                found.append(None)
                continue
            kind = table.atoms[atom].kind
            of = Unknown(made_of[0], {}, ()) if kind == "inverse" else _itself(made_of)
            with self.within(given):
                if not _mentions(of, by):
                    value = of  # It is the same here, also where only the motion gives it a value.
                elif kind == "inverse":
                    value = 1 / _put_in(made_of[0], by)
                else:
                    value = _one_put_in(made_of, by, True, specialize_jets=motion)
            if kind == "inverse" and value is of:
                formula = _alone(self.table.inverse(*made_of))
            else:
                formula = self.table.formula(value)
            if kind == "follow":
                # It stands for the same number here, which the use gives a value (ADR 119).
                for n in _atoms_in(formula):
                    for member in self.table.atoms[n].members:
                        self.let_exist(_atoms_in(member), given)
                found.append(_data(formula))
                continue
            self.let_exist(_atoms_in(formula), given)
            if kind == "root":
                with self.within(given):
                    sign = Claim(value, ">=").proof()
                if sign is None:
                    raise NotWritten("no proof was found of the sign of a root")
                found.append([_data(formula), self.proof(sign)])
            else:
                found.append(_data(formula))
        return found


class _Inside(_Writer):
    """A proof for any point between two ends: a run of its own, with two facts to begin with.

    It is the proof of the rate in `increases`, and the proof that an integral with a log, a
    root, or a division has a value between its ends. `seeds` are the two facts of where the
    runner is, `outside` is what is given around it, and `given` is what the proof around it has.
    """

    def __init__(
        self,
        outer: _Writer,
        runner: int,
        seeds: Sequence[Claim],
        outside: Sequence[Claim],
        given: Sequence[Claim],
    ) -> None:
        super().__init__(outer.book, outer.table, lambda claim: False, outer.moving, outer.moves)
        self.outer, self.runner = outer, runner
        self.runners = outer.runners | {runner}
        self.outside, self.given_outside = tuple(outside), given
        for claim in seeds:
            self.claims[id(claim)] = self.count
            self.count += 1
            self.keep.append(claim)

    def claim(self, claim: Claim, given: Sequence[Claim]) -> int:
        """A seed, or a fact from outside that says nothing of the runner, or what was shown."""
        if id(claim) in self.claims:
            return self.claims[id(claim)]
        if any(claim is one for one in self.outside):
            if _mentions(claim.of, {self.runner}):
                raise NotWritten(
                    f"'{claim}' is about what runs, so it cannot be taken from outside"
                )
            fact = self.outer.claim(claim, self.given_outside)
            found = self.add("import", fact)
            self.claims[id(claim)] = found
            self.keep.append(claim)
            return found
        if claim.shown_by is None:
            raise NotWritten(f"'{claim}' is taken for true inside an interval")
        return super().claim(claim, given)


def _alone_number(one: Unknown) -> int:
    [(monomial, _)] = one.top.items()
    [(number, _)] = monomial
    return int(number)


def _witness_names(claims: Sequence[Claim]) -> list[_Name]:
    """The free unknowns in the claims to be checked against a witness."""
    return [
        name
        for name in _all_names_in(
            *(
                formula
                for claim in claims
                for formula in (claim.of.top, *(key.base for key in claim.of.below))
            )
        )
        if _is_unknown(name) or name.jet is not None
    ]


def _write_witness(
    table: _Table, names: Iterable[_Name], witness: Mapping[int, Fraction]
) -> list[list[int | str]]:
    """The exact value for each unknown, in the statement's atom numbers."""
    result: list[list[int | str]] = []
    for name in names:
        if name.number not in witness:
            raise NotWritten(f"the exact witness has no value for {name.text}")
        result.append([table.name(name), _digits_of(witness[name.number])])
    return result


def _of_step(claim: Claim, step: object) -> bool:
    """Whether a claim is a fact of this step of `ends`, `at_end` or a derivative."""
    return isinstance(claim.shown_by, Ended) and claim.shown_by.step is step


def _runner_number(variable: object) -> int:
    """The number of the name of an unknown that runs."""
    assert isinstance(variable, Unknown)
    [(monomial, _)] = variable.top.items()
    [(number, _)] = monomial
    return int(number)


def _one_of(claims: Sequence[Claim]) -> Callable[[Claim], bool]:
    return lambda claim: any(claim is one for one in claims)


def _proofs(shown: Shown) -> list[Proof]:
    """The proofs of a statement whose rule has only proofs at one moment."""
    found = [one for one in shown.proofs if isinstance(one, Proof)]
    if len(found) != len(shown.proofs):
        raise NotWritten(f"a proof is of a kind that `{shown.rule}` does not have")
    return found


def _defined(book: Book, table: _Table, premise: Premise, given: Sequence[Claim]) -> list[Step]:
    """That each atom of each claim of a premise has a value, from what is given and its `where`
    alone, with its points as any numbers and its jets as they are (ADR 123). For a premise that
    is a polynomial in unknowns, whole numbers and jets there is nothing to show. Of one that a
    stated `same_for_all` claims, the numbers that a motion defines and the jets at them are left
    out, as the checker leaves them out: their value is claimed (ADR 156)."""
    whole = [*given, *premise.where]
    writer = _Writer(book, table, _one_of(whole))
    formulas = [table.formula(claim.of) for claim in premise.claims]
    atoms = {atom for of in formulas for atom in _atoms_in(of)}
    if premise.claimed and any(one.follow is not None for one in table.atoms):
        numbers, jets = _valued(table.atoms, _reachable(table.atoms, *formulas))
        atoms -= {*numbers, *jets}
    writer.let_exist(atoms, whole)
    return writer.steps
