"""`Book`: the theorems of a program, written down for `certificates/` to check.

A `Book` takes the theorems that a program proved, one at a time, and writes each one with its
proofs and the laws that it rests on, as the JSON that `certificates.check` reads. `_WRITE` says
which function writes each kind of statement. A proof that cannot be written is `NotWritten`.

Each statement that `add` and `add_law` write is checked as it is written, as the file will have it,
by the second checker's own session (`certificates.driver._Session`), under the same budget that the
checker will give it, and each statement that a theorem shows is printed there once (ADR 129). So
the prover refuses to write what the checker would refuse for being read, for its names, its
constructions, its words, or for work or size, in the checker's words. What a rule refuses
otherwise is written, and the checker says so when the file is checked again, as before. A
statement written by `number` alone, as a motion of the library writes one to check it at once with
`certificates.check`, is not checked twice.
"""

import json
from collections.abc import Callable, Iterator, Sequence
from contextlib import contextmanager
from dataclasses import replace
from typing import TYPE_CHECKING, Any

from totum.certificates import FORMAT
from totum.certificates.atoms import _atoms_in
from totum.certificates.core import Refused
from totum.certificates.driver import _Session
from totum.certificates.frees import _free, _Frees
from totum.certificates.lets import (
    _ALL_SIZE,
    _ALL_TOO_LARGE,
    _MOST,
    _SIZE,
    _STANDS,
    _TAKEN,
    _TOO_LARGE,
    _TOO_MANY,
    _ask_stands_for_enough,
    _bound_name,
)
from totum.certificates.polynomials import _atom, _weight
from totum.certificates.work import _TooMuchWork, unbounded
from totum.errors import ChemError
from totum.laws.derivations import LawApplication, LawDeclaration, law_placement
from totum.prover.core.cases import _a_case, _is_met
from totum.prover.core.claims import Claim
from totum.prover.core.placement import Usable
from totum.prover.core.premises import _example_proofs, _examples_of
from totum.prover.core.state import _names
from totum.prover.motion import Shown
from totum.prover.witness.motions import (
    _motion,
    _write_eventually,
    _write_happens,
    _write_hits,
    _write_joined,
    _write_lasts,
    _write_lasts_for,
    _write_no_closed_orbit,
    _write_repeats,
    _write_returns,
    _write_root,
    _write_settles,
    _write_settles_at,
)
from totum.prover.witness.paths import (
    _placed_in,
    _stated,
    _write_comes_back,
    _write_emerges,
    _write_encloses,
    _write_goes,
    _write_handover,
    _write_reaches,
    _write_tells,
)
from totum.prover.witness.statements import (
    _asked,
    _write_cases,
    _write_each_n,
    _write_finite_spectrum,
    _write_finite_states,
    _write_gene_reaction,
    _write_hopf,
    _write_linear_program,
    _write_numbers,
    _write_point,
    _write_production,
    _write_same_for_all,
    _write_whether,
    _write_witness_terms,
)
from totum.prover.witness.table import NotWritten, Step, _data, _Table
from totum.prover.witness.writer import (
    _defined,
    _one_of,
    _runner_number,
    _witness_names,
    _write_witness,
    _Writer,
)

if TYPE_CHECKING:
    from totum.language import Law


class Book:
    """Statements with their proofs, each after those that it builds on."""

    def __init__(self) -> None:
        """Begin with none."""
        self.statements: list[dict[str, Any]] = []
        self.theorems: list[dict[str, Any]] = []
        self.tables: list[_Table] = []
        self._numbers: dict[int, int] = {}
        self._keep: list[Shown] = []
        self._theorem_numbers: dict[int, int] = {}
        self._kept_theorems: list[Usable] = []
        self.laws: list[dict[str, Any]] = []
        self._law_numbers: dict[int, int] = {}
        self._kept_laws: list[Law] = []
        self._law_tables: dict[int, _Table] = {}
        self._session = _Session()
        self._writing = 0

    def data(self) -> dict[str, Any]:
        """All of it, as `json` can write it."""
        result = {"format": FORMAT, "theorems": self.theorems, "statements": self.statements}
        if self.laws:
            result["laws"] = self.laws
        return result

    @unbounded()
    @unbounded()
    def add_law(self, law: Law, place: str = "") -> int:
        """Write a classified law and its dependencies before it. Each law is checked as the file
        will have it, after the laws before it, by the checker's own session, and one that the
        checker would refuse for work or size is `NotWritten`, in its words (ADR 129)."""
        with self._writing_proofs():
            return self._add_law(law, place)

    def _add_law(self, law: Law, place: str) -> int:
        if id(law) in self._law_numbers:
            return self._law_numbers[id(law)]
        if law.standing not in ("core", "empirical", "derived"):
            raise NotWritten("law has no standing")
        declaration = law.declaration
        file = place or getattr(getattr(law.test, "__code__", None), "co_filename", "")
        if declaration is None:
            return self._remember_law(
                law,
                {
                    "name": law.name,
                    "file": file,
                    "standing": law.standing,
                    "source": law.source,
                    "atoms": [],
                    "parameters": [],
                    "range": [],
                    "claim": None,
                    "uses": [],
                    "ranges": [],
                    "proof": [],
                },
            )
        table = _Table()
        parameters = [table.name(_names[_runner_number(value)]) for value in declaration.parameters]
        valid = [table.claim(claim) for claim in declaration.range]
        claim = table.claim(declaration.claim)
        uses: list[Any] = [
            self._law_application(table, declaration, one) for one in declaration.applications
        ]
        for application in declaration.theorems:
            self.add(application.theorem)
            writer = _Writer(self, table, _one_of(declaration.range))
            writer.use(application.use, declaration.range)
            uses.append(
                {
                    "theorem": self._theorem_numbers[id(application.theorem)],
                    "claim": table.claim(application.claim),
                    "proof": writer.steps,
                }
            )
        ranges = [
            _Writer(self, table, _one_of(declaration.range)).end(proof)
            for proof in declaration.range_proofs
        ]
        givens = [
            *declaration.range,
            *(one.claim for one in declaration.applications),
            *(one.claim for one in declaration.theorems),
        ]
        proof = (
            _Writer(self, table, _one_of(givens)).end(declaration.proof)
            if declaration.proof is not None
            else []
        )
        domains = []
        if any(atom.kind != "unknown" for atom in table.atoms):
            for formula, given in [
                *((condition.of, ()) for condition in declaration.range),
                (declaration.claim.of, declaration.range),
            ]:
                writer = _Writer(self, table, _one_of(given))
                writer.let_exist(_atoms_in(table.formula(formula)), given)
                domains.append(writer.steps)
        self._law_tables[len(self.laws)] = table
        return self._remember_law(
            law,
            {
                "name": law.name,
                "file": file,
                "standing": law.standing,
                "source": law.source,
                "atoms": table.data(),
                "parameters": parameters,
                "arguments": declaration.argument_count,
                "caller_ranges": declaration.caller_ranges,
                "range": valid,
                "claim": claim,
                "uses": uses,
                **({"domains": domains} if domains else {}),
                "ranges": ranges,
                "proof": proof,
            },
        )

    def _law_application(
        self, table: _Table, declaration: LawDeclaration, application: LawApplication
    ) -> list[Any]:
        number = self.add_law(application.law)
        bindings = [table.formula(argument) for argument in application.arguments]
        binding = [_data(formula) for formula in bindings]
        premise = application.law.declaration
        assert premise is not None
        other = self._law_tables[number]
        formulas = [one.of for one in (*premise.range, premise.claim)]
        needed = [other.formula(formula) for formula in formulas]
        if all(atom.kind == "unknown" for atom in other.atoms) and all(
            table.atoms[n].kind == "unknown" for formula in bindings for n in _atoms_in(formula)
        ):
            return [number, binding]
        writer = _Writer(self, table, _one_of(declaration.range))
        by = dict(zip(map(_runner_number, premise.parameters), application.arguments, strict=True))
        with writer.within(declaration.range):
            by = law_placement(formulas, by)
        into = writer.into(
            other,
            [*needed, *(_atom(n) for n in range(len(premise.parameters)))],
            by,
            declaration.range,
        )
        return [number, binding, into, writer.steps]

    def _everywhere(
        self, table: _Table, shown: Shown, without: Sequence[Claim] = ()
    ) -> dict[str, Any]:
        """What holds at every point, the example fields, and that they meet it (ADR 113).

        A field that no premise speaks of meets each of them as 0 does, as well as any other. The
        example proofs, and the proofs that a premise has a value, take what is given but
        `without`: in the statement inside `same_for_all`, the formulas of its numbers (ADR 122).
        """
        given = [claim for claim in shown.given if not any(claim is one for one in without)]
        premises = [
            {
                "at": [table.name(point) for point in premise.at],
                "where": [table.claim(claim) for claim in premise.where],
                "claims": [table.claim(claim) for claim in premise.claims],
            }
            for premise in shown.everywhere
        ]
        shown_by: list[list[list[Step]]] = []
        # What is claimed at every point of `same_for_all` is shown with the witness put in, or is
        # still to be shown in a stated one: it has no example proofs (ADR 121).
        held = [p for p in shown.everywhere if not p.claimed]
        proved = iter(_example_proofs(held, given))
        for premise in shown.everywhere:
            if premise.claimed:
                shown_by.append([])
                continue
            where, proofs = next(proved)
            whole = _one_of([*given, *where])
            shown_by.append([_Writer(self, table, whole).end(proof) for proof in proofs])
        # That each premise has a value wherever it holds, from what is given but `without`, as
        # the example proofs, and its `where` (ADR 122, 123). One claimed of what `same_for_all`
        # chooses has it from what is given of the lists alone, which `_write_same_for_all` writes.
        defined = [
            [] if premise.claimed else _defined(self, table, premise, given)
            for premise in shown.everywhere
        ]
        examples = _examples_of(shown.everywhere)
        written = {
            name: _data(table.formula(examples[id(field)])) if id(field) in examples else []
            for field, name in table._fields.items()
        }
        return {
            "everywhere": premises,
            "examples": [[name, of] for name, of in written.items()],
            "examples_shown": shown_by,
            "everywhere_defined": defined,
        }

    def _remember_law(self, law: Law, record: dict[str, Any]) -> int:
        refusal = self._session.law(json.loads(json.dumps(record)), self.theorems)
        if isinstance(refusal, _TooMuchWork):
            raise NotWritten(str(refusal)) from refusal
        number = len(self.laws)
        self.laws.append(record)
        self._law_numbers[id(law)] = number
        self._kept_laws.append(law)
        return number

    @unbounded()
    def add(self, theorem: Usable, place: str = "") -> bool:
        """Write down what a theorem showed. Gives whether it showed anything for every case.

        Each statement that it shows, and each open one that those rest on, is printed as the
        checker prints it, and a theorem whose words the checker would refuse is `NotWritten`.
        """
        with self._writing_proofs():
            return self._add(theorem, place)

    @contextmanager
    def _writing_proofs(self) -> Iterator[None]:
        """Check each statement written meanwhile as the checker will (`_checked_as_written`).
        The session reads first what `number` wrote alone before, to number as the file does."""
        for statement in self.statements[len(self._session.statements) :]:
            self._read_as_written(statement)
        self._writing += 1
        try:
            yield
        finally:
            self._writing -= 1

    def _add(self, theorem: Usable, place: str) -> bool:
        previous = self._theorem_numbers.get(id(theorem))
        if previous is not None:
            if place and not self.theorems[previous]["file"]:
                self.theorems[previous]["file"] = place
            return True
        shown = [one for one in theorem.shown if isinstance(one, Shown)]
        if shown:
            numbers = [self.number(one) for one in shown]
            resting = frozenset().union(*(self._session.rests[n] for n in numbers))
            for number in [*numbers, *sorted(resting)]:
                self._printed(number)
            self._theorem_numbers[id(theorem)] = len(self.theorems)
            self._kept_theorems.append(theorem)
            self.theorems.append({"name": theorem.name, "file": place, "shows": numbers})
        return bool(shown)

    @unbounded()
    def number(self, shown: Shown) -> int:
        """The number of a statement, which is written down if it was not.

        Inside `add` and `add_law`, it is checked first as the checker will read it
        (`_checked_as_written`), and a statement with names is printed then too, as its names are
        what its words may refuse (ADR 124).
        """
        if id(shown) not in self._numbers:
            table = _Table()
            table.premises = shown.everywhere
            table.saying = True
            statement = self.record(table, shown)
            if table.lets:
                statement["let"] = _let_data(table, _moved_numbers(statement))
            if table.definitions:
                # Numbers the same for all read them in the statement inside (ADR 126).
                inside = statement.get("inner") if shown.rule == "same_for_all" else None
                (statement if inside is None else inside)["follows"] = table.follows()
            statement["atoms"] = table.data()
            # Atoms that were found later have no entry there.
            _fill_places(statement, len(table.atoms))
            if self._writing:
                self._checked_as_written(statement)
            if self._writing and "let" in statement:
                try:
                    self._printed(len(self.statements))
                except NotWritten:
                    # It is not written, so the session forgets it too.
                    self._session.drop()
                    raise
            self.statements.append(statement)
            self.tables.append(table)
            self._numbers[id(shown)] = len(self.statements) - 1
            self._keep.append(shown)
        return self._numbers[id(shown)]

    def _checked_as_written(self, statement: dict[str, Any]) -> None:
        """Check a statement as the second checker will, in the order of the file, and refuse to
        write it, in the checker's words, where the checker would refuse it for being read, for its
        names or its constructions, or for work or size (ADR 127, 128, 129).

        It is read from its `json`, as the file will have it, by the checker's own session, which
        runs the statement's rule first, as the driver does: so what only the rule fills in, as the
        binders of `repeats` and what `same_for_all` witnesses, is there when the names are asked
        and the words are printed. What a rule refuses otherwise is left to the check of the
        file, as before, and the statement is "refused" to those that build on it there too.
        """
        number = len(self._session.statements)
        refusal = self._read_as_written(statement)
        if refusal is None:
            return
        if self._session.stages[number] != "rule" or isinstance(refusal, _TooMuchWork):
            self._session.drop()
            words = (
                str(refusal) if isinstance(refusal, Refused) else f"it cannot be read: {refusal!r}"
            )
            raise NotWritten(words) from refusal

    def _read_as_written(self, statement: dict[str, Any]) -> Exception | None:
        """Add a copy of a statement, as the file will have it, to the checker's session, and say
        why it is refused, if it is. Its budget is measured by the copy at once, so that the
        session holds no copy of what the book holds (`work._Budget`)."""
        refusal = self._session.add(json.loads(json.dumps(statement)))
        budget = self._session.budgets[-1]
        if budget is not None:
            budget.measured()
        return refusal

    def _printed(self, number: int) -> None:
        """Print a statement as the checker prints it, once, unless the checker refused it, and
        refuse it in the checker's words where the checker would refuse its words."""
        if self._session.refused[number] is not None:
            return
        try:
            self._session.words(number)
        except Refused as error:
            raise NotWritten(str(error)) from error

    def record(self, table: _Table, shown: Shown, without: Sequence[Claim] = ()) -> dict[str, Any]:
        """One statement, written in the atoms of a table, but for the atoms themselves.

        Numbers the same for all write the statement inside them with this, in their own table,
        `without` the formulas of the numbers among what its example proofs take.
        """
        of = self.number(shown.refuted) if shown.refuted is not None else None
        # The names are those of what the statement says, as `number` begins it, and not those of
        # a statement inside it, which says the witness of a number too, nor those of a proof.
        saying = table.saying
        _say(table, shown)
        table.saying = False
        if saying:
            table.said_names(shown.lets)
        statement: dict[str, Any]
        if shown.open and shown.rule == "same_for_all":
            statement = {"rule": shown.rule, "open": shown.open}
            statement |= _write_same_for_all(self, table, shown)
        elif shown.open:
            statement = {"rule": shown.rule, "open": shown.open, **_stated(table, shown)}
            if shown.asked is not None:
                # A question about a motion that is stated still says what it asks (ADR 132).
                statement["asked"] = _asked(self, table, shown.asked)
        else:
            statement = {
                "rule": shown.rule,
                **({"of": of} if of is not None else {}),
                **_WRITE[shown.rule](self, table, shown),
            }
        if "residuals" in statement or "given_residuals" in statement:
            statement["rule"] = "partials"
        words: tuple[str, ...] = ("given", "always", "start", "throughout", "goal")
        for word in words:
            statement[word] = [table.claim(claim) for claim in getattr(shown, word)]
        if shown.rule == "each_n":
            words += ("each", "large")
        if any(
            claim.of._has_partial
            for word in words
            for claim in getattr(shown, word)
            if word not in ("given", "always") or statement["rule"] != "partials"
        ):
            raise NotWritten("partial derivatives must be shown in a claim about numbers")
        statement["construction"] = [
            [
                word,
                index,
                table.construction(
                    claim.of,
                    new_atoms=shown.rule in ("numbers", "cases"),
                    variable_inverses=shown.rule == "numbers",
                )
                or [["normalized", _data(table.formula(claim.of))]],
            ]
            for word in words
            for index, claim in enumerate(getattr(shown, word))
        ]
        if shown.witness_case is not None:
            statement["witness"] = [
                [table.name(_names[n]), str(value)]
                for n, value in sorted(shown.witness_case.items())
            ]
        else:
            given_names = _witness_names(shown.given)
            witness = shown.given_case
            required = {name.number for name in given_names}
            if (
                witness is None
                or not required <= witness.keys()
                or not _is_met(shown.given, witness)
            ):
                witness = _a_case(shown.given, 5000) if shown.given else {}
            if witness is None:
                raise NotWritten("no exact case meets all the given claims")
            statement["witness"] = _write_witness(table, given_names, witness)
        if shown.everywhere:
            statement.update(self._everywhere(table, shown, without))
        if shown.limits:
            statement["limits"] = [
                [table.name(_names[n]), _data(table.formula(of))] for n, of in shown.limits.items()
            ]
        return statement


def _let_data(table: _Table, moved: set[int]) -> list[Any]:
    """The names of a statement as `json` can write them, each with its formula in atoms (ADR 124).

    A name that the second checker would refuse for what the statement is, or for its formula, is
    refused here, with the checker's message, rather than written: a word of the name of an atom
    or of a motion that defines numbers, `d` before the name of the parameter of an integral, an
    atom whose name has the word "stands", a name of a number or of one unknown, pi or a box root
    alone, a formula of a number that derivatives in the start move (`moved`, ADR 125), more
    than 256 names, and a formula, or all of them together, past the caps on their weight. What
    else the words would refuse, `Book._printed` asks, with the checker's own words.
    """
    if len(table.lets) > _MOST:
        raise ChemError(_TOO_MANY)
    for atom in table.atoms:
        if "stands" in atom.name.split():
            raise ChemError(_STANDS)
    taken = {word for atom in table.atoms for word in atom.name.split()}
    taken |= {definition.name for definition in table.definitions}
    differentials = {
        "d" + table.atoms[atom.by].name
        for atom in table.atoms
        if atom.kind in ("integral", "open") and atom.by is not None
    }
    weight = 0
    frees = _Frees(table.atoms)
    for name, formula in table.lets:
        if name in taken:
            raise ChemError(_TAKEN.format(name))
        if reached := _free(table.atoms, formula, frees=frees) & moved:
            raise ChemError(_bound_name(name, (table.atoms[n].name for n in sorted(reached))))
        if name in differentials:
            raise ChemError(
                f"the name {name!r} reads as the differential of an integral; choose another"
            )
        try:
            _ask_stands_for_enough(table.atoms, name, formula)
        except Refused as error:
            raise ChemError(str(error)) from error
        if _weight(formula) > _SIZE:
            raise ChemError(_TOO_LARGE)
        weight += _weight(formula)
    if weight > _ALL_SIZE:
        raise ChemError(_ALL_TOO_LARGE)
    return [[name, _data(formula)] for name, formula in table.lets]


def _moved_numbers(statement: dict[str, Any]) -> set[int]:
    """The atoms that the derivatives in the start of a written statement move wherever they are
    (ADR 125), in it or in the statement inside it, which the words bind."""
    found: set[int] = set()
    for one in (statement, statement.get("inner") or {}):
        found |= {
            move["unknown"]
            for move in one.get("in_start", {}).get("moves", [])
            if "unknown" in move
        }
    return found


def _fill_places(statement: dict[str, Any], size: int) -> None:
    """Give each proof that puts formulas in for the atoms of a statement an entry for each."""
    placed = statement["proofs"] if statement["rule"] == "repeats" else []
    if statement["rule"] == "tells" and "open" not in statement:
        placed = _placed_in(statement["method"])
    placed += [
        one
        for jump in statement.get("events", [])
        for one in [*jump["proofs"], *jump.get("leaves", [])]
    ]
    for proof in placed:
        proof["into"] += [None] * (size - len(proof["into"]))
    if "inner" in statement:
        _fill_places(statement["inner"], size)


def _say(table: _Table, shown: Shown) -> None:
    """Give all that a statement says its atoms, before its proofs bring in what they need.

    Two proofs of one statement then number them alike, so the checker prints one text for both.
    Numbers the same for all say what the statement inside says, without the formulas, so that
    two formulas do not number the atoms in two ways.
    """
    if shown.asked is not None:
        # A question about a motion says what it asks, and nothing itself (ADR 132).
        _say(table, shown.asked)
        return
    if shown.inner is not None:
        witnessed = {id(claim) for _, claim in shown.choice}
        given = tuple(claim for claim in shown.inner.given if id(claim) not in witnessed)
        # Nor the premise that says the witness of a field, which is not printed either.
        premises = {id(premise) for _, premise in shown.field_choice}
        everywhere = tuple(p for p in shown.inner.everywhere if id(p) not in premises)
        _say(table, replace(shown.inner, given=given, everywhere=everywhere))
        for number, members in shown.chosen:
            table.name(_names[number])
            for member in members:
                table.name(_names[member])
        return
    if shown.rule in ("reaches", "periodic_orbit"):
        return  # `atoms_to_follow` does this, in the order in which the motion was followed.
    if shown.rates is not None:
        _motion(table, shown)
    if shown.weight is not None:
        table.formula(shown.weight)
    for formula in (shown.limits or {}).values():
        table.formula(formula)
    for formula in shown.by or ():
        table.formula(formula)
    if shown.first is not None:
        table.formula(shown.first[0].of)
    for moment in shown.moments:
        for formula in moment.by or ():
            table.formula(formula)
    if shown.root is not None:
        table.name(_names[_runner_number(shown.root.runner)])
        table.name(_names[_runner_number(shown.root.at)])
        for formula in (shown.root.of, shown.root.start, shown.root.end, shown.root.rise):
            table.formula(formula)
    for values in (shown.steps.first, shown.steps.after) if shown.steps is not None else ():
        for number, formula in values.items():
            table.name(_names[number])
            table.formula(formula)
    for jump in shown.events:
        for formula in jump.steps.values():
            table.formula(formula)
        if jump.level is not None:
            table.formula(jump.level)
    for premise in shown.everywhere:
        for point in premise.at:
            table.name(point)
    said = [*shown.given, *shown.each, *shown.large, *(one for j in shown.events for one in j.when)]
    said += [*shown.throughout, *shown.start, *shown.goal, *shown.always, *shown.so_when]
    said += [claim for moment in shown.moments for claim in moment.claims()]
    for one in (*shown.endings, *shown.assuming):
        said += [claim for part in one.parts for claim in part.claims()]
    said += [claim for premise in shown.everywhere for claim in (*premise.where, *premise.claims)]
    for claim in said if shown.on is None else [*said, shown.on]:
        table.claim(claim)


_WRITE: dict[str, Callable[[Book, _Table, Shown], dict[str, Any]]] = {
    "finite_states": _write_finite_states,
    "gene_reaction": _write_gene_reaction,
    "linear_program": _write_linear_program,
    "finite_spectrum": _write_finite_spectrum,
    "hopf": _write_hopf,
    "network_production": _write_production,
    "numbers": _write_numbers,
    "there_is": _write_point,
    "there_is_by": _write_witness_terms,
    "refutes": _write_point,
    "cases": _write_cases,
    "each_n": _write_each_n,
    "eventually": _write_eventually,
    "lasts": _write_lasts,
    "lasts_for": _write_lasts_for,
    "happens": _write_happens,
    "returns": _write_returns,
    "hits": _write_hits,
    "root": _write_root,
    "settles": _write_settles,
    "settles_at": _write_settles_at,
    "repeats": _write_repeats,
    "joined": _write_joined,
    "reaches": _write_reaches,
    "periodic_orbit": _write_reaches,
    "encloses": _write_encloses,
    "emerges": _write_emerges,
    "comes_back": _write_comes_back,
    "handover": _write_handover,
    "tells": _write_tells,
    "goes": _write_goes,
    "no_closed_orbit": _write_no_closed_orbit,
    "same_for_all": _write_same_for_all,
    "whether": _write_whether,
}
