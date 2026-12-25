"""`check`: go through every statement of a proof file in order, and report what it shows.

`_check` sends each statement to the module of its rule, `check` reads the statements, the
theorems that show them, and the laws, and returns a `Checked` with what is wrong and what each
theorem says. The table of rules is here, so that the modules of the rules do not import each
other. `_Session` checks the statements of a file one at a time, each under a budget of its own
(ADR 129): `check` goes through a file with one, and the prover writes each statement through one,
so that both refuse the same statements for work, in the same words.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import sys
from collections.abc import Callable, Sequence
from contextlib import nullcontext
from dataclasses import dataclass, field
from functools import partial
from typing import NoReturn

from .core import _TOO_DEEP, FORMAT, Json, Refused, _ask, _only
from .emerges import _check_emerges
from .encloses import _check_encloses
from .finite_states import _check_finite_statement
from .gene_reaction import _check_gene_reaction_statement
from .laws import _check_law, _check_laws, _LawFormula
from .linear_programs import _check_linear_statement
from .lyapunov import _check_hopf_statement
from .names import _theorem_name
from .network_production import _check_production_statement
from .premises import _check_premises
from .questions import _ask_question, _check_whether
from .rounds import _check_comes_back, _check_handover
from .rules_cases import _check_cases, _check_each_n, _check_point, _check_witness_terms
from .rules_goes import _check_goes
from .rules_joined import _check_joined
from .rules_methods import _check_tells
from .rules_motion import (
    _check_eventually,
    _check_happens,
    _check_hits,
    _check_lasts,
    _check_no_closed_orbit,
    _check_repeats,
    _check_returns,
    _check_root,
    _check_settles,
    _check_settles_at,
)
from .rules_numbers import _check_numbers, _check_partials
from .same_for_all import _check_open_same_for_all, _check_same_for_all
from .spectral_certificates import _check_spectrum_statement
from .statement_reader import _EXPLICIT_WORDS, _constructed_bounds, _read_statement
from .statements import Statement, _Cited, _pi_twice
from .stream import _TooDeep
from .stretches import _check_lasts_for
from .tubes import _check_periodic_orbit, _check_reaches
from .witnesses import _check_open, _check_witness
from .words import _ask_names_bind_nothing, in_words
from .work import (
    _TERM,
    Spent,
    _Budget,
    _budget_for,
    _current,
    _file_too_much,
    _opened,
    _record,
    _spend,
    _TooMuchWork,
    recording,
)


def _check(statement: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Check one statement with its proofs, and note which bounds it used."""
    rules: dict[str, Callable[[Statement, Json, Sequence[Statement]], None]] = {
        "finite_states": _check_finite_statement,
        "gene_reaction": _check_gene_reaction_statement,
        "linear_program": _check_linear_statement,
        "finite_spectrum": _check_spectrum_statement,
        "hopf": _check_hopf_statement,
        "network_production": _check_production_statement,
        "numbers": _check_numbers,
        "partials": _check_partials,
        "cases": _check_cases,
        "each_n": _check_each_n,
        "lasts": _check_lasts,
        "lasts_for": _check_lasts_for,
        "eventually": _check_eventually,
        "happens": _check_happens,
        "returns": _check_returns,
        "hits": _check_hits,
        "settles": _check_settles,
        "settles_at": _check_settles_at,
        "root": _check_root,
        "repeats": _check_repeats,
        "joined": _check_joined,
        "reaches": _check_reaches,
        "periodic_orbit": _check_periodic_orbit,
        "encloses": _check_encloses,
        "emerges": _check_emerges,
        "comes_back": _check_comes_back,
        "handover": _check_handover,
        "tells": _check_tells,
        "goes": _check_goes,
        "no_closed_orbit": _check_no_closed_orbit,
        "there_is": _check_point,
        "there_is_by": _check_witness_terms,
        "refutes": _check_point,
        "whether": _check_whether,
    }
    # It checks the statement inside it by that one's rule, from this table.
    rules["same_for_all"] = partial(_check_same_for_all, rules=rules)
    _ask(statement.rule in rules, f"there is no rule {statement.rule!r}")
    if statement.rule not in ("there_is", "refutes") and (statement.given or statement.witness):
        _check_witness(statement.atoms, statement.given, statement.witness)
    if statement.everywhere:
        _check_premises(statement, data, before)
    rules[statement.rule](statement, data, before)
    _ask(
        bool(statement.explicit_words) == (statement.rule in _EXPLICIT_WORDS),
        "only the rules that name every premise write their own words, and each of them does",
    )
    # The least that a statement says: a claim, or, for "encloses", that the motion goes on, or, for
    # a rule that writes its own words, those words. Numbers the same for all say what the
    # statement inside them says, which `_check_same_for_all` asks.
    _ask(
        bool(statement.always or statement.goal or statement.endings or statement.moments)
        or statement.asked is not None
        or statement.rule == "encloses"
        or bool(statement.explicit_words)
        or statement.section is not None
        or statement.inner is not None,
        "it says nothing",
    )


_MOST_PROBLEMS = 100
"""The most problems of a file that are told word for word. Each names the theorem that shows its
statement, and a name may have 1,000 characters, so the words of a file of many refused statements
would grow as their number: past these, the problems are counted in one more line (ADR 129)."""


def _printed(theorem: str, session: _Session, number: int) -> list[str]:
    """The words of a statement that a theorem shows, or why they cannot be printed, with its name.

    Printing may refuse a statement whose names ask too much work (ADR 124), or whose words ask
    for more work than the statement may still spend (ADR 129), which is a refusal for work.
    """
    try:
        return session.words(number)
    except _TooMuchWork as error:
        raise _TooMuchWork(f"{theorem}: {error}") from error
    except Refused as error:
        raise Refused(f"{theorem}: {error}") from error


def _chain(error: BaseException | None, apart: set[int]) -> list[BaseException]:
    """An error and each error chained to it (`__cause__`, `__context__`), each once, but for those
    whose `id` is in `apart`, and what is chained to them only through those."""
    found: list[BaseException] = []
    waiting = [error] if error is not None else []
    seen = set(apart)
    while waiting:
        one = waiting.pop()
        if id(one) in seen:
            continue
        seen.add(id(one))
        found.append(one)
        waiting += [chained for chained in (one.__cause__, one.__context__) if chained is not None]
    return found


def _without_frames[E: BaseException](error: E, outside: BaseException | None) -> E:
    """The error, to be kept after its check: with no traceback, and none on the errors chained to
    it (`__cause__`, `__context__`) that the check raised.

    A traceback holds each frame that the error went through, with all that the frame held: the
    runs with their facts, the tables of what atoms name, the polynomials being made, and through
    the session's own frame the session. So a kept refusal kept the whole check that raised it, and
    its weight against the statement's budget (`work._Kept`), for as long as the refusal was kept.
    The chain is kept, and so are the words: `str` and `repr` read only an error's arguments.

    `outside` is the error that was being handled when the check began, if one was. A check called
    from a handler raises with it as the context, and it and its chain are the caller's, who may
    still log or raise them: they keep their frames.
    """
    theirs = {id(one) for one in _chain(outside, set())}
    for one in _chain(error, theirs):
        one.__traceback__ = None
    return error


class _Lines(list[str]):
    """The lines of a statement's words, printed once and given to each theorem that shows it as
    this one list, which nothing may change: a statement shown many times is not copied for each."""

    __slots__ = ()

    def _frozen(self, *_: object, **__: object) -> NoReturn:
        raise TypeError("the words of a statement are not changed")

    __setitem__ = __delitem__ = __iadd__ = __imul__ = _frozen
    append = extend = insert = pop = remove = clear = sort = reverse = _frozen

    def __reduce__(self) -> tuple[type[list[str]], tuple[list[str]]]:
        """A copy, or a pickle, is a plain list of the same lines."""
        return (list, (list(self),))


class _Session:
    """The statements of one file, checked one at a time in its order, each under a budget of its
    own.

    `add` reads a statement, checks it by its rule, asks what its names bind and what its
    constructions bound, under a budget sized by the statement's bytes (`work._budget_for`), which
    is a part of the budget current when it is added, and keeps the statement with its budget and
    what it rests on. A statement that is refused is kept as "refused", for those that build on it.
    `words` prints a statement under that same budget, once. `check` goes through a file with one,
    and the prover's `Book` writes each statement through one, as the file has it, so that the
    prover and the checker refuse the same statements for work, in the same words.
    """

    def __init__(self) -> None:
        """Begin with no statement."""
        self.statements: list[Statement] = []
        self.rests: list[frozenset[int]] = []
        """For each statement, the open statements that it rests on, by their numbers: itself, if
        it is open; otherwise those that each statement which its proof read rests on."""
        self.budgets: list[_Budget | None] = []
        """For each statement, the budget that it spent from, or `None` if it was refused before
        its size was known."""
        self.refused: list[Exception | None] = []
        """For each statement, why it was refused, or `None`: the error, without the frames of
        the check that raised it (`_without_frames`), so that a refused statement keeps nothing of
        its check."""
        self.stages: list[str] = []
        """For each statement, what was being asked of it when it was refused, or "" if it was not:
        "read" (its size, and reading it), "rule", "names" or "bounds". The prover refuses to write
        a statement refused in any of these but the rule, and one refused for work or size in
        any (`work._TooMuchWork`)."""
        self._words: dict[int, _Lines] = {}
        self._stage = ""
        self.laws: list[_LawFormula] = []
        """The laws checked so far, in their order, for the laws after them (`law`)."""
        self.law_words: list[tuple[str, list[str]]] = []
        self._laws_refused = False

    def add(self, data: Json) -> Exception | None:
        """Check one more statement, as the file writes it, and give why it is refused, if it is.

        A statement that the stream of `check_file` did not read, as it nests too deep, is refused
        in the words that `check` gives a statement that nests too deep.
        """
        number = len(self.statements)
        budget: _Budget | None = None
        rest: frozenset[int] = frozenset()
        refusal: Exception | None = None
        outside = sys.exception()
        self._stage = "read"
        try:
            _ask(not isinstance(data, _TooDeep), _TOO_DEEP)
            budget = _budget_for(data)
            with _opened(budget):
                statement, rest = self._checked(data, number)
            self._stage = ""
        except Exception as error:  # A statement that cannot be read is refused, whatever is wrong.
            refusal = _without_frames(error, outside)
            # Others may build on it.
            statement = Statement("refused", [], [], [], [], [], [], {}, set())
            rest = frozenset()
        self.statements.append(statement)
        self.rests.append(rest)
        self.budgets.append(budget)
        self.refused.append(refusal)
        self.stages.append(self._stage)
        return refusal

    def law(self, data: Json, theorems: Json) -> Exception | None:
        """Check one more law, as the file writes it, after the laws before it and with the theorems
        written so far, as `laws._check_laws` does, and give why it is refused, if it is.

        A law refused for work or size is not one of the laws after it, as the prover does not
        write it. The check of a file stops at the first law refused for any other reason, so no
        law after one is asked. The refusal given has none of the frames of the check of the law
        (`_without_frames`), as its caller may keep it.
        """
        if self._laws_refused:
            return None
        number = len(self.laws)
        words = self.law_words
        outside = sys.exception()
        try:
            _check_law(data, number, self.laws, theorems, self.statements, self.rests, words)
        except _TooMuchWork as error:
            return _without_frames(error, outside)
        except Exception as error:  # As the check of the file, which refuses the laws there.
            self._laws_refused = True
            return _without_frames(error, outside)
        return None

    def drop(self) -> None:
        """Forget the statement added last, as the prover does one that it refuses to write."""
        number = len(self.statements) - 1
        for kept in (self.statements, self.rests, self.budgets, self.refused, self.stages):
            kept.pop()
        self._words.pop(number, None)

    def _checked(self, one: Json, number: int) -> tuple[Statement, frozenset[int]]:
        """One statement read and checked, with the open statements that it rests on."""
        statements, rests = self.statements, self.rests
        rest: frozenset[int] = frozenset()
        statement = _read_statement(one)
        self._stage = "rule"
        if statement.open:
            rest = frozenset({number})
            if statement.inner is not None:
                # What the statement inside takes for true at every point is checked with its
                # example, as for one that is shown (ADR 121).
                cited = _Cited(statements)
                _check_open_same_for_all(statement, one["inner"], cited)
                rest = rest.union(*(rests[n] for n in cited.read))
            else:
                # A question about a motion says what it asks (ADR 132), and nothing itself.
                _check_open(statement if statement.asked is None else statement.asked)
            if statement.rule == "whether":
                _ask_question(statement)
            if statement.everywhere:
                # What it takes for true at every point is checked as for one that is shown, with
                # its example: so it can be met, though the rest is open.
                cited = _Cited(statements)
                _check_premises(statement, one, cited)
                rest = rest.union(*(rests[n] for n in cited.read))
        else:
            cited = _Cited(statements)
            _check(statement, one, cited)
            rest = frozenset().union(*(rests[n] for n in cited.read))
        # Once it is checked, as some of what its words bind is known only then (ADR 124).
        self._stage = "names"
        _ask_names_bind_nothing(statement)
        self._stage = "bounds"
        statement.bounds |= _constructed_bounds(statement, one)
        return statement, rest

    def words(self, number: int) -> list[str]:
        """The words of a statement, printed under its own budget the first time that they are
        asked for, and then the same lines, which may not be changed, for each call (`_Lines`)."""
        if number not in self._words:
            budget = self.budgets[number]
            with nullcontext() if budget is None else _opened(budget):
                self._words[number] = _Lines(in_words(self.statements[number]))
        return self._words[number]


@dataclass
class Checked:
    """What came of checking a file."""

    problems: list[str] = field(default_factory=list)
    """What is wrong. All of it holds if there is nothing here."""
    theorems: list[tuple[str, list[list[str]]]] = field(default_factory=list)
    """Each theorem by its name, with what it shows, in words. Each rests on no open statement:
    all that it says is shown, for every case."""
    resting: list[tuple[str, list[list[str]], list[tuple[str, str, list[str]]]]] = field(
        default_factory=list
    )
    """Each theorem that rests on an open statement, by its name, with what it says, in words, and
    each open statement that it rests on: the theorem that states it ("" if none does), what is
    still to be shown, and the statement in words. What it says holds if every one of those does.
    It is not among `theorems`."""
    rests: list[bool] = field(default_factory=list)
    laws: list[tuple[str, str]] = field(default_factory=list)
    law_words: list[tuple[str, list[str]]] = field(default_factory=list)
    """Each derived law and the checked words of its premises and conclusion."""
    """For each theorem of the file, in its order, whether it rests on an open statement: so the
    file's theorems that are in `theorems`, and those in `resting`, are known one by one."""
    reused: bool = False


def _most_work(most_work: object) -> int:
    """`most_work`, if it is a whole number of units above 0."""
    if type(most_work) is not int or most_work <= 0:
        raise ValueError("most_work is a whole number of units of work above 0")
    return most_work


def check(data: Json, *, most_work: int | None = None) -> Checked:
    """Check all statements of a file, in order.

    Each statement may spend 5,000,000 units of work, and 10,000 more for each byte that it writes
    (ADR 129), for being read, checked, its names, its constructions and its words; past that it
    is refused. With `most_work`, the whole file may spend at most that many units, all of its
    statements and its laws together, and the check stops at the first statement that is refused.
    A check inside another adds no allowance: each budget that it opens is a part of the one that
    is current.
    """
    if most_work is None:
        return _checked_file(data, stop=False)
    most = _most_work(most_work)
    with _opened(_Budget(most, _file_too_much(most), parent=_current())):
        return _checked_file(data, stop=True)


def _checked_file(data: Json, stop: bool) -> Checked:
    """Check a file, and with `stop`, stop at the first statement that is refused."""
    checked = Checked()
    problems = checked.problems
    more = 0

    def note(why: str) -> None:
        nonlocal more
        if len(problems) < _MOST_PROBLEMS:
            problems.append(why)
        else:
            more += 1

    session = _Session()
    printing = False
    try:
        _only(
            data,
            ("format", "theorems", "statements", "laws"),
            "the file has a field that is not read",
        )
        _ask(data["format"] == FORMAT, "this is written in another format")
        # A name is printed, also in what is wrong, so it is read before anything is printed.
        for one in data["theorems"]:
            _ask(isinstance(one, dict), "a theorem is not written as its fields")
            _only(one, ("name", "file", "shows"), "a theorem has a field that is not read")
            name = one["name"]
            _ask(
                _theorem_name(name),
                "the name of a theorem is not one plain name, as Python writes it",
            )
            _ask(isinstance(one.get("file", ""), str), "the file of a theorem is not a text")
        names = {n: one["name"] for one in data["theorems"] for n in one["shows"]}
        for number, one in enumerate(data["statements"]):
            refusal = session.add(one)
            if refusal is not None:
                why = refusal if isinstance(refusal, Refused) else f"it cannot be read: {refusal!r}"
                note(f"{names.get(number, 'a step')}: {why}")
                if stop:
                    return checked
        statements = session.statements
        _ask(
            not _pi_twice(statement.atoms for statement in statements),
            "an unknown is named pi, and so is the angle",
        )
        printing = True
        for one in data["theorems"]:
            known = all(type(n) is int and 0 <= n < len(statements) for n in one["shows"])
            _ask(known and bool(one["shows"]), f"{one['name']} shows nothing")
            if not problems:
                # What a theorem joins of the words that it shows, and of what they rest on, is
                # spent from a budget of its own, sized by its bytes: an entry of `shows` costs
                # `_TERM`, and so does each open statement that one rests on.
                with _opened(_budget_for(one)):
                    _spend(_TERM * len(one["shows"]))
                    shown = [_printed(one["name"], session, n) for n in one["shows"]]
                    rest: set[int] = set()
                    for n in one["shows"]:
                        _spend(_TERM * len(session.rests[n]))
                        rest |= session.rests[n]
                    checked.rests.append(bool(rest))
                    if rest:
                        _spend(_TERM * len(rest))
                        opened = [
                            (
                                names.get(n, ""),
                                statements[n].open,
                                _printed(one["name"], session, n),
                            )
                            for n in sorted(rest)
                        ]
                        checked.resting.append((one["name"], shown, opened))
                    else:
                        checked.theorems.append((one["name"], shown))
        printing = False
        if "laws" in data and not problems:
            checked.laws = _check_laws(
                data["laws"], data["theorems"], statements, session.rests, checked.law_words
            )
    except Exception as error:
        # Only its words are kept. Held in a name past this handler, the error would hold the
        # frames that it went through, this one among them, and so the session and what a print
        # kept, in a cycle that only the garbage collector breaks.
        note(str(error) if isinstance(error, Refused) else f"the file cannot be read: {error!r}")
        if printing:
            # No consumer sees an earlier theorem beside a refused print, as none would beside a
            # refusal before printing.
            checked.theorems.clear()
            checked.resting.clear()
            checked.rests.clear()
    finally:
        for number, budget in enumerate(session.budgets):
            if budget is not None:
                _record("statement", number, budget)
    if more:
        problems.append(f"and {more:,} more problems")
    return checked


def report(data: Json, *, most_work: int | None = None) -> list[Spent]:
    """Check a file as `check` does, and give what each of its statements spent and was allowed
    (`work.Spent`), in their order: so that how near the honest proofs come to their allowance can
    be asked of them, without checking them again (ADR 129)."""
    with recording() as found:
        check(data, most_work=most_work)
    return found
