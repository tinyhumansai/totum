"""Printing formulas in words: one print of a statement's words, and the names that it uses.

`_formula_in_words` writes a formula as it would be written in a program, naming each atom by its
role, and with the names of the statement (`_Names`, ADR 124) where they print it shorter. `words`
makes what a statement says of these.

**What printing costs** (ADR 129). Each text is spent from the current budget before it is joined
(`_text`): `_TERM` for it and for each atom that it visits, and `_TERM` for each line of the words.
The words of each atom are made once in a print, for each set of names that may be used in them,
and an atom that is reached again is given them (`_Print`), so a print costs what it prints,
however many paths lead to an atom. No text of the words, and no statement's words in all, may be
longer than `_MOST_WORDS` characters, and no number in them may have more than
`_MOST_PRINTED_BITS` bits in its top or its bottom: each is refused before it is made, with words
of its own. So what a print copies and holds is bounded by those caps, as copying a character
takes about 0.02 ns, a five-thousandth of a unit, and its steps by the budget.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Generator, Iterable, Sequence
from contextvars import ContextVar
from fractions import Fraction

from .atoms import _ANALYTIC, _COMPLEX_GAMMA, Atom, _atoms_in
from .core import Claim, Monomial, Polynomial, _ask
from .folds import _WORK, _fold, _lone_atom, _named, _put_names, _Work
from .lets import (
    _MOST_PRINTED_BITS,
    _MOST_WORDS,
    _NUMBER_TOO_LARGE,
    _PRINT_TOO_MUCH,
    _WORDS_TOO_LONG,
)
from .polynomials import _atom
from .statements import Let
from .work import _TERM, _pass_work, _spend, _TooMuchWork, _within


def _shown_name(name: str) -> str:
    """A name as a formula shows it: in brackets if it is more than one word, as it is a factor."""
    return f"({name})" if " " in name else name


def _formula_in_words(atoms: Sequence[Atom], a: Polynomial, naming: _Names | None = None) -> str:
    """A polynomial as it would be written in a program.

    With `naming`, it is first written with the names of the statement (`_Names.shown`), and an atom
    that has a name prints as that name. Each name is a number past the last atom, in the order of
    the names, so the terms are sorted as without them: names after atoms, in their order.
    """
    return _run_words(_formula_steps(a, naming, atoms), atoms, naming)


_Step = Generator[int | Polynomial, str, str]
"""A step of printing (`_run_words`): it asks for the words of an atom, by its number, or of a
formula, is given them, and gives its own words at the end."""


class _Print:
    """One print of the words of a statement (`in_words`): the words of each atom that it made,
    and how many characters of words it made.

    The words of an atom depend on the atom, on the names that may be used in them (`naming`, up
    to `naming.until`), and on nothing else. So each is made once in a print for each such set of
    names, with the names that it used, and an atom that is reached again, on another path or in
    another formula, is given its words, and its names are marked used again (`_Names.replay`):
    what the print says, the names that it uses, and what their own cap (`_WORK`) is spent, are as
    if the atom were printed again, as a fold made once is kept by the names already. So a print
    costs what it prints, and a ladder of roots, each the root of the two before it, is made once
    for each root, and not once for each path to it.
    It keeps at most `_MOST_KEPT` characters of such words: past that, an atom is printed again
    where it is asked, and spent again, as before any was kept.

    `made` counts the characters of each formula that the print made whole, but for a claim that
    the words say once though it is given twice (`_claims_in_words`); once it is past
    `_MOST_WORDS`, the print makes no more (`_run_words`).
    """

    __slots__ = ("atoms", "kept", "made", "words")

    def __init__(self, atoms: Sequence[Atom]) -> None:
        """A print of words of these atoms, that has made nothing yet."""
        self.atoms = atoms
        self.words: dict[tuple[_Names | None, int], dict[int, tuple[str, tuple[int, ...]]]] = {}
        self.kept = 0
        self.made = 0

    def of(self, naming: _Names | None) -> dict[int, tuple[str, tuple[int, ...]]]:
        """The words of atoms made with these names, as far as they may be used now, with the
        names that each used."""
        return self.words.setdefault((naming, naming.until if naming is not None else 0), {})

    def keep(
        self,
        words: dict[int, tuple[str, tuple[int, ...]]],
        atom: int,
        said: str,
        names: tuple[int, ...],
    ) -> None:
        """Keep the words of an atom, and the names that they used, if there is room for them."""
        if self.kept + len(said) <= _MOST_KEPT:
            words[atom] = said, names
            self.kept += len(said)


_MOST_KEPT = _MOST_WORDS
"""The most characters of the words of atoms that one print keeps to give again: as many as the
words of one statement may have. So a print of atoms nested deep, each a little longer than the
one inside it, holds no more than that, though all their words together are longer."""


_PRINTING: ContextVar[_Print | None] = ContextVar(__name__, default=None)
"""The print that `in_words` is making, if it is making one: every formula that it prints shares
the words of its atoms. A formula printed outside it, as a rule prints one, is a print alone."""


def _print_of(atoms: Sequence[Atom]) -> _Print | None:
    """The print that is being made of these atoms, if there is one."""
    printing = _PRINTING.get()
    return printing if printing is not None and printing.atoms is atoms else None


def _run_words(first: _Step, atoms: Sequence[Atom], naming: _Names | None) -> str:
    """The words that a step of printing gives, with each step that it asks for made first.

    A formula asks for the words of each atom in it (`_formula_steps`), and an atom for those of
    each formula it is made of (`_atom_in_words`). Each ask waits on a list here, rather than as a
    call inside a call, so atoms nested to any depth print at a depth of a few calls: a file that
    the reader takes prints, however deeply its atoms nest. The words, and the order in which they
    are made, are those of calls. An atom whose words the print has made already is given them,
    with the names that they used (`_Print`).

    A print whose words made so far are past `_MOST_WORDS` is refused before it makes more: so a
    claim that the words say once though it is given twice is not counted twice
    (`_claims_in_words`), and what a print holds is at most the cap and one text more.
    """
    printing = _print_of(atoms) or _Print(atoms)
    if printing.made > _MOST_WORDS:
        raise _TooMuchWork(_WORDS_TOO_LONG)
    made = printing.of(naming)
    # Each step that waits, with the atom that it prints (-1 for a formula), and where the names
    # that it is the first to use begin in `naming.said`.
    waiting: list[tuple[_Step, int, int]] = []
    step, atom, mark, given = first, -1, 0, None
    while True:
        try:
            asked = next(step) if given is None else step.send(given)
        except StopIteration as done:
            words: str = done.value
            if atom >= 0:
                said = tuple(naming.said[mark:]) if naming is not None else ()
                printing.keep(made, atom, words, said)
            if not waiting:
                printing.made += len(words)
                return words
            (step, atom, mark), given = waiting.pop(), words
            continue
        if isinstance(asked, int):
            found = made.get(asked)
            if found is not None:
                given, names = found
                if naming is not None:
                    naming.replay(names)
                continue
            waiting.append((step, atom, mark))
            step, atom = _atom_in_words(atoms, asked, naming), asked
            mark = len(naming.said) if naming is not None else 0
        else:
            waiting.append((step, atom, mark))
            step, atom = _formula_steps(asked, naming, atoms), -1
        given = None


def _text(pieces: Sequence[str], visits: int = 0) -> str:
    """Words made of some pieces, once their work is spent: `_TERM` for the text and for each atom
    that it visits. Words longer than the words of a whole statement may be are refused before they
    are made, as they would be a part of them: so no text that a print copies is longer."""
    if sum(map(len, pieces)) > _MOST_WORDS:
        raise _TooMuchWork(_WORDS_TOO_LONG)
    _spend(_TERM * (1 + visits))
    return "".join(pieces)


def _number_text(number: Fraction | int) -> str:
    """A number as the words write it, once its top and its bottom are known to have at most
    `_MOST_PRINTED_BITS` bits each: so each has at most 4,300 digits, which `str` writes whatever
    the interpreter's own limit is by default, and the words never depend on that limit."""
    if max(number.numerator.bit_length(), number.denominator.bit_length()) > _MOST_PRINTED_BITS:
        raise _TooMuchWork(_NUMBER_TOO_LARGE)
    return str(number)


def _plain(one: Atom) -> str | None:
    """The words of an atom that is one word already, which a formula prints with no step of its
    own: an unknown, a whole number or a box root by its name, and pi. Else `None`."""
    if one.kind in ("unknown", "whole", "box_root"):
        return _shown_name(one.name)
    return "pi" if one.kind == "pi" else None


def _formula_steps(a: Polynomial, naming: _Names | None, atoms: Sequence[Atom]) -> _Step:
    """The words of a polynomial, as a step of `_run_words`: it asks for the words of each atom in
    it that prints as no name and is not one word already (`_plain`), in order, and is spent, and
    asked against the cap, before its words are joined (`_text`)."""
    if naming is not None:
        a = naming.shown(a)
    pieces: list[str] = []
    visits = 0
    for monomial, number in sorted(a.items(), key=lambda term: (not term[0], term[0])):
        parts: list[tuple[str, ...]] = []
        for atom, power in monomial:
            named = naming.word(atom) if naming is not None else None
            word = named if named is not None else _plain(atoms[atom])
            if word is None:
                word = yield atom
            parts.append((word, f"**{power}") if power > 1 else (word,))
        visits += len(monomial)
        if abs(number) != 1 or not parts:
            size = abs(number)
            shown = _number_text(size)
            parts.insert(0, ("(", shown, ")") if size.denominator > 1 and parts else (shown,))
        if pieces:
            pieces.append(" - " if number < 0 else " + ")
        elif number < 0:
            pieces.append("-")
        for place, part in enumerate(parts):
            if place:
                pieces.append(" * ")
            pieces.extend(part)
    return _text(pieces, visits) if pieces else _text(("0",))


def _asked(atom: int) -> _Step:
    """A step of printing that asks for the words of one atom, and gives them as its own."""
    return (yield atom)


def _listed(formulas: Iterable[Polynomial]) -> Generator[Polynomial, str, list[str]]:
    """The words of some formulas, asked for in turn."""
    said = []
    for one in formulas:
        said.append((yield one))
    return said


def _between(said: Sequence[str], comma: str = ", ") -> list[str]:
    """Some words as pieces of one text, with `comma` between each and the next."""
    pieces: list[str] = []
    for place, one in enumerate(said):
        if place:
            pieces.append(comma)
        pieces.append(one)
    return pieces


def _atom_in_words(atoms: Sequence[Atom], atom: int, naming: _Names | None) -> _Step:
    """One atom as a formula shows it, by its role, whether or not it has a name.

    It is a step of `_run_words`: it asks for the words of each formula that the atom is made of,
    in turn, and is given them. What it is of (`inside`) is asked first, as by the calls before,
    but only of the kinds that print it. Its words are spent, and asked against the cap, before
    they are joined (`_text`).
    """
    one = atoms[atom]
    plain = _plain(one)
    if plain is not None:
        return plain
    if one.kind == "integral" and one.wave and one.by is not None:
        ends = []
        for value in (*one.at_from.values(), *one.at_to.values()):
            ends.append((yield value))
        parameter = atoms[one.by].name
        factor = yield one.factor
        wave = ("integral((", factor, ") * |", one.wave, "(", parameter, ")|, ", parameter)
        return _text((*wave, ", from ", ends[0], " to ", ends[1], ")"))
    if one.kind in ("integral", "open"):
        inside = yield one.of
        assert one.by is not None
        by = yield _atom(one.by)
        start = yield one.at_from.get(one.by, {})
        if one.at_to or one.kind == "open":
            end = yield one.at_to.get(one.by, {})
        else:
            end = "positive infinity"
        word = "open_integral" if one.kind == "open" else "integral"
        path = yield from _path_in_words(atoms, one)
        return _text((word, "(", inside, " d", by, " from ", start, " to ", end, *path, ")"))
    if one.jet is not None:
        jet = one.jet
        args = yield from _listed(one.members)
        counts = ", ".join(
            f"{atoms[axis].name}={count}"
            for (axis, _), count in zip(jet.coordinates, jet.index, strict=True)
            if count
        )
        tail = (" [jet ", counts, "]") if counts else ()
        return _text((_shown_name(one.name), "(", *_between(args), ")", *tail))
    if one.follow is not None:
        args = yield from _listed(one.members)
        tail = (" [jet ", one.follow.by_name, "=1]") if one.follow.by is not None else ()
        return _text((one.name, "(", *_between(args), ")", *tail))
    if one.kind == "least":
        members = yield from _listed(one.members)
        return _text(("least(", *_between(members), ")"))
    if one.kind in _COMPLEX_GAMMA:
        args = yield from _listed(one.members)
        mode = ", abel=True" if one.abel else ""
        return _text((one.kind, "(", *_between(args), mode, ")"))
    inside = yield one.of
    if one.kind == "whole_turn":
        return _text(("whole_turn(", inside, ")"))
    if one.kind in ("sin", "cos", "exp", "log", *_ANALYTIC):
        return _text((one.kind, "(", inside, ")"))
    return _text(
        {
            "floor": ("floor(", inside, ")"),
            "root": ("sqrt(", inside, ")"),
            "inverse": ("(1 / (", inside, "))"),
        }[one.kind]
    )


class _Names:
    """The names of one statement's words (ADR 124), and which of them the words have used.

    A name of one atom prints wherever that atom would, also inside other atoms. Any other name
    prints where `_fold` finds its formula in a formula. Name `j` is the number `size + j`, past
    the atoms. While the line of name `j` is printed, only the names before it are used (`until`).
    All that its folds and checks do is spent from one `_Work`, so the words of one statement take
    at most `_WORK` to print. The same work is spent from the statement's budget, and a statement
    that runs out of it there is told so with the words of that cap first (`_within`).

    `said` holds the names in the order in which the words first used them, so that the print can
    give an atom its words again and mark again the names that they used (`replay`).
    """

    def __init__(self, size: int, lets: Sequence[Let]) -> None:
        """The names of a statement with `size` atoms."""
        _spend(sum(_pass_work(one.expansion) for one in lets))
        self.size = size
        self.lets = lets
        self.until = len(lets)
        self.used: set[int] = set()
        self.said: list[int] = []
        self.atom_of = {
            j: atom for j, one in enumerate(lets) if (atom := _lone_atom(one.expansion)) is not None
        }
        self.of_atom = {atom: j for j, atom in self.atom_of.items()}
        self.atoms = [frozenset(_atoms_in(one.expansion)) for one in lets]
        self.reached = sum(map(len, self.atoms))
        self.back = {size + j: one.expansion for j, one in enumerate(lets)}
        self.order = sorted(
            (
                _named(size + j, one.expansion)
                for j, one in enumerate(lets)
                if j not in self.atom_of
            ),
            key=lambda name: (-len(name[1]), -name[0]),
        )
        self.work = _Work(_WORK)
        self._shown: dict[tuple[int, frozenset[tuple[Monomial, Fraction]]], Polynomial] = {}

    def shown(self, a: Polynomial) -> Polynomial:
        """A formula with the names put in that print it shorter. Only a name whose formula has no
        atom that `a` lacks is tried, so no other atom comes into the words of `a`. Each name is
        looked at, and the atoms of its formula, before any is tried."""
        with _within(_PRINT_TOO_MUCH):
            _spend(_pass_work(a))
            key = (self.until, frozenset(a.items()))
            if key not in self._shown:
                _spend(_TERM * len(self.order) + self.reached)
                here = _atoms_in(a)
                tried = [
                    name
                    for name in self.order
                    if name[0] - self.size < self.until and self.atoms[name[0] - self.size] <= here
                ]
                shown = _fold(a, tried, self.work) if tried else a
                # Never print a form that is not the formula: the check is exact, as a polynomial.
                _ask(
                    shown is a or _put_names(shown, self.back, self.work) == a,
                    "a name does not stand for its formula",
                )
                self._shown[key] = shown
            return self._shown[key]

    def word(self, atom: int) -> str | None:
        """The name to print for an atom, or for the number of a name, and else `None`."""
        j = atom - self.size if atom >= self.size else self.of_atom.get(atom)
        if j is None or j >= self.until:
            return None
        if j not in self.used:
            self.used.add(j)
            self.said.append(j)
        return self.lets[j].name

    def replay(self, names: Iterable[int]) -> None:
        """Mark used the names that the words of an atom used where they were made, as printing
        the atom again would: those that the words had used before are marked already."""
        for j in names:
            if j not in self.used:
                self.used.add(j)
                self.said.append(j)

    def lines(self, atoms: Sequence[Atom]) -> list[str]:
        """The line of each name that the words used, or that such a line uses, in their order.

        Each is printed with the names before it alone, so no line uses its own name or a later
        one, and the lines read from the top down. A name that is used nowhere is not printed.
        """
        lines: dict[int, str] = {}
        for j in reversed(range(len(self.lets))):
            if j not in self.used:
                continue
            self.until = j
            one = self.lets[j]
            atom = self.atom_of.get(j)
            text = (
                _run_words(_asked(atom), atoms, self)
                if atom is not None
                else _formula_in_words(atoms, one.expansion, self)
            )
            lines[j] = f"{one.name} stands for {text}"
        self.until = len(self.lets)
        return [lines[j] for j in sorted(lines)]


def _by_parts(one: Atom) -> bool:
    """Whether an integral is by parts: open, or one that closes an open one."""
    return one.kind == "open" or (one.kind == "integral" and one.against is not None)


def _path_in_words(atoms: Sequence[Atom], one: Atom) -> Generator[Polynomial, str, list[str]]:
    """For an integral by parts, how each unknown that changes along it goes, and else nothing:
    the pieces of those words, which the integral joins with its own.

    Its value depends on those ends, and two that differ only there would print the same. As a
    part of `_atom_in_words`, it asks for the words of each formula in turn.
    """
    if not _by_parts(one):
        return []
    paths: list[tuple[str, ...]] = []
    for atom, rate in sorted(one.rates.items()):
        if atom == one.by:
            continue
        start = yield one.at_from[atom]
        end = yield one.at_to[atom]
        speed = yield rate
        paths.append((atoms[atom].name, " goes from ", start, " to ", end, " at the rate ", speed))
    pieces: list[str] = [", as "] if paths else []
    for place, path in enumerate(paths):
        if place:
            pieces.append(" and ")
        pieces.extend(path)
    return pieces


def _claims_in_words(
    atoms: Sequence[Atom], found: Iterable[Claim], naming: _Names | None = None
) -> str:
    """Claims as the words say them, `f kind 0`, with " and " between them, and each that is
    said twice only once. The words of a claim said again are not counted among what the print
    has made (`_Print.made`), as the words do not keep them."""
    printing = _print_of(atoms)
    texts: dict[str, None] = {}
    for kind, of in found:
        formula = _formula_in_words(atoms, of, naming)
        text = f"{formula} {kind} 0"
        if text in texts and printing is not None:
            printing.made -= len(formula)
        texts[text] = None
    return " and ".join(texts)
