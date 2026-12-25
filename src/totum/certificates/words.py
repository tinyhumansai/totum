"""What a checked statement says, in words, written from the checked data alone.

`in_words` makes the text that is printed for each theorem, so that what is printed is what was
checked, and not what the program meant. `_formula_in_words` writes a formula, naming each atom
by its role. The text is made here and not copied from the file.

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

from collections.abc import Container, Generator, Iterable, Sequence
from contextvars import ContextVar
from dataclasses import replace
from fractions import Fraction

from .atoms import _ANALYTIC, _COMPLEX_GAMMA, Atom, _atoms_in
from .core import Claim, Monomial, Polynomial, _ask
from .folds import (
    _WORK,
    _fold,
    _lone_atom,
    _named,
    _put_names,
    _Work,
)
from .formulas import _parts_reached
from .lets import (
    _MOST_PRINTED_BITS,
    _MOST_WORDS,
    _NUMBER_TOO_LARGE,
    _PRINT_TOO_MUCH,
    _WORDS_TOO_LONG,
    _bound_name,
)
from .polynomials import _add, _atom, _number, _says
from .statements import Ending, Let, Premise, Says, Statement
from .work import (
    _TERM,
    _current,
    _Kept,
    _pass_work,
    _spend,
    _TooMuchWork,
    _within,
    bounded,
)


def _witness_bound_claims(atom: Atom, term: Polynomial) -> Iterable[Claim]:
    if atom.above is not None:
        yield ">", _add(term, _number(atom.above), -1)
    if atom.below is not None:
        yield ">", _add(_number(atom.below), term, -1)
    if atom.range is not None:
        low, high = atom.range
        yield ">=", _add(term, _number(low), -1)
        yield ">=", _add(_number(high), term, -1)


def _atoms_in_all(*formulas: Polynomial) -> set[int]:
    """The atoms of some formulas, once a pass over each is spent, if a budget is open."""
    budget = _current()
    if budget is not None:
        budget.spend(sum(map(_pass_work, formulas)))
    return {atom for one in formulas for atom in _atoms_in(one)}


def _clocks(s: Statement) -> set[int]:
    """The unknowns that only tell the time: see `_check_comes_back`.

    One is in the rate of no other unknown. Each rate is looked through once, and how many rates
    each atom is in is counted, so that the rates are not looked through again for each unknown.
    """
    found = set()
    inside = {atom: _atoms_in_all(rate) for atom, rate in s.rates.items()}
    rates_with: dict[int, int] = {}
    for atoms in inside.values():
        for atom in atoms:
            rates_with[atom] = rates_with.get(atom, 0) + 1
    _spend(_TERM * len(rates_with))
    for atom, rate in s.rates.items():
        in_others = rates_with.get(atom, 0) > (atom in inside[atom])
        if (
            rate == _number(1)
            and not in_others
            and _says(s.start, "==", _atom(atom))
            and _says(s.goal, ">", _atom(atom))
        ):
            found.add(atom)
    return found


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


class _Table[T]:
    """What each atom of one list of atoms names, each worked out once and kept: `_Frees` and
    `_Fields` are its two kinds.

    Each atom is worked out from what it reaches, and kept: one walk of each atom, however many
    paths lead to it, and however many formulas ask. The reader asks each atom to refer only to
    atoms before it, but a statement made in another way may list an atom before what it is made
    of, as a program that numbers a statement's atoms in an order of its own does: the walk takes
    them in any order, and refuses atoms made of each other in a circle. It waits on a list of its
    own, not in a call. One table serves every question about one list of atoms: a rule that asks of
    many claims, as `same_for_all` does, makes one for the statement and hands it to each. What
    each atom reaches, and each set of names put together, is spent before it is made. What the
    table holds counts against what the statement may keep (`work._Kept`), one for each atom and
    one for each name, for as long as the table lasts: a chain of atoms each with a name of its
    own holds the square of its length.
    """

    def __init__(self, atoms: Sequence[Atom]) -> None:
        """No atom worked out yet."""
        self.atoms = atoms
        self.known: dict[int, frozenset[T]] = {}
        self.kept = _Kept()

    def __del__(self) -> None:
        """Keep none of it any more: the table is gone."""
        self.kept.drop(self.kept.weight)

    def of(self, *formulas: Polynomial) -> set[T]:
        """What the atoms of some formulas name, together."""
        parts = [self.atom(atom) for atom in _atoms_in_all(*formulas)]
        _spend(sum(_TERM + len(part) for part in parts))
        found: set[T] = set()
        for part in parts:
            found |= part
        return found

    def atom(self, number: int) -> frozenset[T]:
        """What one atom names, with each atom that it reaches worked out first."""
        known = self.known
        if number not in known:
            waiting = [number]
            opened: set[int] = set()
            while waiting:
                atom = waiting[-1]
                if atom in known:
                    waiting.pop()  # Reached on two paths, and worked out on the first.
                    continue
                missing = [n for n in self._reached(atom) if n not in known]
                if missing:
                    # What waits above an opened atom is what it is made of: to meet it again there
                    # is to meet a circle.
                    assert atom not in opened, "atoms are made of each other"
                    opened.add(atom)
                    waiting += missing
                    continue
                waiting.pop()
                opened.discard(atom)
                made = self._made(atom)
                self.kept.add(1 + len(made))
                known[atom] = made
        return known[number]

    def _reached(self, atom: int) -> Iterable[int]:
        """The atoms that one atom goes into, once that is spent."""
        raise NotImplementedError

    def _made(self, atom: int) -> frozenset[T]:
        """What one atom names, from what the atoms that it reaches name, each worked out."""
        raise NotImplementedError


class _Frees(_Table[int]):
    """The unknowns that the words of each atom name freely, but not as names inside integrals,
    each worked out once (`_free`). `fields` is the table of the fields that the same atoms name,
    for the same questions (`_fields_named`)."""

    def __init__(self, atoms: Sequence[Atom]) -> None:
        """No atom worked out yet."""
        super().__init__(atoms)
        self.fields = _Fields(atoms)

    def _reached(self, atom: int) -> set[int]:
        """The atoms that the words of one atom go into."""
        one = self.atoms[atom]
        if one.kind in ("unknown", "whole"):
            return set()
        if one.kind in ("integral", "open"):
            inside = [one.of, one.factor, *one.at_from.values(), *one.at_to.values()]
            if _by_parts(one):
                inside += one.rates.values()
            return _atoms_in_all(*inside)
        if one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
            return _atoms_in_all(*one.members)
        return _atoms_in_all(one.of)

    def _made(self, atom: int) -> frozenset[int]:
        """What one atom names freely, from what the atoms that it reaches name."""
        one = self.atoms[atom]
        if one.kind in ("unknown", "whole"):
            return frozenset({atom})
        if one.kind in ("integral", "open"):
            assert one.by is not None
            inside = [one.of, one.factor]
            bound = {one.by}
            if _by_parts(one):
                inside += one.rates.values()
                bound |= one.rates.keys() | _atoms_in_all(*one.rates.values())
            ends = self._union(*one.at_from.values(), *one.at_to.values())
            return frozenset((self._union(*inside) - bound) | ends)
        if one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
            return frozenset(self._union(*one.members))
        return frozenset(self._union(one.of))

    def _union(self, *formulas: Polynomial) -> set[int]:
        """What the atoms of some formulas name freely, each worked out already."""
        parts = [self.known[atom] for atom in _atoms_in_all(*formulas)]
        _spend(sum(_TERM + len(part) for part in parts))
        found: set[int] = set()
        for part in parts:
            found |= part
        return found


def _free(atoms: Sequence[Atom], *formulas: Polynomial, frees: _Frees | None = None) -> set[int]:
    """The unknowns that the words of some formulas name, but not as a name inside an integral.

    The parameter of an integral is such a name, and so are, in one by parts, what changes along
    it and the rate of each. Each stands for a number at each point of the integral. With `frees`,
    the table of those atoms that others asked for already is used, and filled.
    """
    return (frees if frees is not None else _Frees(atoms)).of(*formulas)


def _in_start_in_words(s: Statement, naming: _Names | None = None) -> str:
    """What the derivatives in the start are, as `_check_in_start` showed: a line after the start.

    The moment is held, and not moved with the start: "at the same time after a start". With a
    moved number, the start that is moved is printed outright, from the one claim of each tracked
    unknown at first, so that no other reading of "at first" can be taken for it.
    """
    found = s.in_start
    assert found is not None
    atoms = s.atoms
    letter = _unused_letter(s, naming)
    many = len(found.moves) > 1
    hs = [f"{letter}{i + 1}" if many else letter for i in range(len(found.moves))]
    xs = ", ".join(atoms[x].name for x in found.tracked)

    def direction(d: tuple[Polynomial, ...]) -> str:
        text = ", ".join(_formula_in_words(atoms, one, naming) for one in d)
        return text if len(d) == 1 else f"({text})"

    turns = [
        f"by {h} times {direction(move.direction)}"
        for h, move in zip(hs, found.moves, strict=True)
        if move.direction is not None
    ]
    numbers = [
        f"{atoms[move.parameter].name} moved by {h}"
        for h, move in zip(hs, found.moves, strict=True)
        if move.parameter is not None
    ]
    if numbers:
        # The check kept the start that is moved, so that the words never work it out again.
        moved = found.moved_start
        assert moved is not None
        at = ", ".join(
            f"{atoms[x].name} = {_formula_in_words(atoms, start, naming)}"
            for x, start in zip(found.tracked, moved, strict=True)
        )
        start = f"a start {at} with {' and '.join(numbers)}, in the rates and in that start" + (
            f", and then moved {' and '.join(turns)}" if turns else ""
        )
    else:
        start = f"a start moved {' and '.join(turns)} from where it is"
    blocks = []
    for index, ws in found.blocks:
        times = " and ".join(f"{_times_in(n)} in {h}" for n, h in zip(index, hs, strict=True) if n)
        blocks.append(f"{', '.join(atoms[w].name for w in ws)} {times}")
    return (
        f"so, at each moment, these are derivatives at {' = '.join(hs)}"
        f" = 0 of {xs} at the same time after {start}, with all else as it was: "
        + "; ".join(blocks)
    )


def _derivative_rates_in_words(s: Statement) -> str:
    """The one line that stands for the rates of the derivatives in the start, which are not
    printed: `_check_in_start` showed that they are what the line after the start says."""
    found = s.in_start
    assert found is not None
    ws = [s.atoms[w].name for w in found.derivatives()]
    if len(ws) == 1:
        return (
            f"{ws[0]} changes at the rate that makes it the derivative that the line after the "
            "start says (the checker works it out from the rates above)"
        )
    return (
        f"{', '.join(ws)} change at the rates that make them the derivatives that the line after "
        "the start says (the checker works them out from the rates above)"
    )


def _times_in(count: int) -> str:
    """How many times a block is differentiated in one h: once, twice, 3 times."""
    return {1: "once", 2: "twice"}.get(count, f"{count} times")


def _unused_letter(s: Statement, naming: _Names | None = None) -> str:
    """The letter of the numbers by which the start is moved: h, unless an atom, a field, a
    motion that defines numbers (ADR 119) or a name of the words (ADR 124) is named h, or h and
    digits; then hh, and so on, so that the line names nothing else of the statement. For
    "same_for_all" the statement is the one inside, with its motions, which the words around it
    print first, and the names of `naming` are on the statement around.

    A name keeps out only the letter of as many h as it begins with, when only digits, or
    nothing, follow them: so each name is read once, and not once for each letter tried."""
    names = {one.name for one in s.atoms if one.name} | {one.name for one in s.follows}
    names |= {one.name for one in naming.lets} if naming is not None else set()
    _spend(_TERM * len(names) + sum(map(len, names)))
    taken = set()
    for name in names:
        rest = name.lstrip("h")
        if len(rest) < len(name) and (not rest or rest.isdigit()):
            taken.add(len(name) - len(rest))
    count = 1
    while count in taken:
        count += 1
    return "h" * count


def _definitions_in_words(s: Statement, naming: _Names | None = None) -> list[str]:
    """Each motion that defines numbers, whole, before the claims that speak of them (ADR 119).

    Every part of what makes two definitions one is in the words: the name, each unknown with its
    rate and start, the clock, where it ends, and the derivatives in the arguments. So two that
    differ print two texts.
    """
    # Imported here: `follows.py` imports this module.
    from .follows import _time, _values_needed

    lines = []
    atoms = s.atoms

    def named(found: Iterable[int]) -> str:
        return ", ".join(atoms[atom].name for atom in found)

    # The arguments in which numbers of each motion are differentiated, by one pass over the atoms.
    _spend(_TERM * len(atoms))
    differentiated: dict[int, set[int]] = {}
    for one in atoms:
        if one.follow is not None and one.follow.by is not None:
            differentiated.setdefault(one.follow.definition, set()).add(one.follow.by)
    for definition in s.follows:
        rates = ", ".join(
            f"{atoms[x].name} changes at the rate {_formula_in_words(atoms, rate, naming)}"
            + (" (its clock)" if x == definition.clock else "")
            for x, rate in zip(definition.unknowns, definition.rates, strict=True)
        )
        start = " and ".join(
            f"{_formula_in_words(atoms, _add(_atom(x), at, -1), naming)} == 0"
            for x, at in zip(definition.unknowns, definition.start, strict=True)
        )
        clock = atoms[definition.clock].name
        level = _formula_in_words(atoms, definition.until, naming)
        if definition.timed:
            time = _formula_in_words(atoms, _time(definition), naming)
            end = f"it ends at the moment {clock} is {time}"
            where = f"{time} is above 0, and the motion goes on until that moment"
        else:
            end = f"it ends at the first moment at which {level} >= 0"
            where = (
                f"{level} is below 0 at the start, the motion goes on until that moment, and the "
                f"rate of {level} is above 0 then"
            )
        if _values_needed(atoms, definition):
            # Decision 3 of ADR 126: the start, or the time, has a value only somewhere.
            parts = "the start and the time" if definition.timed else "the start"
            if definition.tangents:
                parts += ", and in their derivatives in the arguments with tangents,"
            where = (
                f"each root and log in {parts} is of what is above 0, each one over something "
                f"there of what is not 0, {where}"
            )
        arguments = named(definition.arguments)
        lines.append(
            f"motion {definition.name} of ({arguments}): {rates}; at first: {start}; {end}"
        )
        along_each: dict[int, list[tuple[int, int]]] = {}
        for x, i, w in definition.tangents:
            along_each.setdefault(i, []).append((x, w))
        for i in sorted(along_each):
            pairs = along_each[i]
            moved = named(x for x, _ in pairs)
            along = atoms[definition.arguments[i]].name
            lines.append(
                f"{named(w for _, w in pairs)} {'is' if len(pairs) == 1 else 'are'} how {moved} "
                f"change{'s' if len(pairs) == 1 else ''} with {along}: the derivative"
                f"{'' if len(pairs) == 1 else 's'} of {moved}, at the same time after the start, "
                f"as {along} moves from where it is, with all else as it was"
            )
        numbers = ", ".join(f"{definition.name}.{atoms[x].name}" for x in definition.unknowns)
        lines.append(
            f"{numbers} of ({arguments}) are {named(definition.unknowns)} at that moment; each has "
            f"a value only where {where}"
        )
        # The first motion equal to this one, as the atoms name a motion by its place.
        _spend(_TERM * len(s.follows))
        index = s.follows.index(definition)
        for by in sorted(differentiated.get(index, ())):
            name = atoms[definition.arguments[by]].name
            lines.append(
                f"[jet {name}=1] after a number of {definition.name} is its derivative in its "
                f"argument {name}, with the moment at which the motion ends moving too, and it has "
                "a value wherever the number does"
            )
    return lines


def _said(s: Statement) -> list[Polynomial]:
    """Every formula that the words of a statement may name, but for those of a method's proof."""
    said = [*s.rates.values(), *s.limits.values(), *([s.weight] if s.weight is not None else [])]
    said += [of for _, of in [*s.given, *s.always, *s.start, *s.throughout, *s.goal]]
    said += [of for _, of in [*s.each, *s.large]]
    said += [of for steps, when in s.events for of in [*steps.values(), *(f for _, f in when)]]
    said += [of for _, of in s.so_when]
    said += [of for pair in s.steps.values() for of in pair]
    said += [of for one in s.endings for part in one.says for _, of in [*part.goal, *part.always]]
    said += [of for one in s.assumed for part in one.says for _, of in [*part.goal, *part.always]]
    # The words of a part with a deadline, or with a first moment, name these.
    said += [of for one in s.endings for part in one.says for of in _moment_of(part)]
    said += [_atom(atom) for atom in s.bounds]
    said += [of for premise in s.everywhere for _, of in (*premise.where, *premise.claims)]
    if s.rule == "joined":
        # The words of a moment by a deadline, or of the first moment of something, name these.
        said += [*(s.by or ()), *([s.first[1]] if s.first is not None else [])]
    if s.matrix_rank is not None:
        source, _ = s.matrix_rank
        said += [entry for row in source for entry in row]
    if s.in_start is not None:
        # The words of the derivatives in the start name the moves: each direction, and each
        # number that is moved, so that a whole number or a fixed one there is asked and listed.
        for move in s.in_start.moves:
            said += [
                *(move.direction or ()),
                *([_atom(move.parameter)] if move.parameter is not None else []),
            ]
    return said


def _moment_of(part: Says) -> list[Polynomial]:
    """The clock and the deadline of a part with `by`, or the formula of its `first`."""
    return [*(part.by or ()), *([part.first[1]] if part.first is not None else [])]


def _numbers_givens(
    s: Statement, frees: _Frees | None = None
) -> tuple[list[Claim], list[Claim], list[Claim]]:
    """For "same_for_all": what is given of the lists alone, what is said of the numbers, and the
    rest of what the statement inside is given, each in its order.

    A given that names no number, and nothing but what the lists hold, is about the lists. It is
    said before the numbers, and their formulas may rest on it. One that names numbers, and
    nothing outside their lists, is said of the numbers: it is claimed, and shown. Any other is
    taken for true with the rest. The formula of each number is in none of the three.
    """
    inner = s.inner
    assert inner is not None
    listed = _all_listed(s)
    frees = frees if frees is not None else _Frees(inner.atoms)
    lists: list[Claim] = []
    claimed: list[Claim] = []
    rest: list[Claim] = []
    for index, claim in enumerate(inner.given):
        if index in s.witnessed:
            continue
        names = _free(inner.atoms, claim[1], frees=frees)
        numbers = names & s.chosen.keys()
        others = names - numbers
        if not numbers:
            (lists if others <= listed else rest).append(claim)
        elif others <= {member for number in numbers for member in s.chosen[number]}:
            claimed.append(claim)
        else:
            rest.append(claim)
    return lists, claimed, rest


def _all_listed(s: Statement) -> set[int]:
    """For "same_for_all": all that the lists of its numbers and of its fields hold."""
    found = {member for members in s.chosen.values() for member in members}
    return found | {member for members in s.fields_chosen.values() for member in members}


class _Fields(_Table[str]):
    """The fields that each atom names, as a jet of each at any depth, each worked out once.

    It goes down by what each atom depends on, as `formulas._reachable` does, so it names the jets
    that that walk reaches (`_fields_named`).
    """

    def _reached(self, atom: int) -> list[int]:
        """What one atom depends on, as `_reachable` goes down from it."""
        parts = _parts_reached(self.atoms, atom)
        _spend(_TERM * (1 + len(parts)))
        return parts

    def _made(self, atom: int) -> frozenset[str]:
        """The fields that one atom names: its own, if it is a jet, and those of its parts."""
        parts = [self.known[n] for n in self._reached(atom)]
        _spend(sum(_TERM + len(part) for part in parts))
        one = self.atoms[atom]
        found = {one.name} if one.jet is not None else set()
        for part in parts:
            found |= part
        return frozenset(found)


def _fields_named(
    atoms: Sequence[Atom], *formulas: Polynomial, fields: _Fields | None = None
) -> set[str]:
    """The fields that some formulas name, as a jet of each, also inside an argument. With
    `fields`, the table of those atoms that others asked for already is used, and filled."""
    return (fields if fields is not None else _Fields(atoms)).of(*formulas)


def _premises_split(s: Statement, frees: _Frees | None = None) -> tuple[list[int], list[int]]:
    """For "same_for_all": the premises at every point of the statement inside that are claimed of
    what it says there is, and the rest, each by its place, in order (ADR 121).

    A premise that names a field or a number that is chosen is claimed: it is part of what is said
    to be there, and is shown with the witnesses put in. `_ask_premises_claimed` asks that it
    names nothing else but their lists and its own points. Any other premise is taken for true
    with the rest, and needs its example, as for one with no field chosen. The witness of a field
    is in neither.
    """
    inner = s.inner
    assert inner is not None
    frees = frees if frees is not None else _Frees(inner.atoms)
    claimed: list[int] = []
    rest: list[int] = []
    for index, premise in enumerate(inner.everywhere):
        if index in s.field_witnessed:
            continue
        formulas = [of for _, of in (*premise.where, *premise.claims)]
        chosen = _fields_named(inner.atoms, *formulas, fields=frees.fields) & s.fields_chosen.keys()
        numbers = _free(inner.atoms, *formulas, frees=frees) & s.chosen.keys()
        (claimed if chosen or numbers else rest).append(index)
    return claimed, rest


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


def _premise_in_words(atoms: Sequence[Atom], premise: Premise, naming: _Names | None = None) -> str:
    """At every point, where it holds: what holds there."""
    at = ", ".join(atoms[point].name for point in premise.at)
    at = at if len(premise.at) == 1 else f"({at})"
    where = f" with {_claims_in_words(atoms, premise.where, naming)}" if premise.where else ""
    return f"at every point {at}{where}: {_claims_in_words(atoms, premise.claims, naming)}"


def _same_for_all_words(
    s: Statement, naming: _Names | None = None, frees: _Frees | None = None
) -> list[str]:
    """What numbers the same for all say: first what is given of their lists alone, then the
    numbers with what is claimed of them, then all the rest that the statement inside says.

    No formula of a number is in the words, so two proofs with two formulas print one text, and
    a statement with no proof prints it too. The bounds of what a list holds are said as given,
    and those of a number as claimed, whether or not a proof used them.
    """
    inner = s.inner
    assert inner is not None
    atoms = inner.atoms

    def claims(found: Sequence[Claim]) -> str:
        return _claims_in_words(atoms, found, naming)

    def names(found: Iterable[int]) -> str:
        return ", ".join(atoms[atom].name for atom in found)

    frees = frees if frees is not None else _Frees(atoms)
    lists, claimed, rest = _numbers_givens(s, frees)
    listed = sorted(_all_listed(s))
    # A number may be made of a whole number of its list, and the words say so before they say
    # what it is made of. Where no list holds one, the line stays where it was, inside.
    first = any(atoms[atom].kind == "whole" for atom in listed)
    lines = _wholes_in_words(atoms) if first else []
    # A motion that defines numbers is closed, and reads no number that is chosen: it prints once,
    # first, and not again with the rest (ADR 126).
    lines += _definitions_in_words(inner)
    if listed and inner.rates:
        # Each of them is fixed in the motion: `_check_same_for_all` asks for that.
        if inner.rule == "tells" or inner.exact:
            lines.append(
                f"{names(listed)} "
                + (
                    "is an exact number, a fraction such as 3/7, and never changes"
                    if len(listed) == 1
                    else "are exact numbers, fractions such as 3/7, and never change"
                )
            )
        else:
            lines.append(f"{names(listed)} never change" + ("s" if len(listed) == 1 else ""))
    bounds = [claim for atom in listed for claim in _witness_bound_claims(atoms[atom], _atom(atom))]
    if lists or bounds:
        lines.append(f"given: {claims([*lists, *bounds])}")
    groups = [sorted(members) for members in s.chosen.values()]
    made = [
        f"made of {names(members)} alone" if members else "the same for all of this"
        for members in groups
    ]
    numbers = list(s.chosen)
    if not s.fields_chosen and len(numbers) == 1:
        chosen = f"there is a number {names(numbers)}, {made[0]}"
    elif not s.fields_chosen and all(group == groups[0] for group in groups):
        chosen = f"there are numbers {names(numbers)}, {made[0]}"
    elif not s.fields_chosen:
        each = [f"{atoms[number].name}, {one}" for number, one in zip(numbers, made, strict=True)]
        chosen = "there are numbers " + ", and ".join(each)
    else:
        each = [
            f"a number {atoms[number].name}, {one}"
            for number, one in zip(numbers, made, strict=True)
        ]
        each += [_field_in_words(inner, name, members) for name, members in s.fields_chosen.items()]
        chosen = ("there is " if len(each) == 1 else "there are ") + ", and ".join(each)
    said = [
        *(
            claim
            for number in numbers
            for claim in _witness_bound_claims(atoms[number], _atom(number))
        ),
        *claimed,
    ]
    held, others = _premises_split(s, frees)
    parts = [claims(said)] if said else []
    parts += [_premise_in_words(atoms, inner.everywhere[index], naming) for index in held]
    which = "".join(f"{part}, and " for part in parts)
    lines.append(f"{chosen}, with which {which}all that follows is so")
    rest_of = replace(inner, given=rest, everywhere=[inner.everywhere[n] for n in others])
    fields = set(s.fields_chosen)
    return lines + _words(rest_of, {*listed, *numbers}, first, fields, naming, frees, True)


def _field_in_words(inner: Statement, name: str, members: Sequence[int]) -> str:
    """A field that "same_for_all" says there is: its coordinates, its order, and its list."""
    atoms = inner.atoms
    _spend(_TERM * len(atoms))
    jet = next(one.jet for one in atoms if one.jet is not None and one.name == name)
    coordinates = ", ".join(atoms[axis].name for axis, _ in jet.coordinates)
    listed = ", ".join(atoms[member].name for member in sorted(members))
    made = (
        f"made of {listed} alone besides ({coordinates})"
        if members
        else f"made of ({coordinates}) alone"
    )
    return (
        f"a field {_shown_name(name)} of ({coordinates}) through order {jet.order}, {made}, "
        "defined at every point"
    )


def _side_in_words(side: Statement, yes: bool, given: bool) -> str:
    """The last line of a question: which side the statement `side` shows, and, for no, where."""
    if yes:
        return "answer: yes, in every case"
    point = ", ".join(
        f"{_shown_name(side.atoms[n].name)} = {_number_text(value)}"
        for n, value in sorted(side.point_witness.items())
    )
    meets = ", which meets all that is given" if given else ""
    return f"answer: no, as it fails at the point {point}{meets}"


@bounded
def in_words(s: Statement) -> list[str]:
    """What a statement says, made from the formulas that were checked and from nothing else.

    With names (ADR 124), the line of each name that is used comes first, `A stands for ...`,
    and above them, in a statement about a motion, about steps, about places, about a point, or a
    question, one line that says that a name stands for its formula at each moment, at each step,
    at each place, at the point below, or in every case. Put each
    name's formula, in brackets, wherever it is printed, and the lines are those of the statement
    without names, but for the order of terms: so they say what was checked. A name over what the
    words bind after its line is refused here, whoever prints them (`_ask_names_bind_nothing`).
    The names hold the atom numbers of the file: a caller that numbers the atoms again numbers
    them too, or prints without them, as `in_words(replace(s, lets=()))`.

    It is one print (`_Print`), whose work is spent from the current budget, or from a fresh
    allowance of its own if none is current (ADR 129). Words longer than `_MOST_WORDS` characters
    in all are refused: those of a text as it is made, and those of all the lines at the end.
    """
    token = _PRINTING.set(_Print(s.atoms))
    try:
        lines = _in_words(s)
    finally:
        _PRINTING.reset(token)
    if sum(map(len, lines)) > _MOST_WORDS:
        raise _TooMuchWork(_WORDS_TOO_LONG)
    _spend(_TERM * len(lines))
    return lines


def _in_words(s: Statement) -> list[str]:
    """The lines of `in_words`, made in its print."""
    frees = _Frees(s.atoms)
    if not s.lets:
        if s.inner is not None:
            return _same_for_all_words(s, frees=frees)
        return _words(s, set(), frees=frees)
    _ask_names_bind_nothing(s, frees)
    naming = _Names(len(s.atoms), s.lets)
    if s.inner is not None:
        said = _same_for_all_words(s, naming, frees)
    else:
        said = _words(s, set(), naming=naming, frees=frees)
    lines = naming.lines(s.atoms)
    return [*_names_header(s), *lines, *said] if lines else said


def _names_header(s: Statement) -> list[str]:
    """The line above the lines of the names, where the words speak of what changes.

    A name stands for its formula wherever it is printed, so a name of what moves moves with it,
    as the unknowns in it do. Without this line, a reader who took a name for one number fixed
    where its line is would read "at every moment: room > 0" as a claim about one number.
    """
    about = s.inner if s.inner is not None else s
    if about.rule == "no_closed_orbit":
        return ["each name stands for its formula at each place"]
    if about.rates:
        return ["each name stands for its formula at each moment"]
    if about.steps:
        return ["each name stands for its formula at each step"]
    if s.rule == "whether":
        return ["each name stands for its formula in every case"]
    if s.rule in ("there_is", "refutes"):
        # Before the line that gives the point, which the line of the names comes before.
        return ["each name stands for its formula at the point below"]
    return []


def _bound(s: Statement) -> set[int]:
    """Every unknown that some part of the words binds, after the lines of the names (ADR 124).

    Each is a number that the words speak of inside a part that binds it: the parameter of an
    integral, and what changes along one by parts; the numbers that an ending says there are, and
    those it is said for each of; the numbers of "same_for_all"; the points of a premise; the
    coordinates of a field; the root of "root"; the values of "there_is_by"; what each step has
    anew; what may be other for each n; the unknowns and arguments of a motion that defines
    numbers; the position and the family values of a sum over indices; the clock of "emerges",
    which its lines run "from 0 to" an end; and the numbers that derivatives in the start move,
    which their line moves "in the rates and in that start" (ADR 125). For "same_for_all" it is
    what the statement inside binds, and its numbers too.
    """
    found: set[int] = set()
    for one in (s, *([s.inner] if s.inner is not None else [])):
        for ending in (*one.endings, *one.assumed):
            found |= ending.some
            for part in ending.says:
                found |= part.each
        found |= one.chosen.keys()
        for premise in one.everywhere:
            found |= set(premise.at)
        if one.root_at >= 0:
            found.add(one.root_at)
        found |= one.witness_terms.keys()
        found |= one.fresh | one.varies | ({one.grows} if one.grows is not None else set())
        for definition in one.follows:
            found |= {*definition.unknowns, *definition.arguments}
        if one.indexed is not None:
            position, members, _ = one.indexed
            found |= {position, *members}
        if one.emergence is not None:
            found.add(one.emergence.clock)
        if one.in_start is not None:
            found |= one.in_start.parameters()
    _spend(_TERM * len(s.atoms))
    for atom in s.atoms:
        if atom.jet is not None:
            found |= {axis for axis, _ in atom.jet.coordinates}
        if atom.kind in ("integral", "open"):
            assert atom.by is not None
            found.add(atom.by)
            if atom.kind == "open" or atom.against is not None:
                found |= atom.rates.keys() | _atoms_in_all(*atom.rates.values())
    return found


def _ask_names_bind_nothing(s: Statement, frees: _Frees | None = None) -> None:
    """Refuse a name whose formula reaches an unknown that a part of the words binds (ADR 124).

    The lines of the names come first. A reader who reads `A stands for ...` as a number fixed
    there, and then meets a part that binds an unknown of it, would read another claim. It is
    asked of what the statement holds when it is printed, so of every binder that its words print:
    the driver asks it once the statement is checked, as some of them, such as what each step of
    "repeats" has anew, are known only then, and `in_words` asks it again for every caller.
    """
    if not s.lets:
        return
    frees = frees if frees is not None else _Frees(s.atoms)
    bound = _bound(s)
    for one in s.lets:
        reached = _free(s.atoms, one.expansion, frees=frees) & bound
        _ask(not reached, _bound_name(one.name, (s.atoms[n].name for n in sorted(reached))))
        fields = _fields_named(s.atoms, one.expansion, fields=frees.fields) & s.fields_chosen.keys()
        _ask(
            not fields,
            f"the name {one.name!r} stands for a formula of the field "
            + ", ".join(sorted(fields))
            + ", which the words say there is after its line",
        )


def _wholes_in_words(atoms: Sequence[Atom]) -> list[str]:
    """The line that says which unknowns are whole numbers, if any are.

    Without it a claim about a whole number reads as a claim about every real number.
    """
    whole = [one.name for one in atoms if one.kind == "whole"]
    if not whole:
        return []
    return [f"{', '.join(whole)} {'is a whole number' if len(whole) == 1 else 'are whole numbers'}"]


def _words(
    s: Statement,
    leave: set[int],
    wholes_said: bool = False,
    fields: Container[str] = (),
    naming: _Names | None = None,
    frees: _Frees | None = None,
    definitions_said: bool = False,
) -> list[str]:
    """What a statement says. Nothing is said here of what never changes in `leave`, nor of its
    bound, nor of the declaration of a field in `fields`, nor, with `definitions_said`, of its
    motions that define numbers: the words around it say that (see `_same_for_all_words`). They
    are still the statement's, so no letter that the words make up is one of their names."""
    if s.explicit_words:
        return s.explicit_words

    def claims(found: Sequence[Claim]) -> str:
        return _claims_in_words(s.atoms, found, naming)

    if s.rule == "there_is_by":
        terms = s.witness_terms
        choices = ", ".join(
            f"{s.atoms[n].name} = {_formula_in_words(s.atoms, of, naming)}"
            for n, of in terms.items()
        )
        assumptions: list[Claim] = []
        requirements: list[Claim] = []
        for claim in s.given:
            target = requirements if terms.keys() & _atoms_in_all(claim[1]) else assumptions
            target.append(claim)
        used = _atoms_in_all(*(of for _, of in [*s.given, *s.always]), *terms.values())
        for n in sorted(used):
            target = requirements if n in terms else assumptions
            target.extend(_witness_bound_claims(s.atoms[n], _atom(n)))
        requirements += s.always
        whole = [s.atoms[n].name for n in sorted(used) if s.atoms[n].kind == "whole"]
        lines = [f"whole numbers: {', '.join(whole)}"] if whole else []
        if assumptions:
            lines.append(f"given: {claims(assumptions)}")
        lines.append(
            f"there are values for {', '.join(s.atoms[n].name for n in terms)} with "
            f"{claims(requirements)}"
        )
        return [*lines, f"witness: {choices}"]

    if s.rule in ("there_is", "refutes"):
        assignments = ", ".join(
            f"{s.atoms[n].name} = {_number_text(v)}" for n, v in s.point_witness.items()
        )
        givens = [f"the point meets: {claims(s.given)}"] if s.given else []
        result = "holds" if s.rule == "there_is" else "fails"
        return [f"at the point {assignments}", *givens, f"{claims(s.always)} {result}"]

    def names(found: Iterable[int]) -> str:
        return ", ".join(s.atoms[atom].name for atom in sorted(found))

    lines = []
    _spend(_TERM * len(s.atoms))
    declared = {one.name: one.jet for one in s.atoms if one.jet is not None}
    for name, jet in declared.items():
        if name in fields:
            continue
        coordinates = ", ".join(s.atoms[axis].name for axis, _ in jet.coordinates)
        # In a motion it is at every point that the motion goes through, and so it says so.
        everywhere = ", defined at every point" if s.rates else ""
        lines.append(
            f"field {_shown_name(name)} of ({coordinates}) through order {jet.order}{everywhere}"
        )
    if not definitions_said:
        lines += _definitions_in_words(s, naming)
    lines += [_premise_in_words(s.atoms, premise, naming) for premise in s.everywhere]
    if not wholes_said:
        lines += _wholes_in_words(s.atoms)
    # The rates of derivatives in the start are not printed (ADR 125): one line stands for them.
    hidden = set(s.in_start.derivatives()) if s.in_start is not None else set()
    lines += [
        f"{s.atoms[atom].name} changes at the rate {_formula_in_words(s.atoms, rate, naming)}"
        for atom, rate in sorted(s.rates.items())
        if atom not in hidden
    ]
    if s.in_start is not None:
        lines.append(_derivative_rates_in_words(s))
    lines += s.handed
    if s.section is not None:
        axis, level, low, high = s.section
        along = 1 - axis
        result = "goes round for ever" if s.rule == "comes_back" else "returns to its exact start"
        return [
            *lines,
            f"a nonconstant motion from {s.atoms[axis].name} = {_number_text(level)} and "
            f"{_number_text(low)} < {s.atoms[along].name} < {_number_text(high)} {result}",
        ]
    said = _said(s)
    # What never changes is said only of a name that stands for one number in what is printed.
    frees = frees if frees is not None else _Frees(s.atoms)
    named = frees.of(*said)
    still = (s.fixed - s.limits.keys() - leave) & named
    if still and (s.rule == "tells" or s.exact):
        lines.append(
            f"{names(still)} "
            + (
                "is an exact number, a fraction such as 3/7, and never changes"
                if len(still) == 1
                else "are exact numbers, fractions such as 3/7, and never change"
            )
        )
    elif still:
        lines.append(f"{names(still)} never change" + ("s" if len(still) == 1 else ""))
    for atom, of in s.limits.items():
        lines.append(
            f"{s.atoms[atom].name} is where {_formula_in_words(s.atoms, of, naming)} settles"
        )
    if s.grows is not None:
        lines.append(
            f"{names(s.varies - {s.grows})}{', ' if s.varies - {s.grows} else ''}and "
            f"{s.atoms[s.grows].name} may be other numbers for each n, and "
            f"{s.atoms[s.grows].name} grows past every number"
        )
        lines.append(f"for each n: {claims(s.each)}")
        lines.append(f"for n large enough: {claims(s.large)}")
    if s.indexed is not None:
        position, members, folds = s.indexed
        length = s.atoms[position].name
        if members:
            lines.append(f"{names(members)} are the indexed family values at {length}")
        for kind, total, term in folds:
            lines.append(
                f"{s.atoms[total].name} is the {kind} of {_formula_in_words(s.atoms, term, naming)}"
                f" over indices from 0 up to {length} (exclusive)"
            )
    for number, (first, after) in sorted(s.steps.items()):
        lines.append(
            f"{s.atoms[number].name} starts at {_formula_in_words(s.atoms, first, naming)}, and"
            f" each step makes it {_formula_in_words(s.atoms, after, naming)}"
        )
    if s.fresh:
        lines.append(f"each step has another {names(s.fresh)}")
    for steps, when in s.events:
        made = [
            f"{s.atoms[atom].name} becomes {_formula_in_words(s.atoms, of, naming)}"
            for atom, of in sorted(steps.items())
        ]
        if s.must is not None:
            # It has to happen, and `when` is what is then true, by the rule.
            lines.append(
                f"at the first moment after the start at which {claims([('>=', s.must)])}, and at"
                f" the first after each event, an event happens, and at no other: {', '.join(made)}"
            )
            lines.append("if events pile up at a moment, nothing is said from that moment on")
            continue
        before = f", if {claims(when)} just before it" if when else ""
        lines.append(f"at each event{before}: {', '.join(made)}")
    # A bound is taken for true as what is given is, so it is said also where no proof used it. Two
    # proofs of one statement then read the same. One on the start of what moves says nothing later.
    moves = s.rates.keys() | s.steps.keys() | {atom for steps, _ in s.events for atom in steps}
    held = {atom for atom in named - moves if s.atoms[atom].above is not None}
    above = [
        (">", _add(_atom(atom), _number(s.atoms[atom].above or 0), -1))
        for atom in sorted((s.bounds | held) - leave)
    ]
    # A later moment comes only if the motion does not end first, unless that was shown.
    unless = "" if s.sure else ", unless the motion ends first"
    waits = bool(s.goal) and not s.at_once
    if s.rule == "no_closed_orbit" and s.weight is not None:
        lines.append(f"both rates are weighed by {_formula_in_words(s.atoms, s.weight, naming)}")
    words = {
        "no_closed_orbit": "so, no path closes in the region, as their divergence, or minus it, is",
        "numbers": "so",
        "partials": "so",
        "cases": "so",
        "each_n": "so",
        "repeats": "so, after any number of steps",
        "lasts": "so, from then on",
        "settles": "so, from that moment on",
        "settles_at": "so, from that moment on",
        "eventually": "so, from that moment on",
        "joined": "so, from that moment on" if waits else "so, from then on",
        "whether": "the question, whether in every case",
    }
    encloses = s.rule == "encloses"
    time = str(s.time) if s.time is None else _number_text(s.time)
    if encloses:
        lines.append(f"there is one motion from the start, and it goes on for the time {time}")
        goal = f"so, at the moment {time}"
    elif s.rule == "emerges" and s.emergence is not None:
        e = s.emergence
        clock = s.atoms[e.clock].name
        ends_at = _number_text(e.until)
        for atom in sorted(e.series):
            low, high = e.boxes[atom]
            lines.append(
                f"{s.atoms[atom].name} is "
                f"{_formula_in_words(s.atoms, e.series[atom], naming)} plus "
                f"{clock}^{e.orders[atom]} times a number from {_number_text(low)} to "
                f"{_number_text(high)}, for {clock} from 0 to {ends_at}"
            )
        lines.append(
            f"there is one motion with that, it is regular where {clock} is 0, and it goes on "
            f"until {clock} is {ends_at}"
        )
        for atom, rest in sorted(e.remainders.items()):
            lines.append(
                f"{s.atoms[rest].name} is what is left of {s.atoms[atom].name} over its series, "
                f"at the moment {ends_at}"
            )
        goal = f"so, at the moment {ends_at}"
    elif s.rule == "lasts_for" and s.stretch is not None:
        tick, until = s.stretch
        goal = (
            f"so, the motion goes on at least until {s.atoms[tick].name} is "
            f"{_formula_in_words(s.atoms, until, naming)}, and at that moment"
        )
    elif s.rule == "root":
        goal = f"so, there is exactly one number {s.atoms[s.root_at].name} with"
    elif s.rule == "joined" and s.by is not None:
        # The moment may be the one at which the clock is at the deadline. A motion that ends
        # before then, or is cut before then by `throughout`, is not still going on then.
        clock, deadline = (_formula_in_words(s.atoms, one, naming) for one in s.by)
        goal = (
            f"so, if the motion is still going on at the moment {clock} is {deadline}, then at a "
            "moment, at the start or later"
        )
    elif s.rule == "joined" and s.first is not None:
        # Nothing shows that the moment comes, so the words say what is so if it does.
        kind, of = s.first
        goal = (
            "so, if at some moment, at the start or later, "
            f"{_formula_in_words(s.atoms, of, naming)} {kind} 0, then at the first such moment"
        )
    elif s.at_once:
        goal = "so, at that moment too"
    elif s.rule == "comes_back":
        # Its goal says that a clock is above 0, at which it was at first.
        goal = f"so, at some later moment{unless}"
    elif s.rule == "handover":
        goal = f"so, after the hand-over, at a later moment{unless}"
    else:
        goal = f"so, at the start or later{unless}"
    for word, found in (
        ("given", [*s.given, *above]),
        (
            "at every step"
            if s.rule == "repeats"
            else "at every place"
            if s.rule == "no_closed_orbit"
            else "at every moment",
            s.throughout,
        ),
        ("at first", [*s.start, *([(">", _add({}, s.must, -1))] if s.must is not None else [])]),
        (goal, s.goal),
        (
            f"so, at every moment up to {time}" if encloses else words.get(s.rule, "so"),
            s.always[: len(s.start)] if s.so_when else s.always if s.matrix_rank is None else [],
        ),
        (
            f"so, from then on, at each moment at which {claims(s.so_when)}",
            s.always[len(s.start) :] if s.so_when else [],
        ),
    ):
        if word == goal and s.rule == "settles_at":
            lines.append("the unique forward solution from each such start continues for all time")
        if found:
            text = (
                " and ".join(s.partial_words)
                if found is s.always and s.partial_words
                else claims(found)
            )
            if word == "given" and s.given_words:
                text = " and ".join([*s.given_words, *([claims(above)] if above else [])])
            lines.append(f"{word}: {text}")
        if word == "at first" and s.in_start is not None:
            lines.append(_in_start_in_words(s, naming))
    if s.matrix_rank is not None:
        source, rank = s.matrix_rank
        rows = [
            ", ".join(_formula_in_words(s.atoms, entry, naming) for entry in row) for row in source
        ]
        matrix = ", ".join(f"[{row}]" for row in rows)
        lines.append(f"so, matrix({matrix}) has rank {rank}")

    def told(head: str, ending: Ending) -> None:
        """An ending, in a line that `head` begins, and each thing that it says."""
        some = ""
        if len(ending.some) == 1:
            some = f"there is a number {names(ending.some)} with which "
        elif ending.some:
            some = f"there are numbers {names(ending.some)} with which "
        lines.append(f"{head}{some}all of this is so")
        for part in ending.says:
            each = " and ".join(sorted(s.atoms[n].name for n in part.each))
            several = len(part.each) > 1
            every = f"for all numbers {each}" if several else f"for each number {each}"
            if part.goal and part.by is not None:
                # As for a "joined" with `by`: the moment may be the one at the deadline.
                clock, deadline = (_formula_in_words(s.atoms, one, naming) for one in part.by)
                before = f"{every}, " if part.each else ""
                lines.append(
                    f"{before}if the motion is still going on at the moment {clock} is {deadline}, "
                    f"then at a moment, at the start or later: {claims(part.goal)}"
                )
            elif part.goal and part.first is not None:
                # As for a "joined" with `first`: nothing shows that the moment comes.
                kind, of = part.first
                before = f"{every}, " if part.each else ""
                lines.append(
                    f"{before}if at some moment, at the start or later, "
                    f"{_formula_in_words(s.atoms, of, naming)} {kind} 0, then at the first such "
                    f"moment: {claims(part.goal)}"
                )
            elif part.goal:
                # The moment is another one for another N, so neither line may say one for all.
                moment = f"{every} there is a moment, " if part.each else ""
                lines.append(
                    f"{moment}at the start or later, unless the motion ends first: "
                    f"{claims(part.goal)}"
                )
            if part.always and part.goal:
                those = f", for {'those' if several else 'that'} {each}" if part.each else ""
                lines.append(f"from that moment on{those}: {claims(part.always)}")
            elif part.always:
                before = f"{every}, " if part.each else ""
                lines.append(f"{before}from the start on: {claims(part.always)}")

    if s.rule == "tells":
        lines.append(
            "there is one method of exact steps, the same for every such start, that always stops"
            " and gives one of these answers, which is then true of each motion from that start"
        )
        for ending in s.endings:
            told(f"the answer '{ending.name}' says that ", ending)
    if s.rule == "goes":
        if s.assumed:
            lines.append("for each motion from such a start that goes as follows:")
            for one in s.assumed:
                told("assumed: ", one)
            lines.append("each such motion goes one of these ways, which is then true of it:")
        else:
            lines.append(
                "for each motion from such a start, it goes one of these ways, which is then true "
                "of it:"
            )
        for ending in s.endings:
            told(f"the way '{ending.name}' says that ", ending)
    if s.rule == "comes_back":
        clocks = _clocks(s)
        back = [s.atoms[atom].name for atom in sorted(s.rates.keys() - clocks)]
        clock = names(clocks)
        lines.append(
            f"{'so,' if s.sure else 'if it gets there, then'} from that moment on: "
            f"{' and '.join(back)} "
            f"{'is what it was' if len(back) == 1 else 'are what they were'} one turn before, "
            f"where a turn is as long as it took to that moment by the clock {clock}"
        )
        lines.append(
            f"and {'then' if s.sure else 'if it gets there,'} nothing ends it: one motion from that"
            " start goes on for ever"
        )
    if s.answer:
        # A question's words are the same whichever side is shown; the side is this last line.
        lines.append(s.answer)
    return lines
