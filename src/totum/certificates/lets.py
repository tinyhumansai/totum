"""Names for formulas in the words of a statement (`let`, ADR 124): how they are read, and refused.

A statement may carry `let`, a list of names, each with a formula in atoms and earlier names. No
rule reads a name: every rule, and every proof, sees the statement as it is without them. Only the
words print them (`printing._Names`): a line `A stands for ...` for each name that is used, and the
name wherever its formula is found. So a name cannot make a proof pass, and the question is only
whether the words still say what was checked. Each refusal here is one way in which they might not:

- A name is one plain word, `[A-Za-z][A-Za-z0-9_]*`. It is no word of the name of an atom, a
  field or a definition, no word of a formula (`_FUNCTION_WORDS`), no word that the lines are made
  of (`_LINE_WORDS`, which a test holds to the strings of `words.py` and `printing.py`), and no `d`
  before the name of the parameter of an integral. So within one text a name is one thing, no line
  can be taken for a line of a name but those, and no name is the n of "for each n" or the du of an
  integral.
- A name stands for more than a number or one unknown, and for no formula that another name
  stands for. Its formula refers only to atoms and to earlier names, with powers of at most 1,000
  as in every formula, and is worked out within caps on its weight, its terms and their factors
  (`_SIZE`), on the weight of all names together (`_ALL_SIZE`), and on the work done, counted in
  pairs of terms with their factors (`_WORK`). Each is counted before the product is made. So a
  file of names cannot make the reader build a huge polynomial, nor spend long or hold much memory
  on a small one.
- A name's formula reaches no unknown that a part of the words binds, as the sum over indices
  binds its position. `words._ask_names_bind_nothing` asks that where the
  words are printed, once all that they bind is known.
- A rule whose words are made while it is checked, or by itself, takes no name: those words would
  print without them, or from atoms of another statement (`_NO_NAMES`).

The work of working out the names is charged to the statement's budget too (ADR 129), and a
statement that runs out of it there is refused with the words of the cap on that work first.

This module also keeps the words of the refusals of printing (`_PRINT_TOO_MUCH`, `_WORDS_TOO_LONG`,
`_NUMBER_TOO_LARGE`): a test holds every other string of `words.py` and `printing.py` to be a word
that its lines may print, which no name may be.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import re
from collections.abc import Iterable
from fractions import Fraction

from .atoms import _FUNCTION_WORDS, Atom, _atoms_in
from .core import Json, Polynomial, _ask, _read_number
from .polynomials import (
    _HIGHEST_POWER,
    _TOO_HIGH_POWER,
    _atom,
    _number,
    _product_work,
    _times,
    _weight,
)
from .statements import Let, Statement
from .work import _add_numbers, _within

_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


_LINE_WORDS = frozenset(
    (
        *("a", "abel", "above", "after", "all", "alone", "along", "always", "an", "and"),
        *("another", "answer", "answers", "any", "are", "argument", "as", "assumed", "at", "be"),
        *("becomes", "before", "below", "besides", "both", "box_root", "by", "case", "cases"),
        *("change", "changes", "clock", "closes", "comes_back", "continues", "d", "defined"),
        *("derivative", "derivatives", "divergence", "does", "each", "each_n", "else", "emerges"),
        *("encloses", "ends", "enough", "event", "events", "eventually", "ever", "every"),
        *("exact", "exactly", "exclusive", "fails", "False", "family", "field", "first"),
        *("follow", "follows", "for", "formula", "forward", "fraction", "fractions", "from"),
        *("gets", "given", "gives", "goes", "going", "grows", "hand", "handover", "happens"),
        *("has", "holds", "how", "if", "in", "indexed", "indices", "infinity", "inverse", "is"),
        *("it", "its", "jet", "joined", "just", "large", "lasts", "lasts_for", "later", "left"),
        *("let", "long", "made", "makes", "matrix", "may", "meets", "method", "minus", "moment"),
        *("motion", "moves", "moving", "n", "name", "never", "no", "no_closed_orbit"),
        *("nonconstant", "nothing", "number", "numbers", "of", "on", "one", "only", "open", "or"),
        *("order", "other", "over", "partials", "past", "path", "pile", "place", "plus", "point"),
        *("positive", "question", "rank", "rate", "rates", "refutes", "region", "regular"),
        *("repeats", "returns", "root", "round", "said", "same", "says", "series", "settles"),
        *("settles_at", "so", "solution", "some", "stands", "start", "starts", "step", "steps"),
        *("still", "stops", "such", "tells", "that", "the", "their", "then", "there", "there_is"),
        *("there_is_by", "these", "they", "this", "those", "through", "time", "times", "to"),
        *("too", "took", "True", "true", "turn", "unique", "unknown", "unless", "until", "up"),
        *("value", "values", "was", "way", "ways", "weighed", "were", "what", "where"),
        *("wherever", "whether", "which", "whole", "with", "witness", "yes"),
        # The words of the line of derivatives in the start (ADR 125), and of what a motion that
        # defines numbers holds (ADR 126).
        *("arguments", "checker", "h", "line", "make", "moved", "not", "once", "out"),
        *("something", "tangents", "them", "twice", "works"),
        # The words of lines that are still to come, reserved before any program has a name: the
        # answer of a question about a motion, a moment that comes after another, and the least or
        # greatest value over a window. A later line with a new word would refuse a name that a file
        # written before it holds.
        *("claimed", "comes", "fixed", "followed", "greatest", "have", "moments", "none", "while"),
    )
)
"""Every word that the lines of a statement are made of, which a name may not be, so that a name
never reads as a part of a sentence, nor as the n of "for each n" or the d of an integral. A test
holds it to every word of every string that `words.py` and `printing.py` print, but the "s" that
they put after a word to make a plural; the words of a formula are `_FUNCTION_WORDS`. `stands` and
`for` are among them, so no name makes a line read as the line of another name."""


_SIZE = 20_000
"""The most weight that the formula of a name may have while it is worked out: one for each term,
and one for each factor of it (`_weight`). So a name of a few long terms is held as one of many
short ones, in the time and the memory that it takes."""


_ALL_SIZE = 50_000
"""The most weight that the formulas of all the names of one statement may have together."""


_POWER = 64
"""The most times that a name may be a factor of one term of a later name's formula."""


_WORK = 1_000_000
"""The most work that working out the formulas of a statement's names may take: for each product
of two formulas, each pair of their terms with the factors of both (`_product_work`). Each
product is counted before it is made, so no file of names, however small, is slow to read or
holds much memory: a formula is at most `_SIZE` in weight, and all of them at most `_ALL_SIZE`."""


_MOST = 256
"""The most names of one statement, so that a file cannot make the words slow to print."""


_TOO_MANY = f"a statement has at most {_MOST} names"


_STANDS = "with names, an atom's name has no word 'stands', as a line of a name opens with it"


_TAKEN = "the name {!r} is taken by an atom, a field or a motion"
"""What is said of a name that is a word of the name of an atom, or the name of a motion that
defines numbers, with the name put in. The prover says it too."""


_A_NUMBER = "the name {!r} stands for a number; write the number"
"""What is said of a name of a number, with the name put in. The prover says it too."""


_ONE_WORD = "the name {!r} stands for one unknown, or pi, which prints as one word already"
"""What is said of a name of one unknown, a whole number, pi or a box root alone."""


_PRINT_TOO_MUCH = (
    "the names of this statement take too much work to print; name fewer or smaller formulas"
)
"""What is said of names whose folds and checks would take more than `folds._WORK` to print, or
whose print runs out of the statement's budget (ADR 124, ADR 129)."""


_MOST_WORDS = 16_000_000
"""The most characters that the words of one statement may have, and that one print may keep of
the words of its atoms: 10.5 times the most that an honest statement prints, 1,520,695 in a
`partials` of the library (ADR 129)."""


_WORDS_TOO_LONG = f"the words of this statement would be longer than {_MOST_WORDS:,} characters"


_MOST_PRINTED_BITS = 14_284
"""The most bits that the top, or the bottom, of a number in the words may have. A number of 14,284
bits has at most 4,300 digits, which `str` writes under the interpreter's own limit; one of 14,285
bits may have 4,301. So the words of a statement never depend on that limit, nor fail on it."""


_NUMBER_TOO_LARGE = f"a number in the words would have more than {_MOST_PRINTED_BITS:,} bits"


def _bound_name(name: str, reached: Iterable[str]) -> str:
    """What is said of a name over what the words bind, with the names of what it reaches. The
    words say it (`words._ask_names_bind_nothing`), and the prover too, of the numbers that
    derivatives in the start move."""
    return (
        f"the name {name!r} stands for a formula of {', '.join(reached)}, which the words bind "
        "after its line; write it out where it is bound"
    )


_NO_NAMES = {
    "partials": "its words are made while its residuals are checked",
    "handover": "its words print the rates of each stage in that stage's own atoms",
}
"""Rules that take no name, beside those that write their own words, and why."""


def _read_lets(data: Json, s: Statement, explicit: Iterable[str]) -> tuple[Let, ...]:
    """The names of a statement, in order, each with its formula worked out in atoms alone.

    `s` is the statement as it was read without them, and `explicit` the rules that write their
    own words. Whatever is not right is refused, with what to change. A name is no word of the
    name of an atom (an unknown named `x at index` takes `x`, `at` and `index`), and no `d` before
    the name of the parameter of an integral, which its words print as `du`.
    """
    _ask(isinstance(data, list) and bool(data), "names are a list of at least one name")
    _ask(len(data) <= _MOST, _TOO_MANY)
    _ask(s.rule not in explicit, f"the rule {s.rule!r} writes its own words, so it takes no name")
    _ask(s.rule not in _NO_NAMES, f"the rule {s.rule!r} takes no name: {_NO_NAMES.get(s.rule)}")
    atoms = s.atoms
    taken = {word for atom in atoms for word in atom.name.split()}
    # The motions that define numbers print in the same text: those of the statement, and those
    # of the one inside "same_for_all", whose names are on the statement around (ADR 126).
    inside = s.inner.follows if s.inner is not None else []
    taken |= {one.name for one in (*s.follows, *inside)}
    for atom in atoms:
        _ask("stands" not in atom.name.split(), _STANDS)
    differentials = {
        "d" + atoms[atom.by].name
        for atom in atoms
        if atom.kind in ("integral", "open") and atom.by is not None
    }
    lets: list[Let] = []
    names: set[str] = set()
    formulas: set[frozenset[tuple[tuple[tuple[int, int], ...], Fraction]]] = set()
    work = [_WORK, _ALL_SIZE]
    for entry in data:
        _ask(
            isinstance(entry, list) and len(entry) == 2 and isinstance(entry[1], list),
            "a name is written with its formula",
        )
        name, formula = entry
        _ask(
            type(name) is str and _NAME.fullmatch(name) is not None,
            "a name is one word of ASCII letters, digits and _, that begins with a letter",
        )
        _ask(
            name not in _FUNCTION_WORDS and name not in _LINE_WORDS,
            f"the name {name!r} is a word of the printed text; choose another",
        )
        _ask(name not in taken, _TAKEN.format(name))
        _ask(
            name not in differentials,
            f"the name {name!r} reads as the differential of an integral; choose another",
        )
        _ask(name not in names, f"the name {name!r} is given twice")
        # Its work is the statement's too: a statement that runs out of it here is told so with
        # the words of this cap first (ADR 129).
        with _within(_TOO_MUCH):
            expansion = _expanded(formula, atoms, lets, work)
        _ask_stands_for_enough(atoms, name, expansion)
        key = frozenset(expansion.items())
        _ask(
            key not in formulas,
            f"the name {name!r} stands for a formula that another name stands for",
        )
        work[1] -= _weight(expansion)
        _ask(work[1] >= 0, _ALL_TOO_LARGE)
        names.add(name)
        formulas.add(key)
        lets.append(Let(name, expansion))
    return tuple(lets)


def _expanded(data: Json, atoms: list[Atom], lets: list[Let], work: list[int]) -> Polynomial:
    """The formula of a name in atoms alone: each earlier name put in for its formula.

    A factor is an atom, by its number, or an earlier name, by its name. An atom to a power is one
    factor, and a power is at most `polynomials._HIGHEST_POWER`, as in every formula that a file
    writes: so the prover, which writes a name's formula as it writes any other, refuses the same
    names. A name is a factor at most `_POWER` times in one term, and each product with it is
    counted before it is made, in terms and their factors (`_product_work`): one that could pass
    `_SIZE` in weight, or the work left in `work[0]`, is refused before it is made. The formula is
    at most `_SIZE` in weight when it is done.
    """
    _ask(bool(data), "a name stands for a formula, and this one is empty")
    earlier = {one.name: one.expansion for one in lets}
    total: Polynomial = {}
    for term in data:
        _ask(
            isinstance(term, list) and len(term) == 2 and isinstance(term[1], list),
            "a term of a name's formula is a number with its factors",
        )
        number, factors = term
        _ask(isinstance(number, str | int) and not isinstance(number, bool), "a number is inexact")
        value = _fraction(number)
        _ask(bool(_number(value)), "a term of a name's formula is 0")
        powers: dict[int, int] = {}
        named: list[tuple[Polynomial, int]] = []
        for factor in factors:
            _ask(
                isinstance(factor, list) and len(factor) == 2,
                "a factor of a name's formula is an atom or a name, with its power",
            )
            what, power = factor
            _ask(type(power) is int and power > 0, "a power is not a whole number above zero")
            if type(what) is int:
                _ask(0 <= what < len(atoms), "a name's formula has an atom that is not there")
                _ask(power <= _HIGHEST_POWER, _TOO_HIGH_POWER)
                powers[what] = powers.get(what, 0) + power
            else:
                _ask(
                    type(what) is str and what in earlier,
                    "a name's formula has a factor that is no atom and no earlier name",
                )
                _ask(power <= _POWER, f"a name is a factor at most {_POWER} times in one term")
                named.append((earlier[what], power))
        part: Polynomial = {tuple(sorted(powers.items())): value}
        for formula, power in named:
            for _ in range(power):
                cost = _product_work(part, formula)
                _ask(cost <= _SIZE, _TOO_LARGE)
                work[0] -= cost
                _ask(work[0] >= 0, _TOO_MUCH)
                part = _times(part, formula)
        for monomial, of in part.items():
            total[monomial] = _add_numbers(total.get(monomial, Fraction(0)), of)
        _ask(len(total) <= _SIZE, _TOO_LARGE)
    found = {monomial: of for monomial, of in total.items() if of}
    _ask(_weight(found) <= _SIZE, _TOO_LARGE)
    return found


_TOO_LARGE = (
    f"a name's formula passes {_SIZE} terms and factors when it is worked out; name smaller parts"
)


_ALL_TOO_LARGE = f"the formulas of the names pass {_ALL_SIZE} terms and factors together"


_TOO_MUCH = "the formulas of the names take too much work to work out; name smaller parts"


def _fraction(number: str | int) -> Fraction:
    """An exact number of a file: a whole number or a fraction, in a text or as a whole number,
    read as every number of a file is (`core._read_number`): with no exponent, point or `_`, and
    at most 4,300 digits in each part."""
    return _read_number(number, "a number of a name's formula is not exact", integers=True)


def _ask_stands_for_enough(atoms: list[Atom], name: str, expansion: Polynomial) -> None:
    """A name stands for more than a number, one unknown, a whole number, pi, or a box root.

    Each of those already prints as one word, and a name for it would only give it a second.
    """
    _ask(bool(_atoms_in(expansion)), _A_NUMBER.format(name))
    alone = [atom for atom in _atoms_in(expansion) if expansion == _atom(atom)]
    _ask(
        not any(atoms[atom].kind in ("unknown", "whole", "pi", "box_root") for atom in alone),
        _ONE_WORD.format(name),
    )
