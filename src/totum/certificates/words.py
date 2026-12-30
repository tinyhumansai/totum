"""What a checked statement says, in words, written from the checked data alone.

`in_words` makes the text that is printed for each theorem, so that what is printed is what was
checked, and not what the program meant. `printing._formula_in_words` writes a formula, naming each
atom by its role. The text is made here and not copied from the file.

**What printing costs** (ADR 129): see `printing`, which makes each text of the words.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Container, Iterable, Sequence, Set
from dataclasses import replace

from .atoms import Atom, _through
from .core import Claim, Polynomial, Refused, _ask
from .frees import _atoms_in_all, _fields_named, _free, _Frees
from .lets import _MOST_WORDS, _WORDS_TOO_LONG, _bound_name, _mixed_name, _moved_name
from .polynomials import _add, _atom, _number, _says
from .printing import (
    _PRINTING,
    _claims_in_words,
    _formula_in_words,
    _Names,
    _number_text,
    _Print,
    _shown_name,
)
from .statements import Definition, Ending, Moment, Premise, Says, Statement, _inside
from .work import _TERM, _spend, _TooMuchWork, bounded


def _witness_bound_claims(atom: Atom, term: Polynomial) -> Iterable[Claim]:
    if atom.above is not None:
        yield ">", _add(term, _number(atom.above), -1)
    if atom.below is not None:
        yield ">", _add(_number(atom.below), term, -1)
    if atom.range is not None:
        low, high = atom.range
        yield ">=", _add(term, _number(low), -1)
        yield ">=", _add(_number(high), term, -1)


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


def _in_start_in_words(s: Statement, naming: _Names | None = None) -> str:
    """What the derivatives in the start are, as `_check_in_start` showed: a line after the start.

    The moment is held, and not moved with the start: "at the same time after a start". With a
    moved number, the start that is moved is printed outright, from the one claim of each tracked
    unknown at first, so that no other reading of "at first" can be taken for it.
    """
    found = s.in_start
    assert found is not None
    atoms = s.atoms
    if found.said:
        # Its blocks are joined below, each with its moves: spent first, for a said form, which no
        # step 7 has spent for (ADR 155).
        _spend(_TERM * len(found.blocks) * (1 + len(found.moves)))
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
    if found.said:
        # Said, and not worked out (ADR 155): no rates of them are in the file, and the line says
        # what they are, without saying that the checker works them out. Its join is spent.
        _spend(_TERM * len(ws))
        if len(ws) == 1:
            return (
                f"{ws[0]} changes at the rate that makes it the derivative that the line after the "
                "start says"
            )
        return (
            f"{', '.join(ws)} change at the rates that make them the derivatives that the line "
            "after the start says"
        )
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


def _held_by(s: Statement, name: str) -> bool:
    """Whether a motion that defines numbers holds the field of this name (ADR 146).

    Its motion reads the field at every point it passes, so in a claim about numbers too the
    field is a function, defined at every point, and not free numbers at points."""
    holding = [d for d in s.follows if d.fields]
    if not holding:
        return False
    _spend(_TERM * len(holding))
    return any(name in d.fields for d in holding)


def _definitions_in_words(
    s: Statement, naming: _Names | None = None, hosts: bool = True
) -> list[str]:
    """Each motion that defines numbers, whole, before the claims that speak of them (ADR 119).

    Every part of what makes two definitions one is in the words: the name, each unknown with its
    rate and start, the clock, where it ends, and the derivatives in the arguments. So two that
    differ print two texts.

    Each is a block of lines. The names of its own unknowns and arguments alone (ADR 136) are
    offered in its block, and in no other line, beside the names of the statement if `hosts`:
    "same_for_all" prints its motions with no name of the statement around (ADR 126). The lines
    of those that are used come right after the motion's first line, which binds what they reach,
    under one line that says where they stand for their formulas.
    """
    lines = []
    atoms = s.atoms
    # The arguments in which numbers of each motion are differentiated, by one pass over the atoms.
    _spend(_TERM * len(atoms))
    differentiated: dict[int, set[int | tuple[int, ...]]] = {}
    for one in atoms:
        if one.follow is not None and one.follow.by is not None:
            differentiated.setdefault(one.follow.definition, set()).add(one.follow.by)
    for definition in s.follows:
        if naming is None:
            lines += _block_in_words(s, definition, None, differentiated)
            continue
        with naming.block(definition.name, hosts) as here:
            block = _block_in_words(s, definition, here, differentiated)
            named = here.lines(atoms, definition.name) if here is not None else []
        if named:
            header = (
                f"each name stands for its formula at each moment of motion {definition.name}, "
                "in each line of that motion"
            )
            block[1:1] = [header, *named]
        lines += block
    return lines


def _block_in_words(
    s: Statement,
    definition: Definition,
    naming: _Names | None,
    differentiated: dict[int, set[int | tuple[int, ...]]],
) -> list[str]:
    """The lines of one motion that defines numbers, but those of its names: its first line, the
    line of its tangents in each argument, the line of its numbers, and a line for each argument
    in which a number of it is differentiated (`differentiated`, by the place of each motion)."""
    # Imported here: `follows.py` imports this module.
    from .follows import _index_name, _time, _values_needed

    atoms = s.atoms
    lines = []

    def named(found: Iterable[int]) -> str:
        return ", ".join(atoms[atom].name for atom in found)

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
    lines.append(f"motion {definition.name} of ({arguments}): {rates}; at first: {start}; {end}")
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
    # The order of a motion of order 2 or more (ADR 149), which is part of what makes it one.
    # The numbers of the motion itself alone: a claim of the order of a tangent's number is not
    # needed, and is not made (ADR 149).
    base = definition.base()
    itself = ", ".join(f"{definition.name}.{atoms[x].name}" for x in base)
    orders = (
        f"; {itself} {'has' if len(definition.base()) == 1 else 'have'} derivatives in "
        f"{'its' if len(definition.base()) == 1 else 'their'} arguments through order "
        f"{definition.order} wherever {'it has' if len(definition.base()) == 1 else 'they have'} "
        "a value"
        if definition.order != 1
        else ""
    )
    if definition.order != 1 and definition.tangents and (definition.holds or definition.fields):
        # Of a motion that holds a field or another's numbers, a tangent's number is only
        # C^(K - 1), and a bound may speak of it to that order: so the words say it (ADR 151).
        tangents = ", ".join(
            f"{definition.name}.{atoms[w].name}" for w in definition.unknowns if w not in base
        )
        orders += f", and {tangents} through order {definition.order - 1}"
    lines.append(
        f"{numbers} of ({arguments}) are {named(definition.unknowns)} at that moment; each has "
        f"a value only where {where}{orders}"
    )
    lines += _extremes_in_words(s, definition, naming)
    # The first motion equal to this one, as the atoms name a motion by its place.
    _spend(_TERM * len(s.follows))
    index = s.follows.index(definition)
    found = differentiated.get(index, set())
    for by in sorted(one for one in found if isinstance(one, int)):
        name = atoms[definition.arguments[by]].name
        lines.append(
            f"[jet {name}=1] after a number of {definition.name} is its derivative in its "
            f"argument {name}, with the moment at which the motion ends moving too, and it has "
            "a value wherever the number does"
        )
    for counts in sorted(one for one in found if isinstance(one, tuple)):
        names = [atoms[a].name for a in definition.arguments]
        mark = _index_name(counts, names)
        how = " and ".join(
            f"{_times_in_words(n)} in its argument {name}"
            for name, n in zip(names, counts, strict=True)
            if n
        )
        lines.append(
            f"[jet {mark}] after a number of {definition.name} is its derivative of order "
            f"{sum(counts)}, {how}, with the moment at which the motion ends moving too, and it "
            "has a value wherever the number does"
        )
    return lines


def _extremes_in_words(s: Statement, d: Definition, naming: _Names | None) -> list[str]:
    """A line for each least or greatest of a motion over its window (ADR 148).

    It says what the number is, the greatest lower bound or least upper bound of its formula over
    every moment from the start to the moment at which the motion ends, while it goes on, and where
    it has a value: what each step of it shows, and no more. A motion without them has no line."""
    if not d.extremes:
        return []
    # Imported here: `follows.py` imports this module.
    from .extremes import _rates_needed
    from .follows import _time, _values_needed

    atoms = s.atoms
    arguments = ", ".join(atoms[a].name for a in d.arguments)
    time = _formula_in_words(atoms, _time(d), naming)
    where = ""
    if _values_needed(atoms, d):
        parts = "the start and the time"
        if d.tangents:
            parts += ", and in their derivatives in the arguments with tangents,"
        where += (
            f"each root and log in {parts} is of what is above 0, each one over something there "
            "of what is not 0, "
        )
    if _rates_needed(atoms, d):
        where += (
            "each root and log in the rates is of what is above 0 at the start, each one over "
            "something there of what is not 0, "
        )
    lines = []
    for one in d.extremes:
        f = _formula_in_words(atoms, one.formula, naming)
        which, side = ("greatest", "below") if one.least else ("least", "above")
        lines.append(
            f"{d.name}.{one.name} of ({arguments}) is the {which} number that {f} is not {side} "
            "at any moment from the start to that moment, while the motion goes on; it has a "
            f"value only where {where}{time} is not below 0, and {f} is not {side} some number "
            "at all those moments"
        )
    return lines


def _times_in_words(count: int) -> str:
    """How many times a derivative is taken in one argument: once, twice, or 3 times and more."""
    return {1: "once", 2: "twice"}.get(count, f"{count} times")


_PILE_IN_GOES = (
    "if events pile up at a moment, or an event is followed at once by another, the motion ends at "
    "that moment, and nothing is said of it from that moment on"
)
"""The end of the life of a motion of "goes" with an event (ADR 143). A `lasts` shows that its
event leaves its level, and prints the shorter line of ADR 117."""


def _said(s: Statement) -> list[Polynomial]:
    """Every formula that the words of a statement may name, but for those of a method's proof."""
    said = [*s.rates.values(), *s.limits.values(), *([s.weight] if s.weight is not None else [])]
    said += [of for _, of in [*s.given, *s.always, *s.start, *s.throughout, *s.goal]]
    said += [of for _, of in [*s.each, *s.large]]
    said += [of for jump in s.events for of in jump.formulas()]
    said += [of for _, of in s.so_when]
    said += [of for pair in s.steps.values() for of in pair]
    said += [of for one in s.endings for part in one.says for _, of in [*part.goal, *part.always]]
    said += [of for one in s.assumed for part in one.says for _, of in [*part.goal, *part.always]]
    # And what "goes" says of the past (ADR 141), which says no moment, as an assumption does.
    said += [of for one in s.past for part in one.says for _, of in [*part.goal, *part.always]]
    # The words of a part that says something at the moments of its `when` name these.
    said += [of for one in s.endings for part in one.says for _, of in [*part.so, *part.when]]
    # The words of a part with a deadline, or with a first moment, name these.
    said += [of for one in s.endings for part in one.says for of in _moment_of(part)]
    # And those of moments one after another, of a part and of a "joined" (ADR 130).
    said += [of for one in s.endings for part in one.says for of in _chain_of(part.moments)]
    said += _chain_of(s.moments)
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


def _chain_of(moments: Sequence[Moment]) -> list[Polynomial]:
    """Every formula that the words of moments one after another name: of what is so at each,
    and of its deadline or the formula of its first moment."""
    said: list[Polynomial] = []
    for one in moments:
        said += [of for _, of in [*one.goal, *one.up_to]]
        said += [*(one.by or ()), *([one.first[1]] if one.first is not None else [])]
    return said


def _chain_in_words(
    atoms: Sequence[Atom],
    moments: Sequence[Moment],
    claims: Callable[[Sequence[Claim]], str],
    naming: _Names | None,
    heads: tuple[str, str],
    then: str,
) -> list[str]:
    """The lines of moments one after another, one for each moment (ADR 130).

    The first is from the start, and begins with the first of `heads` for a moment that a link
    waits for, else the second; each later one is from the moment before, "that one", and begins
    with `then`. A later line speaks of a moment that is there only where the one before is: the
    lines are one claim, read in order. A first moment of today's kind, by a deadline or one that
    a link waits for, prints as a part of that kind does.
    """
    lines = []
    for number, one in enumerate(moments):
        at = "that one" if number else "the start"
        so = claims(one.goal)
        if one.by is not None:
            clock, deadline = (_formula_in_words(atoms, of, naming) for of in one.by)
            line = (
                f"if the motion is still going on at the moment {clock} is {deadline}, then at a "
                f"moment, at {at} or later: {so}"
            )
        elif one.first is not None:
            kind, of = one.first
            level = f"{_formula_in_words(atoms, of, naming)} {kind} 0"
            # With `up_to`, what is so at every moment up to it comes first, then what is so at
            # it, if anything is. The form of a first moment that may be at the one before says
            # "the first such moment", as its line without `up_to` does.
            plain = not (one.after or one.comes)
            until = "up to the first such moment" if plain else "up to it"
            up = f"at every moment from {at} {until}: {claims(one.up_to)}" if one.up_to else ""
            and_at = f", and at it: {so}" if one.goal else ""
            if one.comes:
                which = (
                    f"the first moment after {at} at which {level}"
                    if one.after
                    else f"the first moment, at {at} or later, at which {level}"
                )
                rest = f"; {up}{and_at}" if one.up_to else f", and at it: {so}"
                line = f"{which} comes, unless the motion ends first{rest}"
            elif one.after:
                line = f"if there is a first moment after {at} at which {level}, then "
                line += f"{up}{and_at}" if one.up_to else f"at it: {so}"
            else:
                line = f"if at some moment, at {at} or later, {level}, then "
                line += f"{up}{and_at}" if one.up_to else f"at the first such moment: {so}"
        elif number:
            line = f"at a moment, at that one or later, unless the motion ends first: {so}"
        else:
            line = f"at the start or later, unless the motion ends first: {so}"
        waits = one.by is None and one.first is None
        head = then if number else heads[0] if waits else heads[1]
        lines.append(f"{head}{line}")
    return lines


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


def _listed_fields(s: Statement) -> list[str]:
    """For "same_for_all": the fields that the lists of its fields hold (ADR 157), each once, by
    name."""
    return sorted({one for listed in s.fields_listed.values() for one in listed})


def _premises_of_the_lists(s: Statement, frees: _Frees | None = None) -> list[int]:
    """For a stated "same_for_all" whose lists hold fields (ADR 157): the premises of the lists,
    by place, in order. Each is taken for true and names a field that a list holds: it is printed
    before the line of what is chosen, as what that field is taken to be, and its example and value
    are shown from what is given of the lists alone. `_ask_numbers` asks that it names nothing but
    the fields of the lists, what the lists hold and its own points. With no field in a list there
    is none, and nothing is walked."""
    if not s.fields_listed:
        return []
    inner = s.inner
    assert inner is not None
    frees = frees if frees is not None else _Frees(inner.atoms)
    listed = set(_listed_fields(s))
    _, rest = _premises_split(s, frees)
    found = []
    for index in rest:
        premise = inner.everywhere[index]
        formulas = [of for _, of in (*premise.where, *premise.claims)]
        _spend(_TERM * len(formulas))
        if _fields_named(inner.atoms, *formulas, fields=frees.fields) & listed:
            found.append(index)
    return found


def _defined_everywhere(s: Statement, name: str) -> str:
    """ ", defined at every point" where a field's line says so, else nothing.

    In a motion it is at every point that the motion goes through, and so it says so. So it is
    where a motion that defines numbers reads it (ADR 146), and where a claim about numbers takes a
    premise at every point, which is about one function (ADR 150)."""
    if s.rates or _held_by(s, name) or (s.rule == "numbers" and bool(s.everywhere)):
        return ", defined at every point"
    return ""


def _listed_field_lines(s: Statement, inner: Statement) -> list[str]:
    """The line of each field that a list holds (ADR 157), by name, as `_words` says a field's:
    above the line of what is chosen, which is made of it."""
    atoms = inner.atoms
    _spend(_TERM * len(atoms))
    declared = {one.name: one.jet for one in atoms if one.jet is not None}
    lines = []
    for name in _listed_fields(s):
        jet = declared[name]
        assert jet is not None
        coordinates = ", ".join(atoms[axis].name for axis, _ in jet.coordinates)
        # As `_words` says it, by the statement inside: a field is chosen only for a motion, so
        # under one choice the first claim's rates are those of every claim.
        lines.append(
            f"field {_shown_name(name)} of ({coordinates}) {_through(jet.order)}"
            f"{_defined_everywhere(inner, name)}"
        )
    return lines


def _premise_in_words(
    atoms: Sequence[Atom],
    premise: Premise,
    naming: _Names | None = None,
    valued: Sequence[int] = (),
) -> str:
    """At every point, where it holds: what holds there.

    `valued` are the atoms whose value a premise claimed in a stated "same_for_all" claims, as the
    check noted them (`Statement.valued`, ADR 156): the numbers that a motion defines among them
    are said to have a value there, each once, in order, before the claims.
    """
    at = ", ".join(atoms[point].name for point in premise.at)
    at = at if len(premise.at) == 1 else f"({at})"
    where = f" with {_claims_in_words(atoms, premise.where, naming)}" if premise.where else ""
    said = _claims_in_words(atoms, premise.claims, naming)
    numbers = [n for n in valued if atoms[n].follow is not None]
    if numbers:
        have = " and ".join(_formula_in_words(atoms, _atom(n), naming) for n in numbers)
        said = f"{have} {'has' if len(numbers) == 1 else 'have'} a value, and {said}"
    return f"at every point {at}{where}: {said}"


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
    # A field that a list holds is what is chosen is made of: its line comes first (ADR 157).
    lines += _listed_field_lines(s, inner) if s.fields_listed else []
    # A motion that defines numbers is closed, and reads no number that is chosen: it prints once,
    # first, and not again with the rest (ADR 126), with the names of its own alone (ADR 136).
    lines += _definitions_in_words(inner, naming, hosts=False)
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
    # What the fields of the lists are taken to be, before what is made of them (ADR 157).
    of_lists = _premises_of_the_lists(s, frees)
    lines += [_premise_in_words(atoms, inner.everywhere[index], naming) for index in of_lists]
    numbers = list(s.chosen)
    chosen = _chosen_in_words(s, inner)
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
    parts += [
        _premise_in_words(atoms, inner.everywhere[index], naming, inner.valued.get(index, ()))
        for index in held
    ]
    which = "".join(f"{part}, and " for part in parts)
    lines.append(f"{chosen}, with which {which}all that follows is so")
    rest_of = replace(
        inner, given=rest, everywhere=[inner.everywhere[n] for n in others if n not in of_lists]
    )
    fields = {*s.fields_chosen, *_listed_fields(s)}
    return lines + _words(rest_of, {*listed, *numbers}, first, fields, naming, frees, True)


def _chosen_in_words(s: Statement, inner: Statement) -> str:
    """The start of the line of what "same_for_all" chooses: "there is a number C, made of k
    alone", or "there are ...", with its fields, without what is claimed of them."""
    atoms = inner.atoms

    def names(found: Iterable[int]) -> str:
        return ", ".join(atoms[atom].name for atom in found)

    groups = [sorted(members) for members in s.chosen.values()]
    made = [
        f"made of {names(members)} alone" if members else "the same for all of this"
        for members in groups
    ]
    numbers = list(s.chosen)
    if not s.fields_chosen and len(numbers) == 1:
        return f"there is a number {names(numbers)}, {made[0]}"
    if not s.fields_chosen and all(group == groups[0] for group in groups):
        return f"there are numbers {names(numbers)}, {made[0]}"
    if not s.fields_chosen:
        each = [f"{atoms[number].name}, {one}" for number, one in zip(numbers, made, strict=True)]
        return "there are numbers " + ", and ".join(each)
    each = [
        f"a number {atoms[number].name}, {one}" for number, one in zip(numbers, made, strict=True)
    ]
    each += [
        _field_in_words(inner, name, members, s.polynomials, s.fields_listed.get(name, ()))
        for name, members in s.fields_chosen.items()
    ]
    return ("there is " if len(each) == 1 else "there are ") + ", and ".join(each)


def _claims_under_one_choice_words(
    s: Statement, naming: _Names | None = None, frees: _Frees | None = None
) -> list[str]:
    """What several claims under one choice say (ADR 140): what is said once for all of them,
    then each claim, after a line "claim 1 of 2:".

    Once, above the claims: the whole numbers, the motions that define numbers, which the claims
    share, what the lists hold and what is given of them, which is one list for all (the checker
    asks it), the line of what is chosen with what is claimed of it in all the claims, each
    printed once, and the declaration of each field that is not chosen. Then each claim says the
    rest of what it says, as the statement inside one claim does after its line of what is chosen.
    The words above read the rule, `exact` and the motion of the first claim, which the checker
    asks to be the same in all of them.
    """
    views = s.under_one_choice
    first = views[0]
    inner = first.inner
    assert inner is not None
    atoms = inner.atoms
    frees = frees if frees is not None else _Frees(atoms)

    def claims(found: Sequence[Claim]) -> str:
        return _claims_in_words(atoms, found, naming)

    def names(found: Iterable[int]) -> str:
        return ", ".join(atoms[atom].name for atom in found)

    lists, _, _ = _numbers_givens(first, frees)
    listed = sorted(_all_listed(first))
    lines = _wholes_in_words(atoms)
    # The fields that a list holds, and what they are taken to be, are said once, above what is
    # made of them (ADR 157): the checker asks each claim to take the same of them.
    lines += _listed_field_lines(first, inner) if s.fields_listed else []
    lines += _definitions_in_words(inner, naming, hosts=False)
    if listed and inner.rates:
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
    of_lists = [_premises_of_the_lists(view, frees) for view in views]
    lines += [_premise_in_words(atoms, inner.everywhere[index], naming) for index in of_lists[0]]
    numbers = list(s.chosen)
    bounded = [
        claim for number in numbers for claim in _witness_bound_claims(atoms[number], _atom(number))
    ]
    parts = [claims(bounded)] if bounded else []
    rests = []
    for view, taken in zip(views, of_lists, strict=True):
        part = view.inner
        assert part is not None
        _, claimed, rest = _numbers_givens(view, frees)
        held, others = _premises_split(view, frees)
        parts += [claims([one]) for one in claimed]
        parts += [
            _premise_in_words(atoms, part.everywhere[index], naming, part.valued.get(index, ()))
            for index in held
        ]
        kept = [part.everywhere[n] for n in others if n not in taken]
        rests.append(replace(part, given=rest, everywhere=kept))
    # What two claims claim alike is printed once: by its words, which are what is claimed.
    once = list(dict.fromkeys(parts))
    _spend(_TERM * len(parts))
    which = "".join(f"{part}, and " for part in once)
    lines.append(
        f"{_chosen_in_words(s, inner)}, with which {which}each of these {len(views)} claims is so"
    )
    declared = {one.name: one.jet for one in atoms if one.jet is not None}
    above = set(_listed_fields(s))
    for name, jet in declared.items():
        if name in s.fields_chosen or name in above:
            continue
        coordinates = ", ".join(atoms[axis].name for axis, _ in jet.coordinates)
        # As one claim says it (`_words`): also where a shared definition reads it (ADR 146), and
        # where some claim about numbers takes a premise at every point (ADR 150).
        everywhere = (
            ", defined at every point"
            if inner.rates
            or _held_by(inner, name)
            or any(
                view.inner is not None
                and view.inner.rule == "numbers"
                and bool(view.inner.everywhere)
                for view in views
            )
            else ""
        )
        lines.append(
            f"field {_shown_name(name)} of ({coordinates}) {_through(jet.order)}{everywhere}"
        )
    for number, claim in enumerate(rests, start=1):
        lines.append(f"claim {number} of {len(views)}:")
        lines += _words(claim, {*listed, *numbers}, True, set(declared), naming, frees, True)
    return lines


def _field_in_words(
    inner: Statement,
    name: str,
    members: Sequence[int],
    polynomials: Set[str] = frozenset(),
    fields: Sequence[str] = (),
) -> str:
    """A field that "same_for_all" says there is: its coordinates, its order, and its list. One
    said to be a polynomial is said so, with its coordinates and list, and no order (ADR 139): a
    polynomial has a value and every derivative at every point. The fields of its list (ADR 157)
    come first, by name, each as "the field D"."""
    atoms = inner.atoms
    _spend(_TERM * len(atoms))
    jet = next(one.jet for one in atoms if one.jet is not None and one.name == name)
    coordinates = ", ".join(atoms[axis].name for axis, _ in jet.coordinates)
    listed = ", ".join(
        [
            *(f"the field {_shown_name(one)}" for one in sorted(fields)),
            *(atoms[member].name for member in sorted(members)),
        ]
    )
    if name in polynomials:
        # ADR 139: the list is in brackets as the coordinates are, so that the ", and " which
        # joins the items of "there are" is never inside one of them.
        of = f"({coordinates}) and ({listed})" if members else f"({coordinates})"
        return f"a polynomial {_shown_name(name)} of {of}, with fractions for its coefficients"
    made = (
        f"made of {listed} alone besides ({coordinates})"
        if listed
        else f"made of ({coordinates}) alone"
    )
    return (
        f"a field {_shown_name(name)} of ({coordinates}) {_through(jet.order)}, {made}, "
        "defined at every point"
    )


_ASKED = "the question, whether all that follows, up to the answer, is so"
"""The first line of a question about a motion, which no other statement prints (ADR 132)."""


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
        if s.under_one_choice:
            return _claims_under_one_choice_words(s, frees=frees)
        if s.inner is not None:
            return _same_for_all_words(s, frees=frees)
        return _words(s, set(), frees=frees)
    naming = _Names(len(s.atoms), s.lets, _ask_names_bind_nothing(s, frees))
    if s.under_one_choice:
        said = _claims_under_one_choice_words(s, naming, frees)
    elif s.inner is not None:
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
    # Several claims under one choice are of one rule, all with a motion or none (ADR 140).
    about = next(iter(_inside(s)), s)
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


def _bound(s: Statement) -> tuple[set[int], list[Definition]]:
    """Every unknown that some part of the words binds, after the lines of the names (ADR 124),
    but those of the motions that define numbers; and those motions.

    Each is a number that the words speak of inside a part that binds it: the parameter of an
    integral, and what changes along one by parts; the numbers that an ending says there are, and
    those it is said for each of; the numbers of "same_for_all"; the points of a premise; the
    coordinates of a field; the root of "root"; the values of "there_is_by"; what each step has
    anew; what may be other for each n; the position and the family values of a sum over indices;
    the clock of "emerges", which its lines run "from 0 to" an end; and the numbers that
    derivatives in the start move, which their line moves "in the rates and in that start" (ADR
    125). For "same_for_all" it is what the statement inside binds, and its numbers too. A motion
    that defines numbers binds its unknowns and arguments in its own lines, its block, where the
    names of them alone are printed (ADR 136): so they are given apart, with the motion, and an
    unknown of one that another part binds too is in the first set as well.
    """
    found: set[int] = set()
    definitions: list[Definition] = []
    # What a question about a motion asks binds what it binds (ADR 132).
    # And each claim under one choice (ADR 140), whose views bind the numbers too.
    inside = [*s.under_one_choice, *_inside(s)]
    for one in (s, *inside):
        for ending in (*one.endings, *one.assumed, *one.past):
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
        definitions += [d for d in one.follows if not any(d is other for other in definitions)]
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
    return found, definitions


def _ask_names_bind_nothing(s: Statement, frees: _Frees | None = None) -> dict[int, str]:
    """Refuse a name whose formula reaches an unknown that a part of the words binds after its
    line (ADR 124), and give the names that are printed in the block of a motion that defines
    numbers (ADR 136): each by its place in `s.lets`, with the name of that motion.

    The lines of the names come first. A reader who reads `A stands for ...` as a number fixed
    there, and then meets a part that binds an unknown of it, would read another claim. It is
    asked of what the statement holds when it is printed, so of every binder that its words print:
    the driver asks it once the statement is checked, as some of them, such as what each step of
    "repeats" has anew, are known only then, and `in_words` asks it again for every caller.

    A motion that defines numbers binds its unknowns and arguments in its first line, and its
    block goes on with the lines of the names of them (`_scope`). Only a name over what is bound
    is asked that, which is what was refused before: a statement with no such name spends what it
    spent then.
    """
    if not s.lets:
        return {}
    frees = frees if frees is not None else _Frees(s.atoms)
    base, definitions = _bound(s)
    bound = base.union(*({*one.unknowns, *one.arguments} for one in definitions))
    owners: _Owners | None = None
    scopes: dict[int, str] = {}
    for place, one in enumerate(s.lets):
        free = _free(s.atoms, one.expansion, frees=frees)
        if free & bound:
            owners = owners if owners is not None else _Owners(definitions, s.atoms)
            scopes[place] = _scope(s.atoms, one.name, free, base, owners)
        fields = _fields_named(s.atoms, one.expansion, fields=frees.fields) & s.fields_chosen.keys()
        _ask(
            not fields,
            f"the name {one.name!r} stands for a formula of the field "
            + ", ".join(sorted(fields))
            + ", which the words say there is after its line",
        )
    return scopes


class _Owners:
    """The motions that define numbers of a statement, and which of them each of their unknowns
    and arguments is of: made once, for the names over what they bind (ADR 136), with `_TERM` for
    each entry. Two motions share no unknown (`follows._check_definition`), so each has one."""

    def __init__(self, definitions: Sequence[Definition], atoms: Sequence[Atom]) -> None:
        """The map of their unknowns and arguments to their places, and what each moves."""
        self.definitions = definitions
        self.of: dict[int, int] = {}
        self.own: list[set[int]] = []
        self.moved: list[set[int]] = []
        for place, one in enumerate(definitions):
            own = {*one.unknowns, *one.arguments}
            _spend(_TERM * (len(own) + len(one.tangents) + len(one.said_along)))
            for x in own:
                self.of.setdefault(x, place)
            self.own.append(own)
            # A first derivative of a number of the motion is in an argument with tangents, whose
            # line moves that argument, or is said in an open statement, whose jet line moves it
            # all the same (`follows._check_definitions`, ADR 155).
            self.moved.append(
                {one.arguments[i] for _, i, _ in one.tangents}
                | {one.arguments[i] for i in sorted(one.said_along)}
            )
        if all(one.order == 1 for one in definitions):
            return
        # A derivative of order 2 or more (ADR 149) needs no tangents: its jet line moves each
        # argument of a count above 0 all the same. Only a motion of a higher order has one, so a
        # statement without one spends what it spent before, and one with one passes its atoms.
        _spend(_TERM * len(atoms))
        for atom in atoms:
            follow = atom.follow
            if follow is not None and isinstance(follow.by, tuple):
                arguments = definitions[follow.definition].arguments
                self.moved[follow.definition] |= {
                    x for x, n in zip(arguments, follow.by, strict=True) if n
                }


def _scope(
    atoms: Sequence[Atom], name: str, free: set[int], base: set[int], owners: _Owners
) -> str:
    """The motion in whose block a name over what the words bind is printed (ADR 136), or its
    refusal.

    The name's formula names freely what `free` holds, and some of it is bound. Its line is
    printed in the block of a motion `d` that defines numbers, after the line that binds what it
    reaches, if all that it names freely is an unknown or an argument of `d`, and none of that is
    bound by another part of the words too (`base`, as the parameter of an integral of the claims
    may be an argument of `d`), nor is an argument in which `d`'s lines differentiate it. Then
    nothing binds what it reaches again after its line, and a reader who takes it for a number
    fixed there reads what the statement says. Anything else is refused: what another part binds,
    as before, with what it reaches; a mix of `d` and what is outside it; and the argument in which
    `d` is differentiated, which the line of its tangents and its jet lines move after the name's.
    """
    # Each refusal's words are made only where it is refused.
    reached = free & base
    if reached:
        raise Refused(_bound_name(name, (atoms[n].name for n in sorted(reached))))
    _spend(_TERM * len(free))
    place = min(owners.of[x] for x in free if x in owners.of)
    definition, own = owners.definitions[place], owners.own[place]
    outside = free - own
    if outside:
        raise Refused(
            _mixed_name(
                name,
                (atoms[n].name for n in sorted(free & own)),
                definition.name,
                (atoms[n].name for n in sorted(outside)),
            )
        )
    moving = free & owners.moved[place]
    if moving:
        raise Refused(_moved_name(name, (atoms[n].name for n in sorted(moving)), definition.name))
    return definition.name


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
    if s.asked is not None:
        # A question about a motion: one line that says where what it asks begins and ends, the
        # words of what it asks, which are the same whichever side is shown, and the side.
        asked = _words(s.asked, leave, wholes_said, fields, naming, frees, definitions_said)
        lines = [_ASKED, *asked]
        return [*lines, s.answer] if s.answer else lines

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
        everywhere = _defined_everywhere(s, name)
        lines.append(
            f"field {_shown_name(name)} of ({coordinates}) {_through(jet.order)}{everywhere}"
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
    for jump in s.events:

        def made(steps: dict[int, Polynomial]) -> str:
            return ", ".join(
                f"{s.atoms[atom].name} becomes {_formula_in_words(s.atoms, of, naming)}"
                for atom, of in sorted(steps.items())
            )

        # An event that chooses says the steps that its cases share, then each case (ADR 142).
        shared = jump.shared() if jump.guards else jump.cases[0]
        jumps_to = made(shared)
        if jump.guards:
            if shared:
                jumps_to = f"{jumps_to}, and what else it makes, as each case below says"
            else:
                jumps_to = "what each case below says"
        if s.must is not None:
            # It has to happen, and `when` is what is then true, by the rule.
            lines.append(
                f"at the first moment after the start at which {claims([('>=', s.must)])}, and at"
                f" the first after each event, an event happens, and at no other: {jumps_to}"
            )
        else:
            before = f", if {claims(list(jump.when))} just before it" if jump.when else ""
            lines.append(f"at each event{before}: {jumps_to}")
        for number, case in enumerate(jump.cases):
            if not jump.guards:
                break
            own = {atom: of for atom, of in case.items() if atom not in shared}
            if number == 0:
                which = f"if {claims([jump.guards[0]])} just before it"
            elif number < len(jump.guards):
                guard = claims([jump.guards[number]])
                which = f"if no case before it is so, and {guard} just before it"
            else:
                which = "if no case before it is so"
            lines.append(f"the event's case {number + 1}, {which}: {made(own)}")
        if s.must is not None and s.rule == "lasts_for" and s.stretch is not None:
            # It shows that they do not, by a count that its box bounds (ADR 144).
            tick, until = s.stretch
            counted = [
                s.atoms[atom].name
                for atom, rate in sorted(s.rates.items())
                if rate == {}
                and all(case.get(atom) == _add(_atom(atom), _number(1)) for case in jump.cases)
            ]
            lines.append(
                f"events pile up at no moment before {s.atoms[tick].name} is "
                f"{_formula_in_words(s.atoms, until, naming)}: "
                + ", ".join(f"{one} becomes {one} + 1" for one in counted)
                + " at each event, and is not above a number until then"
            )
        elif s.must is not None and s.rule != "goes":
            lines.append("if events pile up at a moment, nothing is said from that moment on")
        elif s.must is not None:
            # What a "goes" says of its motions depends on which state counts at an event, and a
            # way that waits has to see that a pile ends the motion (ADR 143, the review's M-1).
            lines.append("at the moment of an event, the values are what the event makes")
            lines.append(_PILE_IN_GOES)
    # A bound is taken for true as what is given is, so it is said also where no proof used it. Two
    # proofs of one statement then read the same. One on the start of what moves says nothing later.
    moves = s.rates.keys() | s.steps.keys() | {atom for jump in s.events for atom in jump.moved()}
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
        "joined": "so, from that moment on" if waits or s.moments else "so, from then on",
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
        (
            # A motion with a past does not begin at its start (ADR 141).
            "at the start" if s.past else "at first",
            [*s.start, *([(">", _add({}, s.must, -1))] if s.must is not None else [])],
        ),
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
        if word == goal and s.moments:
            lines += _chain_in_words(s.atoms, s.moments, claims, naming, ("so, ", "so, "), "then, ")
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
            if part.moments:
                # Each later line is of the moment of the line before, for the same numbers.
                those = f", for {'those' if several else 'that'} {each}" if part.each else ""
                heads = (f"{every} there is a moment, ", f"{every}, ") if part.each else ("", "")
                lines.extend(
                    _chain_in_words(s.atoms, part.moments, claims, naming, heads, f"then{those}, ")
                )
                if part.always:
                    lines.append(f"from that moment on{those}: {claims(part.always)}")
                continue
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
            elif part.goal and part.sure:
                # Only what is assumed says so: a motion that ends first is not spoken of (ADR 133).
                moment = f"{every} the motion" if part.each else "the motion"
                lines.append(
                    f"{moment} gets to a moment, at the start or later, at which: "
                    f"{claims(part.goal)}"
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
            if part.so:
                # As `always` is said, but only at the moments at which all of `when` is so.
                at_each = f"at each moment at which {claims(part.when)}: {claims(part.so)}"
                if part.goal:
                    those = f", for {'those' if several else 'that'} {each}" if part.each else ""
                    lines.append(f"from that moment on{those}, {at_each}")
                else:
                    before = f"{every}, " if part.each else ""
                    lines.append(f"{before}from the start on, {at_each}")

    if s.rule == "tells":
        lines.append(
            "there is one method of exact steps, the same for every such start, that always stops"
            " and gives one of these answers, which is then true of each motion from that start"
        )
        for ending in s.endings:
            told(f"the answer '{ending.name}' says that ", ending)
    if s.rule == "goes":
        if s.past:
            # The motion of the rates times minus one from the start is the motion run back: its
            # later moments are the moments before the start (ADR 141). Each word is one that no
            # name may be already, so no program that names a formula is refused for it.
            lines.append(
                "for each motion through such a start which, before the start, was as follows, "
                "said of the motion from that start with each rate times minus one, so that a "
                "later moment of that motion is a moment before the start:"
            )
            for one in s.past:
                told("before: ", one)
            if s.assumed:
                lines.append("and which, from the start on, goes as follows:")
                for one in s.assumed:
                    told("assumed: ", one)
            lines.append("each such motion goes one of these ways, which is then true of it:")
        elif s.assumed:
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
