"""Questions about a motion: `whether` around a `goes`, and the side that earlier statements show.

A question about a motion asks whether each motion from a set of starts goes one of some ways
(ADR 132). It holds what it asks, `asked`, an open "goes" in the question's own atoms, read by the
rule `goes`. Its words are those of `asked`, after one line that says that they are asked, and
before the answer:

- yes: an earlier "goes" that says all that `asked` says, field by field (`_says_what_is_asked`);
- no: an exact point; an earlier "goes" F about the one motion from it, whose one way E the checker
  forms here, as the other side of each way of `asked` (`_other_side`); and an earlier
  "lasts_for" H, which shows that the motion goes on long enough for E to say what it says.

Each atom, claim and term that is compared or worked out here is charged before it is (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections import Counter
from collections.abc import Callable, Sequence
from dataclasses import replace
from fractions import Fraction

from .atoms import Atom, _atoms_in
from .core import Claim, Json, Polynomial, _ask, _only, _read_number
from .follow_keys import _key
from .formulas import _change, _has_a_value, _reachable, _unknowns
from .intervals import _exact, _exact_power
from .polynomials import _add, _atom, _number, _polynomial, _put_atoms
from .printing import _number_text, _shown_name
from .rules_cases import _other_side as _not
from .rules_methods import _claim_keys, _ending_key, _events_key
from .shapes import Shape, _Keys
from .statements import Ending, Moment, Says, Statement
from .steps import Key
from .witnesses import _check_open, _in_declared_bounds
from .work import _TERM, _add_numbers, _multiply_numbers, _spend

_FORMS = ("moment", "never", "never_when", "again", "then_never", "first")
"""How the other side of a way fails one of its parts. See `_failing`."""

_FOR_EVER = frozenset(("never", "never_when", "again", "then_never"))
"""The forms whose part is false only of a motion that never ends."""

_COMPARED = frozenset(
    (
        *("rule", "atoms", "given", "start", "throughout", "rates", "fixed", "endings"),
        *("assumed", "past", "exact", "follows", "everywhere", "in_start", "bounds", "events"),
        "must",
    )
)
"""The fields of a "goes" that its words read, which the side yes is compared by with what is
asked (`_says_what_is_asked`). Its atoms are compared by the keys of the formulas that name them,
and its bounds as the bounds that its proofs took."""

_NOT_ASKED = frozenset(
    (
        # Read by other rules, or not by "goes": none is set in a "goes" that its reader takes.
        *("always", "goal", "witness", "at_once", "steps", "initial", "fresh"),
        *("so_when", "so", "limits", "each", "large", "varies", "grows", "root_at", "time"),
        *("weight", "section", "point_witness", "witness_terms", "refuted", "given_words"),
        *("partial_words", "explicit_words", "matrix_rank", "indexed", "emergence", "handed"),
        *("by", "first", "moments", "inner", "under_one_choice", "chosen", "witnessed"),
        *("fields_chosen", "fields_listed", "of_the_lists"),
        *("field_witnessed", "polynomials", "stretch", "answer", "asked", "values"),
        # Worked out from `follows`, which is compared (ADR 145, ADR 146).
        *("nested", "held"),
        # Worked out from `everywhere` in the statement inside a stated "same_for_all" alone, which
        # no question asks (ADR 156).
        "valued",
        # What a proof found, or what is said of the statement and not by it: a side that is open
        # is one that the question rests on, and names print the same words in other letters.
        *("sure", "examples", "open", "lets"),
    )
)
"""The fields of a statement that the words of a "goes" do not read. A test holds the two lists to
every field of `Statement`, so a field added later is placed in one of them."""


def _ask_motion_question(s: Statement) -> None:
    """What every question about a motion is, answered or open.

    - Its own claims are empty: what it asks is in `asked`, which is a "goes" with no proof.
    - What holds at every moment is of `>` and `>=` claims only, which a motion that goes on
      long enough keeps (`_check_lasting`); a number that a motion defines is not in what is
      given, at first or at every moment, which the point and H work out; there is no premise
      at every point and no derivative in the start.
    - One text is one question, as for a question about numbers (ADR 118): no root of a box, no
      unknown named pi, no bound below or range; and nothing that moves has a bound, which the
      words would print as given.
    - Each part of each way has another side in the forms of `_failing`: no deadline, `so` only
      from the start on, and moments one after another whose first is neither by a deadline nor
      says what is so up to it.
    """
    asked = s.asked
    assert asked is not None
    own = (s.given, s.always, s.start, s.throughout, s.goal, s.rates, s.fixed, s.endings)
    _ask(not any(own), "a question about a motion says all that it asks in what it asks")
    _ask(asked.rule == "goes", "a question about a motion asks how it goes, so far")
    _ask(
        all(atom.kind != "box_root" and atom.name != "pi" for atom in s.atoms),
        "a question speaks of a root of a box or of an unknown named pi, which print as a free "
        "unknown or the angle do",
    )
    _ask(
        all(atom.below is None and atom.range is None for atom in s.atoms),
        "a question speaks of an unknown with a bound below or a range, which its words cannot "
        "say yet: give it a bound above, or say the bound with `given`",
    )
    _ask(
        all(s.atoms[atom].above is None for atom in asked.rates),
        "in a question, nothing that moves has a bound of its own: say it at first instead",
    )
    _ask(
        not asked.everywhere and asked.in_start is None,
        "a question about a motion takes no premise at every point and no derivative in the "
        "start, so far",
    )
    _ask(
        all(kind in (">", ">=") for kind, _ in asked.throughout),
        "in a question, what holds at every moment is of > and >= alone, so far",
    )
    said = [of for _, of in [*asked.given, *asked.start, *asked.throughout]]
    _spend(_TERM * len(said))
    _ask(
        all(s.atoms[atom].kind != "follow" for atom in _reachable(s.atoms, *said)),
        "in a question, a number that a motion defines is in no claim given, at first or at "
        "every moment, so far",
    )
    # The side no needs a `lasts_for` with the same rates (`_check_lasting`), which takes none, so
    # such a question could be answered yes alone. In a way or an assumption one is taken.
    _ask(
        all(s.atoms[atom].kind != "follow" for atom in _reachable(s.atoms, *asked.rates.values())),
        "in a question, a number that a motion defines is in no rate, so far: the answer no needs "
        "a lasts_for, which takes none",
    )
    # Its side no would need the `ends` of such a definition, which no `lasts_for` can give:
    # so it could be answered yes and never no (ADR 137, 145, 146). Asked only of the definitions
    # that hold more than `_OWN`, so a question with none spends what it did.
    holding = [d for d in asked.follows if d.holds or d.fields]
    if holding:
        _spend(_TERM * len(holding))
        _ask(
            not any("follow" in d.holds for d in holding),
            "in a question, a number of a definition whose rates hold another's numbers has no "
            "side no yet: the answer no needs its ends, which a lasts_for cannot give",
        )
        # The same for a definition that holds a field (ADR 146).
        _ask(
            not any(d.fields for d in holding),
            "in a question, a number of a motion that holds a field has no side no yet: the "
            "answer no needs its ends, which a lasts_for cannot give",
        )
    for way in asked.endings:
        for part in way.says:
            _ask(part.by is None, "a part of a way with a deadline has no other side yet")
            # A chain fails at a moment before which each is a first moment (`_failing_in_turn`):
            # one whose first moment is by a deadline, or says what is so up to it, has none.
            _ask(
                not part.moments or (part.moments[0].by is None and not part.moments[0].up_to),
                _FIRST_BY_OR_UP_TO,
            )
            _ask(
                not (part.so and part.goal),
                "a part of a way that says what is so at the moments of `when` after a moment "
                "has no other side yet",
            )


def _check_whether_it_goes(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A question about a motion, answered by the statements that it names.

    Let G be what is asked: fixed numbers K, what is given of them, a start S, what holds at
    every moment, assumptions A_i and ways W_j. G says that for every K that meets what is given
    and the printed bounds, every state that meets S, and every motion M from it, cut where a
    claim of what holds at every moment first fails, if M meets each A_i then some W_j is true of
    it. With a past P_l (ADR 141), M is a motion through the state: its past, the motion of the
    rates times minus one from there, cut the same way, meets each P_l too. At most one side can
    be shown.

    **Yes.** An earlier "goes" that says all that G says, by every field that its words read, with
    bounds that the question prints, and is checked by its rule. So G is true.

    **No.** A point (K0, s0) that meets what is given, each declared bound and S, exactly. By H a
    motion M0 from s0 exists, goes on at least until its clock is h0, or for ever, and keeps each
    claim of what holds at every moment until then, so it is not cut before. F says of every
    motion from s0, with K = K0 and the same cut, that it goes the way E: the clock is fresh, has
    the rate 1 and is in no other rate, so F speaks of M0 with its clock. So M0 meets E: each A_i
    as written, and for each W_j a part that is false of a motion that goes on as long as H says
    (`_failing`). So G is false at K0, s0 and M0. A question with a past has no side no, so far:
    F and H say nothing of the motion run back.

    The question rests on what its sides rest on: they are read through `before`.
    """
    asked = s.asked
    assert asked is not None
    _ask_motion_question(s)
    # Each bound is taken for true, as for one that is open, so the words are the same whichever
    # side is shown, and for the question that is open.
    _check_open(asked)
    _ask("answer" in data, "a question that is not open has an answer")
    answer = data["answer"]
    _ask(isinstance(answer, dict), "an answer is written as its fields")
    side = answer.get("side")
    _ask(side in ("yes", "no"), "an answer is yes or no")
    if side == "yes":
        _only(answer, ("side", "statement"), "an answer has a field that is not read")
        yes = _earlier(before, answer.get("statement"))
        why = _says_what_is_asked(asked, yes)
        _ask(why is None, why or "")
        s.answer = "answer: yes, all of it is so"
        return
    # The side no of a motion with a past needs a motion of the rates times minus one from the
    # point that meets the past, shown to go on long enough: not done (ADR 141).
    _ask(not asked.past, "a question about motions with a past has no answer no, so far")
    fields = ("side", "point", "clock", "fails", "statement", "lasting", "sure")
    _only(answer, fields, "an answer has a field that is not read")
    point = _point(asked, answer.get("point"))
    shown = _earlier(before, answer.get("statement"))
    _ask(shown.rule == "goes", "the motion from the point is shown by how it goes")
    lasting = _earlier(before, answer.get("lasting"))
    _ask(lasting.rule == "lasts_for", "how long the motion goes on is shown by `lasts_for`")
    virtual, clock, afters = _fresh(asked, shown, answer.get("clock"), answer.get("fails"))
    sure = _sure_deadlines(asked, virtual, clock, answer["sure"]) if "sure" in answer else {}
    for _, due in sure.values():
        _ask(_value(asked.atoms, due, point) > 0, _SURE_AT_ZERO)
    way, needs, levels = _other_side(asked, virtual, clock, afters, answer["fails"], sure)
    for how, g in levels:
        _check_level(asked, point, how, g)
    _check_shown(asked, point, shown, virtual, clock, way)
    horizon = _check_lasting(asked, point, lasting, virtual[clock])
    _check_horizon(asked, point, way, needs, horizon)
    named = [*sorted(asked.fixed), *sorted(asked.rates)]
    at = ", ".join(f"{_shown_name(s.atoms[n].name)} = {_number_text(point[n])}" for n in named)
    s.answer = (
        f"answer: no, as the motion from the point {at} meets all that is given and assumed, "
        "and goes none of these ways"
    )


def _earlier(before: Sequence[Statement], number: Json) -> Statement:
    """An earlier statement that a side names, which was not refused."""
    _ask(type(number) is int and 0 <= number < len(before), "an answer names an earlier statement")
    assert isinstance(number, int)
    other = before[number]
    _ask(other.rule != "refused", "the side of the question was refused")
    return other


def _says_what_is_asked(asked: Statement, other: Statement) -> str | None:
    """Why a "goes" does not say all that is asked, or None if it does: the predicate of a side yes.

    Every field that the words of a "goes" read is compared (`_COMPARED`), by the keys of its
    formulas: what is given, the start, what holds at every moment, the rates, what is fixed, the
    ways in their order, the assumptions, what it says of the past (ADR 141, a list of its own),
    `exact`, the motions that define numbers, and that it has no premise and no derivative in the
    start. Each bound that its proofs took is a bound that the
    question prints, of an unknown that is the same, bound and all. So it says what is asked, of
    as many motions or more.
    """
    if other.rule != "goes":
        return "a side yes says how the motion goes"
    ours, theirs = _Keys(asked.atoms), _Keys(other.atoms)
    _spend(_TERM * (len(asked.atoms) + len(other.atoms)))
    pairs = (
        (_moving(asked, ours), _moving(other, theirs), "it moves otherwise"),
        (_names(asked, asked.fixed), _names(other, other.fixed), "other numbers never change"),
        (_claims(ours, asked.given), _claims(theirs, other.given), "it is given something else"),
        (_claims(ours, asked.start), _claims(theirs, other.start), "it starts elsewhere"),
        (
            _claims(ours, asked.throughout),
            _claims(theirs, other.throughout),
            "it is cut where something else fails",
        ),
        (_ways(ours, asked.endings), _ways(theirs, other.endings), "it goes other ways"),
        (
            Counter(_ending_key(ours, one)[1:] for one in asked.assumed),
            Counter(_ending_key(theirs, one)[1:] for one in other.assumed),
            "it assumes something else",
        ),
        # A list of its own (ADR 141): a part moved from the past to what is assumed from the start
        # on would have the same key in one list as in the other.
        (
            Counter(_ending_key(ours, one)[1:] for one in asked.past),
            Counter(_ending_key(theirs, one)[1:] for one in other.past),
            "it says something else of the past",
        ),
        (_defined(asked), _defined(other), "a motion defines other numbers"),
        # Its event, the level and each case (ADR 144).
        (_events_key(asked, ours), _events_key(other, theirs), "it has another event"),
    )
    for here, there, why in pairs:
        if here != there:
            return f"a side yes says another thing: {why}"
    if other.exact != asked.exact:
        return "a side yes says another thing: it speaks of fractions alone, or not"
    if other.everywhere or other.in_start is not None:
        return "a side yes says another thing: it takes a premise or derivatives in the start"
    if not _bounds_among(asked, other):
        return "a side yes takes a bound that the question does not say"
    return None


def _moving(s: Statement, keys: _Keys) -> dict[str, Shape]:
    """The rate of each unknown that moves, by its name."""
    return {s.atoms[atom].name: keys.formula(rate) for atom, rate in s.rates.items()}


def _names(s: Statement, atoms: set[int]) -> set[tuple[str, str]]:
    """Some atoms by their kind and name, as a key of an unknown is."""
    return {(s.atoms[atom].kind, s.atoms[atom].name) for atom in atoms}


def _claims(keys: _Keys, claims: Sequence[Claim]) -> Counter[Key]:
    """Claims by their keys, as many times as each is there."""
    return Counter(_claim_keys(keys, claims))


def _ways(keys: _Keys, endings: Sequence[Ending]) -> list[Key]:
    """Each way by its key, name and all, in order: the words print them so."""
    return [_ending_key(keys, one) for one in endings]


def _defined(s: Statement) -> Counter[object]:
    """Each motion that defines numbers, whole (`follow_keys._key`)."""
    _spend(_TERM * len(s.follows))
    return Counter(_key(s.atoms, one) for one in s.follows)


def _point(asked: Statement, data: Json) -> dict[int, Fraction]:
    """The point of a side no: an exact value for each fixed and each moving unknown of what is
    asked, and for nothing else, that meets each declared bound, what is given and the start."""
    _ask(isinstance(data, list), "a point is a list of each unknown and its value")
    point: dict[int, Fraction] = {}
    for pair in data:
        _ask(isinstance(pair, list) and len(pair) == 2, "a point gives an unknown and its value")
        atom, value = pair
        _ask(type(atom) is int and 0 <= atom < len(asked.atoms), "a point names no such unknown")
        _ask(atom not in point, "a point gives each unknown once")
        point[atom] = _read_number(value, "a value of a point is not exact")
    _ask(
        point.keys() == asked.fixed | asked.rates.keys(),
        "a point gives each unknown that is fixed or moves a value, and no other",
    )
    for atom, value in point.items():
        one = asked.atoms[atom]
        _ask(_in_declared_bounds(one, value), "the point is outside a declared bound")
        _ask(
            one.kind != "whole" or value.denominator == 1,
            "the point gives a whole unknown a value that is not whole",
        )
    for claim in [*asked.given, *asked.start]:
        _ask(
            _holds(asked.atoms, claim, point),
            "the point does not meet all that is given and the start",
        )
    return point


def _value(atoms: Sequence[Atom], of: Polynomial, at: dict[int, Fraction]) -> Fraction:
    """A polynomial in plain and whole unknowns, exactly, at a point that gives each of them. A
    power is asked by its size before it is made, and each product and sum after."""
    _ask(
        all(atoms[atom].kind in ("unknown", "whole") and atom in at for atom in _atoms_in(of)),
        "at the point, a claim is a polynomial in what the point gives, so far",
    )
    total = Fraction(0)
    for monomial, coefficient in of.items():
        term = coefficient
        for atom, power in monomial:
            term = _exact(_multiply_numbers(term, _exact_power(at[atom], power)))
        total = _exact(_add_numbers(total, term))
    return total


def _holds(atoms: Sequence[Atom], claim: Claim, at: dict[int, Fraction]) -> bool:
    """Whether a claim holds at a point, worked out exactly (`_value`)."""
    kind, of = claim
    number = _value(atoms, of, at)
    return {">": number > 0, ">=": number >= 0, "==": number == 0, "!=": number != 0}[kind]


def _fresh(
    asked: Statement, shown: Statement, clock: Json, fails: Json
) -> tuple[list[Atom], int, dict[int, int]]:
    """The atoms that the other side is formed in: those of the question, then the clock of F and
    the fresh number of each way that fails again and again. Each is a plain unknown of F with no
    bound, of a name that the question does not have, and none is another. Gives the atoms, where
    the clock is among them, and for each way that has one where its fresh number is."""
    _ask(isinstance(fails, list), "the other side fails one part of each way")
    _ask(len(fails) == len(asked.endings), "the other side fails one part of each way")
    wanted = [clock]
    for entry in fails:
        _ask(isinstance(entry, dict), "a failing part is written as its fields")
        if "after" in entry:
            wanted.append(entry["after"])
    taken = {atom.name for atom in asked.atoms}
    virtual = list(asked.atoms)
    for number in wanted:
        _ask(
            type(number) is int and 0 <= number < len(shown.atoms),
            "the clock, and each number of a way that fails again, is an unknown of the motion "
            "from the point",
        )
        atom = shown.atoms[number]
        _ask(
            atom.kind == "unknown"
            and atom.above is None
            and atom.below is None
            and atom.range is None
            and atom.name not in taken,
            "the clock, and each number of a way that fails again, is a fresh unknown with no "
            "bound",
        )
        taken.add(atom.name)
        virtual.append(atom)
    q = len(asked.atoms)
    afters = {}
    index = q + 1
    for way, entry in enumerate(fails):
        if "after" in entry:
            afters[way] = index
            index += 1
    return virtual, q, afters


def _other_side(
    asked: Statement,
    atoms: list[Atom],
    clock: int,
    afters: dict[int, int],
    fails: list[Json],
    sure: dict[tuple[int, int], tuple[Polynomial, Polynomial]],
) -> tuple[Ending, list[bool], list[tuple[str, Polynomial]]]:
    """E, the way that F has to go: what is assumed, as written, and then the failing parts of
    each way (`_failing`), in `atoms`. Gives E, for each part of it whether it needs a motion that
    goes on for ever (`_check_horizon`), and each formula g of a first moment that E says comes
    at the start or later, with how it has to be at the point (`_check_level`).

    Its `some` numbers are those of the assumptions, which F shows there are, as the motion has to
    meet them. They need no horizon: what an assumption says is what F's parts say, but for a
    moment that is assumed to come (`sure`, ADR 133). F's way says no `sure`, and its part says
    that the moment comes unless the motion ends first, which a motion that ends before it meets,
    and the assumption not. So that part comes by its deadline in `sure`, which is above zero at
    the point and not after the horizon, or else needs a motion that goes on for ever.
    """
    assumed_some = {atom for one in asked.assumed for atom in one.some}
    parts: list[Says] = []
    needs: list[bool] = []
    for i, one in enumerate(asked.assumed):
        for j, part in enumerate(one.says):
            if not part.sure:
                parts.append(part)
                needs.append(False)
                continue
            by = sure.get((i, j))
            copy = replace(part, sure=False)
            if by is not None:
                copy = replace(copy, goal=_by_the_deadline(part.goal, by), by=by)
            parts.append(copy)
            needs.append(by is None)
    levels: list[tuple[str, Polynomial]] = []
    for way, (ending, entry) in enumerate(zip(asked.endings, fails, strict=True)):
        _spend(_TERM * (len(ending.says) + len(entry)))
        for part, needed in _failing(
            asked, atoms, clock, afters.get(way), ending, assumed_some, entry, levels
        ):
            parts.append(part)
            needs.append(needed)
    return Ending("", assumed_some, parts), needs, levels


_THERE_ONLY = "a field of a failing part is there only when it says something"
"""Why a field that says nothing is refused where it is written, so that one answer has one form."""

_ANSWER_THERE_ONLY = "a field of an answer is there only when it says something"
"""Why `sure` in an answer is refused when it is empty, or null: the answer has one form."""

_SURE_AT_ZERO = "a deadline of a moment that is assumed to come is above zero at the point"
"""Why a deadline of a moment that is assumed to come is refused at or below zero: by a deadline
is a later moment (ADR 109), and the clock starts at 0."""


def _sure_deadlines(
    asked: Statement, atoms: list[Atom], clock: int, data: Json
) -> dict[tuple[int, int], tuple[Polynomial, Polynomial]]:
    """The deadline by which each moment that what is asked assumes to come comes, by its
    assumption and its part, with the clock: `[{"assumption": i, "part": j, "deadline": D}]`.

    Each is of a part with `sure`, and not said for each of a number, whose moment may be later
    for each value; one part takes one; D is made of what is fixed. The field is there only when
    it holds one, and its entries may come in any order, as the pairs of the point do.
    """
    _ask(isinstance(data, list) and bool(data), _ANSWER_THERE_ONLY)
    found: dict[tuple[int, int], tuple[Polynomial, Polynomial]] = {}
    _spend(_TERM * len(data))
    for entry in data:
        _ask(isinstance(entry, dict), "a deadline of an assumed moment is written as its fields")
        _only(entry, ("assumption", "part", "deadline"), "a deadline has a field that is not read")
        i, j = entry.get("assumption"), entry.get("part")
        _ask(
            type(i) is int
            and 0 <= i < len(asked.assumed)
            and type(j) is int
            and 0 <= j < len(asked.assumed[i].says),
            "there is no such assumption",
        )
        assert isinstance(i, int) and isinstance(j, int)
        part = asked.assumed[i].says[j]
        _ask(part.sure, "a deadline is for a moment that is assumed to come")
        _ask(
            not part.each,
            "a moment that is assumed to come for each of a number takes no deadline: it needs a "
            "motion that goes on for ever",
        )
        _ask((i, j) not in found, "a moment that is assumed to come takes one deadline")
        _ask("deadline" in entry, "a deadline gives its time")
        by = _deadline(asked, atoms, clock, entry)
        assert by is not None
        found[i, j] = by
    return found


def _failing(
    asked: Statement,
    atoms: list[Atom],
    clock: int,
    after: int | None,
    way: Ending,
    assumed_some: set[int],
    entry: Json,
    levels: list[tuple[str, Polynomial]],
) -> list[tuple[Says, bool]]:
    """The parts of E that make one part of a way false, whatever the way's own numbers are, each
    with whether it needs a motion that goes on for ever.

    The entry names the part, its form, and the claim that fails (`claim`, and `then` for
    `then_never`). For each number that the part is said for each of, it gives a formula of what
    is fixed, the way's own numbers and those of the assumptions, put in where it is a plain
    factor. The way's own numbers become numbers that E's parts are said for each of, so the part
    fails for every value of them. For c the clock, `not q` the other side of a claim q, D a
    deadline made of what is fixed, and T a fresh number:

    - from the start on, A, and S at the moments of W: `moment`, `once [not a]`, or
      `once [W, not s]`, by D or not;
    - once O, then always A: `never`, `always [not o]`;
    - once O, of two claims or more: `never_when`, `so [not o]` at the moments of the rest of O;
    - once O, then always A: `again`, for each T, `once [c - T > 0, not a]`;
    - once O, then always A: `then_never`, `once [not a]`, then `always [not o]`;
    - at the first moment at which g >= 0 (or == 0), O: `first`, `once [g >= 0]`, by D or not,
      and at the first moment of g, `once [not o]`.

    Why each is false of a motion that goes on as long as it needs: `moment`, its moment comes by
    D, or comes, and A fails there. `never`: O's moment never comes, as o fails at every moment.
    `never_when`: at each moment at which the rest of O holds, o fails, so O never holds. `again`:
    after any moment a fails again, so A holds from no moment on. `then_never`: a fails at t*, and
    o fails from t* on, so a moment of O before t* is followed by the failure, and there is none
    after. `first`: g >= 0 comes, and g has no jump, so there is a first such moment, at which o
    fails. Each but a moment by D, and the first moment that the moment of g comes before, needs
    the motion to go on for ever, and so does a part said for each of a number, whose moment may
    be later for each value.
    """
    fields = ("part", "form", "claim", "then", "each", "deadline", "after", "moment")
    _only(entry, fields, "a failing part has a field that is not read")
    # A field is there only when it says something, so that a failing part has one form in a file.
    _ask(entry.get("moment", 0) is not None and entry.get("each", [None]) != [], _THERE_ONLY)
    number = entry.get("part")
    _ask(type(number) is int and 0 <= number < len(way.says), "a way has no such part")
    assert isinstance(number, int)
    part = way.says[number]
    form = entry.get("form")
    _ask(form in _FORMS, "a part fails in no known form")
    _ask(form == "again" or after is None, "only a part that fails again has a fresh number")
    _ask(form == "then_never" or "then" not in entry, "only `then_never` fails a second claim")
    _ask(
        form in ("moment", "first") or "deadline" not in entry,
        "only a part that fails at a moment may fail by a deadline",
    )
    each = _formulas(asked, atoms, part, way.some | assumed_some, entry.get("each", []))
    valued: dict[int, bool] = {}

    def put(claims: Sequence[Claim]) -> list[Claim]:
        """The claims with the formulas of `each` put in where each number is a plain factor.

        Each claim keeps every atom that it is made of and that may have no value, as a root, one
        over something or a log may: a formula that is 0, or that cancels a term, could take such
        an atom away, and the claim would then have a value where what is asked has none. A claim
        has a value where each of its atoms has one, so one that has a value everywhere, as a plain
        unknown or a whole number has, may go. Then E's claims are the asked ones, for those
        numbers, wherever either has a value.
        """
        made = [(kind, _put_atoms(of, each, keep=True)) for kind, of in claims]
        _ask(
            not _unknowns(atoms, *(of for _, of in made)) & part.each,
            "a number of a way is inside a formula that it cannot be put in for",
        )
        _spend(_TERM * sum(len(of) for _, of in claims))
        for (_, of), (_, after) in zip(claims, made, strict=True):
            gone = _atoms_in(of) - each.keys() - _atoms_in(after)
            _ask(all(_has_a_value(atoms, atom, valued) for atom in gone), _TAKEN_AWAY)
        return made

    def pick(claims: Sequence[Claim], word: str) -> int:
        which = entry.get(word)
        _ask(type(which) is int and 0 <= which < len(claims), "a part has no such claim")
        assert isinstance(which, int)
        return which

    def says(
        goal: list[Claim],
        always: Sequence[Claim] = (),
        so: Sequence[Claim] = (),
        when: Sequence[Claim] = (),
        by: tuple[Polynomial, Polynomial] | None = None,
        first: Claim | None = None,
        moments: Sequence[Moment] = (),
    ) -> Says:
        """A part, said for each of the way's own numbers that it names, and the fresh one."""
        named = [*goal, *always, *so, *when, *([first] if first is not None else [])]
        named += [claim for one in moments for claim in _moment_claims(one)]
        spoken = _unknowns(atoms, *(of for _, of in named))
        own = (way.some & spoken) | ({after} if after is not None else set())
        made = Says(own, _by_the_deadline(goal, by), list(always), by, first)
        made.so, made.when, made.moments = list(so), list(when), list(moments)
        return made

    by = _deadline(asked, atoms, clock, entry)
    _ask(
        bool(part.moments) or "moment" not in entry,
        "only a part with moments one after another fails at one of them",
    )
    if part.moments:
        return _failing_in_turn(asked, part, entry, by, put, pick, says, levels)
    if form == "moment":
        _ask(
            not part.goal and part.first is None,
            "only what is so from the start on fails at a moment",
        )
        claims = [*part.always, *part.so]
        which = pick(claims, "claim")
        failed = _not(claims[which])
        goal = put([failed] if which < len(part.always) else [*part.when, failed])
        made = says(goal, by=by)
        return [(made, by is None or bool(made.each))]
    if form == "first":
        _ask(part.first is not None, "only the first moment of something fails as one")
        assert part.first is not None
        _ask_a_value(atoms, part.first[1])
        kind, g = put([part.first])[0]
        failed = put([part.goal[pick(part.goal, "claim")]])[0]
        reached = says([(">=", g)], by=by)
        if kind == "==":
            levels.append(("below", g))
        return [
            (reached, by is None or bool(reached.each)),
            (says([_not(failed)], first=(kind, g)), False),
        ]
    _ask(
        bool(part.goal) and part.first is None and not part.so,
        "only what is so once a moment comes fails for ever",
    )
    if form == "never":
        return [(says([], always=put([_not(part.goal[pick(part.goal, "claim")])])), True)]
    if form == "never_when":
        which = pick(part.goal, "claim")
        rest = [one for k, one in enumerate(part.goal) if k != which]
        _ask_the_rest(atoms, rest)
        return [(says([], so=put([_not(part.goal[which])]), when=put(rest)), True)]
    _ask(bool(part.always), "only a part with what is so from its moment on fails so")
    failed = put([_not(part.always[pick(part.always, "claim")])])[0]
    if form == "again":
        _ask(after is not None, "a part that fails again and again has a fresh number")
        assert after is not None
        later = (">", _add(_atom(clock), _atom(after), -1))
        return [(says([later, failed]), True)]
    assert form == "then_never"
    then = put([_not(part.goal[pick(part.goal, "then")])])
    return [(says([failed], always=then), True)]


def _moment_claims(one: Moment) -> list[Claim]:
    """All that a moment says: what is so at it and up to it, and what it is the first of."""
    return [*one.goal, *one.up_to, *([one.first] if one.first is not None else [])]


_IN_TURN = (
    "a part with moments one after another fails only at a moment before which each is a first "
    "moment, or at what is so from the last on if each is one: a moment by a deadline, or one "
    "that a link waits for, is some moment, and the other side would fail only the one it chose"
)
"""Why a failing place after a moment that is not a first moment is refused (shared rule 3)."""

_FIRST_BY_OR_UP_TO = (
    "a part of a way whose first moment is by a deadline, or says what is so up to it, has no "
    "other side yet"
)
_NO_MOMENT = "a part has no such moment"
_UP_TO = "a part that says what is so up to a moment has no other side there yet"
_LATER_DEADLINE = (
    "only the first moment of a part fails by a deadline: the moments before a later one come "
    "with none"
)
_EQUAL_COMES = (
    "a first moment with == has no other side yet where it has to come: one that comes is of a "
    "claim with >="
)
"""The other refusals of a chain in a question, which the prover gives in these words too."""


def _failing_in_turn(
    asked: Statement,
    part: Says,
    entry: Json,
    by: tuple[Polynomial, Polynomial] | None,
    put: Callable[[Sequence[Claim]], list[Claim]],
    pick: Callable[[Sequence[Claim], str], int],
    says: Callable[..., Says],
    levels: list[tuple[str, Polynomial]],
) -> list[tuple[Says, bool]]:
    """The parts of E that make a part with moments one after another false (ADR 130, 132).

    `moment` names the moment that fails, by its place, or is left out for what is so from the
    last moment on. Each moment before the failing place is a first moment of a claim with `>=`,
    and none at or before it says what is so up to it. Then with c the clock and D a deadline:

    - the first moment, with `first`: as a part of its own from the start, `once [g >= 0]`, or
      `once [g > 0]` with `after`, by D or not; and, as a part of its own from the start, the
      first moment of g with `once [not o]`. With `after`, g leaves the level at the point
      (`_check_level`), so that there is a first moment after the start once g > 0 comes;
    - a later first moment, with `first`: the moments before it, each as it is and with `comes`,
      then this one with `comes` and `once [not o]`;
    - what is so from the last moment on, with `moment`: the moments, each with `comes`, then a
      moment that a link waits for, with `once [not a]`;
    - a moment that comes, with `never`, if it is not one after another: the moments before it
      with `comes`, then `always [-g > 0]`;
    - a moment that a link waits for, with `never`: the moments before it with `comes`, then
      `always [not o]`; with `never_when`, as the first moment alone, `so [not o]` at the moments
      of the rest of what is so at it.

    Each but the first row needs a motion that goes on for ever: the moments come with no
    deadline. What is so at the moments before the failing one is copied, as each is the moment
    that the part speaks of, which comes: so the part fails where E says it does.
    """
    moments = part.moments
    where = entry.get("moment")
    _ask(where is None or (type(where) is int and 0 <= where < len(moments)), _NO_MOMENT)
    form = entry["form"]
    before = moments if where is None else moments[:where]
    _ask(all(one.first is not None for one in before), _IN_TURN)
    reached = moments if where is None else moments[: where + 1]
    _ask(not any(one.up_to for one in reached), _UP_TO)
    _ask(where == 0 or by is None, _LATER_DEADLINE)

    def coming(one: Moment, goal: list[Claim]) -> Moment:
        assert one.first is not None
        _ask(one.first[0] == ">=", _EQUAL_COMES)
        (level,) = put([one.first])
        return Moment(goal, level, one.after, None, True)

    came = [coming(one, put(one.goal)) for one in before]
    if where is None:
        _ask(form == "moment", "what is so from the last moment on fails at a moment")
        failed = _not(put([part.always[pick(part.always, "claim")]])[0])
        return [(says([], moments=[*came, Moment([failed])]), True)]
    one = moments[where]
    _ask(one.by is None, "a moment by a deadline has no other side yet")
    if one.first is None:
        # A moment that a link waits for: o never holds once the moments before have come.
        failed = _not(put([one.goal[pick(one.goal, "claim")]])[0])
        if form == "never":
            return [(says([], always=[failed], moments=came), True)]
        _ask(
            form == "never_when", "a moment that a link waits for fails as `never` or `never_when`"
        )
        _ask(
            where == 0,
            "`never_when` after moments one after another has no other side yet: nothing says "
            "what is so at the moments of `when` after them",
        )
        rest = [claim for k, claim in enumerate(one.goal) if k != entry["claim"]]
        _ask_the_rest(asked.atoms, rest)
        return [(says([], so=[failed], when=put(rest)), True)]
    kind, g = put([one.first])[0]
    if form == "never":
        _ask("claim" not in entry, "the `never` of a moment that comes fails no claim")
        _ask(
            one.comes and not one.after,
            "only a moment that comes, and not one after another, fails as `never`",
        )
        return [(says([], always=[(">", _add({}, g, -1))], moments=came), True)]
    _ask(form == "first", "a first moment fails as `first`, or as `never` if it comes")
    failed = _not(put([one.goal[pick(one.goal, "claim")]])[0])
    if where > 0:
        return [(says([], moments=[*came, coming(one, [failed])]), True)]
    _ask_a_value(asked.atoms, one.first[1])
    reached_part = says([(">", g) if one.after else (">=", g)], by=by)
    if one.after:
        levels.append(("leaves", g))
        at_it = says([], moments=[Moment([failed], (kind, g), True)])
    else:
        if kind == "==":
            levels.append(("below", g))
        at_it = says([failed], first=(kind, g))
    return [(reached_part, by is None or bool(reached_part.each)), (at_it, False)]


_ABOVE_THE_LEVEL = (
    "at the point, the formula of a first moment with == is above zero: the motion may never "
    "come back to it"
)
"""Why a first moment of g == 0 is refused where g > 0 at the point, the start of the motion."""

_TAKEN_AWAY = (
    "a formula of `each` takes away what the claim is made of: give one that leaves each of its "
    "atoms"
)
"""Why a formula put in for a number of a failing part is refused if it cancels an atom of the
claim that may have no value: the claim of E would then have a value where what is asked has
none."""

_FIRST_WITH_A_VALUE = (
    "the formula of a first moment that fails is a polynomial of unknowns, so far: one that may "
    "have no value at a moment may have no first moment at its level"
)
"""Why a first moment of E's own, which its first part says comes, is of a polynomial alone."""


def _ask_a_value(atoms: Sequence[Atom], g: Polynomial) -> None:
    """The formula of a first moment that E says comes, at its first part, and then speaks of, as
    it is asked: a polynomial of unknowns alone, which has a value at every moment, and so does E's,
    as `put` leaves each of its atoms. With one that may have none,
    g >= 0 may hold from a moment on but not at it, as 1 / (x - 1) >= 0 does from x = 1 on: there
    is no first such moment, and the second part of E, and the way, would say nothing. Only a
    proof of F asks that g has a value at every moment, and F may be stated."""
    _spend(_TERM * len(g))
    _ask(
        all(atoms[atom].kind in ("unknown", "whole") for atom in _atoms_in(g)), _FIRST_WITH_A_VALUE
    )


def _check_level(asked: Statement, point: dict[int, Fraction], how: str, g: Polynomial) -> None:
    """What the formula g of a first moment that E says comes has to be at the point, the start of
    the motion from it, worked out exactly. E says that g >= 0 comes (g > 0 with `after`), and,
    as a part of its own, what is so at the first moment of g. That is the moment of the way only
    if there is one, and this is what F says, and not only how it may be proved:

    - `below`, a first moment at which g == 0: g <= 0 at the point. Otherwise g may start above
      zero and never come back to it: E's first part holds at the start, its second says nothing,
      and so does the way.
    - `leaves`, the first moment after the start at which g >= 0: g < 0 at the point, or g == 0
      and falling. Otherwise g could come back to zero at moments that close in on the start,
      there would be no first such moment, and the part of E that speaks of it would say nothing.
    """
    value = _value(asked.atoms, g, point)
    if how == "below":
        _ask(value <= 0, _ABOVE_THE_LEVEL)
        return
    if value < 0:
        return
    needed: set[int] = set()
    change = _change(asked.atoms, g, asked.rates, needed)
    _ask(
        value == 0 and _value(asked.atoms, change, point) < 0,
        "at the point, the formula of a first moment after the start is not below zero, nor zero "
        "and falling: there may be no first such moment",
    )


def _ask_the_rest(atoms: Sequence[Atom], rest: Sequence[Claim]) -> None:
    """The rest of what comes, the `when` of `never_when`: some claims, and no number that a
    motion defines, as a `when` takes none (ADR 126, 131). The same for a part of its own and for
    the first moment of a chain."""
    _ask(bool(rest), "`never_when` fails one claim of several at the moments of the rest")
    _ask(
        all(atoms[one].kind != "follow" for one in _reachable(atoms, *(of for _, of in rest))),
        "`never_when` takes no number that a motion defines in the rest of what comes, as `when` "
        "takes none",
    )


def _formulas(
    asked: Statement, atoms: list[Atom], part: Says, allowed: set[int], found: Json
) -> dict[int, Polynomial]:
    """The formula for each number that a failing part is said for each of: of what is fixed and
    of the numbers in `allowed`, in plain and whole unknowns."""
    _ask(isinstance(found, list), "each number of a failing part is given a formula")
    each: dict[int, Polynomial] = {}
    allowed = allowed | asked.fixed
    for pair in found:
        _ask(isinstance(pair, list) and len(pair) == 2, "a formula is given for an unknown")
        atom, of = pair
        _ask(type(atom) is int and atom in part.each, "a formula is given for no number of it")
        _ask(atom not in each, "a number of a failing part is given two formulas")
        formula = _polynomial(of, len(atoms))
        _ask(
            all(
                atoms[one].kind in ("unknown", "whole") and one in allowed
                for one in _atoms_in(formula)
            ),
            "a number of a failing part is a formula of what is fixed and of the numbers that "
            "the way and what is assumed say there are",
        )
        each[atom] = formula
    _ask(each.keys() == part.each, "each number of a failing part is given a formula")
    return each


def _deadline(
    asked: Statement, atoms: list[Atom], clock: int, entry: Json
) -> tuple[Polynomial, Polynomial] | None:
    """The clock and the deadline of a failing part, if it has one: made of what is fixed."""
    if "deadline" not in entry:
        return None
    due = _polynomial(entry["deadline"], len(atoms))
    _ask(
        all(atoms[one].kind in ("unknown", "whole") for one in _atoms_in(due))
        and _atoms_in(due) <= asked.fixed,
        "a deadline is made of what is fixed",
    )
    return _atom(clock), due


def _by_the_deadline(goal: list[Claim], by: tuple[Polynomial, Polynomial] | None) -> list[Claim]:
    """A goal with, last, the claim that the clock is not past the deadline, if there is one."""
    if by is None:
        return goal
    clock, due = by
    return [*goal, (">=", _add(due, clock, -1))]


def _check_shown(
    asked: Statement,
    point: dict[int, Fraction],
    shown: Statement,
    atoms: list[Atom],
    clock: int,
    other: Ending,
) -> None:
    """F is about the one motion from the point, cut as what is asked is, and goes the way E.

    Its rates are those asked and the clock's, the number 1; it is given the pin of each fixed
    unknown, and starts at the pin of each moving one and the clock at 0; what holds at every
    moment, what is fixed, and the motions that define numbers are those asked; it assumes
    nothing, of its past or from the start on (ADR 141: a past that no motion has would leave F
    about no motion), takes no premise or derivative in the start, and is not `exact`. Its one
    way is E, by its key less the name. Each bound that its proofs took is one that the point meets.
    """
    ours, theirs = _Keys(atoms), _Keys(shown.atoms)
    _spend(_TERM * (len(atoms) + len(shown.atoms)))
    rates = _moving(asked, ours) | {atoms[clock].name: ours.formula(_number(1))}
    pins = [("==", _add(_atom(atom), _number(point[atom]), -1)) for atom in sorted(asked.rates)]
    fixed = [("==", _add(_atom(atom), _number(point[atom]), -1)) for atom in sorted(asked.fixed)]
    checks = (
        (_moving(shown, theirs), rates, "it moves otherwise"),
        (
            _claims(theirs, shown.start),
            _claims(ours, [*pins, ("==", _atom(clock))]),
            "it starts elsewhere than the point, with the clock at 0",
        ),
        (_claims(theirs, shown.given), _claims(ours, fixed), "it is given more than the point"),
        (_names(shown, shown.fixed), _names(asked, asked.fixed), "other numbers never change"),
        (
            _claims(theirs, shown.throughout),
            _claims(ours, asked.throughout),
            "it is cut where something else fails",
        ),
        (_defined(shown), _defined(asked), "a motion defines other numbers"),
        (_events_key(shown, theirs), _events_key(asked, ours), "it has another event"),
    )
    for there, here, why in checks:
        _ask(there == here, f"the motion from the point is another one: {why}")
    _ask(
        not shown.assumed
        and not shown.past
        and not shown.everywhere
        and shown.in_start is None
        and not shown.exact,
        "the motion from the point assumes nothing, of its past or from the start on, takes no "
        "premise or derivatives in the start, and is not of fractions alone",
    )
    _ask(len(shown.endings) == 1, "the motion from the point goes one way, the other side")
    _spend(_TERM * (len(other.says) + len(shown.endings[0].says)))
    _ask(
        _ending_key(theirs, shown.endings[0])[1:] == _ending_key(ours, other)[1:],
        "the motion from the point goes another way than the other side of the question",
    )
    _ask(
        _bounds_among(asked, shown),
        "the motion from the point takes a bound that the point does not meet",
    )


def _bounds_among(asked: Statement, other: Statement) -> bool:
    """Whether each bound that the proofs of another statement took is a bound of what is asked,
    of an unknown that is the same there, bound and all: one that the question prints, as given,
    and that a point meets (`_point`)."""
    named = {atom.name: n for n, atom in enumerate(asked.atoms) if atom.kind == "unknown"}
    _spend(_TERM * len(other.bounds))
    return all(
        other.atoms[n].kind == "unknown"
        and other.atoms[n].name in named
        and asked.atoms[named[other.atoms[n].name]] == other.atoms[n]
        and named[other.atoms[n].name] in asked.bounds
        for n in other.bounds
    )


def _check_lasting(
    asked: Statement, point: dict[int, Fraction], lasting: Statement, clock: Atom
) -> Fraction | None:
    """H is about the motion of F from a set of states that holds the point, and keeps each claim
    of what holds at every moment as long as it lasts. Gives how long: h0, its time at the point,
    or None for ever (`_for_ever`).

    Its rates are F's, by the names of the unknowns, and its clock is F's. Each claim that lasts
    holds at the point with the clock at 0, and so does each claim given, but `h > 0` of a time
    that is for ever. What it keeps holds each claim of what holds at every moment asked: the same
    claim, or the same formula above zero for one not below it (an H claim `x >= 0` does not keep
    a cut at `x > 0`). What is fixed is fixed in what is asked, or is the time if it is for ever,
    and each claim given or at the start names only what the point gives, the clock and that
    time. Each bound that its proofs took is one that the point meets.
    """
    assert lasting.stretch is not None
    tick, until = lasting.stretch
    ours, theirs = _Keys(asked.atoms), _Keys(lasting.atoms)
    _spend(_TERM * (len(asked.atoms) + len(lasting.atoms)))
    _ask(lasting.atoms[tick] == clock, "how long it goes on is told by another clock")
    rates = {name: rate for name, rate in _moving(lasting, theirs).items() if name != clock.name}
    _ask(
        rates == _moving(asked, ours) and tick in lasting.rates,
        "how long it goes on is told of another motion",
    )
    # The motion with the event, as asked, and its level below zero at the point (ADR 144).
    _ask(
        _events_key(lasting, theirs) == _events_key(asked, ours),
        "how long it goes on is told of a motion with another event",
    )
    forever = _for_ever(asked, lasting)
    fixed = _names(asked, asked.fixed)
    if forever is not None:
        fixed.add(("unknown", lasting.atoms[forever].name))
    _ask(_names(lasting, lasting.fixed) <= fixed, "how long it goes on is told of other numbers")
    _ask(
        not lasting.everywhere and not lasting.follows,
        "how long it goes on takes no premise and no number that a motion defines",
    )
    # The values of the point, by the atoms of H.
    names = {asked.atoms[n].name: value for n, value in point.items()}
    at = {
        n: names[atom.name]
        for n, atom in enumerate(lasting.atoms)
        if atom.kind in ("unknown", "whole") and atom.name in names
    }
    at[tick] = Fraction(0)
    below = [] if lasting.must is None else [(">", _add({}, lasting.must, -1))]
    for claim in [*lasting.start[1:], *below]:
        _ask(
            _holds(lasting.atoms, claim, at),
            "the point is not among the starts of how long it goes on",
        )
    for claim in lasting.given:
        if forever is not None and claim == (">", _atom(forever)):
            continue
        _ask(
            _holds(lasting.atoms, claim, at),
            "the point does not meet what is given of how long it goes on",
        )
    kept = list(lasting.start[1:])
    _spend(_TERM * len(kept) * len(asked.throughout))
    for kind, of in asked.throughout:
        key = ours.formula(of)
        _ask(
            any(
                theirs.formula(mine) == key and (here == kind or (here, kind) == (">", ">="))
                for here, mine in kept
            ),
            "how long it goes on does not keep each claim of what holds at every moment",
        )
    _ask(
        _bounds_among(asked, lasting),
        "how long it goes on takes a bound that the point does not meet",
    )
    if forever is not None:
        return None
    time = _value(lasting.atoms, until, at)
    _ask(time > 0, "how long it goes on is not above zero at the point")
    return time


def _for_ever(asked: Statement, lasting: Statement) -> int | None:
    """The time of H, if it says that the motion goes on for ever; otherwise None.

    It does if its time is one unknown h, plain, not whole, with no bound, of a name that the
    question does not have, and not the clock; that is in exactly one claim of what is given,
    `h > 0` as written; and in no rate and no claim of the start (its box and what is so at its
    end may name it). Then what is given holds at the point for every h > 0, so for every h each
    motion from the point goes on until the clock is h, and so for ever.
    """
    assert lasting.stretch is not None
    tick, until = lasting.stretch
    found = _atoms_in(until)
    if len(found) != 1:
        return None
    (h,) = found
    atom = lasting.atoms[h]
    taken = {one.name for one in asked.atoms}
    if (
        until != _atom(h)
        or atom.kind != "unknown"
        or atom.above is not None
        or atom.below is not None
        or atom.range is not None
        or atom.name in taken
        or h == tick
    ):
        return None
    _spend(_TERM * (len(lasting.given) + len(lasting.start) + len(lasting.rates)))
    naming = [claim for claim in lasting.given if h in _reachable(lasting.atoms, claim[1])]
    if naming != [(">", _atom(h))]:
        return None
    if h in _reachable(lasting.atoms, *lasting.rates.values(), *(of for _, of in lasting.start)):
        return None
    return h


def _check_horizon(
    asked: Statement,
    point: dict[int, Fraction],
    other: Ending,
    needs: list[bool],
    horizon: Fraction | None,
) -> None:
    """Each part of E says what it says of the motion from the point, as long as H says it goes on.

    A part that needs a motion that goes on for ever (`_failing`) needs H for ever: a motion that
    ends after h0 but before its moment would meet E and the way alike. A part with a deadline D
    needs the motion to go on until the clock is D: so 0 <= D at the point, and D <= h0.
    """
    _spend(_TERM * len(other.says))
    for part, needed in zip(other.says, needs, strict=True):
        _ask(
            horizon is None or not needed,
            "the other side needs a motion that goes on for ever: show how long it goes on with a "
            "time of its own, given above zero",
        )
        if part.by is None:
            continue
        _, due = part.by
        value = _value(asked.atoms, due, point)
        _ask(value >= 0, "a deadline is below zero at the point")
        _ask(
            horizon is None or value <= horizon,
            "a deadline is after the time that the motion goes on for",
        )
