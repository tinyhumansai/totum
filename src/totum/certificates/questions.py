"""The rule `whether`: a question about numbers, and the side of it that an earlier statement shows.

A question asks whether one claim holds in every case that meets what is given. Its words are the
same whichever side is shown, so a question can be posed, and its words kept, before anyone knows
the answer. The side is a statement that is checked by its own rule, and named by its number:

- yes: a statement of `numbers` or `cases` with the same `given` and the same claim;
- no: a `there_is` with the same `given` and the other side of the claim, which is formed here,
  or a `refutes` with the same `given` and the same claim.

A question about a motion is checked by `motion_questions.py` (ADR 132).

Each atom and claim that the side is compared with the question by is charged before it is
(ADR 129), as many questions may name one large side.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence

from .atoms import _atoms_in
from .core import Json, _ask, _only
from .frees import _free
from .motion_questions import _ask_motion_question, _check_whether_it_goes
from .rules_cases import _other_side
from .statements import Statement
from .words import _side_in_words
from .work import _TERM, _spend

_YES = ("numbers", "cases")
"""The rules of a side yes: what is so in every case, and nothing more than that."""


def _ask_question(s: Statement) -> None:
    """What every question is, answered or open: one claim about numbers, with bounds it can say.

    The words print each bound of an unknown as `x > above`. A bound below, or a range, would be
    printed as if it were one above, so a question about such an unknown is refused. A question
    about a motion is asked what `_ask_motion_question` asks instead.
    """
    if s.asked is not None:
        _ask_motion_question(s)
        return
    motion = (s.rates, s.fixed, s.start, s.throughout, s.goal, s.limits)
    _ask(not any(motion), "a question is about numbers, so far, and not about a motion")
    _ask(len(s.always) == 1, "a question asks about one claim")
    _ask(bool(_atoms_in(s.always[0][1])), "a question speaks of unknowns")
    # Words must stand for one question. A root of a box prints by its name, as a free unknown
    # does, and an unknown named pi prints as the angle: either side could then be shown, in
    # another file, for the same words. Every other atom prints with a sign, a bracket, or a
    # function, which no plain name has (`_plain_name`); a whole one also has its own line.
    _ask(
        all(
            atom.kind != "box_root"
            and not (atom.kind in ("unknown", "whole") and atom.name == "pi")
            for atom in s.atoms
        ),
        "a question speaks of a root of a box or of an unknown named pi, which print as a free "
        "unknown or the angle do",
    )
    _ask(
        all(atom.below is None and atom.range is None for atom in s.atoms),
        "a question speaks of an unknown with a bound below or a range, which its words cannot "
        "say yet: give it a bound above, or say the bound with `given`",
    )


def _printed_bounds(s: Statement) -> set[int]:
    """The unknowns whose bound above the words of a question print, as `in_words` finds them."""
    said = [of for _, of in [*s.given, *s.always]]
    return {n for n in _free(s.atoms, *said) if s.atoms[n].above is not None} | s.bounds


def _check_whether(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A question about numbers, answered by the statement that it names.

    Let G be what is given, B the bounds that the words print, and C the claim. The question is
    whether every case that meets G and B meets C. At most one of these can be shown: that every
    such case meets C, or that some case meets G and B and not C. Both cannot be true. Neither may
    be, if C has an atom that may have no value (a root, one over a formula, a log); a side yes asks
    that C has a value wherever G and B hold, and a side no is a point of plain and whole unknowns,
    so for a polynomial claim in those exactly one is true.

    A side yes is a statement of `numbers` or `cases` with the same G and C, checked by its rule.
    It says that every case that meets G, and the bounds that its proofs took, meets C. Each of
    those bounds has to be among B, so it says at least as much as the answer yes.

    A side no is a point that its rule evaluated exactly: it meets G and each declared bound of the
    unknowns it gives, and it meets the other side of C, which is formed here (`_other_side`). At a
    rational point a polynomial has a value, so there C fails. Or it is a `refutes` of C itself,
    whose point makes C false. Either way it is a case that meets G and B and not C.

    The two statements have one table of atoms, up to the last atom of the question, so their
    formulas speak of the same numbers. The side is read as a premise, so the question rests on
    what the side rests on.
    """
    if s.asked is not None:
        _check_whether_it_goes(s, data, before)
        return
    _ask_question(s)
    # Each bound is taken for true, as `_check_open` takes it for a question that is open, so the
    # words are the same whether it is open, answered yes, or answered no.
    s.bounds |= {
        n for n, atom in enumerate(s.atoms) if atom.kind == "unknown" and atom.above is not None
    }
    _ask("answer" in data, "a question that is not open has an answer")
    answer = data["answer"]
    _ask(isinstance(answer, dict), "an answer is written as its fields")
    _only(answer, ("side", "statement"), "an answer has a field that is not read")
    side, number = answer.get("side"), answer.get("statement")
    _ask(side in ("yes", "no"), "an answer is yes or no")
    _ask(type(number) is int and 0 <= number < len(before), "an answer names an earlier statement")
    other = before[number]
    _ask(other.rule != "refused", "the side of the question was refused")
    # Each atom of the question, each claim given and claimed, and each term of them, compared.
    said = [*s.given, *s.always]
    _spend(_TERM * (len(s.atoms) + len(said)) + sum(len(of) for _, of in said))
    _ask(
        other.atoms[: len(s.atoms)] == s.atoms,
        "the side speaks of other numbers than the question",
    )
    _ask(other.given == s.given, "the side is given something else than the question")
    if side == "yes":
        _ask(other.rule in _YES, "a side yes is a claim about every number")
        _ask(
            other.always == s.always
            and other.matrix_rank is None
            and other.indexed is None
            and not (other.partial_words or other.given_words),
            "a side yes shows another claim",
        )
        _ask(
            other.bounds <= _printed_bounds(s),
            "a side yes takes a bound that the question does not say",
        )
    else:
        _ask(other.rule in ("there_is", "refutes"), "a side no is an exact point")
        expected = s.always if other.rule == "refutes" else [_other_side(s.always[0])]
        _ask(other.always == expected, "a side no makes another claim fail")
    s.answer = _side_in_words(other, side == "yes", bool(s.given or s.bounds))
