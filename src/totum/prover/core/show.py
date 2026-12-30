"""The words that prove and exhibit: `show`, `there_is`, `refutes`, and `whether`.

`show(claim, using=[...])` asks for a proof that a claim holds in every case, with the help that
`using` names, an exact sum of squares from `sos=` (checked by the prover all the same), or the
rates of a motion. `there_is` finds numbers that make a claim true and `refutes` numbers that
meet a theorem's own premises and break its conclusion, each with a witness that is checked
exactly. `whether` asks if a claim holds in every case, and answers it with one of the two: a
proof of the claim, or a point at which it fails. `placement.py` has what these take from other
theorems.
"""

import sys
from collections.abc import Iterator, Sequence
from fractions import Fraction
from types import CodeType
from typing import Literal, cast

from totum.certificates.questions import _SIDE_PREMISES
from totum.certificates.rules_cases import _REFUTES_PREMISES
from totum.checking.evidence import keep_shown, note_answer, stating
from totum.errors import ChemError
from totum.prover.core.arithmetic import _written_out
from totum.prover.core.bounds import _ask_template_tangents, _Bounded
from totum.prover.core.cases import _a_case, _Case, _in_bounds, _is_met
from totum.prover.core.claims import Claim, _chose, _is_totum, _not_shown, _placed_in, may_be_caught
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import _listed
from totum.prover.core.placement import Help, Usable, _builds_on_none, _help_from, _need, _put_into
from totum.prover.core.state import _Choice, _Name, _names, _now
from totum.prover.core.unknowns import (
    Unknown,
    _adds_up,
    _all_names_in,
    _alone,
    _dimension,
    _formula,
    _is_plain_zero,
    _is_unknown,
    _mentions,
    _names_in,
    _parts_of,
)
from totum.prover.motion import ABOUT_NUMBERS, Shown
from totum.prover.polynomials import ONE, Monomial, constant
from totum.prover.proofs import Proof, Sum, _Part


def show(
    claim: object,
    using: Sequence[object] = (),
    *,
    sos: Sequence[tuple[Fraction | int, Unknown]] | Literal[True] | None = None,
    rates: object = None,
    start: Sequence[object] = (),
    throughout: Sequence[object] = (),
    example: Sequence[object] = (),
) -> bool:
    """Show a claim for every case, with help for the search or an exact SOS decomposition.

    `using` holds formulas whose squares may help, and claims that are shown first:

        show(x**2 + x * y + y**2 >= 0, using=[2 * x + y, y])

    `sos` supplies positive rational weights and polynomial squares that add up to a claim:

        show(x**4 + y**4 + x**2 * y**2 >= 0, sos=[(1, x**2), (1, y**2), (1, x * y)])

    With the optional solver installed, `sos=True` searches for those squares.

    Earlier theorems can supply claims once their premises are proved. `for_each_n` needs its
    `given`, `each`, and `large` at the chosen values. `repeats` supplies claims at the initial
    state. `using` may also hold theorems that used `show`: if the theorem's givens follow from
    those here, its conclusions count as given too. `theorem.where([(x, 2 * y)])` puts other
    formulas in for the unknowns of a theorem.

    With `rates`, `using` gives the theorems of a motion in order. The claim is about the
    last moment reached, as in `joined(..., once=[claim])`.
    """
    if rates is not None:
        from totum.motions.joins import _joined

        if sos is not None or stating():
            raise ChemError("motion `show` takes neither `sos` nor `stated`")
        return _joined(
            sys._getframe(1).f_code, using, rates, (), [claim], start, throughout, (), example
        )
    if start or throughout or example:
        raise ChemError("give `rates` to use motion premises in `show`")
    if isinstance(claim, bool):
        if sos is not None:
            raise ChemError("`sos` needs a comparison of unknowns, such as x**2 >= 0")
        return claim
    if not isinstance(claim, Claim):
        raise ChemError(f"show takes a comparison of unknowns, such as x > 0, not {claim!r}")
    why = stating()
    _ask_templates_of_show(claim, shown=not why)
    if why:
        if using:
            raise ChemError("a stated claim uses nothing, as it is not shown; leave out `using`")
        if sos is not None:
            raise ChemError("a stated claim uses nothing, as it is not shown; leave out `sos`")
        keep_shown(Shown("numbers", given=tuple(_now.given), always=(claim,), open=why))
        return True
    proof = _proof_of(claim, using, sos, sys._getframe(1).f_code)
    keep_shown(Shown("numbers", given=tuple(_now.given), always=(claim,), proofs=(proof,)))
    asked_in = sys._getframe(1)
    if (
        _now.choices is not None
        and claim.of.top
        and not _now.moving
        and not _is_totum(asked_in)
        and may_be_caught(asked_in)
    ):
        # Where it fails, the program would go on in its `except`, so this picks the other way.
        said = f"'{claim}' was shown{_placed_in(asked_in)} inside a `try`, which may pick a formula"
        _chose(_Choice(claim, said))
    return True


def _ask_templates_of_show(claim: Claim, *, shown: bool) -> None:
    """Refuse a bound's template that holds what a claim of `show` does not take, kept as the
    bound was made (`bounds._what_it_holds`): first, in a statement that is shown, a first
    derivative with no tangents in it, which the checker refuses as it reads the motion."""
    for name in _all_names_in(*_parts_of(claim.of)):
        bounded = name.bound
        if isinstance(bounded, _Bounded) and bounded.pending is not None:
            if shown:
                _ask_template_tangents(bounded)
            raise ChemError(bounded.pending)


def _proof_of(
    claim: Claim,
    using: Sequence[object],
    sos: Sequence[tuple[Fraction | int, Unknown]] | Literal[True] | None,
    asked_in: CodeType,
) -> Proof:
    """A proof of a claim for every case that meets what is given, or `ChemError` if none is found.

    What `using` adds to what is given is taken away again before it returns.
    """
    before = len(_now.given)
    proof: Proof | None
    helps = [one for one in using if isinstance(one, Help)] if isinstance(using, Sequence) else []
    for one in helps:
        one.unused = ""
    try:
        if sos is not None:
            if using:
                raise ChemError("`using` and `sos` cannot be combined in one `show`")
            proof = _sos_proof(claim, sos)
        else:
            hints = _help_from(using, asked_in)
            proof = claim.proof(hints)
            if not proof:
                # What is shown without help stays as it was found. Only a claim that is refused
                # gets more, so that no proof is lost or made slower by the facts that are added.
                from totum.prover.monotone import term_by_term  # It builds on this module.

                proof = term_by_term(claim, hints)
        if not proof:
            raise _not_shown(claim)
        if _now.proved is not None:
            _now.proved.append((claim, proof))
    except ChemError as error:
        unused = next((one.unused for one in helps if one.unused), "")
        if not unused:
            raise
        raise ChemError(f"{error}{unused}") from error
    finally:
        del _now.given[before:]
    return proof


def _sos_proof(
    claim: Claim, decomposition: Sequence[tuple[Fraction | int, Unknown]] | Literal[True]
) -> Proof:
    """Check a polynomial sum of squares and put it in the ordinary proof format."""
    if claim.kind != ">=" or claim.of.below:
        raise ChemError("`sos` proves only a polynomial claim of the kind >=")
    if not _is_defined(claim.of):
        raise ChemError("the `sos` claim must have a value in every case here")
    goal = _written_out(claim.of.top)
    if decomposition is True:
        from totum.prover.sos import find_squares

        if any(not _is_unknown(name) for name in _names_in(goal)):
            raise ChemError("`sos=True` needs a polynomial in plain unknowns")

        def square_has_unit(monomial: Monomial) -> bool:
            dimension = _dimension({monomial: Fraction(1)})
            return tuple(2 * power for power in dimension) == claim.of.dimension

        squares = find_squares(goal, square_has_unit)
        if not squares:
            raise ChemError("the optional solver found no exact sum of squares for the claim")
        decomposition = [
            (weight, Unknown(polynomial, {}, _dimension(polynomial)))
            for weight, polynomial in squares
        ]
    if not decomposition:
        raise ChemError("`sos` needs at least one weighted square")
    parts: list[_Part] = []
    for part in decomposition:
        if not isinstance(part, tuple) or len(part) != 2:
            raise ChemError("each `sos` part is a (positive exact weight, polynomial) pair")
        weight, formula = part
        if isinstance(weight, bool) or not isinstance(weight, int | Fraction) or weight <= 0:
            raise ChemError("each `sos` weight has to be a positive exact number")
        if not isinstance(formula, Unknown) or formula.below:
            raise ChemError("each `sos` square has to be a polynomial in unknowns")
        if not _is_defined(formula):
            raise ChemError("each `sos` square must have a value in every case here")
        polynomial = _written_out(formula.top)
        if any(not _is_unknown(name) for name in _names_in(polynomial)):
            raise ChemError("each `sos` square has to use plain unknowns, not roots or waves")
        if tuple(2 * dimension for dimension in formula.dimension) != claim.of.dimension:
            raise ChemError("an `sos` square has a different unit from the claim")
        parts.append((Fraction(weight), (), (polynomial,)))
    if not _adds_up(goal, False, parts, []):
        raise ChemError("the supplied `sos` squares do not add up to the claim")
    return Proof(claim, tuple(_now.given), by=(Sum(goal, False, parts),))


def _witness_names_for(claims: Sequence[Claim]) -> set[int]:
    return {name.number for claim in claims for name in _names_in(claim.of.top)}


def _witness_polynomial(formula: Unknown) -> bool:
    return (
        not formula.below
        and not formula.needs
        and all(_is_unknown(name) for name in _names_in(formula.top))
    )


def _witness_terms(pairs: Sequence[object], claims: Sequence[Claim]) -> dict[int, Unknown]:
    if not all(_witness_polynomial(claim.of) for claim in claims):
        raise ChemError("a witness needs polynomial claims in ordinary or whole unknowns")
    used = _witness_names_for(claims)
    terms = {}
    for pair in _listed(pairs, "witness", "pairs"):
        if not isinstance(pair, tuple) or len(pair) != 2 or not isinstance(pair[0], Unknown):
            raise ChemError("a witness takes pairs of an unknown and a term, as in [(y, x + 1)]")
        name, term = _alone(pair[0]), _formula(pair[1])
        if name is None or name.number not in used:
            raise ChemError("a witness can only bind an unknown in the givens or claim")
        if name.number in terms:
            raise ChemError(f"the witness binds {name.text} twice")
        if term is None or not _witness_polynomial(term):
            raise ChemError("a witness term must be an exact polynomial")
        if term.dimension != name.dimension and not _is_plain_zero(term):
            raise ChemError(f"the witness term for {name.text} has another unit")
        if name.whole and (_names_in(term.top) or term.top.get(ONE, Fraction(0)).denominator != 1):
            raise ChemError("a whole unknown needs a whole constant as its witness")
        terms[name.number] = term
    if not terms:
        raise ChemError("a witness must bind at least one unknown")
    if any(_mentions(term, terms) for term in terms.values()):
        raise ChemError("a witness term cannot depend on a bound unknown")
    return terms


def _witness_bounds(name: _Name, term: Unknown) -> Iterator[Claim]:
    """What a term needs to show before it can stand for this unknown."""
    if name.above is not None:
        yield Claim(term - Unknown(constant(name.above), {}, term.dimension), ">")
    if name.below is not None:
        yield Claim(Unknown(constant(name.below), {}, term.dimension) - term, ">")
    if name.between is not None:
        low, high = name.between
        yield Claim(term - Unknown(constant(low), {}, term.dimension), ">=")
        yield Claim(Unknown(constant(high), {}, term.dimension) - term, ">=")


def _show_witness(claim: Claim, pairs: Sequence[object]) -> bool:
    givens = tuple(_now.given)
    terms = _witness_terms(pairs, (*givens, claim))
    assumptions = [one for one in givens if not _mentions(one.of, terms)]
    obligations = [_put_into(one, terms) for one in givens if _mentions(one.of, terms)]
    for number, term in terms.items():
        obligations.extend(_witness_bounds(_names[number], term))
    obligations.append(_put_into(claim, terms))
    _now.given[:] = assumptions
    try:
        proofs = tuple(_need(one, "the witness must meet it") for one in obligations)
    finally:
        _now.given[:] = givens
    keep_shown(Shown("there_is_by", givens, (claim,), proofs=proofs, witness_terms=terms))
    return True


def there_is(claim: object, *, witness: Sequence[object] | None = None) -> bool:
    """Show that a comparison holds by giving exact values or terms for unknowns.

    With no witness, search for a rational point meeting the givens and the claim. With
    `witness=[(y, x + 1)]`, show that the claim and givens involving y hold after replacing y
    by x + 1, for every x that meets its declared bounds and the remaining givens.
    """
    if not isinstance(claim, Claim):
        raise ChemError(f"there_is takes a comparison of unknowns, such as x > 0, not {claim!r}")
    if stating():
        raise ChemError("`there_is` is proved by its witness, so it cannot be inside `stated`")
    if witness is not None:
        return _show_witness(claim, witness)
    case = _point_witness((*_now.given, claim), None)
    keep_shown(Shown("there_is", tuple(_now.given), (claim,), witness_case=case))
    return True


def _point_witness(claims: Sequence[Claim], pairs: Sequence[object] | None) -> _Case:
    """Find or check an exact point where all of the comparisons hold."""
    needed = {
        name.number
        for one in claims
        for name in _all_names_in(one.of.top, *(key.base for key in one.of.below))
        if _is_unknown(name)
    }
    if pairs is None:
        case = _a_case(claims, 5000)
        if case is None or not needed <= case.keys():
            raise ChemError(f"no exact witness was found for '{claims[-1]}'")
        return {number: case[number] for number in needed}
    terms = _witness_terms(pairs, claims)
    if needed != terms.keys() or _names_in(*(one.top for one in terms.values())):
        raise ChemError("an exact point witness must give a constant for every unknown")
    case = {number: term.top.get(ONE, Fraction(0)) for number, term in terms.items()}
    if not all(_in_bounds(_names[number], value) for number, value in case.items()):
        raise ChemError("the witness is outside a declared bound")
    if not _is_met(claims, case):
        raise ChemError("the witness does not meet every given and the required comparison")
    return case


def refutes(theorem: Usable, *, witness: Sequence[object] | None = None) -> bool:
    """Refute one shown or stated numerical claim at an exact point.

    Supply exact constants as `witness=[(x, 1 / 2)]`, or let the prover search for a point.
    The point must meet the theorem's givens and make its claim false.
    """
    if not isinstance(theorem, Usable):
        raise ChemError(f"refutes takes a theorem, not {theorem!r}")
    if stating():
        raise ChemError("`refutes` is proved by its witness, so it cannot be inside `stated`")
    _builds_on_none(theorem.name, theorem.shown, "refutes")
    shown = [one for one in theorem.shown if isinstance(one, Shown) and one.always]
    if len(shown) != 1 or len(shown[0].always) != 1 or shown[0].rule not in ABOUT_NUMBERS:
        raise ChemError("refutes takes a theorem with one claim about every number")
    original = shown[0]
    if original.everywhere:
        raise ChemError(_REFUTES_PREMISES)
    goal = original.always[0]
    case = _point_witness((*original.given, goal.opposite()), witness)
    keep_shown(Shown("refutes", original.given, (goal,), witness_case=case, refuted=original))
    return True


def whether(
    claim: object,
    *,
    yes: object = False,
    no: object = None,
    using: Sequence[object] = (),
) -> bool:
    """Ask whether a claim holds in every case that meets what is given, and answer it.

    The question is printed in the same words whichever way it is answered, and so are its words
    when it is stated and open. So a question can be posed, and its words kept, before anyone knows
    the answer. The answer is one more line, the last, which says which side was shown:

        with given(x >= 1):
            return whether(x**3 - 3 * x + 3 >= 0, yes=True, using=[x - 1])

        with given(x >= 1):
            return whether(x**3 - 3 * x + 1 >= 0, no=[(x, 1)])

    `yes=True` shows the claim, as `show(claim, using=...)` does. `no=[(x, 1)]` gives an exact
    point that meets what is given and every declared bound, and at which the claim fails;
    `no=True` searches for one. Inside `stated`, `whether(claim)` poses the question and answers
    nothing. The second checker forms the other side of the claim itself.

    A question about a motion takes a function of `by` that says one `goes` (ADR 132):

        with given(1 - a >= 0):
            return whether(lambda by: goes([(x, w)], [x == a], [behind], by=by),
                           no=fails_at([(w, 1), (a, 0), (x, 0)], clock=c, fails=[...],
                                       shown_by=it_crosses, lasting=it_goes_on))

    It states what is asked with `by=None`. `yes` is how it goes, as in `yes=answers(...)`, or an
    earlier theorem that shows it; `no` is what `fails_at` makes (`totum.motions.questions`).
    """
    if callable(claim) and not isinstance(claim, Claim):
        # Imported here: the words of motions import this module.
        from totum.motions.questions import whether_it_goes

        return whether_it_goes(claim, yes, no, using, sys._getframe(1).f_code)
    if not isinstance(claim, Claim):
        raise ChemError(f"whether takes a comparison of unknowns, such as x > 0, not {claim!r}")
    if type(yes) is not bool:
        raise ChemError("`yes` takes True, to show the claim")
    if no is False:
        raise ChemError("`no` takes an exact point, as in no=[(x, 1)], or True to search for one")
    given = tuple(_now.given)
    names = [
        name
        for one in (*given, claim)
        for name in _all_names_in(one.of.top, *(key.base for key in one.of.below))
    ]
    if any(one.of._has_partial for one in (*given, claim)) or any(
        name.jet is not None for name in names
    ):
        # The second checker reads fields and partial derivatives only in `show` (ADR 105).
        raise ChemError(
            "a question is about numbers: it takes no field and no partial derivative, so far"
        )
    if not _all_names_in(claim.of.top, *(key.base for key in claim.of.below)):
        raise ChemError(f"a question speaks of unknowns, and '{claim}' is about none")
    if any(name.box_root is not None for name in names) or any(
        _is_unknown(name) and name.text == "pi" for name in names
    ):
        # Each prints as a bare name: a box root by its own name, as a free unknown does, and an
        # unknown named pi as the angle does. One question's words would then stand for two
        # questions, with other answers.
        raise ChemError(
            "a question speaks of a root of a box or of an unknown named pi, which print as a "
            "free unknown or the angle do: name the unknown otherwise, or say the root with `given`"
        )
    if any(
        _is_unknown(name) and (name.below is not None or name.between is not None) for name in names
    ):
        # The words of the checker print each bound as one above, so they could not say these.
        raise ChemError(
            "a question speaks of an unknown with a bound below or a range, which its words cannot "
            "say yet: give it a bound above, or say the bound with `given`"
        )
    why = stating()
    if why:
        if yes or no is not None or using:
            raise ChemError(
                "a question that is stated is not answered yet: leave out `yes`, `no` and `using`"
            )
        keep_shown(Shown("whether", given, (claim,), open=why))
        return True
    if yes == (no is not None):
        raise ChemError(
            "answer the question on one side: `yes=True` shows the claim, and `no=[(x, 1)]` gives "
            "a point at which it fails"
        )
    if _now.everywhere:
        # A question takes no field, so a premise would say nothing of it (ADR 150).
        raise ChemError(_SIDE_PREMISES)
    side: Shown
    if yes:
        proof = _proof_of(claim, using, None, sys._getframe(1).f_code)
        side = Shown("numbers", given, (claim,), proofs=(proof,))
        said = f"yes, '{claim}' holds in every case"
    else:
        if using:
            raise ChemError("a point shows the side no by itself; leave out `using`")
        if not all(_witness_polynomial(one.of) for one in (*given, claim)):
            raise ChemError(
                "the side no is one exact point, so the claim and what is given are polynomials "
                "in plain or whole unknowns, without roots, logs, or one over a formula"
            )
        other = claim.opposite()
        # `no` is True here, to search, or the point: `no=False` was refused above.
        # The point as it was given, which `_point_witness` reads, and refuses if it is no point.
        point_given = cast("Sequence[object] | None", None if isinstance(no, bool) else no)
        case = _point_witness((*given, other), point_given)
        side = Shown("there_is", given, (other,), witness_case=case)
        point = ", ".join(f"{_names[n].text} = {value}" for n, value in case.items())
        said = f"no, '{claim}' fails at {point}"
    keep_shown(Shown("whether", given, (claim,), parts=(side,), side="yes" if yes else "no"))
    note_answer(said)
    return True
