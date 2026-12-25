"""Another statement, with formulas put in for its atoms: `Placed`, and what may stand for what.

A proof builds on what another statement shows by putting a formula in for each atom there that it
needs. `Placed` checks that each formula may stand for its atom, with what a `steps.Run` has shown,
and then each claim there, with the formulas put in, is a claim here. This is part of what has to
be trusted, and the docstring of `Placed` says what may stand for what.

**Work** (ADR 129). What a `Placed` puts in for the atoms of another statement is kept against the
budget of the statement by its weight (`work._Kept`), for as long as the `Placed` lasts, and each
visit of an atom there is charged `work._TERM` before it is made. A public method of `Placed` called
with no budget open takes an allowance of its own (`work.bounded`).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from typing import TYPE_CHECKING

from .atoms import _ANALYTIC, _COMPLEX_GAMMA, Atom, _atoms_in
from .core import _NUMBERS, Claim, Json, Polynomial, _ask
from .follows import _placed_number
from .formulas import _wave_by_laws
from .points import _ask_inherited
from .polynomials import _add, _atom, _number, _power, _times, _weight, _whole_valued
from .shapes import _Keys
from .statements import Premise, Statement
from .wave_integrals import _wave_angle_atoms
from .work import _TERM, _Kept, _spend, bounded

if TYPE_CHECKING:
    from .steps import Run


class _Formulas(list[Polynomial | None]):
    """What a `Placed` puts in for each atom there, each kept by its weight while it lasts."""

    __slots__ = ("kept",)

    def __init__(self) -> None:
        """Begin with none."""
        super().__init__()
        self.kept = _Kept()

    def __del__(self) -> None:
        """Keep none of them any more: the list is gone."""
        self.kept.drop(self.kept.weight)

    def append(self, formula: Polynomial | None, /) -> None:
        """Add what an atom stands for, once its weight is kept."""
        if formula is not None:
            self.kept.add(_weight(formula))
        super().append(formula)


_FIXED_ATOMS = frozenset(("pi", "whole", "whole_turn", "sin", "cos", "box_root"))


_KIND_WORDS = {
    "box_root": "certified root coordinate",
    "pi": "angle pi",
    "whole": "whole number",
    "whole_turn": "whole turn",
    "sin": "sine",
    "cos": "cosine",
    "gamma_re": "real Gamma component",
    "gamma_im": "imaginary Gamma component",
    "gamma_axis_norm": "Gamma squared magnitude",
    "gamma_integral_re": "real Gamma integral component",
    "gamma_integral_im": "imaginary Gamma integral component",
}


_PUT_FOR = {"exp": "e to a power", "log": "a log"}


def _in_words(kind: str) -> str:
    """An atom's kind as a sentence says it."""
    return _KIND_WORDS[kind]


def _lone_atom(value: Polynomial) -> int | None:
    """The atom that a formula is exactly, with the number 1 and the power 1, or None."""
    if len(value) != 1:
        return None
    [(monomial, number)] = value.items()
    if number != 1 or len(monomial) != 1 or monomial[0][1] != 1:
        return None
    return monomial[0][0]


def _same_atom(placed: Placed, there: int, value: Polynomial) -> bool:
    """Whether a formula here is exactly the atom that the other statement has there: of one kind,
    and with one key, worked out once for each atom of either list (`Placed.keys`)."""
    here = _lone_atom(value)
    mine, theirs = placed.keys
    return (
        here is not None
        and mine.atoms[here].kind == theirs.atoms[there].kind
        and mine.atom(here) == theirs.atom(there)
    )


def _total_integral(atom: Atom) -> bool:
    """Whether the endpoint value needs no hypotheses about the integration domain."""
    return not atom.between and not atom.opaque and atom.against is None


class Placed:
    """Another statement, with formulas in for its unknowns.

    `into` has one entry for each atom there. For an unknown it is any formula that has a value. For
    a root, it is `[formula, fact]`, where the square of the formula is what that is the root of,
    and the fact says that it is not below zero. For one over something, it is a formula
    that gives 1 times that. It is null for what is not needed.

    For e to a power, or a log, the entry is exactly one atom here, with the number 1 and the
    power 1, of the same kind, and its power, or what it is the log of, is the one there with the
    formulas put in. So e to a power stands for e to the power that is put in, and a log for the
    log of what is put in, and for nothing else: not for 2 times it, nor its square, nor a plain
    unknown, nor the other kind. The entry is read with `Run.read`, so it has a value here: a log
    has one by `exists`, by being taken for true with a value, or by being in the rates of a
    motion. A total integral stands for its checked value after substitution. A domain-dependent
    integral, an open integral, a least, and a floor are refused.

    A sine, a cosine, pi, a whole number, and a whole turn are not free: each may stand only for
    the same one, and never for a formula that merely has the same kind. Nor may an angle that a
    wave is made of be replaced, as the wave would then no longer be the one that was shown. That
    holds for each atom in the angle, all the way down, such as the members of a least in it.

    A complex Gamma atom or integral is also only itself, and at the same arguments: each of its
    arguments, with the formulas put in, is the argument of the atom that stands for it.
    """

    @bounded
    def __init__(self, run: Run, other: Statement, into: Json, *, law: bool = False) -> None:
        """Check that each formula may stand for its atom."""
        self.run, self.other = run, other
        self.keys = (_Keys(run.atoms), _Keys(other.atoms))
        """What each atom here and there is (`_same_atom`), each worked out once."""
        _ask(len(into) == len(other.atoms), "each atom needs an entry")
        # A visit of each atom there, and a pass for the whole numbers that a turn counts.
        _spend(2 * _TERM * len(other.atoms))
        self.by: list[Polynomial | None] = _Formulas()
        # A whole number that a whole turn counts may stand only for itself, as the turn is fixed.
        turn_counts = {
            n for one in other.atoms if one.kind == "whole_turn" for n in _atoms_in(one.of)
        }
        for there, (atom, entry) in enumerate(zip(other.atoms, into, strict=True)):
            if entry is None:
                self.by.append(None)
                continue
            _ask(
                atom.kind not in ("open", "least")
                and (atom.kind != "integral" or _total_integral(atom)),
                "an integral or a least is not put in for another value yet",
            )
            _ask(atom.kind != "floor", "a floor is not put in for another value yet")
            if atom.follow is not None:
                _ask(not law, "a law takes no number that a motion defines, yet")
                value = _placed_number(run, other, atom, entry, self.put)
            elif atom.jet is not None and other.rule not in _NUMBERS:
                value = run.read(entry)
                self._ask_same_jet(atom, value)
            elif law and atom.kind in (*_COMPLEX_GAMMA, "sin", "cos"):
                value = run.read(entry)
                if atom.kind in _COMPLEX_GAMMA:
                    self._ask_complex_gamma_arguments(atom, value)
                else:
                    angle = self.put(atom.of)
                    lone = _lone_atom(value)
                    direct = (
                        lone is not None
                        and run.atoms[lone].kind == atom.kind
                        and run.same(run.atoms[lone].of, angle)
                    )
                    _ask(
                        direct
                        or run.same(value, _wave_by_laws(run.atoms, atom.kind, angle, budget=10)),
                        "it is a wave at another angle",
                    )
            elif atom.kind in (*_FIXED_ATOMS, *_COMPLEX_GAMMA) and not (
                atom.kind == "whole" and there not in turn_counts
            ):
                value = run.read(entry)
                _ask(
                    _same_atom(self, there, value),
                    f"a {_in_words(atom.kind)} may stand only for itself",
                )
                if atom.kind in _COMPLEX_GAMMA:
                    self._ask_complex_gamma_arguments(atom, value)
            elif atom.kind == "whole":
                value = run.read(entry)
                _ask(_whole_valued(run.atoms, value), "a whole number is only for a whole number")
            elif atom.kind == "integral":
                value = run.read(entry)
                _ask(
                    run.same(value, self.put(atom.value)),
                    "an integral must stand for its checked endpoint value",
                )
            elif atom.kind in ("exp", "log"):
                # It stands for e to a power, or a log, of what it is of here, and for nothing
                # else: not 2 times it, nor its square, nor a plain unknown, nor the other kind.
                value = run.read(entry)
                lone = _lone_atom(value)
                argument = self.put(atom.of)
                if law and (
                    (atom.kind == "exp" and not argument and value == _number(1))
                    or (atom.kind == "log" and argument == _number(1) and not value)
                ):
                    self.by.append(value)
                    continue
                _ask(
                    lone is not None and run.atoms[lone].kind == atom.kind,
                    f"{_PUT_FOR[atom.kind]} may stand only for {_PUT_FOR[atom.kind]}, by itself",
                )
                assert lone is not None
                _ask(
                    run.same(run.atoms[lone].of, argument),
                    "it is e to another power" if atom.kind == "exp" else "it is another log",
                )
            elif atom.kind in _ANALYTIC:
                value = run.read(entry)
                argument = self.put(atom.of)
                lone = _lone_atom(value)
                folded = (atom.kind in ("atan", "erf_integral") and not argument and not value) or (
                    atom.kind == "gamma"
                    and argument in (_number(1), _number(2))
                    and value == _number(1)
                )
                _ask(
                    folded
                    or (
                        lone is not None
                        and run.atoms[lone].kind == atom.kind
                        and run.same(run.atoms[lone].of, argument)
                    ),
                    "it is another function value",
                )
            elif atom.kind == "root":
                value, why = run.read(entry[0]), run.fact(entry[1])
                _ask(why[0] in (">", ">=") and run.same(why[1], value), "a root may be below zero")
                _ask(run.same(_times(value, value), self.put(atom.of)), "it is another root")
            else:
                value = run.read(entry)
                if atom.kind == "inverse":
                    one = _times(value, self.put(atom.of))
                    _ask(run.same(one, _number(1)), "it is one over something else")
            self.by.append(value)
        for angle_atom in () if law else _wave_angle_atoms(other.atoms):
            angle_value = self.by[angle_atom]
            if angle_value is not None:
                _ask(
                    _same_atom(self, angle_atom, angle_value),
                    "an angle of a wave may stand only for itself",
                )

    def _ask_same_jet(self, atom: Atom, value: Polynomial) -> None:
        """In a motion, a field's jet stands only for the same jet, at the arguments put in.

        A statement about a motion speaks of one function, the field, at every point that the
        motion goes through. Its proofs lean on the chain rule from one moment to the next, so the
        jet at the state is not any number: put another formula in for it, and the motion that
        the statement spoke of is not this one. An event that makes x of x + 1 makes F(x) of
        F(x + 1), and nothing else. A claim about numbers says nothing of other points, and its
        jets may stand for any formula, as its proof holds for every value of each.
        """
        lone = _lone_atom(value)
        here = None if lone is None else self.run.atoms[lone]
        _ask(
            here is not None and here.jet is not None,
            "a field in a motion may stand only for the same field",
        )
        assert here is not None and here.jet is not None and atom.jet is not None
        mine, there = here.jet, atom.jet
        _ask(
            here.name == atom.name
            and (mine.dimension, mine.order, mine.index)
            == (there.dimension, there.order, there.index)
            and [unit for _, unit in mine.coordinates] == [unit for _, unit in there.coordinates],
            "a field in a motion may stand only for the same field",
        )
        _ask(
            len(here.members) == len(atom.members)
            and all(
                self.run.same(mine_at, self.put(there_at))
                for mine_at, there_at in zip(here.members, atom.members, strict=True)
            ),
            "a field in a motion is put in at other arguments",
        )

    def _ask_complex_gamma_arguments(self, atom: Atom, value: Polynomial) -> None:
        """A complex Gamma atom stands for the one at its arguments with the formulas put in.

        The key of an atom names the unknowns in its arguments, but not what those unknowns are
        put for, so it cannot say this. Without it, a claim about Gamma at `y` would stand for a
        claim about Gamma at `y` where `y` is 1.
        """
        lone = _lone_atom(value)
        _ask(lone is not None, "it is another complex Gamma atom")
        assert lone is not None
        here = self.run.atoms[lone]
        _ask(
            here.kind == atom.kind and here.side == atom.side and here.abel == atom.abel,
            "it is another complex Gamma atom",
        )
        _ask(
            len(here.members) == len(atom.members)
            and all(
                self.run.same(mine, self.put(there))
                for mine, there in zip(here.members, atom.members, strict=True)
            ),
            "it is a complex Gamma atom at other arguments",
        )

    @bounded
    def put(self, formula: Polynomial) -> Polynomial:
        """A formula from there, in terms of what is here."""
        total: Polynomial = {}
        for monomial, number in formula.items():
            part = _number(number)
            for atom, power in monomial:
                value = self.by[atom] if atom < len(self.by) else None
                _ask(value is not None, "nothing is said of an atom that is needed")
                assert value is not None
                part = _times(part, _power(value, power))
            total = _add(total, part)
        return total

    @bounded
    def ask_for(self, claims: Sequence[Claim], facts: Json, run: Run | None = None) -> None:
        """Each of these claims has to be a fact here."""
        _ask(len(claims) == len(facts), "each claim that is needed has to be shown")
        for (kind, shown), number in zip(claims, facts, strict=True):
            known, here = (run or self.run).fact(number)
            good = known == kind or (known, kind) in ((">", ">="), ("==", ">="), (">", "!="))
            _ask(good and self.run.same(self.put(shown), here), "a claim that is needed is missing")

    @bounded
    def ask_for_premises(self, here: Sequence[Premise]) -> None:
        """Each premise at every point there is one here, with the formulas put in."""
        _ask_inherited(self.other.everywhere, here, self.put, self.run.same)

    @bounded
    def ask_for_bounds(self, facts: Json) -> None:
        """For each unknown whose bound was used there, its formula has to be above that here."""
        shown = dict(facts)
        for atom in self.other.bounds:
            bound = self.other.atoms[atom].above
            assert bound is not None
            _ask(atom in shown, "a bound was used there, and is not shown here")
            over = _add(_atom(atom), _number(bound), -1)
            self.ask_for([(">", over)], [shown[atom]])
