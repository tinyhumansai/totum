"""The steps of a proof, and `Run`, which goes through them and keeps the facts that were shown.

`Run` has every kind of step in `_STEPS`: a fact is taken from a premise, built from known facts
and squares, or shown by a rule about sums, products, `exp`, `log`, integrals, least and greatest
of finitely many, floors, whole numbers, and so on. Nearly all the work is the step `sum`, where a
sum of products of known facts and squares is the goal. `Placed` writes a proof about one
statement into another, with formulas put in for atoms. This is the largest part of what has to be
trusted, and the docstring of each step says what it shows.

**Work** (ADR 129). The primitives charge what they make; here each pass over the atoms of a
statement, each atom that a walk visits, and each look through what has a value is charged
`work._TERM` an atom before it is made, and each step `_STEP` before it is taken, whatever it makes
then. What a run has shown, and what a `Placed` puts in for the atoms of another statement, is
kept against the budget of the statement by its weight (`work._Kept`), for as long as the run or
the `Placed` lasts: so the facts of every live run are counted, also those of the run around a
proof inside `increases` or an integral, and none of a run that is done. A public method of `Run`
or `Placed` called with no budget open takes an allowance of its own (`work.bounded`).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence
from fractions import Fraction

from .atoms import (
    _ANALYTIC,
    _COMPLEX_COMPONENTS,
    _COMPLEX_GAMMA,
    _GAMMA,
    _GAMMA_INTEGRALS,
    Atom,
    _atoms_in,
    _jet_dependencies,
)
from .core import (
    _KINDS,
    _NUMBERS,
    _OPPOSITE,
    _UNIVERSAL_NUMBERS,
    Claim,
    Json,
    Polynomial,
    Refused,
    _ask,
    _read_number,
)
from .follows import _at_end, _ends, _jet, _placed_number
from .formulas import (
    _VALUED,
    _at,
    _change,
    _is_smooth,
    _unknowns,
    _vanishes,
    _wave_by_laws,
    _window_parts,
)
from .intervals import _fraction, _rational_log_bounds
from .points import _ask_inherited, _at_point, _differentiated
from .polynomials import (
    _add,
    _atom,
    _made_of,
    _number,
    _polynomial,
    _power,
    _put_atoms,
    _times,
    _weight,
    _whole_valued,
)
from .shapes import Shape, _Keys
from .statements import Definition, Premise, Statement
from .wave_integrals import _nonnegative_factor, _wave_angle_atoms
from .work import _TERM, _Kept, _spend, bounded

_STEP = _TERM
"""What each step of a proof spends before it is taken, whatever it does then (`Run.go`): about the
CPU time of the least of them, at the rate at which honest proofs spend."""


class _Facts(list[Claim]):
    """The facts of a run, in their order, each kept by its weight (`polynomials._weight`), against
    the budget current when they began, for as long as the list lasts: a run that is done, or that
    is given other facts, keeps none of them. A fact is only ever added at the end."""

    __slots__ = ("kept",)

    def __init__(self, claims: Iterable[Claim] = ()) -> None:
        """Begin with these facts."""
        super().__init__()
        self.kept = _Kept()
        self.extend(claims)

    def __del__(self) -> None:
        """Keep none of them any more: the list is gone."""
        self.kept.drop(self.kept.weight)

    def append(self, claim: Claim, /) -> None:
        """Add a fact, once its weight is kept."""
        self.kept.add(_weight(claim[1]))
        super().append(claim)

    def extend(self, claims: Iterable[Claim], /) -> None:
        """Add facts, each once its weight is kept."""
        for claim in claims:
            self.append(claim)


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


class Run:
    """One proof, gone through step by step. It keeps the facts that were shown, in their order.

    It is about numbers at one moment. `exist` holds the atoms that are known to have a value, and
    a fact can only be about those. `facts` are kept against the budget of the statement for as
    long as the run lasts, however they are set.
    """

    @bounded
    def __init__(
        self, atoms: list[Atom], statements: Sequence[Statement], moves: Iterable[int] = ()
    ) -> None:
        """Begin with nothing. `moves` are the atoms in the rates of a motion, if this is in one."""
        self.atoms, self.statements = atoms, statements
        self.moves = set(moves)
        # A pass over the atoms for those that always have a value.
        _spend(_TERM * len(atoms))
        self.exist = {n for n, atom in enumerate(atoms) if atom.kind in _VALUED}
        self._waves_follow()
        self._facts = _Facts()
        self.whole: list[Claim] = []
        """What was taken for true, and with it that all in it has a value."""
        self.taken: list[Claim] = []
        """What was taken for true once all in it was shown to have a value."""
        self.bounds: set[int] = set()
        """Unknowns whose bound was used."""
        self.induction: Statement | None = None
        """For "repeats": the statement whose proof this is, so that an earlier one can be kept."""
        self.phase = ""
        """For "repeats": "start" for a proof about the start, or "step" for one about a step."""
        self.first_kept: int | None = None
        """The first fact that an earlier induction keeps. What that one needs comes before it."""
        self.outer: list[Claim] | None = None
        """For the proof inside `increases`: the facts of the proof around it, as they were."""
        self.outer_exist: set[int] = set()
        """For the proof inside `increases`: the atoms that had a value around it."""
        self.free: int | None = None
        """For the proof inside `increases`: the unknown that runs over the interval."""
        self.increased: list[tuple[int, Polynomial, Polynomial, Polynomial]] = []
        """Each `increases` step of this proof: the unknown that runs, the ends, and the formula."""
        self.premises: Sequence[Premise] = ()
        """What the statement takes for true at every point, for `at_point` and `differentiated`."""
        self.definitions: Sequence[Definition] = ()
        """The motions of the statement that define numbers, for `ends`, `at_end` and `jet`."""

    @property
    def facts(self) -> list[Claim]:
        """What was shown, in order."""
        return self._facts

    @facts.setter
    def facts(self, claims: list[Claim]) -> None:
        # The facts before are no longer this run's, and the new ones are kept as they are added.
        before = self._facts
        before.kept.drop(before.kept.weight)
        self._facts = _Facts(claims)

    def _waves_follow(self) -> None:
        """A wave has a value wherever its angle has one, so it is there with the angle.

        This is asked again whenever an atom gets a value, as a root or an inverse that an angle
        is made of may get its value after the proof begins.
        """
        _spend(_TERM * len(self.atoms))
        waiting = [
            n
            for n, atom in enumerate(self.atoms)
            if atom.kind in ("sin", "cos", "atan", "erf_integral", "jet") and n not in self.exist
        ]
        while waiting:
            _spend(_TERM * len(waiting))
            left = []
            for n in waiting:
                one = self.atoms[n]
                parts = _jet_dependencies(one) if one.kind == "jet" else _atoms_in(one.of)
                if parts <= self.exist:
                    self.exist.add(n)
                else:
                    left.append(n)
            if len(left) == len(waiting):
                break
            waiting = left

    @bounded
    def go(self, steps: Json) -> Run:
        """Take every step, or refuse.

        Each step is spent `_STEP` before it is taken, for what every step does whatever its kind:
        it is looked up and asked of, and adds a fact. So no step is free: `pi_positive` and
        `gamma_positive` make nothing that a primitive charges, and a million of them took 4.5 s
        of CPU and spent nothing (ADR 129).
        """
        for step in steps:
            _spend(_STEP)
            word, *rest = step
            if isinstance(word, str) and word in _FOLLOWS:
                # A step about numbers that a motion defines (ADR 119): see `follows.py`.
                _FOLLOWS[word](self, step)
                continue
            act = getattr(self, f"_{word}", None)
            _ask(isinstance(word, str) and word in _STEPS and act is not None, f"unknown: {word!r}")
            assert act is not None
            act(*rest)
        return self

    @bounded
    def last(self) -> Claim:
        """What it shows."""
        _ask(bool(self.facts), "a proof has no steps")
        return self.facts[-1]

    @bounded
    def fact(self, number: Json) -> Claim:
        """One of the facts so far."""
        _ask(type(number) is int and 0 <= number < len(self.facts), "there is no such fact")
        return self.facts[number]

    @bounded
    def read(self, data: Json) -> Polynomial:
        """A formula in which everything has a value."""
        found = _polynomial(data, len(self.atoms))
        _ask(_atoms_in(found) <= self.exist, "it uses what may have no value")
        return found

    @bounded
    def same(self, a: Polynomial, b: Polynomial) -> bool:
        """Whether two formulas are the same."""
        return _vanishes(self.atoms, _add(a, b, -1))

    def _given(self, kind: Json, data: Json, whole: Json) -> None:
        """Take something for true. The rule that this proof is for has to allow it."""
        _ask(kind in _KINDS and type(whole) is bool, "a claim is of no known kind")
        claim = (kind, _polynomial(data, len(self.atoms)))
        if whole:
            self._let_exist(_atoms_in(claim[1]))
        else:
            _ask(_atoms_in(claim[1]) <= self.exist, "what is given may have no value")
        (self.whole if whole else self.taken).append(claim)
        self.facts.append(claim)

    def _let_exist(self, atoms: set[int]) -> None:
        self._let_exist_with_parts(atoms)
        self._waves_follow()

    def _let_exist_with_parts(self, atoms: set[int]) -> None:
        """These atoms have a value, and so has each that they are made of, but for what an
        integral that has its value only between its ends is made of.

        Each atom is taken in the order in which a call for the parts of each would take it, so
        `exist` grows in the same order, and the waves of a window follow once its parts have a
        value, as `_let_exist` gives them. The atoms still to take wait on a list of their own,
        not in calls: so no depth of atoms reaches Python's limit on nested calls.
        """
        # For each atom that is being taken: those of its parts that had no value when it was,
        # and whether the waves follow once they all have one.
        waiting = [(iter(atoms - self.exist), False)]
        while waiting:
            left, then_waves = waiting[-1]
            atom = next(left, None)
            if atom is None:
                waiting.pop()
                if then_waves:
                    self._waves_follow()
                continue
            _spend(_TERM)
            self.exist.add(atom)
            one = self.atoms[atom]
            if one.kind == "integral" and one.opaque:
                waiting.append((iter(set(_window_parts(one)) - self.exist), True))
            elif one.kind == "integral" and one.between:
                # It can have a value where its antiderivative at an end has none: the integral of
                # 1 / x from -2 to -1 is a number, and the log of -1 is not. So this gives no more.
                pass
            elif one.kind == "integral":
                # What it is in the state is its value, not how that value was checked.
                waiting.append((iter(_atoms_in(one.value) - self.exist), False))
            elif one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
                parts = {a for member in one.members for a in _atoms_in(member)}
                waiting.append((iter(parts - self.exist), False))
            else:
                waiting.append((iter(_atoms_in(one.of) - self.exist), False))

    def _moving(self) -> None:
        """A motion obeys its rates, so all that is in them has a value at every moment."""
        self._let_exist(self.moves)

    def _box_bound(self, atom: Json, upper: Json) -> None:
        """A coordinate lies strictly between its certified box ends."""
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such box coordinate")
        one = self.atoms[atom]
        root = one.box_root
        _ask(root is not None and type(upper) is bool, "expected a box coordinate and a side")
        assert root is not None
        low, high = root.bounds[one.coordinate]
        gap = _add(_number(high), _atom(atom), -1) if upper else _add(_atom(atom), _number(low), -1)
        self.facts.append((">", gap))

    def _box_equation(self, coordinates: Json, index: Json) -> None:
        """An equation of the certified system vanishes at its ordered coordinates."""
        _ask(isinstance(coordinates, list) and bool(coordinates), "expected box coordinates")
        _ask(
            all(type(n) is int and 0 <= n < len(self.atoms) for n in coordinates),
            "there is no such box coordinate",
        )
        root = self.atoms[coordinates[0]].box_root
        _ask(root is not None, "expected a certified box system")
        assert root is not None
        _ask(
            len(coordinates) == len(root.bounds)
            and all(
                self.atoms[atom].box_root is root and self.atoms[atom].coordinate == column
                for column, atom in enumerate(coordinates)
            ),
            "expected all coordinates from the same box in order",
        )
        _ask(type(index) is int and 0 <= index < len(root.equations), "no such box equation")
        equation = _put_atoms(
            root.equations[index], {i: _atom(n) for i, n in enumerate(coordinates)}
        )
        self.facts.append(("==", equation))

    def _above(self, atom: Json) -> None:
        """An unknown is above its bound."""
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such unknown")
        bound = self.atoms[atom].above
        _ask(bound is not None, "an unknown has no bound")
        assert bound is not None
        self.bounds.add(atom)
        self.facts.append((">", _add(_atom(atom), _number(bound), -1)))

    def _below(self, atom: Json) -> None:
        """An unknown is below its strict upper bound."""
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such unknown")
        bound = self.atoms[atom].below
        _ask(bound is not None, "an unknown has no upper bound")
        assert bound is not None
        self.bounds.add(atom)
        self.facts.append((">", _add(_number(bound), _atom(atom), -1)))

    def _between_bound(self, atom: Json, side: Json) -> None:
        """One closed end of an unknown's declared range."""
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such unknown")
        interval = self.atoms[atom].range
        _ask(
            interval is not None and type(side) is int and side in (0, 1),
            "an unknown has no such range end",
        )
        assert interval is not None
        self.bounds.add(atom)
        bound = interval[side]
        gap = (
            _add(_atom(atom), _number(bound), -1)
            if side == 0
            else _add(_number(bound), _atom(atom), -1)
        )
        self.facts.append((">=", gap))

    def _exists(self, atom: Json, why: Json) -> None:
        """The root of what is not below zero, one over what is not zero, or a log of what is above.

        A root is not below zero. For one over something, this adds that it is not zero. A log
        is only given a value by `>`, so there is no log of zero or of a number below it. It adds
        that what it is the log of is above zero.
        """
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one, (kind, shown) = self.atoms[atom], self.fact(why)
        _ask(_atoms_in(one.of) <= self.exist, "an atom is made of what may have no value")
        _ask(self.same(shown, one.of), "that is shown of another formula")
        allowed = {
            "root": (">", ">=", "=="),
            "inverse": (">", "!="),
            "log": (">",),
            **{kind: (">",) for kind in _GAMMA},
        }
        _ask(kind in allowed.get(one.kind, ()), "that does not give it a value")
        self.exist.add(atom)
        self._waves_follow()
        if one.kind in ("log", *_GAMMA):
            self.facts.append((">", one.of))
        else:
            self.facts.append((">=" if one.kind == "root" else "!=", _atom(atom)))

    def _pi_positive(self, atom: Json) -> None:
        """A semicircle of unit radius has positive arc length."""
        self._exp_atom(atom, "pi")
        self.facts.append((">", _atom(atom)))

    def _check_complex_gamma_domain(self, atom: Json, reasons: Json) -> Atom:
        """Verify convergence or the domain of a complex Gamma value."""
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one = self.atoms[atom]
        _ask(one.kind in _COMPLEX_GAMMA, "expected a complex Gamma atom")
        _ask(
            all(_atoms_in(arg) <= self.exist for arg in one.members),
            "a complex Gamma argument has no value",
        )
        if one.kind == "gamma_axis_norm":
            (y,) = one.members
            guards = [(">", _power(y, 2), "Gamma reflection needs y != 0")]
        else:
            a, *_ = one.members
            guards = [(">", a, "complex Gamma needs Re s > 0")]
            if one.kind in _GAMMA_INTEGRALS:
                _, _, r, w = one.members
                if one.side:
                    guards += [
                        ("==", r, "the boundary branch needs Re b = 0"),
                        (">", _times(_number(one.side), w), "wrong principal branch or zero b"),
                    ]
                    if not one.abel:
                        guards.append(
                            (">", _add(_number(1), a, -1), "ordinary oscillation needs Re s < 1")
                        )
                else:
                    guards.append((">", r, "the interior branch needs Re b > 0"))
        _ask(
            type(reasons) is list and len(reasons) == len(guards),
            "missing complex Gamma conditions",
        )
        for reason, (kind, expected, message) in zip(reasons, guards, strict=True):
            seen_kind, seen = self.fact(reason)
            _ask(seen_kind == kind and self.same(seen, expected), message)
        self._let_exist({atom})
        return one

    def _complex_gamma_value(self, atom: Json, reasons: Json) -> None:
        self._check_complex_gamma_domain(atom, reasons)
        self.facts.append(("==", {}))

    def _gamma_function(self, kind: str, *args: Polynomial) -> Polynomial:
        """Read the value of an elementary function or Gamma component at these arguments."""
        (arg, *_) = args
        if kind in ("atan", "sin") and not arg:
            return {}
        if (kind in ("exp", "cos") and not arg) or (
            kind == "gamma" and arg in (_number(1), _number(2))
        ):
            return _number(1)
        if kind == "log" and arg == _number(1):
            return {}
        _spend(_TERM * len(self.exist))
        for n in sorted(self.exist):
            candidate = self.atoms[n]
            if candidate.kind != kind:
                continue
            actual = candidate.members if kind in _COMPLEX_COMPONENTS else (candidate.of,)
            if all(self.same(x, y) for x, y in zip(args, actual, strict=True)):
                return _atom(n)
            if kind in ("sin", "cos") and self.same(candidate.of, _times(_number(-1), arg)):
                return _times(_number(-1 if kind == "sin" else 1), _atom(n))
        if kind in ("sin", "cos"):
            wave = _wave_by_laws(self.atoms, kind, arg, budget=10)
            _ask(_atoms_in(wave) <= self.exist, "a Gamma integral wave has no value")
            return wave
        raise Refused(f"the complex Gamma equation needs {kind} at its specified argument")

    def _gamma_components(self, a: Polynomial, y: Polynomial) -> tuple[Polynomial, Polynomial]:
        if not y:
            return self._gamma_function("gamma", a), {}
        return self._gamma_function("gamma_re", a, y), self._gamma_function("gamma_im", a, y)

    def _complex_gamma_equation(self, atom: Json, index: Json, reasons: Json) -> None:
        """Replay the Euler transform or imaginary-axis reflection with its domain proofs."""
        one = self._check_complex_gamma_domain(atom, reasons)
        _ask(type(index) is int, "expected a complex Gamma equation index")
        if one.kind == "gamma_axis_norm":
            (y,) = one.members
            if index == 0:
                real, imag = self._gamma_components(_number(1), y)
                factor, right = _power(y, 2), _add(_power(real, 2), _power(imag, 2))
            else:
                _ask(index == 1, "no such Gamma reflection equation")
                circle = self._gamma_function("pi", {})
                angle = _times(circle, y)
                forward = self._gamma_function("exp", angle)
                backward = self._gamma_function("exp", _times(_number(-1), angle))
                factor = _times(_times(_number(Fraction(1, 2)), y), _add(forward, backward, -1))
                right = circle
        else:
            _ask(
                one.kind in _GAMMA_INTEGRALS
                and (index == 0 or (index == 1 and one.kind.endswith("_re"))),
                "no such Gamma integral equation",
            )
            a, y, r, w = one.members
            if one.side:
                angle = _times(_number(Fraction(one.side, 2)), self._gamma_function("pi", {}))
            else:
                # The producer may simplify a rational or a factored divisor. Check
                # atan's argument by cross multiplication with the proved positive r.
                angle = self._gamma_integral_angle(r, w)
            radius_log = _times(
                _number(Fraction(1, 2)),
                self._gamma_function("log", _add(_power(r, 2), _power(w, 2))),
            )
            scale = self._gamma_function("exp", _add(_times(y, angle), _times(a, radius_log), -1))
            real, imag = self._gamma_components(a, y)
            if index == 1:
                _spend(_TERM * len(self.exist))
                partner = next(
                    (
                        n
                        for n in sorted(self.exist)
                        if self.atoms[n].kind == "gamma_integral_im"
                        and self.atoms[n].members == one.members
                        and self.atoms[n].side == one.side
                        and self.atoms[n].abel == one.abel
                    ),
                    None,
                )
                _ask(partner is not None, "the Gamma integral norm needs its imaginary component")
                assert partner is not None
                norm = _add(_power(_atom(atom), 2), _power(_atom(partner), 2))
                rotated = _add(_power(real, 2), _power(imag, 2))
                self.facts.append(("==", _add(norm, _times(_power(scale, 2), rotated), -1)))
                return
            phase = _times(_number(-1), _add(_times(a, angle), _times(y, radius_log)))
            c, d = self._gamma_function("cos", phase), self._gamma_function("sin", phase)
            rotated = (
                _add(_times(real, c), _times(imag, d), -1)
                if one.kind == "gamma_integral_re"
                else _add(_times(real, d), _times(imag, c))
            )
            factor, right = _number(1), _times(scale, rotated)
        self.facts.append(("==", _add(_times(_atom(atom), factor), right, -1)))

    def _gamma_integral_angle(self, real: Polynomial, imag: Polynomial) -> Polynomial:
        if not imag:
            return {}
        _spend(_TERM * len(self.exist))
        for n in sorted(self.exist):
            one = self.atoms[n]
            if one.kind == "atan" and self.same(_times(one.of, real), imag):
                return _atom(n)
        raise Refused("the Gamma integral needs atan(Im b / Re b)")

    def _gamma_positive(self, atom: Json) -> None:
        """The integrand of Gamma is positive for positive integration variables."""
        self._exp_atom(atom, "gamma")
        self.facts.append((">", _atom(atom)))

    def _gamma_prime_sign(self, atom: Json, why: Json, increasing: Json) -> None:
        """Strict convexity and Gamma(1) = Gamma(2) put the minimum between 1 and 2."""
        one = self._exp_atom(atom, "gamma_prime")
        _ask(type(increasing) is bool, "a derivative sign must have a direction")
        kind, shown = self.fact(why)
        gap = _add(one.of, _number(2), -1) if increasing else _add(_number(1), one.of, -1)
        _ask(kind in (">", ">=", "==") and self.same(shown, gap), "wrong gamma argument range")
        self.facts.append((">", _times(_number(1 if increasing else -1), _atom(atom))))

    def _exp_atom(self, atom: Json, kind: str = "exp") -> Atom:
        """An atom of this kind that has a value."""
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one = self.atoms[atom]
        _ask(one.kind == kind, f"this step is only for an atom of the kind {kind}")
        _ask(atom in self.exist, "an atom may have no value")
        return one

    def _exp(self, atom: Json) -> None:
        """e to any power has a value, if the power has one, and is above zero."""
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one = self.atoms[atom]
        _ask(one.kind == "exp", "only e to a power has this step")
        _ask(_atoms_in(one.of) <= self.exist, "an atom is made of what may have no value")
        self.exist.add(atom)
        self._waves_follow()
        self.facts.append((">", _atom(atom)))

    def _exp_zero(self, atom: Json) -> None:
        """e to the power 0 is 1."""
        one = self._exp_atom(atom)
        _ask(not one.of, "the power is not zero")
        self.facts.append(("==", _add(_atom(atom), _number(1), -1)))

    def _exp_add(self, atom: Json, left: Json, right: Json) -> None:
        """e^(a + b) is e^a times e^b."""
        one = self._exp_atom(atom)
        first, second = self._exp_atom(left), self._exp_atom(right)
        _ask(self.same(one.of, _add(first.of, second.of)), "the powers do not add up")
        both = _times(_atom(left), _atom(right))
        self.facts.append(("==", _add(_atom(atom), both, -1)))

    def _exp_log(self, atom: Json, log: Json) -> None:
        """e to the power of a log is what the log is of, which is above zero as it has a value."""
        one, other = self._exp_atom(atom), self._exp_atom(log, "log")
        _ask(self.same(one.of, _atom(log)), "e is not to the power of that log")
        self.facts.append(("==", _add(_atom(atom), other.of, -1)))

    def _log_exp(self, atom: Json, exp: Json) -> None:
        """The log of e to a power is that power."""
        one, other = self._exp_atom(atom, "log"), self._exp_atom(exp)
        _ask(self.same(one.of, _atom(exp)), "it is not the log of that e to a power")
        self.facts.append(("==", _add(_atom(atom), other.of, -1)))

    def _exp_mono(self, high: Json, low: Json, why: Json) -> None:
        """If one power is above (not below) another, so is e to it, as e^x only climbs."""
        first, second = self._exp_atom(high), self._exp_atom(low)
        kind, shown = self.fact(why)
        _ask(kind in (">", ">="), "that does not say a power is above another")
        _ask(self.same(shown, _add(first.of, second.of, -1)), "that is shown of other powers")
        self.facts.append((kind, _add(_atom(high), _atom(low), -1)))

    def _log_mono(self, high: Json, low: Json, why: Json) -> None:
        """If one number is above (not below) another, so is its log, as log only climbs."""
        first, second = self._exp_atom(high, "log"), self._exp_atom(low, "log")
        kind, shown = self.fact(why)
        _ask(kind in (">", ">="), "that does not say a number is above another")
        _ask(self.same(shown, _add(first.of, second.of, -1)), "that is shown of other numbers")
        self.facts.append((kind, _add(_atom(high), _atom(low), -1)))

    def _exp_bound(self, atom: Json) -> None:
        """e^x is not below 1 + x, for any x."""
        one = self._exp_atom(atom)
        self.facts.append((">=", _add(_add(_atom(atom), _number(1), -1), one.of, -1)))

    def _exp_strict(self, atom: Json, why: Json) -> None:
        """The gap exp(x) - 1 - x has its unique minimum at zero.

        Its derivative exp(x) - 1 is negative before zero and positive after zero.
        """
        one = self._exp_atom(atom)
        kind, shown = self.fact(why)
        _ask(
            kind == ">"
            and any(
                self.same(shown, premise)
                for premise in (one.of, _add({}, one.of, -1), _power(one.of, 2))
            ),
            "the power is not shown to differ from zero",
        )
        self.facts.append((">", _add(_add(_atom(atom), _number(1), -1), one.of, -1)))

    def _exp_quadratic(self, atom: Json, why: Json) -> None:
        """For x >= 0 every term x**n / n! after the quadratic is nonnegative."""
        one = self._exp_atom(atom)
        kind, shown = self.fact(why)
        _ask(
            kind in (">", ">=") and self.same(shown, one.of),
            "the power is not shown to be nonnegative",
        )
        linear = _add(_add(_atom(atom), _number(1), -1), one.of, -1)
        self.facts.append((">=", _add(linear, _power(one.of, 2), Fraction(-1, 2))))

    def _exp_midpoint(self, left: Json, right: Json, middle: Json) -> None:
        """The midpoint gap is (exp(left / 2) - exp(right / 2))**2."""
        first, second, midpoint = (self._exp_atom(atom) for atom in (left, right, middle))
        _ask(
            self.same(_add(first.of, second.of), _add(midpoint.of, midpoint.of)),
            "the third power is not the midpoint of the other two",
        )
        self.facts.append((">=", _add(_add(_atom(left), _atom(right)), _atom(middle), -2)))

    def _log_bound(self, atom: Json) -> None:
        """The log of x is not above x - 1. It has a value, so x is above zero."""
        one = self._exp_atom(atom, "log")
        self.facts.append((">=", _add(_add(one.of, _number(1), -1), _atom(atom), -1)))

    def _log_enclosure(self, atom: Json, side: Json, endpoint: Json) -> None:
        """Verify one rational endpoint for the log of a positive rational."""
        one = self._exp_atom(atom, "log")
        _ask(set(one.of) == {()} and one.of[()] > 0, "the log argument must be a positive rational")
        _ask(side in ("lower", "upper"), "a log endpoint is lower or upper")
        bound = _fraction(endpoint, "a log endpoint must be rational")
        low, high = _rational_log_bounds(one.of[()])
        if side == "lower":
            _ask(bound <= low, "the series does not verify this log endpoint")
            self.facts.append((">=", _add(_atom(atom), _number(bound), -1)))
        else:
            _ask(bound >= high, "the series does not verify this log endpoint")
            self.facts.append((">=", _add(_number(bound), _atom(atom), -1)))

    def _floor(self, atom: Json, side: Json) -> None:
        """The floor `f` of P is not above P, and P is below f + 1. Both need P to have a value.

        That is what the greatest whole number not above P is. `below` adds `P - f >= 0`, and
        `above` adds `f + 1 - P > 0`.
        """
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one = self.atoms[atom]
        _ask(one.kind == "floor", "only a floor has this step")
        _ask(_atoms_in(one.of) <= self.exist, "a floor is of what may have no value")
        _ask(side in ("below", "above"), "a floor is below or above what it is of")
        self.exist.add(atom)
        self._waves_follow()
        if side == "below":
            self.facts.append((">=", _add(one.of, _atom(atom), -1)))
        else:
            self.facts.append((">", _add(_add(_atom(atom), _number(1)), one.of, -1)))

    def _whole(self, data: Json, why: Json) -> None:
        """What is a whole number and above zero is not below 1.

        The formula has to have whole numbers only, and whole unknowns and floors only. Then it
        is a whole number, and no whole number lies above 0 and below 1. This adds `P - 1 >= 0`.
        """
        goal, (kind, shown) = self.read(data), self.fact(why)
        _ask(_whole_valued(self.atoms, goal), "that may not be a whole number")
        _ask(kind == ">" and self.same(shown, goal), "a whole number is shown above zero first")
        self.facts.append((">=", _add(goal, _number(1), -1)))

    def _multiple(self, small: Json, big: Json, by: Json, why_small: Json, why_big: Json) -> None:
        """A positive whole number that divides a positive one is not above it.

        `by` is the witness: a whole number k with big = small * k, as formulas. With small and
        big above zero, k is above zero, as small * k is, and k is whole, so k is not below 1.
        Then big - small = small * (k - 1) is not below zero. This adds `big - small >= 0`.
        """
        a, b, k = self.read(small), self.read(big), self.read(by)
        _ask(
            all(_whole_valued(self.atoms, one) for one in (a, b, k)),
            "a divisor, a multiple and a witness are whole numbers",
        )
        _ask(self.same(_times(a, k), b), "the witness does not make the multiple")
        (first, shown_a), (second, shown_b) = self.fact(why_small), self.fact(why_big)
        _ask(first == second == ">", "both are shown above zero first")
        _ask(self.same(shown_a, a) and self.same(shown_b, b), "another formula")
        self.facts.append((">=", _add(b, a, -1)))

    def _sum(self, kind: Json, data: Json, parts: Json) -> None:
        """The goal is a sum of parts: a number, times known facts, times squares.

        A part is not below zero if its number is above zero and its facts are `>` or `>=`. It is
        above zero if they are all `>`, and it has no squares. With a fact that is `==`, it is zero,
        whatever its number.
        """
        goal = self.read(data)
        total, above, plain = self._added(parts, None)
        _ask(self.same(total, goal), "the parts do not add up to the goal")
        _ask(
            kind == ">=" or (kind == ">" and above) or (kind == "==" and plain),
            "the parts may add up to zero, or to more than that",
        )
        self.facts.append((kind, goal))

    def _absurd(self, kind: Json, data: Json, parts: Json) -> None:
        """If the goal were not so, the parts would add up to 0 > 0. The fact -1 is that it is not.

        That it is not `N > 0` is `-N >= 0`, and the other way round.
        """
        goal = self.read(data)
        _ask(kind in _OPPOSITE, "only > and >= can be shown in this way")
        against = (_OPPOSITE[kind], _add({}, goal, -1))
        total, above, _ = self._added(parts, against)
        _ask(self.same(total, {}) and above, "the parts do not add up to 0 > 0")
        self.facts.append((kind, goal))

    def _added(self, parts: Json, against: Claim | None) -> tuple[Polynomial, bool, bool]:
        """The sum, whether it is surely above zero, and whether each part is zero."""
        total: Polynomial = {}
        above, plain = False, True
        for number, facts, squares in parts:
            _ask(isinstance(number, str), "a number is inexact")
            times = _read_number(number)
            part, kinds = _number(times), []
            for one in facts:
                kind, shown = against if one == -1 and against is not None else self.fact(one)
                _ask(kind != "!=", "what is not zero may be below it")
                kinds.append(kind)
                part = _times(part, shown)
            for one in squares:
                root = self.read(one)
                part = _times(part, _times(root, root))
            if "==" not in kinds:
                _ask(times > 0, "a part may be below zero")
                above |= not squares and all(kind == ">" for kind in kinds)
                plain = False
            total = _add(total, part)
        return total, above, plain

    def _equal(self, data: Json, one: Json, two: Json) -> None:
        """It is zero, as it is neither below zero nor above it."""
        goal, (first, above), (second, below) = self.read(data), self.fact(one), self.fact(two)
        _ask(first == second == ">=", "an equality needs two claims of the kind >=")
        _ask(self.same(above, goal) and self.same(below, _add({}, goal, -1)), "another formula")
        self.facts.append(("==", goal))

    def _nonzero(self, data: Json, of: Json, why: Json) -> None:
        """It is not zero, as it times the formula `of` is what is known not to be zero."""
        goal, (kind, shown) = self.read(data), self.fact(why)
        _ask(kind in (">", "!="), "that may be zero")
        _ask(self.same(_times(goal, self.read(of)), shown), "another formula")
        self.facts.append(("!=", goal))

    def _factors(self, data: Json, whys: Json) -> None:
        """It is not zero, as it is a product of facts that say the same of their formulas."""
        goal, total = self.read(data), _number(1)
        for why in whys:
            kind, shown = self.fact(why)
            _ask(kind in (">", "!="), "a factor may be zero")
            total = _times(total, shown)
        _ask(self.same(total, goal), "another formula")
        self.facts.append(("!=", goal))

    def _square(self, why: Json) -> None:
        """The square of what is not zero is above zero."""
        kind, shown = self.fact(why)
        _ask(kind in (">", "!="), "that may be zero")
        self.facts.append((">", _times(shown, shown)))

    def _integral(self, atom: Json, apart: Json = None, steps: Json = None) -> None:
        """A definite integral is its antiderivative at the end, less it at the start.

        The atom itself was checked when it was read: the rate of the antiderivative along the
        rates is the integrand, and its parameter changes at the rate 1. So this adds what the
        fundamental theorem says of it, and that it has a value.

        An integral that closes an open one, with unknowns that change along it, also needs a fact
        that its two ends differ. Otherwise the values of those unknowns at the ends could not be
        any two numbers, as the same point has one value.

        An integral with a log, a root, or one over something needs the order of its ends and a
        proof for each point between them, which `_integral_between` asks for.
        """
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one = self.atoms[atom]
        _ask(one.kind == "integral" and not one.opaque, "only a definite integral has this step")
        if one.between:
            self._integral_between(atom, apart, steps)
            return
        _ask(steps is None, "only an integral with a log, a root, or one over has a proof inside")
        if one.against is not None and set(one.rates) != {one.by}:
            assert one.by is not None
            _ask(
                type(apart) is int,
                "an integral by parts with a changing unknown needs the fact that its ends differ",
            )
            kind, shown = self.fact(apart)
            gap = _add(one.at_to[one.by], one.at_from[one.by], -1)
            _ask(
                kind in (">", "!=")
                and (self.same(shown, gap) or self.same(shown, _add({}, gap, -1))),
                "the ends of an integral by parts with a changing unknown are not shown to differ",
            )
        else:
            _ask(
                apart is None,
                "only a closing integral with a changing unknown needs its ends apart",
            )
        _ask(_atoms_in(one.value) <= self.exist, "the value of an integral may have no value")
        self.exist.add(atom)
        self._waves_follow()
        self.facts.append(("==", _add(_atom(atom), one.value, -1)))

    def _integral_between(self, atom: int, ordered: Json, steps: Json) -> None:
        """An integral with a log, a root, or one over something, between ends that are in order.

        `ordered` is a fact that the end is not below the start, or that the start is not below
        the end. `steps` is a proof for any one number of the parameter between the two. It begins
        with the two facts that say so, takes nothing for true, and may `import` what says nothing
        of the parameter, as the proof inside `increases` does. It has to give a value to every
        atom of the antiderivative, of the integrand, and of the rate that is worked out here.

        Why that is enough: fix every number but the parameter. At each point from the lower end
        to the upper one, each atom has a value, and what `_change` needs for a rate has one: one
        over a root, so the root is not zero, and one over what a log is of. So the antiderivative
        is differentiable at each point of the closed interval, and its derivative is the
        integrand, as was compared when the atom was read. The integrand is made of functions that
        are continuous where they have a value, so it is continuous on the interval, and its
        integral is a number. The fundamental theorem then gives the antiderivative at the upper
        end less it at the lower one. With the ends turned, both sides have the other sign.
        """
        one = self.atoms[atom]
        assert one.by is not None
        _ask(
            type(ordered) is int and isinstance(steps, list),
            "an integral with a log, a root, or one over something needs the order of its ends "
            "and a proof between them",
        )
        start, end = one.at_from[one.by], one.at_to[one.by]
        kind, shown = self.fact(ordered)
        _ask(kind in (">", ">=", "=="), "the order of the ends of an integral is not shown")
        gap = _add(end, start, -1)
        if self.same(shown, gap):
            low, high = start, end
        else:
            _ask(self.same(shown, _add({}, gap, -1)), "what is shown of the ends is another thing")
            low, high = end, start
        needed: set[int] = set()
        _change(self.atoms, one.antiderivative, one.rates, needed)
        needed |= _made_of(self.atoms, one.of, one.antiderivative)
        inside = self._between(one.by, low, high, steps)
        _ask(
            not inside.whole and not inside.taken,
            "nothing is taken for true between the ends of an integral",
        )
        _ask(
            needed <= inside.exist,
            "the integrand or the antiderivative may have no value between the ends",
        )
        self.bounds |= inside.bounds
        # The same atoms at the two ends, which the proof outside has to give a value.
        _ask(_atoms_in(one.value) <= self.exist, "the value of an integral may have no value")
        self.exist.add(atom)
        self._waves_follow()
        self.facts.append(("==", _add(_atom(atom), one.value, -1)))

    def _between(self, by: int, low: Polynomial, high: Polynomial, steps: Json) -> Run:
        """A proof for any one number of `by` from `low` to `high`, gone through.

        It is a run of its own. It begins with two facts, that `by` is not below `low` and not
        above `high`. It knows the facts of this run only through `import`, which refuses one that
        is about `by`. Whoever calls this asks that it took nothing for true.
        """
        inside = Run(self.atoms, self.statements)
        inside.outer, inside.outer_exist, inside.free = list(self.facts), set(self.exist), by
        inside.premises = self.premises
        inside._let_exist(_atoms_in(low) | _atoms_in(high))
        inside.facts = [
            (">=", _add(_atom(by), low, -1)),
            (">=", _add(high, _atom(by), -1)),
        ]
        inside.go(steps)
        return inside

    def _window(self, inner: Json, outer: Json, *orders: Json) -> None:
        """An integral of what is not below zero over a window inside another is not the larger.

        The two are integrals of the same integrand: a factor that is not below zero for any angle,
        times the sign-split wave. With the ends c, a, b, d of the outer start, inner start, inner
        end, and outer end, each order c <= a, a <= b, and b <= d is a fact shown before. The
        difference of the integrals is then the integral over [c, a] and over [b, d], and the
        integrand is not below zero. Turned the other way round, an integral has the other sign, so
        the orders are needed. Both integrals have a value, as the integrand does and the ends do.
        """
        _ask(len(orders) == 3, "the window rule needs three orders")
        for atom in (inner, outer):
            _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        small, big = self.atoms[inner], self.atoms[outer]
        _ask(small.kind == "integral" and big.kind == "integral", "a window is an integral")
        _ask(small.wave != "" and small.wave == big.wave, "the integrals are of different waves")
        _ask(small.by == big.by and small.of == big.of, "the integrals are of different integrands")
        _ask(small.factor == big.factor, "the integrals have different factors")
        _ask(
            _nonnegative_factor(self.atoms, small.factor),
            "the integrand of a window may be below zero",
        )
        assert small.by is not None
        (a,), (b,) = small.at_from.values(), small.at_to.values()
        (c,), (d,) = big.at_from.values(), big.at_to.values()
        for order, (high, low) in zip(orders, ((a, c), (b, a), (d, b)), strict=True):
            kind, shown = self.fact(order)
            _ask(kind in (">", ">=", "=="), "an order has to be at least zero")
            _ask(self.same(shown, _add(high, low, -1)), "that is not the order of these ends")
        for atom in (inner, outer):
            _ask(
                set(_window_parts(self.atoms[atom])) <= self.exist,
                "an integral here has an end that may have no value",
            )
        self.exist |= {inner, outer}
        self.facts.append((">=", _add(_atom(outer), _atom(inner), -1)))

    def _least(self, atom: Json, which: Json) -> None:
        """What a least is: not above a member, or one of them.

        With `which` below the number of members, it adds that the member is not below the least.
        With `which` the number of members, it adds that the product of the gaps, each member less
        the least, is zero. That is so as the least is one of the members, and a gap is zero. Every
        member has a value, as it is a polynomial in unknowns, and so has the least.
        """
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one = self.atoms[atom]
        _ask(one.kind == "least", "only a least has this step")
        _ask(type(which) is int and 0 <= which <= len(one.members), "it has no such member")
        for member in one.members:
            _ask(_atoms_in(member) <= self.exist, "a member of a least may have no value")
        self.exist.add(atom)
        self._waves_follow()
        gaps = [_add(member, _atom(atom), -1) for member in one.members]
        if which < len(gaps):
            self.facts.append((">=", gaps[which]))
            return
        total = _number(1)
        for gap in gaps:
            total = _times(total, gap)
        self.facts.append(("==", total))

    def _lower(self, kind: Json, data: Json, atom: Json, whys: Json) -> None:
        """The goal is the least plus a rest: each member plus the rest is so, so the least is.

        The goal is the least, and only that atom, with the number 1, and a formula without it.
        Each member of the least plus that formula has to be shown, in order, to be above zero for
        `>`, and not below it for `>=`. The least is one of its members, and has a value, so the
        least plus the formula is so too. A member shown only not below zero cannot give `>`.
        """
        goal = self.read(data)
        _ask(kind in _OPPOSITE, "only > and >= can be shown from the members of a least")
        _ask(type(atom) is int and 0 <= atom < len(self.atoms), "there is no such atom")
        one = self.atoms[atom]
        _ask(one.kind == "least", "only a least has members")
        _ask(atom in self.exist, "a least may have no value")
        rest = _add(goal, _atom(atom), -1)
        _ask(atom not in _atoms_in(rest), "the rest of the goal is made of the least")
        _ask(isinstance(whys, list) and len(whys) == len(one.members), "each member needs a fact")
        for member, why in zip(one.members, whys, strict=True):
            known, shown = self.fact(why)
            good = known == kind or (known, kind) == (">", ">=")
            _ask(good and self.same(shown, _add(member, rest)), "a member is not shown")
        self.facts.append((kind, goal))

    def _import(self, number: Json) -> None:
        """A fact of the proof around this one, if it says nothing of the unknown that runs.

        This is only in a proof for any point between two ends: the one inside `increases`, and
        the one inside the step of an integral with a log, a root, or one over something. What it
        takes was so for the numbers around it. Where only the unknown that runs is another number,
        it is still so, as it is not about that unknown, not even inside a root, below a line, or
        in the value of an integral.
        """
        outer, free = self.outer, self.free
        _ask(outer is not None and free is not None, "only the proof of an increase takes this")
        assert outer is not None and free is not None
        _ask(type(number) is int and 0 <= number < len(outer), "there is no such fact outside")
        kind, shown = outer[number]
        _ask(_atoms_in(shown) <= self.outer_exist, "a fact outside is about what has no value")
        _ask(free not in _unknowns(self.atoms, shown), "a fact outside is about the runner")
        self._let_exist(_atoms_in(shown))
        self.facts.append((kind, shown))

    def _increases(
        self,
        by: Json,
        start: Json,
        end: Json,
        of: Json,
        ordered: Json,
        steps: Json,
        strict: Json = False,
    ) -> None:
        """A polynomial does not fall as its unknown `by` runs from `start` to `end`, if its rate
        is not below zero at each point between.

        `of` is a polynomial in unknowns. The rate is worked out here: the change of `of` by `by`
        at the rate 1. The proof `steps` is for any one number between the two ends. It begins
        with two facts, that `by` is not below `start` and that it is not above `end`, and it may
        `import` facts of the proof around it that say nothing of `by`. It has to end with that
        the rate is not below zero. Then this adds that `of` at `end`, less `of` at `start`, is not
        below zero, if `ordered` is the fact that `start` is not above `end`.

        Why that is enough: fix every number but `by`. Then `of` is a polynomial in one number,
        and its derivative is the rate. For each number from `start` to `end`, the proof shows
        that the rate is not below zero there, from what is said of that number and from facts
        that do not change with `by`. A polynomial whose derivative is not below zero on an
        interval is not lower at its end than at its start (the mean value theorem). The ends do
        not change with `by`, so the interval is the same for each number, and what is added is
        not about `by`.

        Inside there is no `given`, as it could take for true what is about `by`. And `by` has no
        bound, as it has to be any number from `start` to `end`.
        """
        n = len(self.atoms)
        _ask(type(strict) is bool, "strict is neither True nor False")
        _ask(type(by) is int and 0 <= by < n, "an increase is over no such atom")
        _ask(self.atoms[by].kind == "unknown", "an increase is only over an unknown")
        _ask(self.atoms[by].above is None, "an unknown with a bound may not run")
        low, high, poly = self.read(start), self.read(end), _polynomial(of, n)
        _ask(
            by not in _unknowns(self.atoms, low, high),
            "the ends of an increase may not be about the unknown that runs",
        )
        _ask(
            _is_smooth(self.atoms, poly),
            "an increase is only of a polynomial in unknowns, waves, roots, one over a "
            "polynomial of these, e to a power, and logs",
        )
        kind, shown = self.fact(ordered)
        _ask(
            kind in ((">",) if strict else (">", ">=", "==")),
            "that the start is not above the end is not shown",
        )
        _ask(self.same(shown, _add(high, low, -1)), "what is shown of the ends is another thing")
        needed: set[int] = set()
        rate = _change(self.atoms, poly, {by: _number(1)}, needed)
        inside = self._between(by, low, high, steps)
        _ask(not inside.whole and not inside.taken, "an increase takes nothing for true inside")
        found, last = inside.last()
        _ask(
            found == (">" if strict else ">=") and inside.same(last, rate),
            "the proof inside shows another rate",
        )
        # Every atom of the polynomial, and of the rate, has a value at each point between the
        # ends, and is differentiable there: a root and one over something only where the proof
        # inside showed that it is not zero, and so that what is under a root is above zero. A log
        # has a value only by `exists` with a fact `>`, so what it is the log of is above zero at
        # each point, and e to a power has one wherever its power has.
        _ask(needed <= inside.exist, "the polynomial or its rate may have no value inside")
        self.bounds |= inside.bounds
        gap = _add(_at(self.atoms, poly, by, high), _at(self.atoms, poly, by, low), -1)
        # The same atoms at the two ends, which are not points that the proof inside spoke of.
        _ask(_atoms_in(gap) <= self.exist, "the polynomial may have no value at an end")
        self.facts.append((">" if strict else ">=", gap))
        self.increased.append((by, low, high, poly))

    def _at_point(self, premise: Json, which: Json, values: Json, whys: Json) -> None:
        """A claim of a premise at every point, at a point: see `points._at_point`."""
        self.facts.append(_at_point(self, premise, which, values, whys))

    def _differentiated(
        self, premise: Json, which: Json, axes: Json, values: Json, whys: Json
    ) -> None:
        """An equation of a premise, differentiated, at a point: see `points._differentiated`."""
        self.facts.append(_differentiated(self, premise, which, axes, values, whys))

    def _use(self, number: Json, which: Json, into: Json, given: Json, bounds: Json) -> None:
        """What another statement shows about numbers, a row member, or an initial state."""
        _ask(type(number) is int and 0 <= number < len(self.statements), "no such statement yet")
        other = self.statements[number]
        _ask(
            other.rule in (*_UNIVERSAL_NUMBERS, "each_n", "repeats"),
            "only a claim about every number or a checked row or start can be used at one moment",
        )
        claims = other.initial if other.rule == "repeats" else other.always
        _ask(type(which) is int and 0 <= which < len(claims), "it says no such thing")
        placed = Placed(self, other, into)
        needed = (
            [*other.given, *other.each, *other.large] if other.rule == "each_n" else other.given
        )
        placed.ask_for(needed, given)
        placed.ask_for_bounds(bounds)
        kind, shown = claims[which]
        put = placed.put(shown)
        # A claim there has a value wherever what it is given holds, and so has each number that a
        # motion defines in it (ADR 119): its proof there showed that.
        self.exist |= {atom for atom in _atoms_in(put) if self.atoms[atom].kind == "follow"}
        self._waves_follow()
        self.facts.append((kind, put))

    def _kept(
        self, number: Json, which: Json, at: Json, names: Json, given: Json, each: Json
    ) -> None:
        """What an earlier induction over the same steps keeps: at the start, now, or next.

        This is only in a proof for "repeats". `names` has, for each atom there, the unknown here
        that it is, or null. What changes there changes here, from the same start by the same
        step, and what is fixed there is fixed here. Then the states that the steps here go
        through are among those that the steps there go through, and all that it keeps is so in
        each of them. "now" is the state before the step, and "next" the one after it.

        The other one has to be given what it was given, and, at a step, what it takes at every
        step. Those facts have to come before the first fact that any induction keeps. Otherwise
        what it takes at a step could rest on what it keeps after that step.
        """
        here, run_is = self.induction, self.phase
        _ask(here is not None, "an earlier induction is kept only in a proof by induction")
        assert here is not None
        _ask(at in ("start", "now", "next"), "a step is at the start, now, or next")
        _ask(at == "start" or run_is == "step", "only a step has a state now and next")
        _ask(type(number) is int and 0 <= number < len(self.statements), "no such statement yet")
        other = self.statements[number]
        _ask(other.rule == "repeats", "only what holds after any number of steps can be kept")
        _ask(type(which) is int and 0 <= which < len(other.always), "it says no such thing")
        _ask(isinstance(names, list) and len(names) == len(other.atoms), "each atom needs a name")
        used = [*(of for _, of in (*other.given, *other.always, *other.throughout))]
        used += [part for first, after in other.steps.values() for part in (first, after)]
        needed = {atom for one in used for atom in _atoms_in(one)} | other.bounds
        # Each of them is asked of there and here.
        _spend(_TERM * (len(needed) + len(other.steps) + len(other.bounds)))
        for atom in needed:
            _ask(other.atoms[atom].kind == "unknown", "only steps of plain unknowns can be kept")
            to = names[atom]
            _ask(type(to) is int and 0 <= to < len(here.atoms), "an unknown there has no name")
            _ask(here.atoms[to].kind == "unknown", "an unknown there is not one here")
            if atom in other.steps:
                _ask(to in here.steps, "what changes there does not change here")
            elif atom not in other.fresh:
                _ask(to not in here.steps and to not in here.fresh, "what is fixed there changes")
        moved = [names[atom] for atom in other.steps]
        _ask(len(set(moved)) == len(moved), "two unknowns there are one here")

        def renamed(a: Polynomial) -> Polynomial:
            return _put_atoms(a, {atom: _atom(names[atom]) for atom in _atoms_in(a)})

        for atom, (first, after) in other.steps.items():
            start, step = here.steps[names[atom]]
            same = self.same(renamed(first), start) and self.same(renamed(after), step)
            _ask(same, "the steps there are not those here")
        for atom in other.bounds:
            above = other.atoms[atom].above
            _ask(here.atoms[names[atom]].above == above, "a bound there is another one here")
            self.bounds.add(names[atom])
        needs = [*other.given, *(other.throughout if at != "start" else [])]
        _ask(isinstance(given, list) and isinstance(each, list), "what is needed is not listed")
        _ask(len(given) + len(each) == len(needs), "each claim that is needed has to be shown")
        limit = len(self.facts) if self.first_kept is None else self.first_kept
        for (kind, shown), fact in zip(needs, [*given, *each], strict=True):
            _ask(type(fact) is int and fact < limit, "what is needed rests on what is kept")
            known, there = self.fact(fact)
            good = known == kind or (known, kind) in ((">", ">="), ("==", ">="), (">", "!="))
            _ask(good and self.same(renamed(shown), there), "a claim that is needed is missing")
        kind, shown = other.always[which]
        formula = renamed(shown)
        if at != "now":
            column = 0 if at == "start" else 1
            formula = _put_atoms(
                formula, {to: pair[column] for to, pair in here.steps.items()}, keep=True
            )
        _ask(_atoms_in(formula) <= self.exist, "a formula may have no value")
        if self.first_kept is None:
            self.first_kept = len(self.facts)
        self.facts.append((kind, formula))


_STEPS = {
    "given",
    "moving",
    "above",
    "below",
    "between_bound",
    "exists",
    "sum",
    "absurd",
    "equal",
    "nonzero",
    "factors",
}
_STEPS |= {"square", "integral", "least", "lower", "use", "kept", "window"}
_STEPS |= {"import", "increases", "floor", "whole", "multiple"}
_STEPS |= {"exp", "exp_zero", "exp_add", "exp_log", "log_exp", "exp_mono", "log_mono"}
_STEPS |= {"exp_bound", "exp_strict", "exp_quadratic", "exp_midpoint", "log_bound", "log_enclosure"}
_STEPS |= {"box_bound", "box_equation", "at_point", "differentiated"}
_FOLLOWS = {"ends": _ends, "at_end": _at_end, "jet": _jet}

_STEPS |= {
    "pi_positive",
    "gamma_positive",
    "gamma_prime_sign",
    "complex_gamma_value",
    "complex_gamma_equation",
}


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


Key = tuple[object, ...]
"""What a claim, an ending or a premise says, made of the shapes of its atoms and formulas
(`shapes.Shape`): so it is compared with another statement's at once, however deep they nest."""


def _atom_key(atoms: Sequence[Atom], atom: int, known: dict[int, Shape] | None = None) -> Shape:
    """What an atom is, in a form that says whether another statement has the same one (see
    `shapes._Keys`). `known` holds the key of each atom of the list that was met, so that each is
    worked out once."""
    return _Keys(atoms, known).atom(atom)


def _formula_key(
    atoms: Sequence[Atom], a: Polynomial, known: dict[int, Shape] | None = None
) -> Shape:
    """A formula in a form that says whether another statement has the same one."""
    return _Keys(atoms, known).formula(a)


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
