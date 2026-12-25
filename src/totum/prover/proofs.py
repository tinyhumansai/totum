"""The records that describe how a claim was proved.

The search in :mod:`totum.prover` builds these records. The independent checker in
:mod:`totum.certificates` checks their written form without importing this module.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from typing import TYPE_CHECKING

from totum.prover.polynomials import Polynomial

if TYPE_CHECKING:
    from totum.prover.core.arithmetic import _Below, _Key
    from totum.prover.core.claims import Claim
    from totum.prover.core.state import _Name
    from totum.prover.core.unknowns import Unknown
    from totum.prover.motion import Shown


@dataclass(frozen=True, eq=False)
class _Fact:
    """Something known: that a polynomial is above zero, or at least not below it."""

    of: Polynomial
    strict: bool
    why: _Why = None
    """Where it is from, for whoever writes the proof down. Nothing is decided by it."""


_Part = tuple[Fraction, tuple[_Fact, ...], tuple[Polynomial, ...]]
"""A number above zero, times some facts, times the squares of some polynomials."""


@dataclass(frozen=True, eq=False)
class FromClaim:
    """A fact that a claim says: its top, or its parts if `split`. `turned` is for minus that."""

    claim: Claim
    split: bool
    turned: bool = False


@dataclass(frozen=True, eq=False)
class FromName:
    """A fact that a name says of itself.

    `says` is "bound" for what it is above, "sign" for that it is not below zero, and "one" or
    "one turned" for that one over a thing, times that thing, is 1. For the least of some
    formulas it is "least" with the `index` of one of them, for that the least is not above it,
    or with their number, for that the product of the gaps is 0, and "least turned" for the other
    side of that.
    """

    name: _Name
    says: str
    index: int = 0
    """For "least" and "least turned": which member it is not above, or the number of them."""


@dataclass(frozen=True, eq=False)
class FromLaw:
    """A fact from a law of e and log, for which the checker has a step of its own.

    `says` is "exp add" for `e^(a + b) = e^a e^b`, with the names `(e^(a + b), e^a, e^b)`;
    "exp zero" for `e^0 = 1`, with `(e^0,)`; "exp log" for `e^(log x) = x`, with
    `(e^(log x), log x)`; "log exp" for `log(e^x) = x`, with `(log(e^x), e^x)`; and "exp mono" or
    "log mono" for a power or number above (or not below) another, with `(high, low)`. Each
    equality is written as two facts, and the second is "turned", for minus the first.
    "exp strict" and "exp quadratic" give bounds for one exponential. "exp midpoint" gives the
    midpoint bound for the two endpoints and their midpoint. `fact` supplies the premise for
    monotonicity and for the strict and quadratic bounds.
    """

    says: str
    names: tuple[_Name, ...]
    turned: bool = False
    fact: _Fact | None = None


@dataclass(frozen=True, eq=False)
class FromCircle:
    """The circle at a symbolic angle: its sine and cosine have squares summing to one."""

    sine: _Name
    cosine: _Name


@dataclass(frozen=True, eq=False)
class Sum:
    """The goal is the sum of these parts. With `against`, they add up to 0 > 0 instead."""

    goal: Polynomial
    strict: bool
    parts: list[_Part]
    against: _Fact | None = None


@dataclass(frozen=True, eq=False)
class ByRoot:
    """The goal is a + b, where b has a root in it.

    `larger` is one of the roots and is not below zero.
    """

    goal: Polynomial
    strict: bool
    larger: PolynomialProof
    gap: PolynomialProof


@dataclass(frozen=True, eq=False)
class ByLeast:
    """The goal is `least + rest`, for the least of some formulas."""

    goal: Polynomial
    strict: bool
    name: _Name
    rest: Polynomial
    members: tuple[PolynomialProof, ...]


PolynomialProof = Sum | ByRoot | ByLeast


@dataclass(frozen=True, eq=False)
class FromWindow:
    """The window rule: a window inside another has an integral that is not the larger."""

    inner: _Name
    outer: _Name
    premises: tuple[_Fact | None, ...]


@dataclass(frozen=True, eq=False)
class FromWhole:
    """`P - 1 >= 0` from the fact that P is above zero, where P is a whole number (ADR 39).

    P has whole numbers for its coefficients and whole unknowns for its names, so it is a whole
    number, and no whole number lies above 0 and below 1.
    """

    above: _Fact


_Why = FromClaim | FromName | FromLaw | FromCircle | FromWindow | FromWhole | Sum | None


@dataclass(frozen=True, eq=False)
class NotZero:
    """Why a polynomial is not zero: one of these, whichever is there."""

    of: Polynomial
    sign: int = 0
    by: PolynomialProof | None = None
    """Shows that `sign` times it is above zero."""
    claim: Claim | None = None
    """Says so of a multiple of it."""
    root_of: NotZero | None = None
    """It is a root, and what it is the root of is not zero."""
    factors: tuple[NotZero, ...] = ()


@dataclass(frozen=True, eq=False)
class Use:
    """A claim is what a theorem about numbers showed, put in terms of what is here."""

    shown: Shown
    which: int
    by: Mapping[int, Unknown]
    needs: tuple[Proof, ...]
    bounds: Mapping[int, Proof]


@dataclass(frozen=True, eq=False)
class Kept:
    """A claim is what an earlier induction over the same steps keeps, at one state of them."""

    shown: Shown
    which: int
    at: str
    needs: tuple[Proof, ...]


@dataclass(frozen=True, eq=False)
class AtPoint:
    """A claim of a premise that holds at every point, at one point (ADR 113).

    `at` has a formula for each point of the premise, and `where` a proof that each claim of where
    it holds is true there. With `axes`, it is an equation of the premise differentiated by those
    points first (ADR 114), which is `derived`, before the formulas are put in.
    """

    premise: object
    which: int
    axes: tuple[_Name, ...]
    at: tuple[Unknown, ...]
    where: tuple[Proof, ...]
    derived: Unknown


@dataclass(frozen=True, eq=False)
class Ended:
    """A fact of a step about numbers that a motion defines: `ends`, `at_end`, or a derivative.

    `step` is what the writer writes (`motions/follows.py`), `which` the place of this fact among
    those that it gives, and `valued` the names that have a value once it is taken (ADR 119).

    `defined` is what else has a value once this fact is taken, as the second checker gives one to
    each atom of it (`follows._put_claims`): each root and log in it, by the number of its name, and
    each divisor. `signs` shows of each divisor that is written as above zero that it is, from
    the facts of the step and what was given before it (ADR 134).

    `alike` is whether the second checker reads this fact as it is here (`witness/at_the_end.py`).
    One that is not alike is never given to a proof.
    """

    step: object
    which: int
    valued: frozenset[int]
    defined: frozenset[int | _Below] = frozenset()
    signs: Mapping[_Key, PolynomialProof] = field(default_factory=dict)
    alike: bool = True


@dataclass(frozen=True, eq=False)
class ByRates:
    """A claim is that something is not zero, and a rate of the motion divides by it."""


@dataclass(frozen=True, eq=False)
class Proof:
    """Why a claim is so, if all in `given` is."""

    claim: Claim
    given: tuple[Claim, ...]
    split: bool = False
    by: tuple[PolynomialProof, ...] | NotZero = ()
