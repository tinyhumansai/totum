"""The unknown numbers that have been named, and what a thread takes for true.

`_Name` is one number in a formula: an unknown that nobody has chosen, or the root, power, log,
wave or integral that was made from others. Every `_Name` is kept in `_names`, and a formula
holds only their positions in it. The other tables here find a name again by what it stands for,
so that one thing gets one name. `_Now` is what a thread assumes at this moment: what is given,
the choices made, and what moves. It is the context that every rule of the prover shares.

This module imports nothing else of the prover's core, and each of the others imports it.
"""

import threading
from dataclasses import dataclass
from fractions import Fraction
from types import FrameType
from typing import TYPE_CHECKING, Protocol

from totum.numbers.dimensions import Dimension
from totum.numbers.sources import MeasurementContext, Source
from totum.numbers.unit_parsing import parse_unit
from totum.prover.polynomials import Monomial, Polynomial
from totum.prover.proofs import Proof

if TYPE_CHECKING:
    from totum.prover.complex_gamma import _ComplexRule
    from totum.prover.core.claims import Claim
    from totum.prover.core.fields import Field, _Jet
    from totum.prover.core.premises import Premise
    from totum.prover.core.unknowns import Unknown
    from totum.prover.integrals.records import _Integral, _Open
    from totum.prover.motions.follows import _Applied


_PLAIN: Dimension = parse_unit("").dimension


@dataclass(frozen=True)
class _BoxRoot:
    """The checked system shared by the names of its coordinates."""

    certificate: str
    numbers: tuple[int, ...]
    equations: tuple[Polynomial, ...]
    bounds: tuple[tuple[Fraction, Fraction], ...]


@dataclass(eq=False)
class _Name:
    """A number in a formula: one that nobody has chosen, or the root of a polynomial."""

    number: int
    text: str
    dimension: Dimension
    above: Fraction | None = None
    square: Polynomial | None = None
    sure: bool = False
    """For a root: that its square is a sum of squares, so that it is there in every case."""
    squares: tuple[Polynomial, ...] = ()
    """For a root: what was squared to make what it is the root of, as far as that is known."""
    inverse: Polynomial | None = None
    """For one over a polynomial that is above zero. Only a search uses these, and no formula."""
    squared: Polynomial | None = None
    """What that polynomial is the square of, if it is only above zero for being one."""
    integral: _Integral | None = None
    """For a definite integral: its integrand, antiderivative, rates, parameter, and ends."""
    opened: _Open | None = None
    """For an open integral: the integrand, motion and ends. Its value is not worked out."""
    exp: Polynomial | None = None
    """For e to a power: the power, written in names, with one over what it is divided by."""
    log: Polynomial | None = None
    """For a natural log: what it is the log of, in the same way. It was shown above zero."""
    arg: Unknown | None = None
    """For e to a power, or a log: the formula that is its power, or that it is the log of."""
    complex_rule: _ComplexRule | None = None
    complex_partner: int | None = None
    analytic: str | None = None
    analytic_of: Polynomial | None = None
    least: tuple[Polynomial, ...] | None = None
    """For the least of some polynomials in unknowns: those polynomials, without repeats."""
    below: Fraction | None = None
    between: tuple[Fraction, Fraction] | None = None
    measured: bool = False
    sources: frozenset[Source] = frozenset()
    contexts: frozenset[MeasurementContext] = frozenset()
    box_root: _BoxRoot | None = None
    role: str = "parameter"
    description: str = ""
    index_scope: object | None = None
    """For a family value or fold: the indexed proof that assigns its meaning."""

    trig: str | None = None
    """For a wave: "sin" or "cos". The name is the exact value at a symbolic angle."""
    wave_angle: Unknown | None = None
    """For a wave: the angle whose sine or cosine this name is."""
    partner: int | None = None
    """For a wave: the number of the other one, the cosine of the same angle for a sine."""
    pi_symbol: bool = False
    """For the exact angle pi, which is a number and not the inexact `pi` quantity."""
    whole: bool = False
    """For a number that is a whole number, such as one used in a whole turn."""
    whole_turn: bool = False
    """For the angle `2 * pi * k`, with `whole_turn_of` the whole number k."""
    whole_turn_of: Polynomial | None = None
    jet: _Jet | None = None
    follow: _Applied | None = None
    """For a number that a motion defines: which one, at which arguments (ADR 119)."""
    bound: object | None = None
    """For a bound on partial derivatives (ADR 147): its template and members, a `_Bounded`."""


_names: list[_Name] = []


_roots: dict[frozenset[tuple[Monomial, Fraction]], _Name] = {}


_exps: dict[frozenset[tuple[Monomial, Fraction]], _Name] = {}


_logs: dict[frozenset[tuple[Monomial, Fraction]], _Name] = {}


_inverses: dict[frozenset[tuple[Monomial, Fraction]], _Name] = {}


_waves: dict[tuple[object, ...], tuple[_Name, _Name]] = {}
"""The sine and cosine names for a base angle and a share of it."""


_wave_angles: dict[tuple[object, ...], Unknown] = {}
"""The wave of a sum of angles, by a key that is that same sum."""


_opaque_forms: dict[tuple[object, ...], Unknown] = {}
"""An angle that is not a sum of single names, kept so that its wave can be worked out again."""


_any_waves = False
"""That a wave has been made, so that formulas have to be looked at for the circle."""


_whole_turn_names: dict[int, _Name] = {}
"""The whole turn `2 pi k` for each whole number named k, made once."""


_new_names = threading.Lock()


_new_waves = threading.Lock()


class _Now(threading.local):
    """What a thread takes for true at the moment."""

    def __init__(self) -> None:
        """Start with nothing."""
        self.given: list[Claim] = []
        self.given_case: dict[int, Fraction] | None = None
        """An assignment already checked against the active `given` block."""
        self.moving: frozenset[int] = frozenset()
        """Names that change with time, so that a bound on their start says nothing of later."""
        self.asking: list[object] = []
        """Integrals whose value is being asked for, so that the search does not ask again."""
        self.cases: _Cases | None = None
        """What follows each way through the claim that is being checked, if it may take cases."""
        self.path: list[Claim] = []
        """The sides taken so far on this way through it. They are the first of what is given."""
        self.choices: list[_Choice] | None = None
        """The comparisons whose answers made formulas, in the program or claim that runs now.
        `None` outside of one, where nothing is remembered."""
        self.watch: _Watch | None = None
        """What the claim that runs now can reach outside itself, to see whether it changes."""
        self.used: list[tuple[object, str]] = []
        """What each program that the program which runs now `use`s defines."""
        self.refused: list[tuple[int, str]] = []
        """Claims of the program that runs now which were refused for what they changed, with
        their lines. They stay refused if the program catches the error."""
        self.everywhere: list[Premise] = []
        """What is taken for true at every point, in `with everywhere(...)` blocks (ADR 113)."""
        self.running: frozenset[int] = frozenset()
        """The names that run while a proof for any one number between two ends is searched, as
        inside `increases`, with those of each such proof around it. A premise about one of them
        is not put in at a point there (`premises._about_what_runs`)."""
        self.pi_bounds = False
        """While a claim that was not shown runs for the second time: every quick search has the
        two bounds of the exact angle pi (ADR 135). A long search does not, so one that found
        nothing in the first run is not made again."""
        self.met_pi = False
        """That a search met the exact angle pi, so that a second run may show more."""
        self.not_found: set[tuple[object, ...]] | None = None
        """While a claim runs: its long searches that met pi and found nothing, by all that they
        started from. Its second run does not make them again."""
        self.instancing = False
        """That the premises are being put in at points now, so that a proof does not ask again."""
        self.proved: list[tuple[Claim, Proof]] | None = None
        """Each claim that `show` shows, with its proof, while something listens: a help that is a
        function shows what it returns where it is called, and that proof is kept for the claim."""
        self.chosen_fields: dict[int, tuple[Field, Unknown | None, frozenset[int]]] = {}
        """While `same_for_all` runs what it says, each field that it chooses, by `id`, with its
        witness (None in `stated`) and the unknowns of its list (ADR 121)."""
        self.listed_fields: dict[int, frozenset[int]] = {}
        """While a stated `same_for_all` runs what it says, each chosen field whose list holds
        fields, by `id`, with the ids of those fields (ADR 157)."""
        self.chosen_lists: dict[int, frozenset[int]] = {}
        """While `same_for_all` runs what it says, each of its numbers with the unknowns of its
        list, also in `stated` (ADR 121)."""
        self.rated: frozenset[int] = frozenset()
        """The names in the rates of the motion whose proof at a moment runs now: each has a
        value at every moment of it, as the motion obeys its rates (ADR 119)."""
        self.reading = False
        """While what another theorem shows is put in here: a number that a motion defines in it
        has a value there, which that theorem showed (ADR 119)."""
        self.formulas: dict[int, Unknown] = {}
        """While `same_for_all` runs what it says, each of its numbers with its formula, which is
        given then. A case that is tried works each number out from its formula."""
        self.held: list[Claim] = []
        """Claims that are taken for true as they are, at a moment of a motion: a number that a
        motion defines in one has a value then, as a claim that is so has every atom with a value
        (ADR 126). It counts only while the claim is given."""
        self.signs: dict[tuple[object, ...], int] | None = None
        """While a part of a definition is built under `where` (ADRs 126, 134): what each search
        for a sign, or for not being zero, answered, by all that it started from (`signs.py`).
        Only the answer is kept, never a proof, which would cite the claims of the search that
        found it. `None` everywhere else."""
        self.meets: list[Claim] = []
        """While a motion word asks for a start: what theorems in its `meets` show of numbers that
        a motion defines at exact arguments. A claim with such a number holds at an example's case
        only if one of these is that claim with the case put in (ADR 126)."""


class _Watch(Protocol):
    """What a claim can reach outside itself: see `outside.Outside`."""

    def begin(self) -> None:
        """See what the program can reach now, if that was not seen yet."""

    def include(self, more: object, name: str) -> None:
        """See what the claim reaches from now on, as it is now."""


@dataclass(frozen=True)
class _Choice:
    """A comparison whose answer picked a formula, and was found from what is given or `above`.

    `if x > 0:`, `max(x, -x)`, and the root of `1 / x^2`, which is `1 / x` where `x > 0`, choose so.
    What is given about something that moves may be true only at the start. So a word about a
    motion asks for each choice about what moves again, without that: see `_choices_hold`.
    """

    shown: Claim
    """What was shown: the comparison that was asked, or its opposite."""
    what: str
    """How it is said in a message, such as "'- h > 0' was answered no on line 9 of f.totum.py,
    which may pick a formula"."""


class _Cases(Protocol):
    """What `branches.py` gives a claim that is being checked, so that it may take cases."""

    def split(self, claim: Claim, asked_in: FrameType) -> bool:
        """The side to take of a comparison that is true in some cases and false in others."""

    def name(self, text: str, dimension: Dimension, above: Fraction | None) -> _Name:
        """An unknown made while the claim runs: the same one each time that it is run again."""


_analytics: dict[tuple[str, frozenset[tuple[Monomial, Fraction]]], _Name] = {}


_now = _Now()
