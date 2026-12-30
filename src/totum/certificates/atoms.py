"""What an atom is: an unknown, or a number made from earlier atoms, as the checker knows it.

`Atom` is one entry of a table of atoms: an unknown, a root, a quotient, `e` to a power, a log, an
integral, a least of finitely many, a wave, and so on. `Jet` is a field and its derivatives. These
are data and what can be said of them; reading them from JSON is `atom_reader`, and what they
mean in a proof is `formulas` and `steps`. A pass over the atoms of a formula (`_atoms_in`,
`_in_order`) is charged to the current budget before it is made, as `work._pass_work` counts it.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterator
from dataclasses import dataclass, field
from fractions import Fraction

from .core import Interval, Polynomial
from .work import _current, _pass_work, _spend


def _atoms_in(a: Polynomial) -> set[int]:
    """The atoms of a formula, each once: a pass over it, spent if a budget is open."""
    budget = _current()
    if budget is not None:
        budget.spend(_pass_work(a))
    return {atom for monomial in a for atom, _ in monomial}


def _in_order(a: Polynomial) -> Iterator[int]:
    """The atoms of a formula as it is read: term by term, and in each term as it is written. An
    atom in two terms comes twice. The pass is charged once it is begun."""
    _spend(_pass_work(a))
    for monomial in a:
        for atom, _ in monomial:
            yield atom


@dataclass(frozen=True)
class _CheckedBox:
    """The equations and bounds of a system whose Krawczyk witness passed."""

    equations: tuple[Polynomial, ...]
    bounds: tuple[Interval, ...]


@dataclass(frozen=True)
class Atom:
    """An unknown, a whole unknown, a floor, a root, one over, e to a power, a log, an integral, or
    a least.

    `of` is what it is of. A whole unknown (`whole`) is one of ..., -1, 0, 1, ...; it has no bound
    and never moves. A floor is the greatest whole number not above `of`, and has a value where
    `of` does. A `log` atom has a value only where `of` is above zero. Like a root, it is only used
    where that was shown, or where a theorem takes it for true with a value.


    A least is the least of `members`, finitely many polynomials in unknowns, at least one. In each
    state it is one of them and not above any. Nothing else is known of it, so for a proof it is a
    number like an unknown, with the facts that its `least` step adds. It has no rate.

    An integral is `of` integrated by the parameter `by` from the value `at_from[by]` to
    `at_to[by]`. Only the parameter's end values are kept. `value` is what the fundamental theorem
    makes it: its antiderivative at the end less its antiderivative at the start, with any sin(by)
    and cos(by) rebuilt at those ends. The rest is kept so that a reader can check that.

    An integral with a log, a root, or one over something in it is `between`. It has that value
    only where each of those has a value at every point between its ends, which its `integral`
    step asks a proof of. Until then it is a number of which nothing is known.
    """

    kind: str
    name: str = ""
    above: Fraction | None = None
    below: Fraction | None = None
    of: Polynomial = field(default_factory=dict)
    value: Polynomial = field(default_factory=dict)
    by: int | None = None
    antiderivative: Polynomial = field(default_factory=dict)
    rates: dict[int, Polynomial] = field(default_factory=dict)
    at_from: dict[int, Polynomial] = field(default_factory=dict)
    at_to: dict[int, Polynomial] = field(default_factory=dict)
    against: int | None = None
    """For an integral that closes an open one: the open integral that its value takes away."""
    wave: str = ""
    """For an integral of `factor * |wave|`: "sin" or "cos". Empty for an ordinary integral."""
    factor: Polynomial = field(default_factory=dict)
    opaque: bool = False
    """A window: an integral with no antiderivative, so no value. Only `window` gives it facts."""
    between: bool = False
    """An integral that has its value only by a proof for each point between its ends."""
    members: tuple[Polynomial, ...] = ()
    range: tuple[Fraction, Fraction] | None = None
    box_root: _CheckedBox | None = None
    coordinate: int = 0
    side: int = 0
    abel: bool = False
    jet: Jet | None = None
    follow: Follow | None = None
    """For a number that a motion defines (ADR 119): which definition, unknown and derivative."""
    bound: Bound | None = None
    """For the largest size of some partial derivatives (ADR 147): the template they are of, with
    `members` the formula put in for each of its slots."""


_ANALYTIC = ("atan", "erf_integral", "gamma", "gamma_prime")


_GAMMA = ("gamma", "gamma_prime")


_COMPLEX_COMPONENTS = ("gamma_re", "gamma_im")


_GAMMA_INTEGRALS = ("gamma_integral_re", "gamma_integral_im")


_COMPLEX_GAMMA = (*_COMPLEX_COMPONENTS, *_GAMMA_INTEGRALS, "gamma_axis_norm")


_BY_MEMBERS = ("least", *_COMPLEX_GAMMA, "jet", "follow", "partials")
"""The kinds of atom made of their `members`, and not of what they are `of`."""


_KINDS_READ = frozenset(
    (
        "unknown",
        "whole",
        "floor",
        "root",
        "inverse",
        "exp",
        "log",
        "pi",
        "whole_turn",
        "sin",
        "cos",
        "box_root",
        "integral",
        "open",
        *_ANALYTIC,
        *_BY_MEMBERS,
    )
)
"""Every kind of atom that `atom_reader` reads. A walk over atoms that sends the kinds it does not
name to a default refuses a kind outside these, rather than read one as what it is of (ADR 147):
so a kind added later is refused until each walk is taught it."""


_UNKNOWN_KIND = "an atom of an unknown kind"


_FUNCTION_WORDS = frozenset(
    (
        "sin",
        "cos",
        "exp",
        "log",
        "pi",
        "sqrt",
        "floor",
        "least",
        "whole_turn",
        "integral",
        "open_integral",
        "partial",
        "first_order",
        *_ANALYTIC,
        *_COMPLEX_GAMMA,
    )
)
"""The words that `_formula_in_words` and the partial rows print for an operation or function.

A field is printed as its name and its arguments, `F(x)`. If its name were one of these words, its
application would read as that operation, so a field may not have one, nor a name for a formula
(ADR 124). A test reads the strings of those functions, and of `_atom_in_words`, which prints each
atom for them, and holds this set to every word that they print before a bracket.
"""


@dataclass(frozen=True)
class Jet:
    """A field declaration and the derivative index of one of its applications. `order` is None for
    a field of every order, a smooth one (ADR 160): ask it only with `_at_least`."""

    coordinates: tuple[tuple[int, tuple[int, ...]], ...]
    dimension: tuple[int, ...]
    order: int | None
    index: tuple[int, ...]
    result_dimension: tuple[int, ...]


def _at_least(order: int | None, needed: int) -> bool:
    """Whether a field of this order has continuous partial derivatives through order `needed`.

    The one comparison of a field's order, in both checkers (ADR 160). Every rule asks the order
    only so: one more in a rate, |i| + b in a bound, |i| + K in a definition, the next jet in the
    chain rule. A field of every order (None) meets each ask; the index of each of its jets is
    capped at read as any other's is."""
    return order is None or needed <= order


def _through(order: int | None) -> str:
    """How the words say a field's order: "through order 3", or "through every order"."""
    return "through every order" if order is None else f"through order {order}"


@dataclass(frozen=True)
class Follow:
    """A number that a motion of the statement defines, at the arguments in `members` (ADR 119).

    `definition` is its place in the statement's list of definitions, and `unknown` the place of
    the unknown in that definition: the number is what the unknown is at the moment at which the
    motion from the start at the arguments ends. With `by`, it is a derivative of that number,
    with the moment moving too: an int is the first derivative in the argument at that place, and
    a tuple of counts, one for each argument, of 2 or more in all, the partial derivative that many
    times in each (ADR 149). `None` is the number itself, and nothing else is: so every reader that
    asks for the number itself by `by is None` meets no derivative of any order. `by_name` is how
    the words name the index: the argument's name, or each count with its argument's name, in the
    order of the arguments, those of 0 left out. `order` is that of its definition (ADR 149), which
    `_read_definitions` puts in with `by_name`.
    """

    definition: int
    unknown: int | None
    """None for a least or greatest over a window (`extreme`), which is no unknown at the end: so a
    reader that indexes the unknowns with it fails loudly, and none matches it to an end number."""
    by: int | tuple[int, ...] | None = None
    by_name: str = ""
    key: tuple[object, ...] = ()
    """The whole of the definition, as written (`follow_keys._key`), once it is checked. Two such
    numbers of two statements are one only if their keys, unknowns, `by` and arguments are."""
    extreme: int | None = None
    """For the least or greatest of a formula over a window of the motion (ADR 148): its place
    among the definition's `extremes`. It has no unknown and no `by`. It is neither smooth nor
    reached, so every reader that differentiates a number refuses it by name."""
    extreme_key: tuple[object, ...] = ()
    """With `extreme`, what it is as written, once it is checked: its name, whether it is a least,
    and the shape of its formula (`follow_keys._extreme_key`). Not its place, so two lists of the
    same extremes in two orders name the same numbers."""
    order: int = 1


@dataclass(frozen=True)
class Bound:
    """What the largest size of some partial derivatives is of (ADR 147): formulas of fresh slots.

    The atom with it is the largest |d^alpha T(zeta)| over each formula T of `formulas` and each
    multi-index alpha over the slots at the places `of`, with `least <= |alpha| <= most`, where
    zeta is the atom's `members`, one for each slot. `total` is that the formulas are polynomials
    in the slots and in jets at polynomials of the slots alone (`bounded_partials`), so that the
    atom has a value wherever its members have one, as a jet does.
    """

    slots: tuple[int, ...]
    of: tuple[int, ...]
    least: int
    most: int
    formulas: tuple[Polynomial, ...]
    total: bool = False


def _jet_dependencies(atom: Atom) -> set[int]:
    return {part for argument in atom.members for part in _atoms_in(argument)}


_FIELD_NAME_TAKEN = "a field has the name of an unknown or a box root"
