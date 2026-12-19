"""The vocabulary of the language: what a `*.totum.py` program is written with.

Chemistry is built from variables. `H - O - H` draws atoms with bonds, and `H * 2 + O` only
counts them. `molecule(...)` makes a substance of either, and substances combine into mixtures
and reactions with `+` and `>>`. Where a substance is expected, atoms will do, so
`mass(H * 2 + O)` works.
"""

import dis
import sys
from bisect import bisect_right
from collections.abc import Callable, Iterable, Mapping, Sequence
from copy import deepcopy
from dataclasses import dataclass, field
from fractions import Fraction
from inspect import CO_ASYNC_GENERATOR, CO_COROUTINE, CO_GENERATOR, signature
from itertools import accumulate
from random import Random
from types import CodeType, FunctionType, MappingProxyType
from typing import Any, overload

from totum.bonding import Fragment
from totum.branches import every_path, reached_by
from totum.certificates import Refused, _check_gene_reaction
from totum.chemistry import Mixture, Reaction, Species, Structure, differences
from totum.discovery import kept as kept
from totum.discovery import reasons as reasons
from totum.discovery import rising as rising
from totum.errors import ChemError, TheoremError
from totum.evidence import (
    Evidence,
    assume,
    begin_stating,
    body_of,
    declarations_here,
    end_stating,
    gather,
    keep_shown,
    leave_out,
    note,
    shown_here,
    stating,
    use_theorem,
)
from totum.fitting import fit as fit
from totum.flows import _check_motion_example
from totum.flows import encloses as encloses
from totum.flows import enclosure as enclosure
from totum.functions import atan as atan
from totum.functions import cosh as cosh
from totum.functions import erf as erf
from totum.functions import fresnel as fresnel
from totum.functions import gamma as gamma
from totum.functions import gamma_median as gamma_median
from totum.functions import lower_gamma as lower_gamma
from totum.functions import sinh as sinh
from totum.functions import tan as tan
from totum.functions import tanh as tanh
from totum.genotypes import read_genotypes as read_genotypes
from totum.graphs import match, without_marks
from totum.intervals import along_segment as along_segment
from totum.intervals import increases as increases
from totum.intervals import mean_value as mean_value
from totum.intervals import taylor_bound as taylor_bound
from totum.joins import comes_back as comes_back
from totum.law_derivations import LawDeclaration, declare
from totum.linear_programs import infeasible as infeasible
from totum.linear_programs import optimum as optimum
from totum.markov import finite_state_projection_certificate as finite_state_projection_certificate
from totum.markov import two_state_relaxation as two_state_relaxation
from totum.methods import answers as answers
from totum.methods import asks as asks
from totum.methods import ending as ending
from totum.methods import goes_by as goes_by
from totum.methods import goes_on as goes_on
from totum.methods import says as says
from totum.methods import tells as tells
from totum.networks import Exchange
from totum.networks import at_most as at_most
from totum.networks import blocked as blocked
from totum.networks import cannot_make as cannot_make
from totum.networks import check_balance as check_balance
from totum.networks import consistent as consistent
from totum.networks import coupled as coupled
from totum.networks import exchange as exchange
from totum.networks import medium as medium
from totum.networks import network as network
from totum.networks import no_atp_cycle as no_atp_cycle
from totum.networks import weakly_producible as weakly_producible
from totum.prover import (
    Claim,
    Guard,
    Unknown,
    Usable,
    _as_claims,
    _case_for_example,
    _instance_counterexample,
    _mentions,
    _unknown_evidence,
)
from totum.prover import Motion as Motion
from totum.prover import greatest as greatest
from totum.prover import integral as integral
from totum.prover import integral_substitution as integral_substitution
from totum.prover import least as least
from totum.prover import motion as motion
from totum.prover import show as show
from totum.prover_motion import Shown
from totum.prover_proofs import Proof
from totum.roots import root_between as root_between
from totum.sequences import dna as dna
from totum.sequences import protein as protein
from totum.sequences import read_fasta as read_fasta
from totum.sequences import read_gene_set as read_gene_set
from totum.sequences import rna as rna
from totum.series import counted_geometric_sum as counted_geometric_sum
from totum.series import geometric_sum as geometric_sum
from totum.series import power_series_tail as power_series_tail
from totum.solver import solve
from totum.states import check_state_certificate as check_state_certificate
from totum.states import finite_states as finite_states
from totum.sums import indexed as indexed
from totum.sums import product_prefix as product_prefix
from totum.sums import sum_prefix as sum_prefix
from totum.tables import Column as Column
from totum.tables import Table as Table
from totum.tables import read_csv_table as read_csv_table
from totum.tables import read_nist_levels as read_nist_levels
from totum.units import (
    LogReading as LogReading,
)
from totum.units import Quantity, agrees, as_quantity
from totum.units import (
    TemperaturePoint as TemperaturePoint,
)
from totum.units import (
    celsius as celsius,
)
from totum.units import (
    decibels as decibels,
)
from totum.units import (
    ph as ph,
)
from totum.vectors import rank_certificate as rank_certificate

Atoms = Structure | Fragment
"""Atoms that are not a substance yet: a formula, or a drawing with bonds."""

Matter = Atoms | Species | Mixture
"""Anything made of atoms. Atoms that are not a substance yet count as one molecule."""


def _not_text(value: object, example: str) -> ChemError:
    return ChemError(f"cannot use {value!r} here; build it from variables, such as {example}")


def molecule(atoms: Atoms) -> Species:
    """Make a neutral substance, such as `molecule(H - O - H)`.

    `molecule(H * 2 + O)` gives only its formula, which is enough to balance and weigh it.
    """
    if isinstance(atoms, Structure):
        return Species(atoms)
    if not isinstance(atoms, Fragment):
        raise _not_text(atoms, "molecule(H - O - H) or molecule(H * 2 + O)")
    result = Species.drawn(atoms.graph())
    if result.charge:
        raise ChemError(f"the charges in {atoms} add up to {result.charge:+}; use ion(...) for it")
    return result


def ion(atoms: Atoms, charge: int | None = None) -> Species:
    """Make a charged substance, such as `ion(S + O * 4, -2)` or `ion(O(H, charge=-1))`.

    A drawing says which atoms are charged, so the charge need not be given again.
    """
    if (
        not isinstance(atoms, Atoms)
        or not isinstance(charge, int | None)
        or isinstance(charge, bool)
    ):
        raise _not_text((atoms, charge), "ion(S + O * 4, -2)")
    if isinstance(atoms, Structure):
        if charge is None:
            raise ChemError(f"say which charge {atoms} has, such as ion({atoms}, -1)")
        result = Species(atoms, charge)
    else:
        result = Species.drawn(atoms.graph())
        if charge is not None and charge != result.charge:
            raise ChemError(
                f"the charges drawn in {atoms} add up to {result.charge}, not {charge}; "
                "put charge= on the atoms that have one"
            )
    if result.charge == 0:
        raise ChemError(f"an ion has a charge; use molecule(...) for neutral {atoms}")
    return result


def _species(value: Atoms | Species) -> Species:
    if isinstance(value, Fragment):
        return Species.drawn(value.graph())
    return value if isinstance(value, Species) else molecule(value)


def formula(value: Atoms | Species) -> Species:
    """What a substance is made of, without its bonds, so that isomers are equal.

    `formula(molecule(H - O - H))` is `H2O` with no bonds, so isomers compare equal.
    It takes atoms, a drawing, or a species, and raises `ChemError` for anything else.
    """
    found = _species(value)
    return Species(found.structure, found.charge)


def same_bonds(a: Fragment | Species, b: Fragment | Species) -> bool:
    """Whether two drawings join the same atoms, whichever way round those are.

    Mirror images have the same bonds, and so do cis and trans forms.
    """
    graphs = [_species(value).graph for value in (a, b)]
    if any(graph is None for graph in graphs):
        raise ChemError("only substances drawn with bonds can have the same ones")
    left, right = (without_marks(graph) for graph in graphs if graph is not None)
    return match(left, right) is not None


def _mixture(value: Matter) -> Mixture:
    return value if isinstance(value, Mixture) else Mixture({_species(value): 1})


def _reaction(value: Reaction) -> Reaction:
    if isinstance(value, Exchange):
        raise ChemError("an exchange belongs in a network; give reaction() a balanced reaction")
    if not isinstance(value, Reaction):
        raise _not_text(value, "2 * hydrogen + oxygen >> 2 * water")
    return value


def reaction(value: Reaction) -> Reaction:
    """State a reaction, raising `ChemError` unless it conserves every element and charge.

    `reaction(2 * hydrogen + oxygen >> 2 * water)` gives back the same reaction. The error lists
    each element or charge that differs, so it says what to change. Use `balance` to find the
    coefficients instead, and `balanced` to ask without an error.
    """
    result = _reaction(value)
    if problems := result.imbalances:
        raise ChemError("\n  ".join([f"not balanced: {result}", *problems]))
    return result


def balanced(value: Reaction) -> bool:
    """Whether a reaction conserves every element and the charge, as `True` or `False`.

    It never raises for an unbalanced reaction. It raises `ChemError` only if its argument is not
    a reaction written with `>>`.
    """
    return not _reaction(value).imbalances


def balance(value: Reaction) -> Reaction:
    """Find the smallest whole coefficients that balance a reaction, ignoring any it has.

    `balance(methane + oxygen >> carbon_dioxide + water)` gives `CH4 + 2 O2 -> CO2 + 2 H2O`. The
    answer is checked with `balanced` before it is returned. It raises `ChemError` if no positive
    coefficients balance the reaction, or if they are not unique because the reaction combines
    several independent ones.
    """
    return solve(_reaction(value))


def exact(text: str | int | Fraction) -> Fraction:
    """Write an exact number, such as `exact("18.015")`. Exact values stay as they are.

    It takes a string of digits (with a point, a fraction such as `"1/3"`, or an exponent such as
    `"1e-3"`), an `int`, or a `Fraction`, and returns a `Fraction`. It refuses a float, with a
    message that shows the quoted form to write, and any text that is not a number. A float
    literal in a program is refused before the program runs, so use this for every decimal.
    """
    if isinstance(text, float):
        raise ChemError(f'write exact("{text}") with quotes, so that no digits are lost')
    if isinstance(text, bool) or not isinstance(text, str | int | Fraction):
        raise ChemError(f'{text!r} is not an exact number; write one such as exact("18.015")')
    try:
        return Fraction(text)
    except (ValueError, ZeroDivisionError) as error:
        raise ChemError(f"'{text}' is not a number") from error


def mass(value: Matter) -> Fraction:
    """Molar mass in g/mol, or the mass of a mixture in grams if its amounts are moles.

    `mass(H * 2 + O)` is the exact `Fraction` 3603/200, that is 18.015 g/mol, from standard
    atomic weights, with no unit attached. It takes atoms, a species, or a mixture. It raises
    `ChemError` for an element that has no standard weight, and says where to look its mass up.
    """
    return _mixture(value).mass


def charge(value: Matter) -> int:
    """Net charge of atoms, a species, or a mixture, as a whole number of elementary charges.

    `charge(ion(S + O * 4, -2))` is `-2`, and `charge(molecule(H * 2 + O))` is `0`.
    """
    return _mixture(value).charge


def count(element: Atoms, value: Matter) -> int:
    """Count the atoms of an element, such as `count(O, water)`.

    This includes every isotope, unless you name one, as in `count(H(isotope=2), water)`.
    """
    found = _species(element).atoms if isinstance(element, Atoms) else {}
    if list(found.values()) != [1]:
        raise ChemError(f"cannot count '{element}': name one element, such as count(O, water)")
    (wanted,) = found
    return sum(
        n
        for e, n in _mixture(value).atoms.items()
        if e.number == wanted.number and wanted.isotope in (None, e.isotope)
    )


def amount(of: Atoms | Species, within: Matter) -> int:
    """How many of a species a mixture holds, as a whole number. It is 0 if the mixture lacks it.

    `amount(water, 2 * water + oxygen)` is 2. Species are compared as drawn, so a formula without
    bonds is a different species from a drawing of the same atoms.
    """
    return _mixture(within).amounts.get(_species(of), 0)


def conserved(before: Matter, after: Matter) -> bool:
    """Whether two mixtures have the same atoms and the same charge, as `True` or `False`.

    It compares what is conserved in a reaction, so `conserved(reaction.reactants,
    reaction.products)` is the same question as `balanced(reaction)`.
    """
    return not differences(_mixture(before), _mixture(after))


def simulate(reactions: Iterable[Reaction], start: Matter, steps: int) -> Mixture:
    """Fire balanced reactions up to `steps` times, always the first one that can fire.

    This is stoichiometry only: there are no rates, temperatures, or equilibria. It
    stops early once no reaction has all its reactants.
    """
    if steps < 0:
        raise ChemError("the number of steps cannot be negative")
    checked = [reaction(r) for r in reactions]
    current = _mixture(start)
    for _ in range(steps):
        fired = (r.fire(current) for r in checked)
        after = next((result for result in fired if result is not None), None)
        if after is None:
            break
        current = after
    return current


def describe(value: Matter) -> str:
    """Summarize the atoms, charge, and mass of a species or mixture, as text for printing.

    The text has the formula, the count of each element, the charge, and the molar mass in g/mol.
    If an element has no standard weight, the mass line says `unknown` and why, rather than
    raising. Use `mass`, `charge`, and `count` to compare values, and not this text.
    """
    subject = _mixture(value)
    atoms = ", ".join(f"{element}: {n}" for element, n in subject.atoms.items())
    try:
        # Standard weights have at most four decimal places, so this loses nothing.
        tenthousandths = round(subject.mass * 10_000)
        sign, whole, part = "-" * (tenthousandths < 0), *divmod(abs(tenthousandths), 10_000)
        weight = f"{sign}{whole}.{part:04d}".rstrip("0").rstrip(".") + " g/mol"
    except ChemError as error:
        weight = f"unknown ({error})"
    return f"{subject}\n  atoms: {atoms or 'none'}\n  charge: {subject.charge}\n  mass: {weight}"


@dataclass(frozen=True)
class Theorem(Usable):
    """A statement that was checked and holds, but for the steps that its evidence says are missing.

    Call it inside another claim to build on it. That claim then rests on all that this one does.
    Nothing then checks that the two speak of the same things. `show(..., using=[theorem])` and
    `joined` do check that.
    """

    name: str
    statement: str
    evidence: Evidence
    shown: tuple[object, ...] = field(default=(), compare=False, repr=False)
    """The checked statements made by `show` and the rules for motions."""
    instance_checked: bool = field(default=False, compare=False, repr=False)
    """That an exact example checked a goal; this does not stand in for a proof."""

    def __call__(self) -> bool:
        """Use this theorem as a step of another claim."""
        use_theorem(self.name, self.evidence, sys._getframe(1).f_code)
        return True


def sorry(why: str = "") -> bool:
    """Stand in for a step of a proof that nobody has found yet, and say what it has to show.

    It counts as true, so that the rest of a proof can be written and checked before it is
    complete. The claim, and each one that uses it, then says that it rests on `sorry`. Write it in
    the claim itself, and not in a helper:

        @theorem
        def no_orbit_lasts():
            return falls_inwards() and sorry("it also has to lose energy")
    """
    caller = sys._getframe(1)
    leave_out(why, caller.f_code, caller.f_lineno)
    return True


# A claim is stated in a plain function: one that stops part way could leave it stated after it.
_STOPS = CO_GENERATOR | CO_COROUTINE | CO_ASYNC_GENERATOR


class stated:  # A word of the language, written in lower case as the others are.
    """Say a claim for every case without showing it, so that other claims can be shown from it.

    `show` and `tells` inside the block state what they say, and look for no proof. The claim is
    a gap, as with `sorry(why)`, and each claim that builds on it rests on it. Written down with
    `--proofs`, it is a statement that is open: the second checker shows the rest from it, and says
    which open statements each theorem rests on. So a plan can be checked to give its goal from its
    pieces, before any piece is shown:

        @theorem
        def for_a_fast_one():
            with stated("a fast one goes past every mark"):
                with given(w > 0):
                    return tells(slide, [x == a], [gets_away])

    A method that is stated has no `method`: it says only that there is one.
    """

    def __init__(self, why: str) -> None:
        """Remember what is still to be shown."""
        self.why = why

    def __enter__(self) -> None:
        """Begin: what the claim says from here is stated, and it rests on that."""
        caller = sys._getframe(1)
        if caller.f_code.co_flags & _STOPS:
            raise ChemError("`stated` cannot be used in a generator or a coroutine")
        if stating():
            raise ChemError("a claim is stated once: write one `stated` around what it says")
        leave_out(self.why, caller.f_code, caller.f_lineno)
        begin_stating(self.why)

    def __exit__(self, *_: object) -> None:
        """End: what is said after it is shown again."""
        end_stating()


@overload
def theorem(
    claim: Callable[[], bool], *, example: Iterable[object] = (), example_time: object = None
) -> Theorem: ...


@overload
def theorem(
    claim: None = None, *, example: Iterable[object] = (), example_time: object = None
) -> Callable[[Callable[[], bool]], Theorem]: ...


def theorem(
    claim: Callable[[], bool] | None = None,
    *,
    example: Iterable[object] = (),
    example_time: object = None,
) -> Theorem | Callable[[Callable[[], bool]], Theorem]:
    """Check a claim, raising `TheoremError` unless it returns `True`.

    Use it as a decorator. A claim about unknowns may name an exact instance to check too. That
    catches a false goal, but does not show it for every possible value:

        @theorem
        def water_is_neutral():
            return charge(H * 2 + O) == 0

        @theorem(example=[x == 2])
        def two_is_above_one():
            with stated("x is above 1"):
                return show(x > 1)

    For `happens` or `settles`, `example_time` gives the duration of a verified run from
    the exact start. `happens` checks its goal at the end. `settles` checks the direction
    of change and the floor or ceiling over the run.
    """
    examples = _as_claims(example, "example")
    if example_time is not None and not examples:
        raise ChemError("`example_time` needs an exact start in `example`")

    def check(function: Callable[[], bool]) -> Theorem:
        name, body = getattr(function, "__name__", repr(function)), body_of(function)
        if body is None:
            raise ChemError(
                f"a theorem is a plain function, so take the other decorator away from '{name}'"
            )

        def wrong(result: object) -> str | None:
            if not isinstance(result, bool):
                return f"theorem '{name}' must return True or False, not {result!r}"
            return None if result else f"theorem '{name}' is false"

        with gather(f"theorem '{name}'", body) as evidence:
            every_path(f"theorem '{name}'", body, evidence, function, wrong, reached_by(function))
            shown = shown_here()
            declarations = declarations_here()
        evidence.unknowns = _unknown_evidence(
            function, shown, declarations, frozenset(evidence.fixed_unknowns)
        )
        checked = False
        ran_motion = False
        if examples:
            for statement in shown:
                if isinstance(statement, Shown) and statement.rule in {"happens", "settles"}:
                    premises = (*statement.given, *statement.example_start, *statement.throughout)
                    case = _case_for_example(examples, premises)
                    if case is None:
                        continue
                    if example_time is None:
                        raise ChemError(
                            f"theorem '{name}' needs `example_time` for a {statement.rule} example"
                        )
                    try:
                        _check_motion_example(statement, case, example_time)
                    except ChemError as error:
                        raise ChemError(f"theorem '{name}' motion example: {error}") from error
                    ran_motion = checked = True
                    continue
                givens = getattr(statement, "given", ())
                goals = (*getattr(statement, "always", ()), *getattr(statement, "goal", ()))
                motion = getattr(statement, "rates", None) is not None
                if motion:
                    if getattr(statement, "rule", "") not in {"encloses", "reaches"} or not getattr(
                        statement, "path", None
                    ):
                        raise ChemError(
                            f"theorem '{name}' has a motion goal that no exact-instance "
                            "checker can follow through time"
                        )
                    # These rules already checked a bounded path and its goal independently.
                    # Require the example to meet the exact start (`encloses`) or the starting
                    # box (`reaches`) of that verified path.
                    givens = (*givens, *getattr(statement, "start", ()))
                    goals = ()
                elif not goals:
                    continue
                if isinstance(statement, Shown) and statement.witness_terms:
                    givens = tuple(
                        one
                        for one in statement.given
                        if not _mentions(one.of, statement.witness_terms)
                    )
                    goals = tuple(one.claim for one in statement.proofs if isinstance(one, Proof))
                elif isinstance(statement, Shown) and statement.rule == "refutes":
                    goals = tuple(goal.opposite() for goal in statement.always)
                matches, failure = _instance_counterexample(examples, givens, goals)
                if not matches:
                    continue
                checked = True
                if failure is not None:
                    raise TheoremError(f"theorem '{name}' fails at its example: {failure}")
            if not checked:
                raise ChemError(
                    f"theorem example {examples!r} does not meet any path's givens in '{name}'"
                )
        if example_time is not None and not ran_motion:
            raise ChemError("`example_time` is for an example of `happens` or `settles`")
        if not shown and _speaks_of_unknowns(function):
            raise ChemError(
                f"theorem '{name}' speaks of unknowns, or of a word that proves, "
                "but shows nothing: no "
                "claim about unknowns was shown on any way through it. Show one, as in "
                "`return show(x != y)`, or say it with numbers"
            )
        if examples and not checked and _speaks_of_unknowns(function):
            raise ChemError(f"theorem '{name}' gives an example but shows no goal to check there")
        if evidence.sorry and _speaks_of_unknowns(function) and not checked:
            raise ChemError(
                f"unproved theorem '{name}' speaks of unknowns but has no checked instance; "
                "give one with `@theorem(example=[x == 2, ...])`"
            )
        return Theorem(name, (function.__doc__ or "").strip(), evidence, shown, checked)

    return check if claim is None else check(claim)


def show_gene_reaction(data: dict[str, object], *, enabled: bool) -> bool:
    """Certify translation and a Boolean gene rule under explicit cited assignments.

    The data include public coding sequences. Use the cells_gene_reactions library to
    prepare them. The certificate retains the input and checks no bibliographic claims.
    """
    copied = deepcopy(data)
    copied["enabled"] = enabled
    try:
        cited, _ = _check_gene_reaction(copied)
    except Refused as error:
        raise ChemError(str(error)) from None
    assume(cited, sys._getframe(1).f_code)
    keep_shown(Shown("gene_reaction", (), gene_reaction=copied))
    return True


_PROVING = (
    "show",
    "partial",
    "measured_unknown",
    "there_is",
    "refutes",
    "lasts",
    "happens",
    "hits",
    "returns",
    "settles",
    "settles_at",
    "reaches",
    "encloses",
    "eventually",
    "joined",
    "repeats",
    "comes_back",
    "periodic_orbit",
    "hopf_at",
    "tells",
    "gronwall",
    "lift_angle",
    "no_closed_orbit",
    "for_each_n",
    "increases",
    "root_between",
    "mean_value",
    "taylor_bound",
    "optimum",
    "infeasible",
    "show_gene_reaction",
    "geometric_sum",
    "counted_geometric_sum",
    "power_series_tail",
    "indexed",
    "sum_prefix",
    "product_prefix",
)
"""The words that prove something about unknowns. A theorem that names one has meant to."""
_LOADS = frozenset({"LOAD_GLOBAL", "LOAD_NAME", "LOAD_DEREF", "LOAD_FROM_DICT_OR_GLOBALS"})


def _speaks_of_unknowns(claim: Callable[[], bool]) -> bool:
    """Whether a theorem speaks of unknowns: whether its code, or code that it calls, reads a name
    that holds an unknown or a claim about them, or one of the words that prove.

    This reads the code, and does not run it. So `x is not y` speaks of `x` and `y`, though it
    makes no claim, and `all(show(q > 5) for q in [])` speaks of `show`, though it never calls it.
    A function of the program that the theorem calls is read too, as far as three calls down. Its
    own local names are not looked up, so a local function called `joined` is not the word.
    """
    import totum
    from totum.prover import Claim, Unknown

    words = {id(getattr(totum, word)) for word in _PROVING}

    def holds(value: object, depth: int = 0) -> bool:
        if isinstance(value, Unknown | Claim) or id(value) in words:
            return True
        if depth < 2 and isinstance(value, list | tuple | set | frozenset):
            return any(holds(one, depth + 1) for one in value)
        if depth < 2 and isinstance(value, dict):
            return any(holds(one, depth + 1) for one in value.values())
        return False

    seen: set[int] = set()

    def reads(function: FunctionType, depth: int) -> bool:
        if id(function.__code__) in seen:
            return False
        seen.add(id(function.__code__))
        cells: dict[str, object] = {}
        for text, cell in zip(
            function.__code__.co_freevars, function.__closure__ or (), strict=True
        ):
            try:
                cells[text] = cell.cell_contents
            except ValueError:  # Not yet set.
                continue
        names = function.__globals__
        builtins = names.get("__builtins__", {})
        codes, read = [function.__code__], set[tuple[bool, str]]()
        while codes:
            code = codes.pop()
            for one in dis.get_instructions(code):
                if one.opname in _LOADS:
                    read.add((one.opname == "LOAD_DEREF", one.argval))
            codes += [one for one in code.co_consts if isinstance(one, CodeType)]
        for inner, text in read:
            # A name read from an enclosing function is the function's own if it was given in a
            # closure, and else a local of the function itself, of which nothing is known here.
            if inner:
                value = cells.get(text)
            elif text in names:
                value = names[text]
            else:
                value = builtins.get(text) if isinstance(builtins, dict) else None
            if holds(value):
                return True
            if (
                isinstance(value, FunctionType)
                and not value.__module__.startswith("totum")
                and depth < 3
                and reads(value, depth + 1)
            ):
                return True
        return False

    return isinstance(claim, FunctionType) and reads(claim, 0)


@dataclass(frozen=True)
class Main:
    """Where a program starts when it is run, rather than used by another.

    `@main` gives one of these. It holds the function and its name and docstring, and is not
    called for you by anything but the `totum` command.
    """

    name: str
    statement: str
    start: Callable[[], object]


def main(start: Callable[[], object]) -> Main:
    """Mark the function that a program starts from. A program has at most one.

    `totum` calls it last, once everything else in the program has been checked and holds.
    It is not called when another program builds on this one with `use`:

        @main
        def weigh_water():
            print(describe(water))
    """
    if signature(start).parameters:
        raise ChemError(f"'{start.__name__}' is where the program starts, so it takes no arguments")
    return Main(start.__name__, (start.__doc__ or "").strip(), start)


@dataclass(frozen=True)
class Law:
    """A rule of nature, stated as a test or a comparison of unknowns.

    `when` takes the same case and says whether it is inside the law's range.
    `always` records why no narrower range is stated; it is not part of the proof.
    """

    name: str
    statement: str
    test: Callable[..., object]
    when: Callable[..., object] | None = None
    standing: str | None = None
    source: str = ""
    declaration: LawDeclaration | None = None
    always: str | None = None

    def applies(self, *case: object) -> bool:
        """Whether a concrete case is inside the range of this law."""
        if self.declaration is not None:
            return self.declaration.applies(case)
        return in_range(self.name, self.when, case)

    def __call__(self, *case: object) -> bool | Claim:
        """Test a concrete case or state a comparison on unknowns inside the law's range."""
        symbolic = any(isinstance(argument, Unknown) for argument in case)
        if symbolic:
            if self.declaration is not None:
                conditions, proposition = self.declaration.bind(case)
                for condition in conditions:
                    self._prove_range(condition)
                return proposition
            return self._apply_to_unknowns(case)
        with Guard() as range_check:  # Outside the range it is refused, and picks no formula.
            inside = range_check.passed(self.applies(*case))
        if not inside:
            raise self._outside_range()
        note(law=True)
        if self.declaration is not None:
            return self.declaration.evaluate(case)
        return _yes_or_no(self.name, self.test(*case))

    def _apply_to_unknowns(self, case: tuple[object, ...]) -> bool | Claim:
        if self.when is not None:
            with Guard() as range_check:
                inside = self.when(*case)
                if isinstance(inside, Claim):
                    self._prove_range(inside)
                    range_check.passed(True)
                elif not range_check.passed(_yes_or_no(self.name, inside)):
                    raise self._outside_range()
        answer = self.test(*case)
        if isinstance(answer, Claim):
            return answer
        return _yes_or_no(self.name, answer)

    def _prove_range(self, condition: Claim) -> None:
        try:
            show(condition)
        except ChemError as error:
            raise ChemError(f"the range of law '{self.name}' is not proved: {error}") from error

    def _outside_range(self) -> ChemError:
        reason = " ".join((self.when.__doc__ or "").split())
        return ChemError(f"law '{self.name}' does not cover this case; it holds when: {reason}")


def in_range(name: str, when: Callable[..., object] | None, case: tuple[object, ...]) -> bool:
    """Whether a case is inside a range, which is everything if there is none."""
    return when is None or _yes_or_no(name, when(*case))


def _yes_or_no(name: str, answer: object) -> bool:
    if not isinstance(answer, bool):
        raise ChemError(f"'{name}' must return True or False, not {answer!r}")
    return answer


@overload
def law(test: Callable[..., object], /) -> Law:
    """Used bare, `@law` turns a test function into a `Law` with no range."""


@overload
def law(
    *,
    when: Callable[..., object] | None = None,
    over: Sequence[object] = (),
    source: str | None = None,
    fitted_on: str | None = None,
    from_: Sequence[object] = (),
    example: Sequence[object] = (),
    always: str | None = None,
    context: Sequence[object] = (),
    assuming: Callable[..., object] | None = None,
    agreement: bool = False,
) -> Callable[[Callable[..., object]], Law]:
    """Declare a law with its range and any provenance or premises."""


def law(
    test: Callable[..., object] | None = None,
    /,
    *,
    when: Callable[..., object] | None = None,
    over: Sequence[object] = (),
    source: str | None = None,
    fitted_on: str | None = None,
    from_: Sequence[object] = (),
    example: Sequence[object] = (),
    always: str | None = None,
    context: Sequence[object] = (),
    assuming: Callable[..., object] | None = None,
    agreement: bool = False,
) -> Law | Callable[[Callable[..., object]], Law]:
    """State a law of nature. Its docstring says what it claims and when it applies.

    Totum takes a law as given: defining one does not show that nature obeys it.

        @law
        def charge_is_conserved(r):
            "A reaction neither creates nor destroys net charge."
            return charge(r.reactants) == charge(r.products)

    If the range of a law can be computed, give it as `@law(when=...)`: a function that takes
    the same case, with a docstring that names the range. Cases outside it are then errors.
    If a law holds everywhere, `@law(always=...)` gives the reason there is no narrower range.
    The reason does not prove the law; it makes the scope of the claim explicit.
    """
    if when is not None and always is not None:
        raise ChemError("a law cannot have both a range and an everywhere reason")
    if always is not None and (not isinstance(always, str) or not always.strip()):
        raise ChemError("the everywhere reason for a law must be nonempty text")

    def declared(test: Callable[..., object]) -> Law:
        statement = (test.__doc__ or "").strip()
        name = test.__name__
        if not statement:
            raise ChemError(f"law '{name}' needs a docstring saying what it claims")
        if when is not None and not (when.__doc__ or "").strip():
            raise ChemError(f"the range of law '{name}' needs a docstring naming it")
        markings = (source is not None, fitted_on is not None, bool(from_))
        if (context or assuming is not None) and not from_:
            raise ChemError(f"only a derived law can declare proof context for '{name}'")
        if not any(markings) and not over and not example and not agreement:
            return Law(name, statement, test, when, always=always)
        if sum(markings) != 1:
            raise ChemError(f"law '{name}' needs one of source=, fitted_on=, or from_=")
        if not over and (from_ or example or agreement):
            raise ChemError(f"law '{name}' needs over= to declare its comparison")
        standing = "derived" if from_ else "core" if source is not None else "empirical"
        citation = source if source is not None else fitted_on
        if standing != "derived" and (not isinstance(citation, str) or not citation.strip()):
            raise ChemError(f"law '{name}' needs a source or a reference to its fitted data")
        declaration = (
            declare(
                test,
                when,
                over,
                from_,
                example,
                context=context,
                assuming=assuming,
                agreement=agreement,
            )
            if over
            else None
        )
        return Law(
            name, statement, test, when, standing, citation or "", declaration, always=always
        )

    return declared if test is None else declared(test)


@dataclass(frozen=True)
class Thing:
    """Something that exists, with what is known about it. Read a property as `x.mass`.

    Nobody can change it later. Programs that use a library share the things in it.
    """

    name: str
    properties: Mapping[str, Any]

    def __post_init__(self) -> None:
        """Keep the properties where nobody else can write."""
        object.__setattr__(self, "properties", MappingProxyType(dict(self.properties)))

    def __getattr__(self, key: str) -> Any:
        """Look up a property."""
        if key.startswith("_") or key == "properties":
            raise AttributeError(key)
        if key not in self.properties:
            known = ", ".join(self.properties) or "nothing"
            raise ChemError(f"{self.name} has no '{key}' on record, only: {known}")
        return self.properties[key]

    def __hash__(self) -> int:
        return hash(self.name)

    def __reduce__(self) -> tuple[type[Thing], tuple[str, dict[str, Any]]]:
        """Copy a thing by making it again, as what keeps others from writing cannot be copied."""
        return Thing, (self.name, dict(self.properties))

    def __str__(self) -> str:
        return self.name


def thing(name: str, /, **properties: object) -> Thing:
    """Define something that exists, such as `thing("photon", charge=0, spin=1)`.

    Each keyword is a property that others read as `photon.spin`. The name comes first, and is
    positional only. Reading a property that was not given raises `ChemError` and lists those
    that were. Nobody can write to a thing afterwards, and two things are equal only by name.
    """
    return Thing(name, properties)


def sample[Outcome](
    chances: Mapping[Outcome, int | Fraction | Quantity], n: int, seed: int
) -> list[Outcome]:
    """Draw `n` outcomes at random. The same seed always gives the same draws.

    `chances` maps each outcome to its probability, and they must add up to 1. If they
    carry errors, the draws use the middle of each bound.
    """
    if n < 0:
        raise ChemError("the number of draws cannot be negative")
    sizes = [as_quantity(chance) for chance in chances.values()]
    if any(size is None or any(size.dimension) or size.value < 0 for size in sizes):
        raise ChemError("each chance must be an exact number or quantity, and not negative")
    known = [size for size in sizes if size is not None]
    if not agrees(sum(known, Quantity(Fraction(0))), 1):
        raise ChemError(f"the chances add up to {sum(known, Quantity(Fraction(0)))}, not 1")
    ends = list(accumulate(size.value for size in known))
    generator, outcomes = Random(seed), list(chances)
    # Scaling by the last end spreads any error in the total over every outcome.
    return [outcomes[bisect_right(ends, _draw(generator) * ends[-1])] for _ in range(n)]


def _draw(generator: Random) -> Fraction:
    """A number from 0 up to but not including 1."""
    return Fraction(generator.getrandbits(64), 2**64)
