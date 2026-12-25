"""Ask of a motion that defines numbers what the second checker asks, as `follow` makes it.

`_ask_definition` writes the definition as a file would, reads it as the second checker does, and
runs the checker's own `_check_definition` on it. So `follow` refuses what the checker refuses of a
definition by itself, in the checker's words, and there is no second copy of that rule that could
come to differ from it (ADR 134).
"""

from collections.abc import Sequence
from typing import Any

from totum.certificates.atoms import Atom
from totum.certificates.core import Refused
from totum.certificates.follows import _NO_DERIVATIVE, _check_definition
from totum.certificates.formulas import _reachable, _unknowns
from totum.certificates.polynomials import _atom
from totum.certificates.statements import Definition
from totum.certificates.work import _budget_for, _opened
from totum.errors import ChemError
from totum.prover.witness.table import _definition_of, _Table

_WRITE_IT_IN = (
    "; write it into the motion's rates, as (1 + x**2) / sqrt(1 + x**2) for sqrt(1 + x**2)"
)
"""What to do about a root in the rates with no one over it there (`_lacks_one_over_a_root`),
which the prover adds to the second checker's words."""


def _ask_definition(definition: Any) -> None:
    """Refuse a definition that the second checker refuses, with its words.

    The work is held to what the bytes of the definition allow, as a file of it alone would be
    (ADR 129). A statement that names one of its numbers has more bytes, and so may do a little
    more, but `follow` does not know that statement: a definition that runs out here is refused
    with the budget's words, as such a file would be.
    """
    table = _Table()
    record = table.follows()[table.definition(definition)]
    atoms = tuple(table.atoms)
    try:
        with _opened(_budget_for({"atoms": table.data(), "follows": [record]})):
            _check_definition(atoms, _definition_of(record, len(atoms)), set(), set(), {})
    except Refused as refused:
        more = ""
        if str(refused) == _NO_DERIVATIVE and _lacks_one_over_a_root(
            atoms, _definition_of(record, len(atoms))
        ):
            more = _WRITE_IT_IN
        raise ChemError(f"{refused}{more}") from None


def _lacks_one_over_a_root(atoms: Sequence[Atom], written: Definition) -> bool:
    """Whether the rates hold a root of what moves, at any depth, and not one over it.

    The change of the root r of p is p' / (2 r), so it needs one over r, and writing r as p / r
    puts that in the rates, where p is not 0. `abs(x)` is the root of x^2. Only then does the
    hint apply: it gives no one over 1 + x^2, which the change of `atan(x)` needs, and no wave of
    1 / x. What is refused is decided by the checker's rule alone: this only says what to do.
    """
    there = _reachable(atoms, *written.rates)
    return any(
        atoms[n].kind == "root"
        and _unknowns(atoms, atoms[n].of)
        and not any(atoms[m].kind == "inverse" and atoms[m].of == _atom(n) for m in there)
        for n in there
    )
