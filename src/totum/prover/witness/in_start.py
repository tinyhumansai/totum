"""Ask of a statement with derivatives in the start what the second checker asks, as it is made.

The prover works out the rates of derivatives in the start and where each starts in its own forms,
and asks some of what the second checker asks of them. So that it never takes what the checker then
refuses, as a start or a premise that ties a moved number to what is held, or more work than the
checker would do (ADR 125), `_ask_in_start` writes the statement's motion, claims and derivatives
as a file would, reads them with the checker's own readers, and runs `_check_in_start` on them.
"""

from typing import Any

from totum.certificates.core import Refused
from totum.certificates.endings import _read_assumed, _read_endings
from totum.certificates.polynomials import _polynomial
from totum.certificates.statements import Premise, Statement
from totum.certificates.tangents import _check_in_start, _check_said_in_start, _read_in_start
from totum.errors import ChemError
from totum.prover.core.state import _names
from totum.prover.motion import Shown
from totum.prover.witness.motions import _motion
from totum.prover.witness.paths import _endings
from totum.prover.witness.table import _data, _Table


def _ask_in_start(shown: Shown) -> Shown:
    """The statement, if the second checker takes its derivatives in the start; else a `ChemError`
    with the checker's own words. A statement without them is given back as it is."""
    if shown.in_start is None:
        return shown
    table = _Table()
    try:
        # It works out what the checker's derivatives need with the checker's `_change`, which
        # may refuse, as for a field past its order (ADR 138): in the checker's words, too.
        rates, data = _motion(table, shown)
    except Refused as refused:
        raise ChemError(str(refused)) from None

    def claims(found: Any) -> list[Any]:
        return [table.claim(claim) for claim in found]

    start, given, throughout = claims(shown.start), claims(shown.given), claims(shown.throughout)
    endings = _endings(table, shown.endings) if shown.endings else []
    assumed = _endings(table, shown.assuming, False) if shown.assuming else []
    premises = [
        (
            [table.name(point) for point in premise.at],
            claims(premise.where),
            claims(premise.claims),
        )
        for premise in shown.everywhere
    ]
    limits = {
        table.name(_names[n]): _data(table.formula(of)) for n, of in (shown.limits or {}).items()
    }
    atoms = table.atoms
    size = len(atoms)

    def read(found: list[Any]) -> list[Any]:
        return [(kind, _polynomial(of, size)) for kind, of in found]

    try:
        statement = Statement(
            rule=shown.rule,
            atoms=atoms,
            given=read(given),
            always=[],
            start=read(start),
            throughout=read(throughout),
            goal=[],
            rates=rates,
            fixed=set(data["fixed"]),
            limits={n: _polynomial(of, size) for n, of in limits.items()},
            endings=_read_endings(endings, atoms) if endings else [],
            assumed=_read_assumed(assumed, atoms),
            everywhere=[
                Premise(tuple(at), tuple(read(where)), tuple(read(said)))
                for at, where, said in premises
            ],
        )
        statement.in_start = _read_in_start(data["in_start"], atoms)
        # Said (ADR 155), the statement is open, as `_in_the_start` asked.
        if statement.in_start.said:
            _check_said_in_start(statement)
        else:
            _check_in_start(statement)
    except Refused as refused:
        raise ChemError(str(refused)) from None
    return shown
