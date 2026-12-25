"""A second run of a claim that was not shown, with the bounds of the exact angle pi (ADR 135)."""

import contextlib
from collections.abc import Callable
from io import StringIO
from types import CodeType

from totum.errors import ChemError
from totum.prover.branches import _Made, _Reaches, _set_outside
from totum.prover.core.state import _now
from totum.prover.outside import Outside


def with_pi_bounds_if_needed[T](
    attempt: Callable[[_Made], T], body: CodeType, reaches: _Reaches
) -> T:
    """What a claim gives, run as before, and once more with the bounds of pi if that failed.

    The bounds are for the whole claim or for none of it. A claim that is shown without them never
    sees them, so its file, its words, and each formula that an answer picked in it stay as they
    were. Offered to one search at a time, they would answer what a rule asks to choose between
    ways to go on, such as which statement of a theorem fits, and would change what was shown.

    The second run is only for a claim that met pi in a search, and sets no name outside it. If it
    fails too, or prints, or changes what is outside it, the first refusal stands, in its words.
    What the first run changed outside the claim is not seen, as the look begins after it (ADR
    135, What is not done): a look before every first run would cost each claim. `attempt` runs
    all of the claim, and `body` and `reaches` say what it is and what it can change
    (`branches.every_path`).
    It is given the unknowns that the claim made in its first run, so that the second makes the
    same ones, and a long search there is the same as the first run's (`search._found`).
    """
    if _now.pi_bounds:
        return attempt({})  # It is made inside a claim that runs for the second time.
    met_pi, not_found = _now.met_pi, _now.not_found
    _now.met_pi, _now.not_found = False, set()
    try:
        return _in_two_runs(attempt, body, reaches)
    finally:
        # A claim that is made inside another is a part of it, so that one met what it met.
        _now.met_pi = not_found is not None and (met_pi or _now.met_pi)
        _now.not_found = not_found


def _in_two_runs[T](attempt: Callable[[_Made], T], body: CodeType, reaches: _Reaches) -> T:
    refused, choices = len(_now.refused), len(_now.choices or ())
    made: _Made = {}
    try:
        return attempt(made)
    except ChemError as error:
        if not _now.met_pi or len(_now.refused) > refused or _set_outside(body) is not None:
            raise
        first = error
    if _now.choices is not None:
        del _now.choices[choices:]
    watch, printed = Outside(*reaches, _now.used), StringIO()
    watch.begin()
    _now.pi_bounds = True
    try:
        with contextlib.redirect_stdout(printed):
            found = attempt(made)
        if printed.getvalue() or watch.changed():
            raise first
    except Exception:
        del _now.refused[refused:]
        raise first from None
    finally:
        _now.pi_bounds = False
    return found
