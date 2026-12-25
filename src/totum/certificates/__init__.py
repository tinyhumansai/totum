"""A second, small checker for proofs about every case, which trusts nothing of the prover.

`totum --proofs proofs.json program.totum.py` writes down each proof that the prover found, and
this package reads it and checks each step. It imports nothing else of Totum, and it searches for
nothing. Every module of it imports only the standard library, or a sibling by a relative import,
so the folder can be copied anywhere and run by itself, from the folder that holds it:

    python -I -S certificates proofs.json

Inside Totum, `python -m totum.certificates proofs.json` does the same. The README of this folder
says what is in each module and in what order to read them.

**What a formula is here.** A polynomial with exact fractions, in *atoms*. An atom is an unknown, or
the root of a polynomial in earlier atoms, or one over such a polynomial, or e to the power of such
a polynomial, or its natural logarithm, or a definite integral, which is its antiderivative at the
end less at the start, by the fundamental theorem, or the least of finitely many polynomials in
unknowns, which is one of them and not above any. An `exp` or `log` atom is opaque to
`_vanishes`: only the steps `exp`, `exp_zero`, `exp_add`, `exp_log`, `log_exp`, `exp_mono`,
`log_mono`, `exp_bound`, `exp_strict`, `exp_quadratic`, `exp_midpoint`, `log_bound`,
and `log_enclosure` say anything of it. So
`1 / x + sqrt(y)` is the sum of two atoms. A polynomial is `[[number, [[atom, power], ...]], ...]`,
and a claim is `[kind, polynomial]`, which says that the polynomial is `>`, `>=`, `==`, or `!=`
zero.

**What a proof is here.** A list of steps, each of which adds one fact. `Run`, in `steps.py`, has
all the kinds. Nearly all the work is done by one of them: a sum of products of known facts and
squares is the goal. `_vanishes` decides whether two formulas are the same, wherever they have a
value.

**What has to be trusted.** This folder: about a dozen kinds of steps (in `steps.py`), and the rules
for motion and for steps, which the docstrings of `lasts`, `happens`, `settles`, `repeats`, and
`joined` argue, and here those of `_check_reaches`, `_turned`, and `_check_encloses`.
And that the formulas written down are those of the program, which is up to
`prover/witness/`. A claim says nothing of units, as the prover has checked those.

**How much work a check may do** (`work.py`, ADR 129). Each statement may spend 5,000,000 units of
work, a unit being about 0.1 µs, and 10,000 more for each byte that it writes; past that it is
refused. `check(data, most_work=N)` and `check_file(path, most_work=N)` hold the whole file to N
units. Every other public function and method takes a fresh allowance for its call when no budget
is open, and `unbounded()` marks the prover's own calls, which spend none. `report(data)` gives what
each statement spent, and `recording()` what each statement checked while it lasts spent.
"""

from .atoms import Atom, Jet
from .box_roots import check_krawczyk_certificate
from .cli import main
from .core import FORMAT, Claim, Interval, Json, Monomial, Polynomial, Refused
from .crystallographic import check_crystallographic_certificate
from .driver import Checked, check, report
from .emerges import Emerged
from .exponentials import check_exponential_certificate, check_linear_motion_certificate
from .files import check_file
from .finite_states import check_markov_certificate, check_state_certificate
from .linear_programs import check_linear_program_certificate
from .lyapunov import (
    check_instability_certificate,
    check_routh_hurwitz_certificate,
    check_stability_certificate,
)
from .network_certificates import check_network_certificate
from .placed import Placed
from .rank_certificates import check_partial_derivative_certificate, check_rank_certificate
from .spectral_certificates import check_spectral_certificate
from .statements import Emergence, Ending, Says, Statement
from .steps import Key, Run
from .stream import read
from .tubes import Tube
from .words import in_words
from .work import Spent, bounded, bounded_by_size, recording, unbounded

__all__ = [
    "FORMAT",
    "Atom",
    "Checked",
    "Claim",
    "Emerged",
    "Emergence",
    "Ending",
    "Interval",
    "Jet",
    "Json",
    "Key",
    "Monomial",
    "Placed",
    "Polynomial",
    "Refused",
    "Run",
    "Says",
    "Spent",
    "Statement",
    "Tube",
    "bounded",
    "bounded_by_size",
    "check",
    "check_crystallographic_certificate",
    "check_exponential_certificate",
    "check_file",
    "check_instability_certificate",
    "check_krawczyk_certificate",
    "check_linear_motion_certificate",
    "check_linear_program_certificate",
    "check_markov_certificate",
    "check_network_certificate",
    "check_partial_derivative_certificate",
    "check_rank_certificate",
    "check_routh_hurwitz_certificate",
    "check_spectral_certificate",
    "check_stability_certificate",
    "check_state_certificate",
    "in_words",
    "main",
    "read",
    "recording",
    "report",
    "unbounded",
]
