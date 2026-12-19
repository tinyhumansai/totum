# Check elementary rates in motions

`encloses` and `reaches` can certify motions with exponential, logarithmic, and
reciprocal rates. The certificates still carry rational boxes or polynomial tubes.
Replay establishes the bounds from the rates and the argument boxes or tubes.

## Decision

For an exact start, keep the Picard box check and its second-order endpoint bound.
Evaluate derived atoms in dependency order. Use reciprocal endpoints away from zero.
For exp and log, use monotonicity and bound the values at the endpoints. Bound exp
with its positive Taylor series after scaling the argument, then square and invert as
needed. For log, scale by a power of 2 and sum the odd series in `(x - 1)/(x + 1)`.
Both series have geometrically bounded tails. Apply the chain rule to the rates to
check contraction and to bound the second time derivative.

For a box of starts, keep the polynomial and remainder that depend on the initial
state. At initialization and after turning the errors, compose each exp or log with
its argument tube by Taylor expansion around the constant coefficient. Give the
coefficients rational bounds. Add an outward bound on the Lagrange remainder and
use the tube product to account for discarded terms, rounding, and input errors.
Use a constant model from the endpoints for a log when the argument width makes
the Taylor tail too wide. For division, keep the existing reciprocal model and
check its residual against the denominator. Between starts use the chain rule to
propagate these atoms with the other tubes.

A positive log argument is a condition of every step. A log that cancels stays in
the atom table so that it retains this condition. Proof replay checks the models
and the conditions using only the standard library.

## Alternatives

Interval-only evaluation throughout `reaches` would lose the dependence on the
starting state that its tubes preserve. Replacing the exact-start boxes with the
tube solver would change how `always` is checked and how the step and precision
options behave. The existing solvers can each keep their current proof structure.

The polynomial plus remainder arithmetic follows [Makino and Berz's Taylor model
description](https://www.ijpam.eu/contents/2003-6-3/1/1.pdf). For comparison, the
[CAPD::DynSys design](https://arxiv.org/abs/2010.07097) uses automatic
differentiation for higher Taylor coefficients and a validated enclosure for
integration. Totum uses rational replay and keeps its existing step rules.
