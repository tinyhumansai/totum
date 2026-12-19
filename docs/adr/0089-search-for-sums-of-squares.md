# 89. Search for sums of squares with an optional solver

- **Status:** Accepted
- **Date:** 2026-12-19

## Context

The exact search chooses linear combinations of facts and squares. Finding the
squares themselves can require choosing among many ways to split the polynomial's
coefficients across a matrix. [ADR 26](0026-search-further-for-proofs.md) kept a
numerical solver out of that search. [ADR 76](0076-say-what-a-claim-rests-on.md)
allows optional search packages when Totum checks every candidate exactly.

## Decision

`show(claim, sos=True)` opts into CVXPY with Clarabel through the `sos` extra.
The finder imports CVXPY when an eligible claim reaches the solver. It searches for
a symmetric Gram matrix with the largest minimum eigenvalue to give rounding some
room. Each monomial coefficient constrains the sum of a disjoint group of matrix
entries. Following [Peyrl and Parrilo (2008)](https://web.mit.edu/parrilo/www/pubs/files/PeyrlParrilo-ComputingSumOfSquaresDecompositionsWithRationalCoefficients.pdf),
the finder rounds entries to rationals with denominators at most 10,000 and projects
each group back to its exact coefficient constraint. Exact elimination then
produces positively weighted squares when the projected matrix is positive
semidefinite.

The prover checks the result through its supplied-decomposition path. The same
proof certificate replays with the standard-library checker. The extra has no
role in replay, and the base install and the usual `show` search work without it.

## Alternatives and limits

A required solver would add dependencies to every installation. An automatic
solver call after the ordinary search would make existing proofs and failures
depend on the environment. An in-tree Python SDP solver would add a numerical
solver to maintain. CVXPY supplies the model and Clarabel solves it with
semidefinite constraints. The exact base search remains available without either.

The first version handles global polynomial nonnegativity without premise
multipliers. To bound matrix size, it tries at most 48 monomials before filtering
by unit. Rounding can fail on the boundary of the semidefinite cone. The finder
requires a rational decomposition that passes the exact check, so it can refuse
a true claim.
