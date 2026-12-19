# ADR 88. Check exponential tails of integrals

A proof of an improper integral must show that the values over finite intervals
converge. An integral to positive infinity uses the same antiderivative and
derivative identity as a finite integral. Its proof file writes `null` for the
upper end. The independent checker computes the limit from the antiderivative.

For each parameter-dependent term the checker verifies an affine exponent with
negative rational net slope across the exponential factors. It then uses the
exponential series to bound a polynomial of degree d times a decreasing
exponential by C/t for t at least 1. Sine and cosine have absolute value at
most 1, so wave factors fit the same bound. Terms independent of t survive in
the limit. This keeps the proof format free of claimed limit values and makes
the convergence check finite. A generic limit witness would need its own
language for quantifying over finite upper ends and proving a bound past each
threshold.

Polynomial change of variables uses a pair of ordinary integral atoms. The
checker determines their integrands by differentiation and compares their
endpoint values in the surrounding proof. A distinct change-of-variable
certificate would duplicate those checks in this fragment. Adjacent intervals
use the same endpoint calculation.

Theorem placement substitutes into the independently computed value of an
integral whose domain is unconditional. When an integral needs an interval
proof, its value can depend on which hypotheses are available at the
destination. Such integrals still use their own proof steps.
