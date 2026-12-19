# 88. Certify convergence to a named equilibrium

- **Status:** Accepted
- **Date:** 2026-12-19

## Context

[ADR 25](0025-prove-that-something-settles.md) proves that a monotone formula has a greatest
floor or least ceiling. A named equilibrium needs an argument that the motion continues.
A finite-time goal for each positive margin may say only that the motion reaches the
goal or ends first.

## Decision

`settles_at` uses `lasts` to bound every coordinate of an autonomous polynomial motion in a
closed box. Every maximal forward solution from the stated starting region continues for
all time by local existence and uniqueness and continuation in a compact set.
The box needs to contain every such solution, including its accumulation points. The
invariant proof need only apply to the stated starts.

Check that the named point is stationary and minimizes the Lyapunov polynomial on the
box. Check that the first derivative along the vector field is nonpositive. The Lyapunov
value along the solution decreases to a finite limit and is constant on the omega-limit
set. The set is nonempty and invariant, so the first derivative and every successive
derivative along the field vanish there. If a finite list of these equalities forces the
named point, every accumulation point is that point. Compactness gives convergence of
the whole solution. This is the singleton case of LaSalle's principle with an algebraic
sufficient condition for isolation. [Khalil, *Nonlinear Systems*, §4.2](https://lewisgroup.uta.edu/Lectures/hassan%20Khalil%20Nonlinear%20Systems%20%283rd%20Edition%29.pdf#page=144)

The independent checker replays the invariant, recomputes the derivatives, and checks the
equilibrium, minimum, sign, and isolation proofs with their allowed premises. It derives
the eventual two-sided margin claim from the named point. Polynomial weak inequalities
and equalities carried by `lasts` pass to that point by closure. The scalar half-gap step
continues to use ordinary theorem substitution.

## Alternatives

A generic rule combining `happens` at arbitrarily small margins would need a separate
proof of continuation. Checking arbitrary invariant subsets of a derivative's zero set
would require a more general witness and a larger replay rule. A finite derivative list
uses the same exact polynomial proof machinery as the strict Lyapunov case. Order is
capped at four beyond the first derivative to bound the number of differentiation passes.
