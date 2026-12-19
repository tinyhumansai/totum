# Finite Markov chains

`markov_chain` takes a finite square transition matrix. Each entry is an exact nonnegative
probability, and each row sums to one. State numbers are the row and column positions, starting at
zero. The transition matrix is also the complete definition of the chain.

```python
from fractions import Fraction
from totum import markov_chain

chain = markov_chain(
    [
        [1, 0, 0],
        [Fraction(1, 2), 0, Fraction(1, 2)],
        [0, 0, 1],
    ]
)
print(chain.absorption([2]))
```

This prints `vector(0, 1/2, 1)`. `absorption(targets)` solves the first-step equations for the
probability of reaching any target. `hitting_time(targets)` solves them for the expected number of
steps. Every state must have a positive-probability path to a target; this makes the finite solution
unique. Before returning either result, Totum checks the equations by substitution and asks the
independent checker in `certificates.py` to check a rational certificate. A certificate can also be
made with `chain.certificate(kind, targets, values)` and checked with
`check_markov_certificate(certificate)`.

`stationary(values)` checks a proposed stationary distribution by verifying nonnegative entries,
normalization, and `values * transition == values`. It does not find the distribution or claim that
it is unique. `stationary_distribution()` solves for a stationary distribution and checks it by
substitution. It requires a unique solution, as in an irreducible finite chain.

`continuous_markov_chain` takes a generator matrix: rates between different states are nonnegative,
and every row sums to zero. Absorption probabilities, expected hitting times, and stationary
distributions use exact uniformization, with the largest exit rate. The expected hitting time is
returned in the units of the generator rates.

`expectation(probabilities, values)` returns the weighted sum for a finite distribution. Concrete
weights must be nonnegative and sum to one. Symbolic Totum formulas remain symbolic only when the
prover can show that each weight is nonnegative and that they sum to one. For example, these
constraints may be supplied with `given(...)` inside a theorem. If either claim cannot be proved,
the expectation is refused; a symbolic expression is not treated as a probability merely because it
was passed in that position.

`finite_state_projection_bound(outward_rate, duration)` returns
`min(1, outward_rate * duration)`. The rate may be one uniform bound for every retained state, or a
list of bounds, one for each retained state; the largest list entry is used. Each supplied bound
must bound the total rate of jumps from that state to any state outside the retained set throughout
the interval. Integrating the outward flux bounds the probability of having left the set by that
time. This is a cumulative escape bound, not an error bound for each retained state's probability.

`finite_state_projection_certificate(outward_rates, initial, duration)` writes this argument down
for exact rational data. Its certificate contains the per-state outward-rate bounds, a normalized
initial distribution supported on the retained states, the duration, and the computed bound. The
independent `check_markov_certificate` verifies the dimensions, nonnegativity, normalization, and
`min(1, max(outward_rates) * duration)` exactly. The outward-rate bounds are premises supplied by
the caller: the checker cannot establish them against an infinite countable process. No transition
rates within the retained set are needed for this conservative flux bound.

## Two-state relaxation

`two_state_relaxation(forward, reverse)` gives the equilibrium population of state 1 and the
exponential decay rate of the deviation from it. Forward goes from state 0 to state 1.

```python
from totum import two_state_relaxation

population, rate = two_state_relaxation(2, 3)
print(population, rate)
```

This prints `2/5 5`. If the initial population is `p0`, its value at time `t` is
`population + (p0 - population) * exp(-rate * t)`. The other population is its complement.
The library program `self_polarizing_beams` checks this solution against the master equation
for arbitrary rates and initial populations with a replayable proof.

The rates must be nonnegative and their sum must be positive. Either direction can have
zero rate, giving an absorbing state. Use numbers in the same time units or quantities
in inverse time. For formulas, the signs must follow from the current givens.

The finite-chain matrix solvers use exact rational arithmetic. The matrix solvers require concrete transition rates and
probabilities, and there is no CME-specific state projection solver; callers supply outward-rate
bounds and the certificate proves only the stated consequence of those premises.
