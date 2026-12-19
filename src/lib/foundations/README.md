# foundations

The tools every other layer reaches for: the exact constants, calculus with bounds, probability, errors, matrices, tensors, variational search, simulation, and special relativity. Some programs build on others: `spacetime` uses `constants`, `variation` and `tensors` use `matrices`, `columns` uses `calculus`, `errors` uses `calculus`, `probability`, and `simulation`, and `simulation` uses `oscillations` (in `motion`) to check its time steps. Everything else here stands alone.

| Program | What it claims |
| --- | --- |
| [`calculus`](calculus.totum.py) | Derivatives and integrals with guaranteed error bounds, and no step size (product rule, fundamental theorem). |
| [`columns`](columns.totum.py) | Formulas of many numbers at once, and how fast the result changes with each of them. |
| [`constants`](constants.totum.py) | Exact SI values, the gas and Faraday constants, measured constants, and named Earth radii with their sources and meanings. |
| [`counting`](counting.totum.py) | What counts as a number of things: 0 and 1 do, `False` and `True` do not. Programs with a count in them call it first. |
| [`crystals`](crystals.totum.py) | A rotation of a 2D or 3D periodic lattice has order 1, 2, 3, 4, or 6, checked by its exact trace. |
| [`errors`](errors.totum.py) | How far off a result is likely to be: scatter that shrinks when repeated, offsets that do not, and errors passed through a formula. |
| [`matrices`](matrices.totum.py) | Matrices as states and measurements: observables, unitary changes, Pauli matrices, and eigenvalues within bounds. |
| [`probability`](probability.totum.py) | Chance: a distribution adds up to 1, independent chances multiply, and rare events follow Poisson. |
| [`simulation`](simulation.totum.py) | Dice for single events and small time steps for smooth change, checked against exact answers. |
| [`sources`](sources.totum.py) | The named editions used for physical measurements. |
| [`spacetime`](spacetime.totum.py) | Special relativity without gravity: the same interval in every frame, time dilation, and length contraction. |
| [`tensors`](tensors.totum.py) | Tables with many indices, and quick sums of their products, within rounding that is bounded. |
| [`variation`](variation.totum.py) | Finding the lowest state by guessing and then bounding what the guess is worth; no state is below the lowest. |

## How to check

```sh
uv run totum src/lib/foundations
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
