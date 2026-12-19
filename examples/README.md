# Examples

Complete programs, checked in CI. Start with `combustion.totum.py`: it is the shortest tour of
the language.

```sh
uv run totum examples/combustion.totum.py   # check one program, then run its @main
uv run totum examples                      # check them all
```

Each program starts from its `@main` function, which is called last, and only if every
claim in the file held. Look for the comment `# Prints:` just above `@main`: it shows exactly
what the program prints, so you can see the result without running anything. A test runs each
program and fails if that comment is out of date.

| Program | What it shows |
| --- | --- |
| [`bigger_term_by_term.totum.py`](bigger_term_by_term.totum.py) | Claims that one side is larger than the other because each part of it is: two sums each cubed, and a quotient of products. |
| [`by_cases.totum.py`](by_cases.totum.py) | Proofs with an `if` on unknown numbers: a rope that only pulls, the larger of two lengths, and a push forwards or backwards. Each is shown on every path. |
| [`carbon_monoxide_and_steam.totum.py`](carbon_monoxide_and_steam.totum.py) | A reaction that average bonds get wrong, worked out from electrons, and `mix` of `strange_mixtures` weighing molecules by them. Takes several minutes. |
| [`combustion.totum.py`](combustion.totum.py) | Burning methane. Check this with `uv run totum examples/combustion.totum.py`. |
| [`anthracene.totum.py`](anthracene.totum.py) | Anthracene, with 66 outer electrons, from its nuclei and electrons: pushes that are certain to be small are left out, and the bound grows to cover them. Takes about a minute and a half. |
| [`benzene.totum.py`](benzene.totum.py) | How much stronger benzene is than its bonds, from its nuclei and electrons. Takes about a minute. |
| [`bouncing_ball.totum.py`](bouncing_ball.totum.py) | A ball that bounces is never above where it was dropped: a proof through every flight and every bounce. |
| [`bounces_add_up.totum.py`](bounces_add_up.totum.py) | A ball that bounces for ever travels a finite way: three inductions, one resting on the other two, for every bounce. |
| [`series_bounds.totum.py`](series_bounds.totum.py) | A geometric sum, and the tail of a power series, are bounded after any number of terms, with a bound on the coefficients. |
| [`bond_strengths.totum.py`](bond_strengths.totum.py) | How strongly four small molecules hold together, found in four ways and measured. Takes about a minute. |
| [`nothing_runs_out.totum.py`](nothing_runs_out.totum.py) | A reaction never uses up all of what it runs on, no part of an epidemic goes below zero, and a cup of coffee never cools past the room, for every rate. |
| [`a_coexistence_sample_moves_nearer.totum.py`](a_coexistence_sample_moves_nearer.totum.py) | A finite enclosure checks one positive start moving closer to coexistence in a three-coordinate model. |
| [`a_small_population_keeps_falling.totum.py`](a_small_population_keeps_falling.totum.py) | An abstract population starting below its growth threshold eventually stays below any positive margin for as long as the motion continues. |
| [`capillary_rise_has_a_limit.totum.py`](capillary_rise_has_a_limit.totum.py) | The exact ideal capillary balance bounds the rise of water under stated ranges for a cylindrical tube. |
| [`mutual_limitation_bounds_two_populations.totum.py`](mutual_limitation_bounds_two_populations.totum.py) | A pair of abstract populations stays inside a bounding box when the product of self-limitation terms exceeds the product of mutual effects. |
| [`one_resource_limits_competitors.totum.py`](one_resource_limits_competitors.totum.py) | A weighted combination cancels the shared resource and bounds the second population once its margin is reached. |
| [`overfishing_empties_the_stock.totum.py`](overfishing_empties_the_stock.totum.py) | Constant extraction above the maximum growth rate gives a deadline for an abstract stock to reach zero. |
| [`prey_with_a_refuge.totum.py`](prey_with_a_refuge.totum.py) | A refuge and the carrying capacity bound an abstract prey population, with a proof for every case and a checked sample trajectory. |
| [`three_reservoirs_keep_their_contents.totum.py`](three_reservoirs_keep_their_contents.totum.py) | Three abstract pools exchange material, keeping every pool positive and their total fixed. |
| [`two_stream_countercurrent_exchange.totum.py`](two_stream_countercurrent_exchange.totum.py) | The corresponding ideal heat exchangers show how the direction of flow changes transfer between two streams. |
| [`two_stage_recurrence_grows_by_lam.totum.py`](two_stage_recurrence_grows_by_lam.totum.py) | An abstract two-stage recurrence grows by at least a factor that meets its exact coefficient condition. |
| [`common_molecules.totum.py`](common_molecules.totum.py) | Unit tests for common molecules, one claim per line. |
| [`counting_levels.totum.py`](counting_levels.totum.py) | A search for laws about how many levels a flat molecule can have: which were proved, which are open, and which needed a large molecule to break. It keeps a [record](counting_levels.jsonl). |
| [`find_what_lasts.totum.py`](find_what_lasts.totum.py) | From the law of gravity alone, what never changes as a planet goes round, and why a body that is fast enough never comes back. Both are found, and then proved. |
| [`a_spring_goes_round.totum.py`](a_spring_goes_round.totum.py) | A stiff spring is followed for one turn, its energy says that it is then exactly where it began, and so it goes round for ever, with no long simulation. |
| [`a_scallop_gets_nowhere.totum.py`](a_scallop_gets_nowhere.totum.py) | A swimmer with one hinge ends each stroke where it began, because its speed over the stroke adds up to nothing: Purcell's scallop theorem, shown with `returns`. |
| [`does_it_come_back.totum.py`](does_it_come_back.totum.py) | Throw a body up from a planet. One method says for every start whether it comes back, always stops, and is never wrong, also at just the speed to escape. |
| [`do_they_part.totum.py`](do_they_part.totum.py) | Two bodies pull on each other in a plane. One method says for every exact start whether they stay within some distance or part for good. Takes about 20 seconds. |
| [`follow_an_orbit.totum.py`](follow_an_orbit.totum.py) | Motions without a formula, followed with a bound on each error: planets with many speeds to their far ends, and three bodies from a row to a triangle. |
| [`every_case.totum.py`](every_case.totum.py) | Proofs about motion for every mass, distance, and speed: energy lasts, escape is for ever, and the two steps of that proof are joined. |
| [`heating_water.totum.py`](heating_water.totum.py) | Building on the library: how much methane does it take to heat a bath? |
| [`inventing_forces.totum.py`](inventing_forces.totum.py) | A search for forces that make two bodies keep a rhythm: which guesses broke, on which force, and which are left. It keeps a [record](inventing_forces.jsonl). |
| [`products_of_facts.totum.py`](products_of_facts.totum.py) | Claims that need a product of three given facts, such as `(a - b)**3 >= 0` from `a >= b`, shown with no help. |
| [`proton_thief.totum.py`](proton_thief.totum.py) | Predicting which molecule takes a proton from which, from their electrons alone. Takes about half a minute. |
| [`redox.totum.py`](redox.totum.py) | Ions, half-reactions, and isomers. |
| [`reading_a_genome.totum.py`](reading_a_genome.totum.py) | Reads a made-up genome, as 23andMe gives it, and says what is known of five variants in it: copies, and what was measured about each molecule, with sources. Never health. |
| [`searching_graphs.totum.py`](searching_graphs.totum.py) | A small search for laws about flat carbon molecules, which keeps each guess and what broke it in a [record](searching_graphs.jsonl). |
| [`shortcuts.totum.py`](shortcuts.totum.py) | Why formulas are worth having: they give what nature does without following every step. |
| [`spin_keeps_a_distance.totum.py`](spin_keeps_a_distance.totum.py) | The lemma of `central_pulls` on its own: with spin squared at most r^2 times speed squared and an energy of at most 0, a body at one moment is at least l2 / (2 mu) from the centre. A bound from below, not a distance reached. |
| [`nearby_motions_drift_apart.totum.py`](nearby_motions_drift_apart.totum.py) | Two paths of one law, one of them pushed a little: Gronwall's inequality bounds how far apart they get, with and without the exponential. |
| [`the_limit_of_a_row.totum.py`](the_limit_of_a_row.totum.py) | Two numbers that are within `first / 2^n` of each other for each n are the same: a claim for each n, shown with one n that is large enough. |
| [`logistic_growth.totum.py`](logistic_growth.totum.py) | A logistic population starting above a positive lower bound and below carrying capacity approaches capacity. |
| [`sliding_puck.totum.py`](sliding_puck.totum.py) | A puck on ice that nobody has measured: its speed settles at some number, and unless that is zero, it passes every mark. |
| [`strange_mixtures.totum.py`](strange_mixtures.totum.py) | Mixing things nobody told Totum about: what it predicts from bond energies, or from electrons if every molecule is listed, and where it is wrong. Change its last lines to try your own. |
| [`why_methane_condenses.totum.py`](why_methane_condenses.totum.py) | What holds molecules together that have no charge, no dipole, and no hydrogen bond. Takes about four minutes. |
| [`world_in_time.totum.py`](world_in_time.totum.py) | Sand sinks through whirling water, followed through time and back to the start. |
| [`a_bullet_on_a_train.totum.py`](a_bullet_on_a_train.totum.py) | Einstein's bullet fired forward on a fast train: two speeds below light's always add up to one below light's, proved for every pair. |
| [`a_light_clock.totum.py`](a_light_clock.totum.py) | Einstein's light clock: light that bounces on a moving train ticks slower by exactly gamma, for every speed and height. |
| [`a_torch_on_a_train.totum.py`](a_torch_on_a_train.totum.py) | Light shone from a train at any speed below c moves at exactly c, seen from the ground. |
| [`lightning_on_the_platform.totum.py`](lightning_on_the_platform.totum.py) | Einstein's lightning at both ends of a platform: at once on the platform, not at once on the train, for every speed; all agree on the interval. |
| [`black_holes_are_not_cold.totum.py`](black_holes_are_not_cold.totum.py) | Hawking's view of 1973, that black holes are at zero temperature, broken by the first law of black holes and the second law of heat: a black hole must be warm and must shine, for every mass. |
| [`hawking_radiation.totum.py`](hawking_radiation.totum.py) | Hawking radiation: from the entropy of a black hole, its temperature by the first law of heat, why smaller holes are hotter, why the edge shrinks, and the life of M^3, for every mass and every value of the constants. |
| [`the_twins.totum.py`](the_twins.totum.py) | Einstein's twins: the one who travels comes home younger, for every speed. |

## Experiments

[`experiments/`](experiments/README.md) holds famous experiments, each one run against the
library in `src/lib/`.

## Writing a new example

- Give it a docstring that says what it shows.
- Put every claim in a `@theorem`, a `@law`, or a top-level `assert`, with a comment on where
  any measured number comes from.
- Print only from the function marked `@main`, and copy what it prints into a `# Prints:`
  comment above it. `uv run pytest tests/test_checker.py -k prints` tells you if it differs.
