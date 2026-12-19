---
description: Show that one motion from an exact start exists, is the only one, and stays inside boxes, with a proof the checker redoes.
---

# One motion from an exact start, in boxes

`reaches` follows every motion from a box to a goal at one moment. It says nothing of the time between.
A return map, a twist map, or a section of a flow needs more: *the solution of `x' = f(x)` from this
exact start exists, is the only one, and stays in these boxes for the whole interval.* `encloses` says that.

```python totum
# A weight on a spring: x changes at v, and the spring pulls v back by x.
x, v = unknown("x"), unknown("v")
spring = [(x, v), (v, -x)]


@theorem
def the_spring_after_one_unit():
    """Let go from 1 at rest, after one unit it is near cos 1, at -sin 1."""
    return encloses(
        spring,
        start=[x == 1, v == 0],
        time=1,
        steps=100,
        goal=[x > exact("0.5402"), x < exact("0.5404"), v < -exact("0.8414"), v > -exact("0.8416")],
        always=[x > 0, x < 2],
    )
```

The exact answer is `x = cos 1 = 0.54030...` and `v = -sin 1 = -0.84147...`. The program does not
know that. It follows the motion in boxes, and the checker works every box out again.

| Write | What it does |
| --- | --- |
| `encloses(rates, start, time, goal=[...], always=[...], digits=12, steps=1)` | shows that the motion exists, is the only one from `start` for the whole `time`, meets `always` at every moment from 0, and meets `goal` at the end |
| `enclosure(rates, start, time, of=[...], digits=12, steps=1)` | gives claims for `goal`, as bounds of each formula in `of` at the end. It shows nothing by itself |

- `rates` is as for [`lasts`](every-case.md) and takes sums, products, divisions, `exp`, and `log`.
  To write a division or log, establish its domain, for example with `given(x > 0)` around `log(x)`.
  The checker establishes the domain again in every box, including for a log or denominator that cancels.
- `start` has one claim `x == number` for each unknown. An unknown that has no rate never changes, and needs one too.
  It is not a box. For a box of starts, use [`reaches`](orbits.md). What is given, and what each unknown is
  `above`, has to be true there, or the theorem is about no motion.
- `time` is an exact number above zero, as `within` is for `reaches`.
- `goal` and `always` have claims with `<`, `<=`, `>=`, `>` about polynomials. Not `==`, and not `!=`.
- `steps` is how many steps to use at least. More of them make the boxes narrower, and take longer. The search
  takes more where it has to. `digits` says how fine the ends of the boxes are: multiples of 1 / 16^digits. For
  `reaches`, `steps` is the most steps to take, and how long one is follows from its `digits`.

## What it says

The checker prints, for the theorem above:

```text
x changes at the rate v
v changes at the rate -x
there is one motion from the start, and it goes on for the time 1
at first: x - 1 == 0 and v == 0
so, at the moment 1: x - 2701/5000 > 0 and -x + 1351/2500 > 0 and -v - 4207/5000 > 0 and v + 526/625 > 0
so, at every moment up to 1: x > 0 and -x + 2 > 0
```

Read the line "there is one motion". It says two things, and both are shown: a solution exists for the whole
time, and no other solution starts at the same place. The last two lines are true of that one.

## How it works

The search is a guess. The checker is `_check_encloses` in `certificates.py`, and it works everything out with whole
numbers and intervals. A step has a time `h`, a box `B`, and an end `E`, with one part of each for every unknown that
moves.

1. Where it begins is in the box. The first step begins at the start, which is one point.
   Each later step begins at the end of the one before.
2. The box holds the path. An interval `F` holds each rate at every point of `B`. The checker asks that the start
   plus `h F`, and the start itself, are in `B`. So the map `x -> y + the integral of the rates along x`, from 0 to
   `t`, takes each path that is in `B` to a path that is in `B`. This is the Picard step.
3. The map shrinks. With `L` the greatest, over the unknowns, of the sum of the largest sizes of the slopes of the
   rate in each unknown, over `B`, the checker asks that `h L < 1`. The mean value theorem makes each rate change by at
   most `L` times the largest change of a place, so the map shrinks distances by `h L`. By Banach's fixed point
   theorem there is one fixed path, and it is a solution. It is in `B` for the whole step.
4. The rates are smooth where defined, so two solutions that meet are the same from there on.
   So the one solution through the start exists to the end of the steps, and the sum of the times has to be the
   `time` that the statement says.
5. The end. At the end of a step the path is in `y + h F`, and also in `y + h (rate at y) + h^2 / 2 G`, where `G`
   holds the change of the rate along the path in `B` (Taylor's theorem with the integral remainder). And it is in
   `B`. The certificate gives an `E` that holds all of those, and the checker asks that it does. That `E` is where the
   next step begins.
6. The claims. Each claim of `goal` is shown from an interval that holds its formula at every point of the last
   `E`. Each claim of `always` is the same, for the box that holds all `B` of all steps. An interval can be wider
   than the true range, so a true claim that is finer than the boxes is refused.

All numbers in the file are exact fractions, as strings. A float, `1e3`, or a fraction with a zero below is refused.

For each step box, the checker encloses every reciprocal, exponential, and log in the rates and
their arguments. Reciprocals use the interval endpoints, and monotonicity reduces the other two
to rational series bounds at the endpoints. The checker uses the chain rule to bound the slopes
for the Picard step and the change of each rate for the second-order endpoint.

## Limits

- A formula of the rates may not be picked by what is given about something that moves, or by what it is
  `above`, as with `max(x, -x)` in `with given(x > 0):`. `encloses` asks each such choice again without that,
  and refuses the motion if it is no longer shown, as [`reaches`](orbits.md#limits) does.

- An enclosure follows one exact start for one stretch of time. In `joined`, it can be the first link
  that advances time. The next link starts with the enclosure's `goal` and `always` claims at the
  certified endpoint. A theorem of `lasts` can prove which claims continue from there.
- The boxes are not Taylor models. The end of a step is of the second order in `h`, and the boxes lose accuracy
  to the wrapping effect of intervals. The spring above needs 100 steps for four digits, and 1000 for six. For a box
  of starts, or for many digits, `reaches` is better.
- Rate boxes must keep every log argument positive and every denominator away from zero.
  The checker can refuse a step if its box is too wide to establish these conditions.
  It accepts exponential arguments up to 1024. Its scalar series bounds round outward on a grid
  of size 2⁻⁹⁶, separately from the grid for state boxes. Roots with a restricted domain, waves,
  and integrals are unsupported in rates. Bounds in `goal`, `always`, and `of` take polynomials.
- No collision. A motion that goes off to infinity in the time, or that gets too wide to follow, is refused, with
  "no step could be followed".
- Not in the time between. The claims of `always` are about boxes. They say where the motion is, and not when it
  is there.
- A float run is not a proof. The tests compare the boxes with a numerical path, and that comparison is a check on
  the checker. It shows nothing by itself.
- The Picard step is the standard one for a fixed `h`. It does not search for the longest step, and the search takes
  `h L` at most one eighth, to keep the boxes narrow. The checker takes any `h L` below 1.

See [ADR 43](../adr/0043-enclose-a-motion-in-boxes.md) for why it is built so.
