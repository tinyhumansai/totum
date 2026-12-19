---
description: Show a theorem about a motion with no formula, for every start in a box, by following it in steps with a bound on each error.
---

# Following every motion from a box

Most motions have no formula. A simulation follows one of them in steps, and what it says is nearly true.
`reaches` follows them in steps too, with a bound on each error. So it shows a theorem, and for every start in a box
at once.

```python totum
# A spring that pulls back with the cube of how far it is drawn out.
x, v = unknown("x"), unknown("v")
stiff = [(x, v), (v, -2 * x**3)]


@theorem
def it_comes_to_the_middle():
    """Let go between 1 and 1.1, it comes to the middle within 2 units."""
    return reaches(stiff, start=[x >= 1, x <= exact("1.1"), v == 0], goal=[x == 0, v < 0], within=2)


@main
def how_fast_it_is_there():
    """Print bounds on the speed in the middle, for a start at 1."""
    for claim in arrival(stiff, start=[x == 1, v == 0], goal=x == 0, within=2, of=[v]):
        print(claim)
```

It prints:

```text
10000000000013/10000000000000 + v >= 0
- 9999999999987/10000000000000 - v >= 0
```

This is a spring that pulls with the cube of how far it is drawn out. By its energy, the speed in the middle is
exactly -1, and the program found that to 12 digits without being told.

| Write | What it does |
| --- | --- |
| `reaches(rates, start=[...], goal=[...], within=2)` | shows that every motion that starts so comes to the goal |
| `arrival(rates, start=[...], goal=[...], within=2, of=[...])` | gives bounds that `reaches` can show for that moment, as a list of claims |

- `rates` is as for [`lasts`](every-case.md).
- `start` says where each unknown with a rate begins: between two numbers, or at a formula in unknowns that never
  change. Those need two numbers too, with `with given(x0 >= 1, x0 <= 2):` around it. Then the goal can speak of where
  a motion began, as in `x < x0 / 2`.
- What is given about an unknown that moves is about the start, and so is what it is `above`. Some state in the
  box has to meet them, or the theorem is about no motion: `with given(x > 0):` around a start at `x == -1` is
  refused. The middle of the box is tried first, and then any state.
- `goal` has claims that are all true at one moment. One of them can be an equality, and then that is the moment. Each
  motion in the box may have its own.
- `within` is how long to look. To say *when*, add a clock: `(t, 1)` to the rates, `t == 0` to the start, and `t == 5`
  to the goal.
- `digits=12` is how exact each step is, and `bends=3` how well a wide box is followed. More of either takes
  longer.
- `steps=10000` is the most steps to take, up to 100000. A step is as long as `digits` allows, so more steps do
  not make it more exact, as `steps` of [`encloses`](flows.md) does. A long motion needs more of them, and is told so.

`arrival` shows nothing by itself. It is for finding out what to claim. Its claims, or rounder ones, go into the goal of
`reaches`, and that is a theorem that [`joined`](every-case.md) can put together with others: until here it is followed,
and from here on an energy keeps it in.

It also shows that no motion in the box ends before the goal, as at a collision.

[`follow_an_orbit.totum.py`](../../examples/follow_an_orbit.totum.py) follows a hundredth of a unit of speeds of a planet to
the far ends of their orbits, and three bodies from a row to a triangle.

## How it works

Each number that changes is a polynomial in time, within one step, and in the place of the start within its box. Around
the polynomial is a tube, and the number never leaves that. A root, a reciprocal, an exponential, or a log is one
more such number with a rate of its own, given by the chain rule. So only sums and products are left, and those are done in whole numbers. What is rounded or left out
makes the tube wider.

At the start and whenever the errors are turned, the checker verifies the initial tubes for
these derived numbers. It recomputes the exponential and log models from the argument tube,
using a Taylor polynomial of degree at most 10 and an explicit bound on the tail. When a positive
log argument has a wide range it can use a constant polynomial with a remainder covering the
range. For a reciprocal it bounds the residual of multiplying the proposed polynomial by the
denominator and subtracting 1, then divides by a lower bound on the denominator's magnitude.

Why a step is right. Take a width for each tube. Anywhere in all of them, no number moves away from its polynomial
fast enough to get out within the step. So none can be the first to leave.

Why it does not get lost at once. Two things would make a box grow without need:

- A box of starts is stretched and turned. As the polynomials keep where in the box a motion began, that costs nothing.
  Only what bends more than `bends` is an error. Makino and Berz call this a Taylor model.
- Errors are stretched and turned too. They have a box of their own, which is laid along the directions in which they
  grow, after each step. Lohner found this in 1987. Without it, errors around a planet grew 400 times in each
  unit of time.

Why a close pass does not stop it. Two bodies that nearly meet have a small gap, between places that are not small.
The law of gravity has the square of that gap, and written out, x² - 2xy + y² is three large numbers that cancel. A
bound on each is far too wide for what is left. So the gap x - y gets a tube of its own, made from those of x and y,
and the rates are written with it. You need not do anything for this. The checker puts each gap back, to see that the
rates are still yours. The decision is [ADR 70](../adr/0070-follow-the-gap-between-two-that-are-close.md).

The search is not trusted. The polynomials, the steps, and the widths are guesses. `reaches` writes them down as a
[certificate](certificates.md), and is true only if the checker accepts it, which it asks each time. The checker needs
a tenth to a third of the time.

## How exact it is

| Motion | What came out | Time |
| --- | --- | --- |
| the stiff spring above | when it is in the middle, 1.31102877714..., to 11 digits. It is half of a number of Gauss | 0.1 s |
| half an orbit, from one start | its far end, to 12 digits | 1 s |
| half an orbit, for speeds from 1.1 to 1.11 | a far end from 1.53 to 1.606. The exact ones go from 1.5316 to 1.6047 | 2 s |
| three bodies on the figure of eight, for all of its 6.3259 units of time | each is back where it began, with its speed, to within 0.0000001 | 30 s |
| two bodies let go 1 apart, through a pass at 0.0101 | when they are back, 1.59466, to within 0.0000025. By Kepler it is 1.5946563 | 5 s |
| the same, through a pass at 0.0025 | 1.57671, to within 0.00001. By Kepler it is 1.5767053 | 7 s |
| three bodies of mass 3, 4, and 5 let go from a triangle with those sides, to the time 2 | past the moment when two of them are 0.0097 apart | 36 s |

The far ends are known from energy and spin, which the program did not use.

For a long time, the stiff spring was let go at 1 with a clock, and followed to a time on it. One turn takes 5.244.

| Until | Asked for | How well its place is known | Steps | Time |
| --- | --- | --- | --- | --- |
| 5, one turn | nothing more | to within 0.00000000005 | 29 | 0.1 s |
| 200, 38 turns | nothing more | to within 0.00000014 | 1153 | 3 s |
| 400, 76 turns | nothing more | to within 0.0000005 | 2309 | 6 s |
| 1000, 191 turns | nothing more | to within 0.000013 | 5769 | 15 s |
| 1200 and more | nothing more | lost after 1150 to 1230, as the tube grows too wide | | 13 s |
| 400 | `digits=24` | to within 0.0000000000000001 | 2713 | 15 s |
| 2000, 381 turns | `digits=24, steps=14000` | to within 0.00000000000000005 | 13584 | 80 s |

The time is that of `reaches`, with its check. `arrival` takes two thirds of it.

## Limits

- It is about a box, and for a while. It does not say what comes after. If motions drift apart, errors grow as
  they do, so each further stretch of time needs more digits. For ever needs something else, such as `lasts`.
- It takes 10000 steps at most, or as many as `steps` says, up to 100000. If they run out, it says so, with how many
  steps all of `within` takes: "ran out of steps after 1472.454 of the time in `rates`: 10000 steps were taken, and
  the motions were still followed. With steps as long as these, all of `within` takes about 14000 steps: ask for more
  with `steps=14000`, or lower `within` if the goal comes sooner." That is not the same as losing track, and more
  digits do not help it.
- Each step is in the certificate, so a long proof is a large file. For the figure of eight, take the
  initial conditions and rates from `examples/follow_an_orbit.totum.py`, add a clock starting at zero,
  and use `reaches` with `digits=9`, `bends=4`, and `within=exact("6.33")`. The goal is clock
  time 6.3259 with every position and velocity within 0.0002 of its starting value. The 106-step
  certificate is 16,206,642 bytes of JSON or 2,168,316 bytes of gzip, 7.47 times smaller. On the
  development machine, loading the plain JSON before replay took 7.21 seconds and 138 MiB of peak
  memory. Replaying through `check_file` took 14.62 seconds and 35.5 MiB for plain JSON, and 14.82
  seconds and 36.2 MiB for gzip. `check_file` spools individual steps before replay, so its memory
  does not grow with the number of motion steps. For the spring above with a clock, a step is
  3.3 kB with 12 digits and 5.6 kB with 24, and the second checker reads it in a thousandth of a second or two. The
  2000 units in the table are 71 MB, which it reads in 23 s. The most steps that were tried are 96787: a decay beside
  a clock, `[(x, -x), (t, 1)]`, to a time of 70000 with `digits=40, steps=100000`. That took 57 s and 0.7 GB of
  memory. The file is 65 MB, and the second checker read it in 3 s.
- The number of steps alone costs next to nothing. Each time the box of the errors is turned, it is made as wide as
  the errors are along it, and a unit or two more for what is rounded. A unit is the smallest number that is kept,
  1 over 2 to the power 73 with 12 digits. So errors grow as the motion makes them grow, and no faster. The decay
  beside a clock is followed to a time of 70000 with 12 digits and `steps=100000`, in 96784 steps and 45 s. Its
  clock is known to within 0.0000000000000003 at the end, as it was after 350 steps. The stiff spring in the table
  is lost after 1150 to 1230, depending on `within`: its turns take longer the wider they are, so motions that start
  close together drift apart.
- A number that grows very large is followed less far. The box of the errors is turned with whole numbers, and
  those cannot say an error of more than about 10^21, with 12 digits and a start near 1. A number with such an
  error is kept out of that box, and from then on its error grows faster than it does. So `[(x, x)]` from 1 is
  followed until x is above 10^37, and not to 10^38. What is refused then ends with "From 73.904 on, an error was
  too wide for the box of the errors, and grew faster than the motions do. More digits keep it in for longer, and
  so does a start in a smaller box." With `digits=14` it is followed to 10^38.
- A step that is 65536 times shorter than the longest one before it is taken for one of a row that gets shorter
  without an end, and the motion is given up as lost. So a pass that is close enough to need such steps is refused
  too. A pass at 0.0025 of where the bodies were let go does not need them. The message then says that the steps had to
  be so short, and not that the tube grew wide, as it cannot tell which of the two it was. How long you look does not matter for this: a longer `within` refuses no step that a shorter one takes.
- It does not say that the goal is met for the *first* time.
- It says nothing of the time between. For one exact start and an interval, see [`encloses`](flows.md).
- It shows that each motion comes back to a place, if you ask for that, and how near to where it began. That it is
  back exactly, and then goes round again and again, takes something that the motion keeps, and
  [`comes_back`](rounds.md).
- All motions of a box have to pass an equality within one step. If the box is too wide for that, split it. If the
  errors are, ask for more digits. Both are told the same way: "the equality in the goal may have come true after
  18.023 of the time in `rates`, but the tube of the motions was too wide to show when for all of them; ask for
  more digits, begin in a smaller box, or raise `within`". An equality that no motion came near is refused with "the
  equality in the goal did not surely come true within the time".
- It stops near a collision, and where a root gets to 0.
- Time goes up quickly with the number of unknowns that start between two numbers, and with `bends`.
- A root, division, or log in `rates` has to be allowed where you write it, with something like
  `with given(x > 0):` around it. `reaches` checks the domain along the path itself.
  A tube for a log argument must be strictly positive on every step. Exponential arguments
  at tube initialization are supported up to 1024.
- So it does for one that cancels. With `given(x >= 0)`, `sqrt(x) - sqrt(x) - 1` is -1 where it has a value, and
  has none below zero. Its root is followed all the same, as one over `x` is in `1 / x - 1 / x`, so a motion
  from 1 is "lost ... after 1". A root of a sum of squares has a value always, and is not followed. A log that
  cancels is followed so that its argument still has to stay above zero.
- What is given about something that moves, and what it is `above`, is not used, and may not pick a formula of
  the rates. This floor pushes a ball up by 100 times how deep it is in, and `max` makes that 0 where `h > 0` is
  given:

  ```python
  h, v = unknown("h"), unknown("v")


  @theorem
  def it_falls_through_the_floor():
      with given(h > 0):
          push = 100 * max(0, -h)
      return reaches([(h, v), (v, push - 10)], start=[h == 1, v == 0], goal=h == -50, within=10)
  ```

  The ball never gets below -0.56, so this is false. It is refused with "'- h > 0' was answered no on line 7 of
  floor.totum.py, which may pick a formula. That came from what is given, or from what an unknown is `above`,
  and it is about h, which `reaches` moves. So it may be true only at the start, and the motion may leave it. Do
  not let what moves choose a formula: write a formula with no choice in it, or one theorem for each side,
  joined where the motion crosses". The same holds for `arrival`, and for `encloses` and `enclosure`. See
  [what lasts](every-case/lasts.md#what-is-assumed) for what is not a choice.
- Rates are made of sums, products, divisions, roots, exponentials, and logs. One with a sine needs two more unknowns, for the sine and
  the cosine, with rates of their own.
