---
description: Put theorems about one motion together with joined, and check that each one fits the others.
---

# Joining theorems

This page is part of [proofs for every case](../every-case.md). Read it when you have shown several things about one motion, in separate theorems, and want one theorem that
uses them together.

`a() and b()` says that both theorems are true. It does not say that the second is about what the first has shown,
so the reader had to check that. `joined` checks it.

```python totum
far, speed = unknown("x", "m"), unknown("v", "m/s")
push, least = unknown("a", "m s^-2"), unknown("w", "m/s", above=0)
goal = unknown("L", "m")

# A body at x moves at v, and a push a changes v.
motion = [(far, speed), (speed, push)]


@theorem
def it_stays_fast():
    """Pushed only forwards, a body at least w fast stays that fast."""
    return lasts(motion, always=[], never_falls=[speed >= least], throughout=[push >= 0 * push])


@theorem
def a_fast_one_gets_there():
    """A body that is always at least w fast gets to the mark L in the end."""
    return happens(
        far >= goal, motion, counts_down=goal - far, by=least, throughout=[speed >= least]
    )


@theorem
def it_gets_there():
    """The two joined: a body that starts at least w fast gets to L."""
    return joined(
        [it_stays_fast, a_fast_one_gets_there],
        motion,
        once=[far >= goal],
        always=[speed >= least],
        start=[speed >= least],
        throughout=[push >= 0 * push],
    )
```

## What `joined` checks

`a_fast_one_gets_there` assumes `speed >= least` at every moment. `it_gets_there` no longer does, because
`it_stays_fast` shows it. `joined` goes through the theorems in order, and shows for each that:

- its unknowns change here as they do there, and what it takes as fixed is fixed here,
- what it was given, and what it assumes for every moment, is true at every moment here,
- what it needs at the start is true at the moment that has been reached.

Then what the theorem says is known from there on. After `happens`, the moment at which the goal is met has been
reached, and what was true only before it is forgotten. So the order matters, and the two swapped are refused.

## What the words mean

- `always` is what is then shown for every moment from the last one reached, and `once` for that moment itself.
- `start` and `throughout` are assumed, and not shown. `--evidence` lists them. Nothing else that the theorems
  assume is left over. A `sorry` in one of them is passed on.
- `--evidence` lists each goal the motion has to reach, and each goal that the motion has to go on for, as it
  may end before. The independent checker guarantees arrival when the link guarantees it, as `reaches` and
  `settles_at` do, and verifies continuation for the whole joined motion. The ambient rates of followed
  coordinates must be polynomial, and any remaining coordinates must be obtained by integrating polynomial
  rates of coordinates already carried or fixed. A claim in `throughout` can still end the joined motion
  first. `reaches` follows only the unknowns that it is about: the second checker leaves the condition out of
  its words only where each unknown of this motion is followed by it or added up from those that are. See
  [the proof file](../certificates.md).
- A numeric theorem counts at every moment if its premises are true at every moment. With premises
  proved only at the current moment, its conclusion is available there. A theorem that used `show`, or a
  comparison by itself, counts for every moment if what it was given is true at every moment, and otherwise
  for the one that has been reached.
- What a theorem showed is kept whole, whatever else the theorem says. If it showed several things, those that do
  not fit are left out, and at least one has to fit.

## By a deadline, and the first moment of something

A `joined` that waits says what is so at a moment "at the start or later, unless the motion ends first". Two words of
`joined` say more of when. `by=(t, T)` says that the moment comes by a deadline, and `first=g >= 0` that it is the
first at which `g >= 0`:

```python totum
# A ball falls from h at rest, pushed up by p, which is at most g / 2 while the window lasts.
y, v, t, p = unknown("y"), unknown("v"), unknown("t"), unknown("p")
g, h, T = unknown("g", above=0), unknown("h", above=0), unknown("T", above=0)
pushed = [(y, v), (v, -g + p), (t, 1)]


@theorem
def it_falls_at_least_so_fast():
    """While p is at most g / 2, the ball falls at least as fast as with g / 2."""
    return lasts(
        pushed,
        always=[],
        never_falls=[-v - g * t / 2 >= 0, h - y - g * t**2 / 4 >= 0],
        throughout=[g - 2 * p >= 0],
    )


@theorem
def the_window_ends():
    """The clock gets to T."""
    return hits(t - T, pushed, rising_by=1, clock=t, deadline=T)


@theorem
def it_is_down_by_the_end():
    """If the window is long enough, the ball is at the floor by its end."""
    with given(g * T**2 - 4 * h >= 0):
        return joined(
            [it_falls_at_least_so_fast, the_window_ends],
            pushed,
            once=[y <= 0],
            start=[y == h, v == 0, t == 0],
            throughout=[g - 2 * p >= 0],
            by=(t, T),
        )


# A spring, let go at rest at a > 0.
x, u = unknown("x"), unknown("u")
a = unknown("a", above=0)
spring = [(x, u), (u, -x)]


@theorem
def it_swings_in():
    """While x is not below zero, it keeps its energy and moves in."""
    return lasts(
        spring,
        always=[],
        never_falls=[-u >= 0, a**2 - x**2 - u**2 >= 0, x**2 + u**2 - a**2 >= 0],
        throughout=[x >= 0],
    )


@theorem
def its_speed_in_the_middle():
    """The first time it is in the middle, it is as fast as it was far out, and moves in."""
    return joined(
        [it_swings_in], spring, once=[u**2 == a**2, u <= 0], start=[x == a, u == 0], first=x <= 0
    )
```

The [second checker](../certificates.md) prints, last for each of the two joins:

```text
so, if the motion is still going on at the moment t is T, then at a moment, at the start or later: t - T == 0 and -t + T >= 0 and -y >= 0
so, if at some moment, at the start or later, -x >= 0, then at the first such moment: u**2 - a**2 == 0 and -u >= 0
```

**`by=(t, T)`.** `t` is a clock, an unknown whose rate is exactly 1, and `T` does not change. Each theorem that
waits is a `hits` with a clock and a deadline, or a `joined` with `by`. Put in here, its clock is `t` itself, not
`t + 1`, and its deadline is shown from what is given to be at most `T`. The goal gets `T - t >= 0` as its last
claim. The moment may be the one at which `t` is `T`, as here. `throughout` is taken: the claim says nothing of a
motion in which the push is more than `g / 2` before `T`, and each link's `throughout` has to follow from it. A
`happens`, `settles`, `reaches`, `encloses`, `comes_back`, `hits` without a clock, or `joined` without `by` says no
time, so it is refused, and so is `by` with no theorem that waits.

**`first=g >= 0`**, or `g == 0`. `g` has to be at most 0 at the start, from what is given, `throughout`, and
`start` alone, and to have a value at every moment, from what is given and `throughout`. No theorem may wait. A
`lasts`, or a `joined` that waits for nothing, whose `throughout` is exactly `g <= 0` holds up to the first moment
and at it, so that is not shown: `x >= 0` above, as `g` is `-x`. The claims of `once` are shown from what is true at
every moment and from `g == 0`, and not from `start`, as the moment may be a later one. `>` is refused, as the
moments at which `g > 0` may have no first one. What is so from that moment on is said with [moments one after
another](#moments-one-after-another). The words say "if", as nothing shows that the moment comes, and nothing builds
on such a theorem. A theorem about numbers is used at every moment or at the
start, and not at the first moment: claims in `using` help there. [ADR 109](../../adr/0109-moments-by-a-deadline-and-the-first-one.md)
says why each check is needed.

## Moments one after another

`after=True`, with `first`, says the first moment *after* the start at which `g >= 0`, and not at it: for a start on
the level, the next time the motion comes to it. `then=[moment(...), ...]` says later moments, each from the one
before, and `always` is so from the last one on, as it is also after one first moment. `comes=theorem` says that a
first moment comes, unless the motion ends first, and `up_to=[...]` what is so at every moment up to it. With
`then`, `theorems` holds one list for each stretch: the theorems up to the first moment, up to each later one, and
those that begin at the last one, for `always`. A swing from the bottom is back at the bottom twice, and a ball
thrown up gets to the top and then lands:

```python totum
x, v, w = unknown("x"), unknown("v"), unknown("w", above=0)
swings = [(x, v), (v, -x)]


@theorem
def it_keeps_its_energy():
    return lasts(swings, always=[], never_falls=[x**2 + v**2 - w**2 >= 0, w**2 - x**2 - v**2 >= 0])


@theorem
def it_swings_back():
    return joined(
        [[it_keeps_its_energy], [], []],
        swings,
        once=[v + w == 0],
        start=[x == 0, v == w],
        first=-x >= 0,
        after=True,
        then=[moment(once=[v - w == 0], first=x >= 0, after=True)],
        always=[x**2 + v**2 - w**2 == 0],
    )


# Thrown up at u from h > 0, it lands at s, where s^2 is u^2 + 2 h.
y, b = unknown("y"), unknown("b")
u, h, s = unknown("u", above=0), unknown("h", above=0), unknown("s", above=0)
falls = [(y, b), (b, -1)]


@theorem
def it_keeps_its_height_and_speed():
    return lasts(
        falls,
        always=[],
        never_falls=[u**2 + 2 * h - b**2 - 2 * y >= 0, b**2 + 2 * y - u**2 - 2 * h >= 0],
    )


@theorem
def it_gets_to_the_top():
    return hits(-b, falls, rising_by=1)


@theorem
def it_gets_past_its_landing_speed():
    return hits(-b - s - 1, falls, rising_by=1)


@theorem
def it_lands():
    with given(s**2 == u**2 + 2 * h):
        return joined(
            [[it_keeps_its_height_and_speed], [], []],
            falls,
            once=[b == 0],
            start=[y == h, b == u],
            first=-b >= 0,
            comes=it_gets_to_the_top,
            then=[
                moment(
                    once=[b + s == 0],
                    up_to=[y >= 0],
                    first=-y >= 0,
                    after=True,
                    comes=it_gets_past_its_landing_speed,
                )
            ],
            example=[y == 4, b == 1, u == 1, h == 4, s == 3],
        )
```

The second checker prints, last for each of the two joins:

```text
so, if there is a first moment after the start at which -x >= 0, then at it: v + w == 0
then, if there is a first moment after that one at which x >= 0, then at it: v - w == 0
so, from that moment on: x**2 + v**2 - w**2 == 0
so, the first moment, at the start or later, at which -b >= 0 comes, unless the motion ends first, and at it: b == 0
then, the first moment after that one at which -y >= 0 comes, unless the motion ends first; at every moment from that one up to it: y >= 0, and at it: b + s == 0
```

The lines are one claim, read in order: a later line speaks of a moment that is there only where the one before has
its own. With `after`, no sign is shown: if `g > 0` at the moment before, there is no first moment after it, and the
line says "if". The claims at the moment may take for true that the change of `g` is not below zero there, as `g` came
up to 0 from below: so `v + w == 0` follows from the energy and `-v >= 0`. Its formula has `>=`, and no field.

**`comes`.** The theorem waits, from the moment before, for a moment at which `g` is not below zero, or above it with
`after`, and is put last in the stretch: it is the one theorem there that waits, and one that does not wait is
refused. Only its goal is used, to show that: what it says is of a moment that may be
later than the first one. The theorems after it begin where it began. With `after`, `g` is shown to leave zero first:
below it at the moment before, or at most zero and falling. In a way of `goes` or an answer of `tells`, `says` takes
`comes=True`, and the one theorem of the stretch that waits is the one. `comes` with `==` is refused.

**`up_to`.** Each claim is shown from what is so at every moment and from the moment before on, what the theorems
that hold up to the moment say, and `-g >= 0`; not from what was so at the moment before alone, nor from `g == 0`,
which is so at the moment alone. A moment may say something only up to it.

A theorem that holds up to a first moment says what is so up to it and at it, and of no later moment: no theorem of a
later stretch builds on it, and neither does `always`. A moment with `by`, or with neither `by` nor `first`, is one that
a theorem of its stretch waits for, as for `by` and a goal. No theorem waits after the last moment. A statement holds
at most 16 moments. `says` takes `after`, `then`, `comes` and `up_to` too, for an ending of `tells` or a way of
`goes`, whose joined gives one list of theorems for each stretch; an answer from `later` takes no first moment.
Nothing builds on such a theorem. [ADR 130](../../adr/0130-moments-one-after-another.md) says why each check is needed.

## Formulas for unknowns

`theorem.where([(x, formula)])` uses a theorem with a formula in place of an unknown.
For a total integral in a theorem about numbers, placement uses its checked endpoint value.
A total integral can also be the formula put in for an ordinary unknown. If that unknown moves there,
the formula has to change here at that rate, which is worked out. If it is fixed there, the formula has to stay the
same here, as an energy does. A bound that it is `above` has to be shown.

For claims about numbers only, `show` takes theorems too, and shows what they were given:

```python totum
p, q = unknown("p"), unknown("q")


@theorem
def a_cube_is_larger():
    """A number above 1 is less than its cube."""
    with given(p > 1):
        return show(p**3 > p)


@theorem
def for_any_q():
    """The same for q^2 + 2, which is above 1, by the theorem above."""
    return show((q**2 + 2) ** 3 > q**2 + 2, using=[a_cube_is_larger.where([(p, q**2 + 2)])])
```

`for_any_q` rests on nothing but its own numbers, because `q^2 + 2 > 1` was shown on the way.

## Derivatives in the start

`tangent(rates, along=[(x, dx), ...], direction=[...])` adds to a motion how its state at a time
changes with its start: for each pair, `dx` changes at the rate at which x's rate changes when each
tracked y changes at `dy`. These are the first variational equations, worked out by the chain rule.
Pass the result as the rates of `joined` and of the theorems it joins:

```python totum
x, v, dx, dv = unknown("x"), unknown("v"), unknown("dx"), unknown("dv")
k = unknown("k", above=0)
spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction=[1, 0])


@theorem
def kept():
    return lasts(
        spring, always=[], never_falls=[k * dx**2 + dv**2 - k >= 0, k - k * dx**2 - dv**2 >= 0]
    )


@theorem
def a_spring_is_as_far_from_its_start_as_it_was():
    return joined([kept], spring, always=[k * dx**2 + dv**2 - k == 0])
```

`joined` starts each `dx` at its part of the direction, takes every unknown of the rates that has
no rate as fixed, and its words print one line for the rates of the derivatives, and one after the
start:

```text
dx, dv change at the rates that make them the derivatives that the line after the start says (the checker works them out from the rates above)
so, at each moment, these are derivatives at h = 0 of x, v at the same time after a start moved by h times (1, 0) from where it is, with all else as it was: dx, dv once in h
so, from then on: -k + k * dx**2 + dv**2 == 0
```

The rates themselves are in the proof file, and `totum --evidence` prints them for the program's
own run. Give more unknowns
for higher orders, `along=[(x, dx, ddx), (v, dv, ddv)]`, and `moving=L` in place of `direction` to
move a number that never changes wherever it is, in the rates and in the start, which `start` then
says once for each tracked unknown, as `x == S`. A tangent of a tangent moves the start again and
gives the mixed derivatives: pair each unknown of the inner one, with 0 in the direction for its
derivatives. Orders go up to 12, and what the checker works out to 500,000 products of terms.
With a moved number, nothing taken for true may tie it to anything else: `given(L > 0)` is taken,
and `throughout=[x - L - c * t == 0]` is refused.

The second checker differentiates the rates again and refuses a rate of `dx` that is not the
derivative, a `dx` that starts elsewhere, and rates that may have no derivative where the motion
goes, or that have what the motion's own rates do not: write `(1 + x**2) / sqrt(1 + x**2)` for
`sqrt(1 + x**2)`, so that one over the root is in the motion. Then the derivatives go on exactly as
long as the motion. An unknown not in `along`, such as a clock, starts where it did: its rate may
not lean on one that is, nor on a moved number. Only `joined`, `tells` and `goes` say this; another
word takes a tangent as rates. The moment is held, so at a return or a first hit, whose time moves
with the start, this is not the derivative of the state there.

The rates may hold a field and its slopes, as `-partial(V(q), q)` for a swing in any potential V. A
field needs one order more than its derivatives in the rates of the derivatives: with V' in the
rates, the first derivatives in the start need V of order 3, and the second of order 4 (and a field
at a clock, which the start does not move, its own order and that of the derivatives). The
derivatives are so for every field of that order, whatever is taken for true of it at every point.
With a moved number L, a field is held as all else is, so nothing taken for true may tie it to L:
`given(V(L) == 0)` is refused. A moved start takes no field yet. See
[ADR 116](../../adr/0116-derivatives-in-the-start.md),
[ADR 125](../../adr/0125-higher-derivatives-in-the-start.md) and
[ADR 138](../../adr/0138-fields-in-the-rates-of-derivatives-in-the-start.md).

### Said, and not worked out

Inside `stated`, `tangent(..., said=True)` says the derivatives and works out none: the file has the moves and the
blocks, and no rate or start of any of them, so order 12 costs about what order 2 does, where working them out stops
past 500,000 products of terms. The words print the same lines, less "(the checker works them out from the rates
above)" and less the block starts in "at first": the line "so, at each moment, these are derivatives ..." is then
what defines the blocks, their start included, and not a consequence of the lines above it. The second checker asks only what makes them exist: the shape, rates made of sums, products, roots, one
over, waves, e, logs, atan, erf, whole numbers and fields (no Gamma), what their first derivatives need in the rates,
and ADR 138's orders of each field as written, and a direction with a value at every start: each part of it is in
what is given or at first, has one whatever is true, or is one over what is given as not 0, or a root or a log of
what is given as above 0, so `1 / c` needs `given(c != 0)` around it. A number named only in a direction is fixed,
as when a block start names it. Only a stated `goes` or `tells` takes it, and only the `goal`,
`always` or `so` of a way or an ending may speak of a derivative: not a `by`, `first`, `when` or moments, nor what is
given, assumed, held at every moment or at first. No step takes such a statement as a side, or goes by it: "a motion
whose derivatives in the start are said is matched with no other, so far". It is said, not shown, and stays open
until a proof of it prints the same words ([ADR 155](../../adr/0155-derivatives-in-the-start-said.md)).

## What each proof contributes

For one comparison at the last moment of a chain, write `show` with the same rates and
start as `joined`. The comparison is the `once` claim. For a comparison from that moment onward,
use `joined` with `always`.

```python totum
x = unknown("x")
rates = [(x, 1)]


@theorem
def bounded():
    return encloses(rates, start=[x == 1], time=1, goal=[x > 3 / 2])


@theorem
def past_the_mark():
    return show(x > 3 / 2, using=[bounded], rates=rates, start=[x == 1])
```

| Earlier proof | What the next proof can use |
| --- | --- |
| [`for_each_n`](../each-n.md) | Its conclusion at one choice of values where `given`, `each`, and `large` all hold. Use `where` to choose values or formulas. |
| [`repeats`](steps.md) | Its `keeps` claims with the initial formulas substituted. Use the same-step induction rule to reuse a later step. |
| [`encloses`](../flows.md) | Its `goal` and interval `always` claims at the exact endpoint. It must be the first link that advances time. |
| [`comes_back`](../rounds.md) | The return goal at the return moment, conditional on getting there when the original return proof is conditional. |
| [`tells`](../methods.md) | Claims about the motion that appear in every ending from the start onward. Put exact rational constants in for the method's fixed unknowns. |

Numeric claims can be used without `rates`. In a motion chain they count at every moment where
all of their premises hold. Motion claims require `rates` and a start that meets the source
theorem's conditions.
