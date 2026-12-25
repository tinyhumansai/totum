---
description: Numbers that a motion defines, such as how long a ball is in the air, as functions of its start, with their derivatives.
---

# Numbers that a motion defines

How long is a ball in the air, as a function of how fast it is thrown? That number is defined by a motion: it
is the time at the first moment at which the ball is down. `follow` names such a motion, and each unknown of it
at that moment is a number that a claim about numbers can speak of, at any formulas for the arguments. It is part
of [proofs for every case](../every-case.md), and [ADR 119](../../adr/0119-numbers-a-motion-defines.md) says
why it is sound.

```python totum
y, v, s = unknown("y"), unknown("v"), unknown("s")
u1, h1, u, h = unknown("u1"), unknown("h1"), unknown("u"), unknown("h")
flight = follow(
    "flight",
    [(y, v), (v, -1), (s, 1)],
    of=[u1, h1],
    start=[(y, h1), (v, u1), (s, 0)],
    clock=s,
    until=-y >= 0,
)
kept = [s >= 0, v - u1 + s >= 0, u1 - s - v >= 0]
kept += [y - h1 - u1 * s + s**2 / 2 >= 0, h1 + u1 * s - s**2 / 2 - y >= 0]


@theorem
def it_keeps_its_speed_and_height():
    return lasts(flight.motion, always=[], never_falls=kept)


@theorem
def where_it_lands():
    with given(u1 >= 0, h1 > 0):
        return joined(
            [it_keeps_its_speed_and_height],
            flight.motion,
            once=[s**2 - 2 * u1 * s - 2 * h1 == 0, -v > 0],
            start=flight.starts(),
            first=-y >= 0,
        )


@theorem
def it_is_down_in_time():
    late = 2 * u1 + h1 + 1
    with given(u1 >= 0, h1 > 0):
        return lasts_for(
            late,
            flight.motion,
            clock=s,
            box=[(y, -(late**2), h1 + u1 * late), (v, u1 - late, u1)],
            always=[],
            never_falls=kept,
            at_end=[-y >= 0],
        )


@theorem
def the_flight_time():
    T = flight.end(s)(u, h)
    with given(u >= 0, h > 0):
        down = ends(flight, at=[u, h], first=where_it_lands, goes=it_is_down_in_time)
        return show(T**2 - 2 * u * T - 2 * h == 0, using=[down])
```

The second checker prints:

```text
motion flight of (u1, h1): y changes at the rate v, v changes at the rate -1, s changes at the rate 1 (its clock); at first: y - h1 == 0 and v - u1 == 0 and s == 0; it ends at the first moment at which -y >= 0
flight.y, flight.v, flight.s of (u1, h1) are y, v, s at that moment; each has a value only where -y is below 0 at the start, the motion goes on until that moment, and the rate of -y is above 0 then
given: u >= 0 and h > 0
so: -2 * u * flight.s(u, h) - 2 * h + flight.s(u, h)**2 == 0
```

## When such a number has a value

`flight.end(s)(u, h)` has a value only where the motion from the start at (u, h) gets to the moment: `-y` is
below 0 at the start, the motion goes on until `-y >= 0`, and `-y` rises then, crossing 0 and not only touching
it. A pendulum let go at the top never gets to the bottom, and one let go just below it does so ever later, so a
number at a touch would jump. So a claim about such a number says that it has one, and `ends` shows it:

- `first` is a `joined` with `first=g >= 0` about the motion, from `flight.starts()`, with nothing taken for true at
  every moment. One claim of its `once` is that the rate of g is above 0: here `-v > 0`.
- `goes` is a `lasts_for` about the motion, with the same clock, whose `at_end` has `g >= 0`.
- What each is given, with `at` put in for the arguments, has to follow here, and so do where `goes` starts and
  that g is below 0 at the start.

Then each number at `at` has a value, the clock there is above 0 and not past the time of `goes`, and each claim of
`first` is so of the numbers. `at_end(flight, at=[...], first=...)` gives what another such `joined` says, once
`ends` has given the numbers a value.

The cited theorems have to be about this motion as it is written: the same rates, start and g, the same atoms in
the same polynomial. A rate `v * (v - 5) / (v - 5)` is `v` wherever it has a value, and it is another motion: it ends
at v = 5. The motion's unknowns and arguments are its own, in no other part of a claim, and have no bound; what is
given says nothing of its numbers.

`at_time=tau` ends it when the clock is tau, a sum of products of the arguments: "it ends at the moment s is t2".
A whole turn may be the time, `at_time=2 * pi_angle`: let `goes` last for a time of 7, and `ends` shows that 7 is past
it from the [bounds on pi](../../adr/0135-bounds-on-the-exact-pi.md).

## Derivatives in an argument

`along=[(u1, [(y, dy), (v, dv)])]` adds to the motion how each unknown but the clock changes with the argument u1,
at the same time after the start: the first variational equations, with the change of the rates in u1 itself, from
the change of the start. `flight.moving` has those rates and `flight.starts(tangents=True)` that start, to write a
`joined` about them for `at_end`. Then `flight.end(y, by=u1)(u, h)` is the derivative of the landing height in u1,
with the moment moving too, printed `flight.y(u, h) [jet u1=1]`. The checker gives, at the end, with G the gradient of
g, f the rates and w the tangents:

```text
d t*/d u1     = -(G . w + dg/du1) / (G . f)
d x(t*)/d u1  = w_x + f_x * d t*/d u1
```

For the ball the two terms cancel: every flight lands at 0, so `flight.y(u, h) [jet u1=1] == 0` is shown.
With `at_time`, the moment moves only if tau is made of u1.

## In the rates of another motion

A rate of `lasts`, `happens`, `hits`, `eventually` or `joined` may be such a number at formulas of the state:
`(z, flight.end(s)(w, h))` adds up the flight time of a throw at w. A proof at a moment gets facts about it from
`ends` there, from what is so at that moment: `lasts` takes `ends(...)` in its `using`. It is a value there, not a
derivative ([ADR 120](../../adr/0120-numbers-a-motion-defines-in-rates.md)).

## Rates that divide

A rate may divide by the unknowns, or take a root of them. Give the rates as a function of no arguments, with what is
so where they have a value in `where`:

```python totum
x, v, s, x1, a = (unknown(n) for n in ("x", "v", "s", "x1", "a"))
rise = follow(
    "rise",
    lambda: [(x, 1 / x), (s, 1)],
    of=[x1],
    start=[(x, x1), (s, 0)],
    clock=s,
    until=x - 2 * x1 >= 0,
    where=[x > 0],
)
kept = [x**2 - 2 * s - x1**2 >= 0, x1**2 + 2 * s - x**2 >= 0]


@theorem
def it_grows():
    with given(x1 > 0):
        return lasts(rise.motion, always=[x > 0], never_falls=[x - x1 >= 0, *kept])


@theorem
def where_it_has_doubled():
    with given(x1 > 0):
        return joined(
            [it_grows],
            rise.motion,
            start=rise.starts(),
            first=x - 2 * x1 >= 0,
            once=[x > 0, rise.rises(), 2 * s - 3 * x1**2 == 0],
        )
```

- **The motion ends where a rate has no value**, such as where x gets to 0. Nothing rests on `where`: it only lets
  `1 / x` be written. Take care that it is right, though. Under `x > 0`, `max(x, -x)` is written x, and that is then
  the rate, also where x is below 0. The second checker prints the rate as it is. And no `lasts` or `joined` takes a
  motion whose formula was chosen so: write `x`, or `1 / x` for `abs(1 / x)`.
- **At an argument that divides**, such as `1 / b`, a claim of `once` with a root, a log, a wave or `exp` may not be
  used, and the message says so. Show the theorem at a plain `a`, and use it with `theorem.where([(a, 1 / b)])`. That
  is refused if `a` is in the angle of a wave.
- **Write `until` without a division**, as `x - 2 * x1 >= 0` and not `1 - 2 * x1 / x >= 0`. `follow` takes the second,
  but `ends` cannot use it yet.
- **`rise.rises()`** is the claim that the formula of `until` rises, which `once` of `first` needs.
- **A sign that `where` gives has to be so at the end too.** Say it in `once`, as `x > 0` here.
- **A rate that may have no derivative where it has a value is refused**: `sqrt(1 + x**2)`, `abs(x)`, `atan(x)`,
  `log(1 + x**2)` and `sin(1 / x)` are, and `1 / x`, `exp(1 / x)` and `(1 + x**2) / sqrt(1 + x**2)` are not. The rule
  asks that what a derivative needs is in the rates. It is asked of every motion made with `follow`, also of one whose
  numbers are not used.
- **Around a centre**, a box holds a place where `1 / r` has no value. A polynomial in `never_falls` of `lasts_for`,
  such as `x**2 + v**2 - x1**2 - v1**2 >= 0`, keeps the motion away from it.

[ADR 134](../../adr/0134-definitions-whose-rates-divide.md) says why this is right, and what is not done.

## In what a motion says

A claim of a motion may speak of such a number at formulas of the state
([ADR 126](../../adr/0126-numbers-a-motion-defines-in-claims.md)). With air, a ball at height p and speed w never
gets higher than the top that a free ball from there would reach:

```python
lasts(
    [(p, w), (w, -c * w**2 - 1)],
    always=[],
    never_falls=[H - top.end(y)(p, w) >= 0],
    throughout=[w > 0],
    using=[ends(top, at=[p, w], first=..., goes=...), at_end(top, at=[p, w], first=...)],
    example=[p == 0, w == 1, c == 0, H == 1],
    meets=[a_free_ball_from_here_goes_that_high],
)
```

As p and w move, `top.y(p, w)` changes by the chain rule: the sum of its derivative in each argument, with the end
moving, times how fast that argument moves. So `top` needs `along` for each argument that moves, and the proof gets
the derivatives by `jet` at the state. No case can work such a number out, so `example` names a start, and `meets`
a shown theorem that says the claim there: `show(1 - top.end(y)(0, 1) >= 0, using=[ends(...)])`.

| Rule | May hold one |
| --- | --- |
| `show` | its claims |
| `lasts` | rates; `always`, `never_falls`, `so`; `throughout` (not with events) |
| `happens`, `hits`, `eventually` | rates; `throughout` |
| `joined` | rates; `start`, `throughout`, `always`, `once` (not `by` or `first`) |
| `goes` | `start`, `throughout`, what its ways and assumptions say |
| `tells` | what its endings say |
| `same_for_all` | the statement inside, by its rule |

Nothing given holds one, nor what counts down, a level, an event, `when`, a share, a method's numbers, the `some` of
an ending, or a split of `either_fixed`. A way of `goes` and an ending of `tells` are shown by a `joined`, which
`answers(..., using=[ends(...)])` helps. In `same_for_all`, the rates and what is taken for true of the motion have
no such number, root, one over something or log of a chosen number or field: a bad choice would leave it no value.

## A start or a time with roots

The start and `at_time` may have roots, one over something, waves, e, logs, atan and erf of the arguments. The
numbers then have a value only where each root and log there is of what is above zero, and each one over something
of what is not zero, as the words say; `ends` shows that at its arguments. Build such a formula where it has a value:
`at_time=lambda: sqrt(k1), where=[k1 > 0]`. Nothing rests on `where`. A time with a division, such as
`k1 / (1 + k1**2)`, is written with the clock times what is 1 wherever the time has a value, and is said as written.

## Not done

`leaving` for a motion that starts on its level, a number of the motion's own future that keeps its value without
derivatives, derivatives of higher order, fields inside a definition, `reaches` or `by` as what shows that the
motion goes on, and these numbers in what holds at every point.
