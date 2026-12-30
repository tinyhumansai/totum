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

Inside `stated`, a first derivative is said, and needs no `along`: the number is C^1 wherever it has a value without
the tangents, which only let `jet` give it a value. It prints the same `[jet u1=1]` line, with no line of tangents,
and a name over u1 is refused as for one with tangents. Shown, it still needs them ([ADR
155](../../adr/0155-derivatives-in-the-start-said.md)).

## Derivatives of a higher order

`follow(..., order=K)`, K from 2 to 12, lets a claim speak of the derivatives of the numbers through order K:
`top.end(y, by=[v1, v1])(p, w)` is how the height at the top of a throw bends with the speed, the derivative twice in
v1, with the moment moving too, printed `top.y(p, w) [jet v1=2]`. The list has one entry for each time it is
differentiated, in any order: `by=[v1, y1, v1]` and `by=[y1, v1, v1]` are one number, `[jet y1=1, v1=2]`. The line of
the numbers says "each has derivatives in its arguments through order K wherever it has a value", and each such index
used has a line of its own. A motion of order K that passes its checks is C^K where its numbers have a value
(C^infinity if it holds no field and no other's numbers), so these are the ordinary partial derivatives there ([ADR
149](../../adr/0149-derivatives-of-any-order-of-numbers-a-motion-defines.md)).

They are said, not shown: no step gives one a value yet, so a claim about one is open, as a stated goal. So no
theorem of `meets` can show one at an example, and a stated `show` of one, or of a bound through order 2 or more of
such a number, needs no checked instance. Under a premise at every point an example is asked all the same, and has to
meet what is given; such a claim is not worked out there ([ADR
153](../../adr/0153-the-prover-writes-higher-orders-of-defined-numbers.md)). They need no
tangents, are in no rate, in nothing given, and have no change where their arguments move; the step `jet` gives first
derivatives alone, which still need their tangents in a shown statement. A motion of order 2 or more is made of sums, products, roots, one
over, waves, e, logs, atan and erf, and of what it holds of others: a derivative F^(i) of a field of order r with
|i| + K <= r ("in a motion that defines numbers through order 4, field F is needed through order 5 here: declare it
so"), one only in a tangent's rate or start with |i| + K - 1 <= r, and a number of another motion of order K or more
("... holds numbers of motions of order 3 or more: declare top with order=3"). Of such a motion the line says that a
tangent's number is one order short: "drift.p, drift.w, drift.z, drift.c have derivatives in their arguments through
order 3 wherever they have a value, and drift.dz through order 2" ([ADR
151](../../adr/0151-orders-of-definitions-that-hold-fields-or-others-numbers.md)). A bound on partial derivatives
([ADR 147](../../adr/0147-a-bound-on-every-partial-at-once.md)) may be of order up to K, of the number itself; of a
tangent's number of order 1 at most, or K - 1 of a motion that holds a field or another's numbers. An order above 12,
or a derivative past the motion's order, is refused: "a derivative of order 4 of a number of a motion of order 3:
declare order=4".

## In the rates of another motion

A rate of `lasts`, `happens`, `hits`, `eventually` or `joined` may be such a number at formulas of the state:
`(z, flight.end(s)(w, h))` adds up the flight time of a throw at w. A proof at a moment gets facts about it from
`ends` there, from what is so at that moment: `lasts` takes `ends(...)` in its `using`. It is a value there, not a
derivative ([ADR 120](../../adr/0120-numbers-a-motion-defines-in-rates.md)). A rate of `goes` may be one too, at
arguments that are polynomials in plain unknowns, moving or fixed. Its ways are shown as any way of `goes` is,
by `answers` with `joined` theorems; a `lasts` that takes `ends(...)` is one link such a theorem may use, and a
way can also follow from what is assumed alone ([ADR 137](../../adr/0137-numbers-a-motion-defines-in-the-rates-of-goes.md)). The motion obeys its rates only where
they have a value: where the number has none, it ends, and what a way says is so up to then.

## In the rates of another definition

A definition's rates and `until` may hold a number of a definition written before it, by its value, at arguments made
of plain unknowns alone: `drift = follow("drift", [(p, 0), (w, 0), (z, top.end(s)(p, w)), (c, 1)], ...)` gathers the
time to the top of a free throw from (p, w). The inner block prints first, and the outer's line says `z changes at the
rate top.s(p, w)`. "The motion goes on until that moment" then says that the inner number has a value along the way.
Each such number is C^1 wherever it has a value, so the outer is a definition like any other. Refused, each in its own
words: a number of a definition listed after, or of itself; a derivative, or the value of a derivative of the inner's
motion, by value (that needs order 2); arguments with a root, pi or another such number; an inner number in `until`
that is not in the rates. With `along`, the outer's derivatives hold the inner's first derivatives, so the inner needs
its own `along` in each argument that moves. Nothing gives such an outer a value yet: its `ends` would need a
`lasts_for` with such a rate, and `at_end` and `jet` carry no inner number. No step is at the outer's own unknowns, and
a question holds no such definition. See [ADR 145](../../adr/0145-definitions-whose-rates-hold-another-definitions-numbers.md).

## Fields inside a definition

A field of the statement may be in a definition's rates, `until` and start: `(m, F(x))` gathers any push F over one
turn of an orbit, and `start=[(x, G(x1)), ...]` throws a ball from any ground G. Each derivative of the field there is
of one order less than the field is declared through; of a definition of order K, a derivative F^(i) needs |i| + K
([ADR 151](../../adr/0151-orders-of-definitions-that-hold-fields-or-others-numbers.md)). The definition is then one of ADR 119's for each F of the
declaration, and a claim about its numbers is for every F that meets the premises. The field's line says "defined at
every point", also in a claim about numbers. Refused: a field that `same_for_all` chooses (a choice could leave the
definition with no value), a field declared over the definition's own unknowns, a field in the time of `at_time`, and
a question with such a definition. No fact ties a value of the field to such a number: `ends` would need a
`lasts_for` with a field, and `at_end`, `jet` and a cited `given` carry no derivative of a field. An open claim may
tie them, and be true, so where a statement with such a definition is used, a derivative of the field stands only for
the same derivative at the arguments put in. See [ADR 146](../../adr/0146-fields-inside-a-definition.md).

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
| `goes` | rates, at polynomials in plain unknowns, moving or fixed; `start`, `throughout`, what its ways and assumptions say |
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

## Names inside a definition

A name (`let`) of a part of the rates, the start or the time, made of the motion's own unknowns and arguments, is
printed inside the motion's lines, right after the first line, which binds what it reaches, under the line "each name
stands for its formula at each moment of motion flight, in each line of that motion". So a long force can be named
once: `(vx, -k1 * let("sp", (vx**2 + vy**2) * let("ir", 1 / r)) * vx)`. A name of the motion and of what is outside
it, and a name of the argument in `along`, which the line of its tangents moves, are refused. The rates of the
derivatives in `along` are worked out by `follow`: name their parts with `names=[let("e", 3 * v**2 * dv), ...]`,
formulas of the motion's unknowns, their derivatives and the arguments. See
[names inside a definition](../language/claims.md#names-inside-a-definition) and
[ADR 136](../../adr/0136-names-inside-a-definition.md).

## The least or greatest over a window

With `at_time`, `least={"m": f}` or `greatest=` names the least or greatest of a formula over every moment from the
start to that time, as `low.bound("m")(u, t)`: see [the least or greatest over a window](least-over-a-window.md).

## Not done

`leaving` for a motion that starts on its level, a number of the motion's own future that keeps its value without
derivatives, a value of a derivative of order 2 or more, `reaches` or `by` as what shows that the motion goes on, these numbers in
what holds at every point, and `ends` of a definition whose rates hold another's numbers or a field.
