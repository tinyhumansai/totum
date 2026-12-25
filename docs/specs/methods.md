---
description: Show with tells that one method says how a motion ends, for every exact start, and that it always stops.
---

# One method for every start

Throw a ball up from a planet. Does it come back? [`happens`](every-case/in-the-end.md) shows that a slow one does, and
[`lasts`](every-case/lasts.md) that a fast one does not. The question itself is another one. Its answer is not the same
for every start, and what it asks is whether there is *a way to find it*: one method, for all starts, that always stops,
and is never wrong. `tells` says that, and shows it.

```python totum
# A puck that slides at a steady speed w, from the place a.
place, speed, begins_at = unknown("x"), unknown("w"), unknown("a")
mark, size = unknown("N"), unknown("R")
slide = [(place, speed)]

# The two ways in which it can go, and what each of them means.
gets_away = ending(
    "it goes past every mark", says(once=[place > mark], always=[place > mark], for_each=[mark])
)
stays = ending("it stays behind a mark", says(always=[place <= size]), some=[size])


@theorem
def it_gets_past():
    with given(speed > 0):
        return happens(place > mark, slide, counts_down=mark + 1 - place, by=speed)


@theorem
def and_stays_past():
    with given(speed > 0):
        return lasts(slide, always=[place > mark])


@theorem
def it_stays_behind():
    with given(speed <= 0):
        return lasts(slide, always=[], never_falls=[place <= size])


@theorem
def one_look_at_the_speed_tells():
    """Ask whether the speed is above zero."""
    return tells(
        slide,
        start=[place == begins_at],
        endings=[gets_away, stays],
        method=asks(
            speed > 0,
            answers(gets_away, [it_gets_past, and_stays_past]),
            answers(stays, [it_stays_behind], some=[(size, begins_at)]),
        ),
    )
```

[`does_it_come_back.totum.py`](../../examples/does_it_come_back.totum.py) does this for the ball, and
[`do_they_part.totum.py`](../../examples/do_they_part.totum.py) for two bodies that pull on each other.

## What it says

The checker prints, for `one_look_at_the_speed_tells`:

```text
x changes at the rate w
w, a are exact numbers, fractions such as 3/7, and never change
at first: x - a == 0
there is one method of exact steps, the same for every such start, that always stops and gives one of these answers, which is then true of each motion from that start
the answer 'it goes past every mark' says that all of this is so
for each number N there is a moment, at the start or later, unless the motion ends first: x - N > 0
from that moment on, for that N: x - N > 0
the answer 'it stays behind a mark' says that there is a number R with which all of this is so
from the start on: -x + R >= 0
```

- **The method is not in the words.** Two methods that answer the same question show the same statement. So a question
  can be written down before anyone has a method for it.
- **Every start is one of exact numbers.** Every unknown that has no rate, in `start`, in the rates, or in what is given,
  is a fraction. A method can have all of a fraction. It cannot have all of any real number.
- **"Unless the motion ends first"** is as for `happens`. A motion that runs into a place where its rates have no value
  ends there. One can also end by going past every size in a finite time, as `x' = x^2` does. Then each `once` is
  right. So find out first how a motion can end, and say in the other endings what keeps it from that, as
  `says(always=[distance >= d])` does where it can only end in a collision.
- **"Of each motion from that start"** says nothing of a start from which there is none. That is one at which the rates
  have no value, such as a distance of 0 that a pull divides by. Any answer is right there. Leave such starts out with
  what is given of the exact numbers, as `a > 0` for a distance that starts at `a`. What is given of a thing that moves
  only lets the rates be written. It is not part of what is shown, and is not in the words.
- An ending that the method never gives may be in the list. It says nothing of whether some start ends so.

## What an ending is

| Write | What it does |
| --- | --- |
| `ending(name, says(...), ...)` | one way in which a motion can go. All of its `says` are so. The name is plain words, and is printed |
| `says(once=[...], always=[...], for_each=[N])` | all of `once` comes true together, at the start or later, and `always` is so from that moment on. Without `once`, it is so from the start on. It is said for each number `N` |
| `says(once=[...], by=(t, T))`, `says(once=[...], first=g >= 0)` | as `joined` with [`by` or `first`](every-case/joining.md#by-a-deadline-and-the-first-moment-of-something): the moment comes by T on the clock t if the motion is still going on then, or `once` is so at the first moment at which `g >= 0`, if there is one. Not in what `goes` assumes |
| `says(once=[...], first=g >= 0, after=True, then=[moment(...)], comes=True, up_to=[...])` | [moments one after another](every-case/joining.md#moments-one-after-another): the first after the start, later moments each from the one before, that one comes, unless the motion ends first, and what is so up to it; `always` is so from the last one on. The joined that shows it takes one list of theorems for each stretch, and with `comes` the one theorem of its stretch that waits shows that it comes. Not in what `goes` assumes, and not in an answer from `later` with a first moment |
| `says(so=[...], when=[...])` | what `so` says is so at each moment at which all of `when` is, from the start on, or with `once` from that moment on, as `lasts` [says it](every-case/lasts.md#what-follows-at-some-moments); see [claims at some moments](#claims-at-some-moments) |
| `says(once=[...], sure=True)` | only in what `goes` assumes: the motion gets to that moment, so one that ends first is not spoken of; see [goes](goes.md#a-moment-that-is-assumed-to-come) |
| `some=[R]` in `ending` | there is a number `R` with which all of the ending is so |

`R` is one number for all of an ending, and it is there before any `N` is chosen. So these say different things:

| What is meant | How to write it |
| --- | --- |
| it stays within some size | `ending("it stays near", says(always=[r <= R]), some=[R])` |
| it gets past any size, for good | `ending("it leaves", says(once=[r > N], always=[r > N], for_each=[N]))` |
| it gets past any size, again and again, with a clock `t` | `ending("it swings out", says(once=[t > T, r > N], for_each=[T, N]))` |

### Claims at some moments

`says(so=[...], when=[...])` says what is so at each moment at which all of `when` is: at each crossing of the bottom
moving right, a swing has the energy of its start.
[`tests/test_said_at_some_moments.py`](../../tests/test_said_at_some_moments.py) has the whole program:

```python
x, v, k, u = unknown("x"), unknown("v"), unknown("k"), unknown("u")
swing = [(x, v), (v, -k * x)]
crossing = ending(
    "it has the energy of the start at each crossing",
    says(so=[v**2 - u**2 == 0, v != 0], when=[x == 0, v > 0]),
)


@theorem
def its_energy_lasts():
    return lasts(
        swing, always=[], never_falls=[v**2 + k * x**2 - u**2 >= 0, u**2 - v**2 - k * x**2 >= 0]
    )


@theorem
def at_each_crossing():
    return goes(swing, [x == 0, v == u], [crossing], by=answers(crossing, [its_energy_lasts]))
```

It prints `from the start on, at each moment at which x == 0 and v > 0: v**2 - u**2 == 0 and v != 0`. With `once`,
it is said from that moment on: `says(once=[y > N], so=[y - N > 0], when=[y - N - 1 <= 0], for_each=[N])` prints
"from that moment on, for that N, at each moment at which -y + N + 1 >= 0: y - N > 0".

- `so` and `when` take claims of every kind, and go together. Neither is empty.
- Each claim of `so` is shown at such a moment from `when`, from what is given and holds at every moment, and from
  what the theorems say from the moment of `once` on. What is so only at the start, or only at the moment of `once`,
  is not taken: `x == 0` at the start says nothing of the next crossing.
- `when` holds no number that a motion defines, as the `when` of `lasts` does not. `so` may hold one, as `always` may.
- It is not in what `goes` assumes, not with `first`, not with moments one after another, and not in an answer from
  later.
- `abs` says it too only for a strict `when`: `max(-w, x) >= 0` is "at each moment at which w > 0: x >= 0". Where w
  only touches zero, as w = -(t - 1)^2 does at t = 1, "at each moment at which w >= 0: x >= 0" says more: with x = -1,
  the first holds at every moment, and the second fails at t = 1.

[ADR 131](../adr/0131-claims-at-the-moments-at-which-something-is-so.md) says why it is sound.

## What a method is

| Write | What it does |
| --- | --- |
| `asks(claim, yes, no)` | asks whether a comparison is true, and takes one of two ways |
| `goes_on([(n, n - 1)])` | changes what it keeps in mind, all at once, and begins again at the top |
| `goes_by(theorem)` | goes on as the method of another theorem does, and gives what that one gives |
| `answers(ending, [theorems], some=[(R, 2 * a)])` | stops, and gives an ending, which the theorems show |

A method has the exact numbers of the start, and what it keeps in mind. It can add, subtract, multiply, divide, and
compare. It cannot take a root: compare squares instead. With these steps, and as many numbers as it likes, a method can
work out whatever a computer can. So "there is a method" means that a program can do it.

- `begins=[(n, a**2)]` says what each number that it keeps in mind is at first.
- `keeps=[n >= 0]` holds claims about its numbers that are so at first, and that each step keeps.
- `counts_down=n, by=1` says why it stops: where it goes on, `n` is not below zero, and the step makes it less by 1 at least.
  How much is made of the numbers of the start, so it is the same at every step.
- In `answers`, the theorems are gone through as [`joined`](every-case/joining.md) does. What is known is all that was
  given and kept, and what was answered on the way. If an ending has several `says`, give a list of theorems for each.
- `using` in `answers`, `goes_on`, and `goes_by` holds claims and theorems about the numbers of the method, as for `show`.

## A question that is split

A hard question can be split by what a method can ask. Each side is a theorem of its own, with that side given:

```python totum
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R = unknown("N"), unknown("R")
slide = [(x, w)]
gets_away = ending("it goes past every mark", says(once=[x > N], always=[x > N], for_each=[N]))
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])


@theorem
def it_gets_past():
    with given(w > 0):
        return happens(x > N, slide, counts_down=N + 1 - x, by=w)


@theorem
def and_stays_past():
    with given(w > 0):
        return lasts(slide, always=[x > N])


@theorem
def it_stays_behind():
    with given(w <= 0):
        return lasts(slide, always=[], never_falls=[x <= R])


@theorem
def for_a_fast_one():
    with given(w > 0):
        return tells(
            slide, [x == a], [gets_away], answers(gets_away, [it_gets_past, and_stays_past])
        )


@theorem
def for_a_slow_one():
    with given(w <= 0):
        return tells(slide, [x == a], [stays], answers(stays, [it_stays_behind], some=[(R, a)]))


@theorem
def for_all_of_them():
    """Nothing is left to join by hand: the two sides are every start."""
    sides = asks(w > 0, goes_by(for_a_fast_one), goes_by(for_a_slow_one))
    return tells(slide, [x == a], [gets_away, stays], sides)
```

The other theorem has to be about the same motion from the same start, with the same unknowns. Each of its endings has to
be one here, word for word. What it was given has to follow from what is known by then.

## A method that follows the motion

For most motions nothing tells how they end but to follow them: take steps of time, with a bound
on the error, until the state shows the answer. A method can do that if it keeps in mind where the
motion is. Here a body decays, `x' = -x`, from `x = a > 0`. The method follows it for one step of
a tenth, and then says that it stays above zero:

```python totum
from fractions import Fraction

x, s, a, h, t0 = unknown("x"), unknown("s"), unknown("a"), unknown("h"), unknown("t0")
decay = [(x, -x)]
timed = [*decay, (s, 1)]
stays_up = ending("it stays above zero", says(always=[x > 0]))
H = Fraction(1, 10)


@theorem
def it_stays_up_for_a_while():
    with given(h > 0):
        return lasts(timed, always=[x > 0], never_falls=[s >= 0], throughout=[s <= h])


@theorem
def it_gets_through_a_while():
    with given(h > 0, a > 0):
        return lasts_for(
            h,
            timed,
            clock=s,
            box=[(x, 0, a)],
            always=[x > 0],
            never_falls=[a - x >= 0],
            at_end=[x > 0, x <= a],
        )


@theorem
def it_stays_up():
    return lasts(decay, always=[x > 0])


@theorem
def two_looks_tell():
    with given(a > 0):
        return tells(
            decay,
            start=[x == a],
            endings=[stays_up],
            begins=[(t0, 0)],
            keeps=[t0 >= 0],
            counts_down=2 * H - t0,
            by=H,
            place=[x > 0, x <= a],
            so_far=[x > 0],
            tau=t0,
            method=asks(
                t0 >= H,
                answers(stays_up, [it_stays_up], later=True),
                moves_on(
                    [(t0, t0 + H)],
                    by=H,
                    because=[
                        it_stays_up_for_a_while.where([(h, H)]),
                        it_gets_through_a_while.where([(h, H)]),
                    ],
                ),
            ),
        )
```

The words of `two_looks_tell` are the same as those of a method that answers at once: how a
method finds its answer is not in the words.

| Write | What it does |
| --- | --- |
| `place=[...]` in `tells` | claims about where the motion is at the method's own moment, made of what moves, the exact numbers, and what the method keeps |
| `so_far=[...]` | claims of the same kind that were so at every moment up to then |
| `tau=t0` | the number that the method keeps for the time of its moment. It begins at 0 |
| `lasts_for(h, rates, clock=s, box=[(x, low, high)], at_end=[...], always=..., never_falls=...)` | the motion goes on until the clock `s`, which starts at 0, is `h`, and then `at_end` is so. `lasts` shows, with `s <= h` at every moment, that the state stays in the box, and the rates are smooth there |
| `moves_on(to, by=h, because=[stays, arrives])` | follows the motion for the time `h`, to a new place, and begins again at the top. `stays` used `lasts` with `throughout=[s <= h]` alone, and `arrives` used `lasts_for(h, ...)` |
| `answers(ending, [theorems], later=True)` | the theorems are about the motion from the place. What the ending says from the start on comes from `so_far` before then |

- **At first** the method's moment is the start. So the place and `so_far` are shown of the state
  that `start` names, with the first numbers put in.
- **A proof about the method's numbers may take the place for true**, as some state is in it.
- **At `moves_on`** the step theorems are about every motion from a state in the place, with an
  extra clock that is the time since then, and the rates of this motion. The new place follows
  from where `arrives` says the motion is at the end, the new `so_far` from the old one before
  then and from what `stays` says during the step, and `tau` becomes `tau + h`.
- **At `goes_on`** the motion is where it was. If the place or `so_far` speaks of a number that
  changes, the new claims are shown from the old ones. `tau` changes only at `moves_on`.
- **Why `lasts_for` is right.** A motion that ends at a finite time leaves every closed and bounded
  set on which its rates are smooth. The box is one: each claim of the start shows, without the
  motion, that the state is in it, and the motion stays in it until the clock is `h`. So it goes on
  past then. A root or a log in the rates has to be of what is above zero in the box, and a division
  of what is not zero there. What lasts holds there too: each claim of it that is a polynomial, read
  as `>=`, may help to show that. Every unknown in the rates that does not move is fixed.
  [ADR 115](../adr/0115-methods-that-follow-the-motion.md) has the argument, and
  [ADR 134](../adr/0134-definitions-whose-rates-divide.md) that for what lasts.
- An example with more in it: a damped spring with a cubic force, `x'' = -x^3 - c x'`, kicked hard
  enough, swings past 1. The method keeps a box for the state, follows the motion in steps of a
  hundredth with one `lasts_for` that bounds the force on a bigger box, and answers when the box
  is past 1. `tests/test_methods_that_follow.py` has it; its proof takes about 30 seconds.

## Why it is so

Take fractions of which all that is given is true. The method begins with fractions, and makes only fractions, as none of
its steps makes anything else. It never divides by zero, as each formula that it gets to has a value there. So each of
its steps can be carried out exactly. What it keeps is so at first, and each step keeps it. What counts down is never below
zero where it goes on, and falls by a fixed number each time, so it goes on only so many times. Then it gets to an answer.
There, all that was given, kept, and answered is true of its numbers. The theorems show from that, for every motion from
that start, what the answer says. A number in `some` is made of numbers that are there by then, and nothing that the
theorems take for true is about a number in `for_each`. So the first is there before the second is chosen.

`_check_tells` in `certificates/rules_methods.py` is the rule. For each answer it makes the statement that a `joined` would show, and has
it checked as any other. Beside that it asks only for proofs about the numbers of the method, each made without a motion:
the method has to stop also where nothing moves.

## Limits

- **Following the motion needs a margin.** A method stops after so many steps, and each step has an error. So it can
  tell only what is so with some room: "it gets closer than 101/100 d, or it stays farther than d", and not "it gets
  to d, or it does not". A count cannot lean on the moment at which something happens: `happens` carries no time.
- `lasts_for` is only for a method's step: `joined` does not build on it. Its box is made of fixed numbers, and each
  root or log in its rates is of what is above zero there.
- That *no* method can tell is not something that Totum can say.
- `start` has one claim for each unknown that moves, such as `x == a`. The prover writes it with no division: name the number instead. A hand-written proof file may divide there, and the second checker then takes the start for true in a proof about the method's numbers only once that proof has shown, from what is given, that it has a value.
- That the numbers of the start are fractions is in the words, and no proof can use it yet: one is for all real numbers.
  A whole number of the start is whole in a proof too: from `n > 0` it may take `n - 1 >= 0`
  ([ADR 108](../adr/0108-whole-numbers-in-motions.md)).
- It takes no `throughout`. What has to hold of the motion is shown, or is part of an ending.
- What `goes` assumes says no moment by a deadline, no first moment, and no moments one after another, and an answer
  from later has no part with `first`: its moment would be the first after the method's own one, and one may have come
  before it.
- An answer from later has no part with `so` and `when`: its theorems are about the motion from the place, and nothing
  shows what the part says of the moments before.
- A number in `some` may have a root in it, as it is there and the method need not work it out. What `asks` compares may not.
- `joined` and motion `show` can use claims shared by every ending from the start onward. Put an
  exact rational constant in for each fixed unknown, and show the method's start and assumptions.
  The prover cannot do this yet for a method with a whole number of the start: `where` takes no
  whole number.
  A shared claim may refer to the motion and its fixed values. A claim about a number chosen
  inside an ending, or one stated only after a goal, stays in that ending. `goes_by` reuses the
  method itself and keeps its full set of possible answers.
- With long formulas the search takes long. Show what is hard for a few plain unknowns first, and put formulas in with
  `where`, as `do_they_part.totum.py` does. Two bodies in a plane then take about 20 seconds.
