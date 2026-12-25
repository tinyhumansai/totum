---
description: Show with goes what each motion from a start does for the rest of its life, as one of some ways, with no method.
---

# What a motion does for the rest of its life

A puck slides at a steady speed. It goes past every mark, or it stays behind one. [`tells`](methods.md) says that with a
method that tells the two apart. `goes` says less: each motion goes one of these ways, and nothing says how to find out
which. That is what many texts say, and it needs no method.

```python totum
# A puck that slides at a steady speed w, from the place a.
place, speed, begins_at = unknown("x"), unknown("w"), unknown("a")
mark, size = unknown("N"), unknown("R")
slide = [(place, speed)]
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
def when_it_leaves():
    with given(speed > 0):
        why = answers(gets_away, [it_gets_past, and_stays_past])
        return goes(slide, [place == begins_at], [gets_away, stays], by=why)


@theorem
def when_it_stays():
    with given(speed <= 0):
        why = answers(stays, [it_stays_behind], some=[(size, begins_at)])
        return goes(slide, [place == begins_at], [stays], by=why)


@theorem
def each_puck_goes_one_way():
    """Split the speeds in two."""
    split = either_fixed(speed > 0, when_it_leaves, when_it_stays)
    return goes(slide, [place == begins_at], [gets_away, stays], by=split)
```

The checker prints, for the last theorem:

```text
x changes at the rate w
w, a never change
at first: x - a == 0
for each motion from such a start, it goes one of these ways, which is then true of it:
the way 'it goes past every mark' says that all of this is so
for each number N there is a moment, at the start or later, unless the motion ends first: x - N > 0
from that moment on, for that N: x - N > 0
the way 'it stays behind a mark' says that there is a number R with which all of this is so
from the start on: -x + R >= 0
```

## What it says

`goes(rates, start, ways, assuming=[...], throughout=[...], by=..., exact=False)` says: for each motion that obeys the
rates and begins as `start` says, and that goes as each of `assuming` says, one of `ways` is true of it.

- `start` is any claims, as for [`joined`](every-case/joining.md). It need not be one state.
- Each unknown with no rate, that is not a number of a way or of an assumption, never changes. With `exact=True`, it is
  said only of fractions for them, as `tells` is, and the words say so.
- `throughout` cuts the motion where one of its claims first fails, as for `joined`, and is printed as `at every
  moment: ...`. What is assumed is assumed of the motion so cut.
- A way is an [`ending`](methods.md#what-an-ending-is), printed as an answer of `tells` is. What it says of a later
  moment is so unless the motion ends first. It may say what is so at the moments at which something is, with
  [`so` and `when`](methods.md#claims-at-some-moments).
- Each number of a way's `some` or `for_each` is named by what the way says: by a claim, or by a moment alone, in the
  formula of its first moment, what is so up to it, or its deadline, which the words print too. So
  `says(once=[x >= 0], first=x - N >= 0, for_each=[N])` prints "for each number N, if at some moment, at the start or
  later, x - N >= 0, then at the first such moment: x >= 0". A number that nothing names is refused.

## What is assumed of each motion

`assuming` holds a `says`, or an `ending` for an assumption with `some` numbers (its name is not part of the claim).
The words list each before the ways:

```text
for each motion from such a start that goes as follows:
assumed: there is a number R with which all of this is so
from the start on: -x + R >= 0
each such motion goes one of these ways, which is then true of it:
```

An assumption has no `so` and `when`, no `by` and no `first`, and no moments one after another, so far. A proof
takes a part of an assumption for true by naming it in `because`, as a theorem is named. One with `for_each`
needs a formula for each of its numbers, of what never changes: `far.where([(M, N / 2)])`.

- **Only `always`.** It is true at every moment, as what is in `throughout` is. So it lets a proof show nothing that
  `throughout=[X]` would not: it says the same of fewer motions. That is its use: a text says "for each motion that
  never comes within d", and with `throughout` the claim would also speak of motions that come within d later.
- **With `once`.** It holds for each motion that does not end first: there is a moment at which `once` is so, and from
  which `always` is. The proof waits for that moment, but only while it has waited for nothing else, as an
  [enclosure](flows.md) must come first. After that, the moment may be an earlier one, so it gives only its `always`,
  from the later of the two moments on, and what was so only at the moment reached is forgotten. A motion that ends
  first is spoken of too, and gets nothing from it: a way that waits says what comes unless the motion ends first, and
  one that says only `always` cannot wait.
- **With `once` and `sure=True`.** The motion gets to that moment. One that ends first, or that `throughout` cuts
  first, is not spoken of.

### A moment that is assumed to come

"If the puck is still on the table at t = 5, the table is at least 5 w long." The table ends the motion:
`throughout=[L - x >= 0]`. With `once=[t >= 5]` alone, a puck that falls off at t = 1 ends first, so it is spoken of,
and the claim is false of it. `says(once=[t >= 5], sure=True)` leaves it out, and prints:

```text
the motion gets to a moment, at the start or later, at which: t - 5 >= 0
```

- It is only for what `goes` assumes. A way of `goes` and an ending of `tells` say that a moment comes unless the
  motion ends first, and neither takes it.
- `says(once=[t > N], for_each=[N], sure=True)` speaks only of motions that go on for ever.
- **A proof takes the same from it as from `once` alone.** Nothing says that the moment comes, so a claim that is
  true only because of it can be stated, and not yet shown. `always=[L - 5 * w >= 0]` above is one: no rule takes a
  claim of fixed numbers from a later moment back to the start. `once=[L - 5 * w >= 0]` is shown, at that moment.
- Inside [`same_for_all`](language/claims.md#numbers-the-same-for-all), nothing in its `once` is made of a number or a
  field that is chosen: a choice could put the moment past the end of every motion.

Before you state such a goal, ask:

1. Can the motion get to the moment inside `throughout`? With `throughout=[f > d]` it ends where `f == d`, so
   `once=[f <= d]` never comes, and the claim says nothing. Write `f >= d`.
2. Does `throughout` cut the motion where the stretch that you mean ends, and not later?
3. Does any other line name a number that `same_for_all` chooses: `given`, a rate, `start`, `throughout`, the
   `always` beside the `once`, or another assumption? A choice could cut each motion before the moment, or leave none.
   Only what is in `once` is asked.

[ADR 133](../adr/0133-a-moment-that-is-assumed-to-come.md) has the argument.

## Splits

`by` is one of three things.

- `answers(way, because, some=...)`: one way is so of every such motion, as an answer of a method is shown. A number
  in `some` is a formula of what is fixed, and of the numbers that an assumption says there are.
- `either_fixed(claim, yes, no)`: the fixed numbers are split by a comparison that has a value wherever what is given
  is true. `yes` is a theorem that used `goes` with the claim among what it was given, and `no` one with its other side.
- `either(claim, yes, no, ...)`: the motions are split by the whole life of one claim P. The checker makes what each
  side assumes from P itself, and each side assumes that besides what is assumed here:

| Form | `yes` assumes | `no` assumes |
| --- | --- | --- |
| `either(P, yes, no)` | P at every moment | `not P` at some moment |
| `either(P, yes, no, bounded=R)` | there is R with P(R) at every moment | for each R, `not P(R)` at some moment |
| `either(P, yes, no, for_good=N, clock=t, after=T)` | for each N, from some moment on P(N) | there is N such that for each T, `not P(N)` at a moment with t > T |

`t` changes at the rate 1. P has a value at every moment: it is made of plain unknowns, or what is given and
`throughout` give it one, which the proof shows. Then where P is not so, `not P` is. A motion that ends is on the
second side at least, as what only comes unless it ends first says nothing of it. [`test_goes.py`](../../tests/test_goes.py)
has a program for each form.

Each side is about the same rates, `start`, and `throughout`, is given nothing that is not given here (or the side of
`either_fixed`), and goes only ways that are here. A side that says `exact=True` is only for a `goes` that does too.
Sides are matched strictly, word for word: a side assumes exactly these assumptions and its own side, in any order, so
one that assumes less is refused too; it has the same `throughout`, not fewer claims; and each of its ways is one here
with its claims in the same order.

## Fields and premises

A rate or a way may have a field, and `goes` may stand in a `with everywhere(...)` block, as `tells` may: it then
speaks of every motion of every field that meets the premises, and each way's `joined` takes them
([ADR 122](../adr/0122-premises-around-numbers-and-in-goes.md)). A premise names no number of a way or of an
assumption, as that may be another for each motion, and no point of a premise is one of them. A side of a split takes
for true only premises that are here, word for word: it is shown in the same block, or in none. The number of a split,
and `after`, is no point of a premise, and `either_fixed` is not split by a field, as `F(0) >= 0`.
[`test_goes_with_fields.py`](../../tests/test_goes_with_fields.py) has the programs and the refusals.

## Why it is so

A way shown by `answers` is shown for all motions at once, by a [`joined`](every-case/joining.md) for each thing that
it says. A split is the excluded middle: for numbers, of one comparison that has a value; for motions, of one claim in
the two forms "there is R with P(R) at every moment, or for each R not at some moment" and "for each N, from some moment
on P(N), or there is N with P(N) failing again and again". Each motion is on a side, and there what the side says is
true of it. [ADR 111](../adr/0111-what-a-motion-does-for-the-rest-of-its-life.md) has the argument.

## Questions about how a motion goes

`whether` asks how each motion from a set of starts goes, in words that are the same whichever side is shown, so a
question can be posed before anyone knows the answer ([ADR 132](../adr/0132-questions-about-how-a-motion-goes.md)). It
takes a function of `by` that says one `goes`; `by=None` states it, and `yes=answers(...)` shows it. A side no names a
point, the theorem that shows how the motion from it goes, and one that shows how long it goes on.
[`tests/test_questions_about_motions.py`](../../tests/test_questions_about_motions.py) has the whole program:

```python
behind = ending("it stays behind the mark", says(always=[1 - x >= 0]))
failing = [fails("moment", claim=0, deadline=2)]
crossed = other_side([behind], failing, clock=c)  # the way that `it_crosses` shows, from the point


@theorem
def a_puck_crosses_the_mark():
    with given(1 - a >= 0):
        return whether(
            lambda by: goes([(x, w)], [x == a], [behind], by=by),
            no=fails_at(
                [(w, 1), (a, 0), (x, 0)],
                clock=c,
                fails=failing,
                shown_by=it_crosses,
                lasting=it_goes_on_until_two,
            ),
        )
```

It prints "the question, whether all that follows, up to the answer, is so", the words of the `goes`, and last
"answer: no, as the motion from the point w = 1, a = 0, x = 0 meets all that is given and assumed, and goes none of
these ways". A side yes prints "answer: yes, all of it is so".

- **Yes** is a `goes` that says all that is asked: the same rates, start, `given`, `throughout`, ways in order,
  assumptions, `exact`, and bounds that the question prints.
- **No** is an exact point that meets what is given, each bound and the start; a `goes` from it, given the pin of each
  fixed unknown, with a fresh clock c of rate 1, that goes the one way `other_side(...)`; and a `lasts_for` with the
  same rates and clock, from starts that hold the point, that keeps each claim of `throughout`.
- `fails` says how each way fails: `"moment"` (by a `deadline` or not) for what is so from the start on; `"never"`,
  `"never_when"` (at the moments of the rest of `once`), `"again"` (for each fresh T `after`), and `"then_never"` for
  a way with `once`; `"first"` for one with `first`, whose formula is a polynomial and, with `==`, not above zero at
  the point. `each` gives a formula for each number of `for_each`, which takes away no atom of the claim that may
  have no value.
- A way with moments one after another fails at the moment that `moment=k` names, or at what is so from the last on
  without it, where each moment before is a first moment: as `"first"`, a later one after the moments before, each
  with `comes`; as `"never"`, a moment that comes, or one that a theorem waits for. With `after` on the first moment,
  its formula is below zero at the point, or zero and falling.
- A moment that what is asked assumes to come (`sure`) comes in the other side by a deadline of `fails_at(...,
  sure=[(i, j, D)])`, above zero at the point, or needs a motion that goes on for ever.
- A deadline D is at least 0 at the point, and at most how long the motion goes on. Only `"moment"` and `"first"` take
  one, and `"first"` of a chain only at its first moment. A way that fails by a deadline, and not for each number of
  the way, needs the motion to go on until D; every other needs a motion that goes on for ever: a `lasts_for` whose
  time is a fresh unknown h, given only `h > 0`, and in no rate and no claim of its start.

## Limits

- Nothing builds on a `goes` but another `goes`: no `joined`, `comes_back`, or `goes_by` takes it, as its ways are true
  only of the motions that meet its assumptions.
- A number of a way is a formula. It cannot be where something settles yet.
- An assumed `always X` is refuted by nothing: a rule that a motion that is bound to fail X is not spoken of needs, as
  a proof step, a statement's own mark that no motion ends before its goal, which totum keeps only for the words
  ([ADR 68](../adr/0068-the-checker-prints-only-what-it-checked.md)). That mark is not `sure=True` of an assumption,
  above ([ADR 133](../adr/0133-a-moment-that-is-assumed-to-come.md)): one is shown of a statement, and the other is
  assumed of the motions spoken of. Neither is a step that a proof may use.
- A number of `for_each` of an assumption is put in for only where it is not inside a root, a division, or another
  atom: the second checker refuses that. The prover asks more, that all of each such claim is made of plain unknowns.
- No exact example checks a `goes`, as none follows a motion through time: a stated one stays a listed gap.
- A field in the rates of a `tangent` is refused, as the tangent needs smooth rates. An assumption that names a field
  and nothing that moves may leave no field, and then the claim says nothing, which is true.
- A question about a motion takes no way with a deadline, or with `so` after a moment; no chain whose first moment is
  by a deadline or says what is so up to it, and no failing place after a moment that is not a first moment;
  no `throughout` with `==` or `!=`; no premise, field or derivative in the start; and no number that a motion defines
  in `given`, `start` or `throughout`, so far.
