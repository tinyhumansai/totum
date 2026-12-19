---
description: What a proof for every case assumes, what to trust in it, how it was tested, and what the words cannot do.
---

# Proofs for every case: what to trust

This goes with [proofs for every case](every-case.md). It says what a proof there assumes, what you have to trust,
and what the words cannot do.

## What it assumes

`totum --evidence` lists what each claim assumes: what is given, what has to be true at the start, what is said to
hold at every moment or step or just before an event, and what is taken as fixed.

```text
  theorem 'it_never_comes_back': rests on assumptions
    given: '- w^2 + c > 0'
    given: 'R > 0'
    at the start: 'v - w > 0'
    at the start: 'R - 1/2 start > 0'
    at the start: 'R - start >= 0'
    at the start: '(- 2 G M + R v^2 - R c) / (R) >= 0'
    taken as fixed, having no rate: G M, c, start, w
```

So that nothing goes missing, `given`, `lasts`, `happens`, `settles`, `joined`, `repeats`, `reaches`, and `encloses`
have to be in the theorem or `assert` itself, and not in a helper outside it. An `event` assumes nothing until
`lasts` takes it, so it can be made anywhere. `given` cannot be in a generator either. What a number is `above` is
part of what the number is, and is not listed, except for a number that is new at each step.

## What you have to trust

- The search is not trusted. A proof is a list of products of known facts and squares that add up to the claim.
  Another piece of code multiplies it out and compares, so a search that errs loses proofs and makes no false ones.
  A theorem proved with [the optional solver](every-case.md#finding-a-sum-of-squares) can be certified because
  the rational squares are checked on their own.
- A second program can check each proof. `totum --proofs FILE` writes them down with every step, and
  [a small checker](certificates.md) that shares no code with the prover goes through them. Then you have to trust
  that one file, and the arithmetic that brings a formula to its simplest form. CI does this for the library and the
  examples. The checker knows events and `so` as well, and what lasts as it changes in proportion to itself.
- Without that, this is trusted: the arithmetic of formulas, the rules for roots and for change, and the rules of
  `lasts` with its events (which `gronwall` is built on), `happens`, `settles`, `joined`, and `repeats`. They are in
  `src/totum/prover.py` and `joins.py`, with the reason for each beside it.
- That each choice is remembered. A comparison whose answer may pick a formula, as in an `if` or `max`, is kept
  with its answer when it is shown from what is given or from what an unknown is `above`, and so is the sign by
  which a root is written. Each word about a motion asks those about what moves again, without either, and
  refuses the motion if one is not shown ([ADR 65](../adr/0065-ask-choices-again-where-things-move.md)). What
  only lets the work go on is not kept: an `assert` that holds, a law's range that holds, and Totum's own checks.
  Which is which is read from the program's code, where the question was asked.
- That a choice stays in its claim. What is given, and the side of an `if` that took cases, end with the claim,
  and a formula that they picked does not. So once a claim makes such a choice, what the program can reach
  outside it is looked at, and again when it ends. If it changed, and a choice is not shown without what is given,
  the claim is refused, and stays refused if the program catches the error. A cache of `functools` forgets what
  it worked out. What can be reached, and what is not seen, such as what only an object of Totum holds, is in
  [ADR 69](../adr/0069-choices-stay-in-their-claim.md).
- What can never be true is refused. From `x > 1` and `x < 0` anything follows. So one case has to meet all that is
  given. If none is found, name one: `given(..., example=[x == 2, y == 1])`.

## What cancels still counts

A formula keeps each root and log that it was made of, as it keeps what it divides by. With `given(x >= 0)`,
`sqrt(x) - sqrt(x) + 1` is written as 1, and `0 * sqrt(x)` as 0. But neither has a value below zero, so each word
asks that the root has one, as it would if the root were still there:

```python
x = unknown("x")


@theorem
def one_is_one():
    with given(x >= 0):
        one = sqrt(x) - sqrt(x) + 1
    return show(one == 1)
```

This is refused with "'0 == 0' was made with sqrt(x), which is not in it now, but has a value only where x is not
below zero. If that was ruled out in a `with given(...):` block, ask for the proof inside the block, as in
`return show(...)`". Inside the block it passes. The same holds for `sqrt(x) ** 0`, for `exp(sqrt(x) ** 2)`, which
is written as `exp(x)`, for a log, and where a formula is put in for an unknown, as `where` does. `reaches` follows
such a root, `encloses`, `integral`, and `least` refuse one, and `lasts` and the other motion words ask that it has
a value wherever they ask it of a root that is still there. A root of a sum of squares, and e to a power, have a
value always, so they may cancel freely: `exp(x) - exp(x)` is 0 for every `x`.

## How we tried to fool it

Each test below finds mistakes, and none can show that there are none.

Claims and motions:

- Of random claims with random things given, the search showed 409. None failed on the cases tried. After
  [the search was made to reach further](../adr/0026-search-further-for-proofs.md), it showed 255 of 900 more, and
  none failed on 240,349 exact cases.
- Of random motions, `lasts` showed 239, and none failed in 5,917 runs that followed them in small steps.
- Of random sums and steps, `repeats` showed over 1,000, and none failed in about 200,000 exact steps.
- Versions that we broke on purpose were caught in all three of those tests.
- Of random motions, `happens` showed over 1,000. None failed in about 9,000 runs, with forces picked to hold it up,
  and four broken versions were caught.
- Of 1,301 claims whose evidence names nothing as fixed, none failed when the unknowns without a rate changed at
  random. Of those whose evidence names one, 41% failed when that one did.
- Of random motions with random events, `lasts` showed 963. None failed in 19,221 runs that followed them through
  52,320 events, and five broken versions were caught, two of them by one run each.
- Of random motions of two unknowns, with rates of degree 2 at most, `lasts` showed that 414 stay above zero. None
  reached zero in 6,210 runs that followed their logarithms, so that rounding could not take them below it. A
  version that did not check the rest, 2a, was caught in 174 of 300 motions.
- Of random motions with a claim `x - y > 0`, `lasts` showed 163, all with a share that the search found. Without
  the share search, none of 1,000 were shown. None closed the gap in 2,445 runs, and a version that took any share
  was caught in 212 of 300.

Reviews found nine ways to a false theorem, which are now refused. Four of them hung on what had been written
before: after `abs(sqrt(x))`, the root of `x` was taken to exist for every `x`.

A later review found a tenth: a formula of a motion picked by what is given about something that moves, as with
`max(0, -h)` where `h > 0` is given. Eight programs that showed what is false that way are refused now.
A later review found five more with one cause, which are now refused too. `lasts` took it that each claim in
`always` has a value just after the first moment at which one fails, and changes without a jump. Two claims could
give each other a value, so that `x' = 1` from 0 kept `x` at 0. `1 / x > 0` lasted for `x' = -1`, as its change is
not below zero while it has a value. `exp(1 / x) - 2 > 0` did too, in the prover only. And an open integral that
moves could jump, in a claim or in a share. Each claim with `>` now has a value from those before it, and such an
integral may not move there. See [ADR 66](../adr/0066-what-lasts-keeps-its-value.md).

An eleventh: a theorem that picked such a formula under `given`, and left it in a list, a name, or a cache for the
next theorem, which then showed it with nothing given. The four programs of that review are refused now.

`joined`:

- Random theorems about motions that can be followed exactly were put together at random. It accepted 11,721 of
  these, 6,031 of them with a goal, and none failed in about 132,000 runs.
- Four versions that we broke on purpose were caught: one that does not ask for what is true at the start, one that
  keeps it after a goal, one that takes it for true at every moment, and one that does not compare the rates.
- A review then found a false one: it forgot what an unknown is `above`, if that was only in what is given. The
  second checker refuses it.

`settles`:

- Of 161,180 random claims about motions whose limits are known exactly, it showed 19,025. None failed in 743,388
  runs, with margins down to a millionth.
- Of 162,028 random joins with a limit in them, 1,907 were accepted, and none failed in 58,988 runs. The second
  checker accepted all of both.
- We made 13 broken versions. Random claims found a false theorem from 11 of them. The other two needed one written
  by hand: a version that takes what is assumed of a limit as a reason that it is there, and one that lets the limit
  be in the rates. The second checker let none of these through.
- A review then found that one theorem could use a name for two limits, and that a limit could be assumed to be
  below its floor, from which anything follows. Both are refused now. An assumption about a limit that can never be
  true, but that no single state shows to be so, is still not seen.

## Limits

- It knows sums, products, quotients, whole powers, roots, and sizes. It has the exact waves of a symbolic angle
  (see [ADR 34](../adr/0034-exact-waves-at-a-symbolic-angle.md)), and [e to a power and the log](exp-log.md) of an
  unknown, with the laws that the page lists and no others.
- `settles` finds an unnamed limit when a formula goes one way. `settles_at` checks a named equilibrium for a
  bounded autonomous polynomial motion. The checker trusts continuation for bounded solutions of smooth
  fields and the omega-limit set argument in [ADR 88](../adr/0088-certify-convergence-to-a-named-equilibrium.md).
  A row of paths cannot itself be given a limit path.
- Sums of any length have a bound, but no value: [`geometric_sum` and `power_series_tail`](series.md) show a bound
  after any number of steps, not a limit, and no claim for a given n.
- [`encloses`](flows.md) and `reaches` establish existence and locate the solution up to a finite time.
  `settles_at` proves forward continuation and convergence without locating the solution at a specified time.
  `lasts` says what is so for as long as it goes on. `happens`, `hits`, `settles`, and a `joined` that waits for
  one of them say that the goal comes true, or the motion ends first: they do not show that it goes on until then,
  and the second checker prints "unless the motion ends first". `lasts` also takes for granted that what moves
  does so without a jump, but for the events that it is given. It does not find what a collision does: that has to
  be given as an event. It does not take it that a claim keeps its value: each claim in `always` has to have one
  from those before it. [`comes_back`](rounds.md) also shows that a motion goes on for ever, for one that is
  back where it began, and only if what it builds on shows that the motion gets back, as `reaches` does for what
  it follows, and the rest of the motion goes on as long, with no claim in `throughout` that could end it before.
  Built on
  `happens` or `hits`, it says that if the motion gets back, it goes on for ever.
- Nothing shows that an event happens, and `happens` knows no events. So that a ball does come down
  again is not shown. [`hits`](first-hits.md) shows that a level comes to zero, and by when, but not that an event
  fires there: that is still given. An event does the same each time: it has no number that is new each time, as
  `repeats` has.
- A motion needs something to show. `lasts` with no claim in `always` and none in `never_falls` is refused.
- Numbers have to be exact, so `pi`, `log(2)`, and measured numbers are refused. `pi_angle` and
  [`exact_log(2)`](exp-log/exact-log.md) are exact, and have no digits.
- An [`abs_wave_integral`](integrals/waves.md) has a value only between half
  multiples of `pi_angle`, or for an antiderivative zero where the wave is. A window has no value, and is
  bounded only through the three orders of its ends, given as facts.
- The mean value theorem and Taylor bounds are for polynomials, waves, roots, and quotients, as an inequality, with
  no strict form. See [intervals](intervals.md).
- An [`integral`](integrals.md#a-log-a-division-or-a-root) with a log, a division, or a root has its value only
  between ends in a known order, where each of them is shown to have a value. It takes no end at infinity.
- Many facts at once are slow. A claim about 14 unknowns took 45 seconds with every step named. `using` helps.
- The search stops at products of two given things, and at squares that completing the square finds.
- `joined` takes theorems about one motion, or about numbers. It does not take what `repeats` showed, so joining a
  sum within a sum is still up to the reader. Nor does it know that a program computes the formulas in a theorem.
- It has no sets. The least and greatest of numbers that are written out are [words](finite-sets.md), but a family with
  a symbolic length, and an induction on the number of its members, are not.
- It shows what follows from a law, and not that nature obeys it.
- Whole numbers are in the checker, and only partly in the prover. [ADR 39](../adr/0039-whole-numbers-floors-and-divisors.md)
  adds `whole` unknowns, floors, and `multiple` to the file. `integer(...)` makes a whole number in the language, and
  the prover writes it. It does not write a floor or `multiple` yet. A greatest common divisor of numbers is whatever
  Python computes, and is not in the file.
