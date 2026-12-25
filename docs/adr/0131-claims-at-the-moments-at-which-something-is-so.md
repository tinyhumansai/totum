# 131. Claims at the moments at which something is so

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

`lasts` says some of its claims only at the moments at which something is so: `so=[...]` with `when=[...]`
([ADR 117](0117-clocks-that-restart-at-events.md)). A `lasts` cannot be stated, though
([ADR 74](0074-state-a-piece-so-a-plan-is-checked.md), [ADR 110](0110-numbers-the-same-for-all.md)): a goal that is
stated for others to show is a `show`, a `tells` or a `goes`. What the endings of a method
([ADR 73](0073-one-method-for-every-start.md)) and the ways of a `goes`
([ADR 111](0111-what-a-motion-does-for-the-rest-of-its-life.md)) say is made of `once`, `always`, `by` and `first`.
So "at each crossing of the bottom moving right, a swing has the energy of its start", or "at each launch, the pair is
the closest one", had to be written with `abs`.

For a `when` of one comparison `w > 0` and a claim `x >= 0`, `max(-w, x) >= 0`, written with `abs` as
`-w + x + abs(-w - x) >= 0`, says the same at each moment at which both have a value. For `w >= 0` it says less: where
`w` only touches zero, it says nothing of `x` there. With `w = -(t - 1)^2` and `x = -1`, the `abs` form holds at
every moment, and "at each moment at which `w >= 0`: `x >= 0`" fails at `t = 1`. For `w >= 0` the two say the same
only where `w` crosses zero, by continuity. With a strict claim `x > 0`, `max(-w, x) > 0` also asks `x > 0` where
`w = 0`. And for a `when` with `==`, or with several claims (a launch is `R = S` and `R' > 0`), `abs` says it only
with a claim at a touch (`R = S` and `R' = 0`) that is not meant. A test holds the counterexample.

## Decision

`says(so=[...], when=[...])`, beside `always`, says what `so` says at each moment at which all of `when` is so: from
the start on, or with `once` from the moment of `once` on, for each number of `for_each`. It is a part of an ending
of `tells` or a way of `goes`, as `lasts` has it:

```python
crossing = ending(
    "it has the energy of the start at each crossing",
    says(so=[v**2 - u**2 == 0, v != 0], when=[x == 0, v > 0]),
)
```

The words of a way print one line for it:

```text
the way 'it has the energy of the start at each crossing' says that all of this is so
from the start on, at each moment at which x == 0 and v > 0: v**2 - u**2 == 0 and v != 0
```

With `once` and `for_each=[N]`, the line is "from that moment on, for that N, at each moment at which ...", and
without `once` it begins "for each number N, from the start on, ...". Each word of the line is a word of the lines
already, so no name of a program that was taken is refused.

- **What it takes.** `so` and `when` are lists of claims of every kind, `>=`, `>`, `==` and `!=`. They go together,
  and neither is empty. A part may have `always` beside them, and `once`, and `by`.
- **The file.** A part writes `"so"` and `"when"`, two lists of claims, only when it has them. A file that writes one
  without the other, or either empty, is refused, so that a part has one form in a file.
- **The proof.** The `joined` that shows a part of an answer or a way has them, and its `proofs` end with one for
  each claim of `so`. Each may take for true what is given, what holds at every moment, what the links say from the
  moment reached on (`ever`), and the claims of `when`, which give what is in them a value, as in `lasts`. It may not
  take what is so at the start alone, nor what is so at the moment reached alone (`now`).
- **When it is read.** `so` and `when` name only what moves, what is fixed, and the ending's own numbers; a number of
  `for_each` may be named in them alone. No number that a motion defines is in `when`, as in the `when` of `lasts`
  ([ADR 126](0126-numbers-a-motion-defines-in-claims.md)); `so` may hold one, as `always` may, and its proof gets
  what `ends` says at the state. A whole number in them is fixed. A point of a premise at every point is in neither.
  The key by which a method that goes by another, and a side of a split, are matched holds both lists, so a part with
  them is never one without them, or with others. `_ending_key` keys each part in six tagged entries, in a fixed order
  whatever it holds: the numbers it is said for each of, `goal`, `always`, its moment, whether that moment is sure to
  come, and last `so` with `when`. A part takes no `so` with moments one after another
  ([ADR 130](0130-moments-one-after-another.md)), whose joined has no proof of what is so at those moments.
- **Numbers the same for all.** Around `same_for_all`, `when` names what moves too, as the `when` of `lasts` does, and
  no atom of it that may have no value is made of a chosen number or field: of the chosen numbers alone it is so at
  every moment or at none, and a bad choice would make it so at none.
- **Refused.** With `first`, whose moment says nothing of the moments after it. In what `goes` assumes: a link that
  takes an assumption for true gives its proofs what is so at every moment from one on, and a claim said at some
  moments is no such fact. In an answer of a method from later
  ([ADR 115](0115-methods-that-follow-the-motion.md)): its joined is shown from the method's moment on, the words say
  "from the start on", and nothing shows it of the moments before.
- **The prover.** `says(so=, when=)` refuses what the checker refuses, in its words: one without the other, `first`
  with `so`, a number that a motion defines in `when`; `goes` refuses it in `assuming`, and a method in an answer from
  later. `same_for_all` refuses a `when` of the chosen numbers alone, or one that a choice may leave with no value,
  and names the claim. Each claim of `so` is shown last, at the moments of `when`, from what is so at every moment
  from the moment reached on, and each claim of `when` has to have a value there. A statement without `so` and `when`
  is written, read and printed as before.

## Why it cannot let a false claim be checked

Take a motion that the statement speaks of, cut where a claim of `throughout` first fails, and the moment τ that the
part's joined reaches: the start, or the moment of `once`. At every moment of the cut motion, what is given and
`throughout` are so. From τ on, what each link says from then on is so where it has a value, which is what `ever`
holds, as for `always`. Take a moment τ' at or after τ at which all of `when` is so: each claim of `when` then has
a value and holds. A proof of a claim of `so` takes for true only those three kinds of claim, each of which
is so at τ', and its steps hold at any one moment, so the claim is so at τ'. That is what the line says. What is so at
the start alone, or at τ alone, may be false at τ', so the proof may not take it. With `first`, τ is the first moment
of something and says nothing of the moments after it, so that is refused.

An answer from later would show this from the method's moment τ_m on, and the line says "from the start on". A part
with only `always` asks a `before` proof of each claim from what the method knows of the moments before τ_m, but a
part with only `so` and `when` asks none. For x = t - 1 and w = t - 2, from x = -1 and w = -2, a method that moves on
to t = 3 and answers "at each moment at which w + 2 >= 0: x - 2 >= 0" from there, by a `lasts` of x >= 2, would be
taken, and it fails at the start. It is refused, by the prover and by the checker.

The tests in `tests/test_said_at_some_moments.py`, `tests/test_methods_that_follow.py` and
`tests/test_defined_numbers_in_claims.py` hold each refusal, of a file that the prover wrote and that was then
changed: a proof of `so` that takes the start, or what a `happens` says only at its moment; `so` without `when`, the
reverse, either empty, and `first` with them; an assumption with them; the answer from later above; a number that a
motion defines in `when`; a `when` of a chosen number alone, and one that a choice may leave with no value; and a side
of a split whose way has another `when`, or none.

## Bounded work

Each proof of `so` is a run of its statement, and its last comparison is made by the primitives that spend from the
statement's budget ([ADR 129](0129-bounded-work-for-every-check.md)). So is each look of a proof among what it may take
for true, each key, and each line of the words. A file of 2.5 KB whose proof of `so` compares r^16 u with r^14 p u,
with r the root of p, a sum of 21 squares, took 13 s of CPU and 586 MB with the budget lifted, and was refused only by
the cap on the terms of a formula; with the budget it is refused in 0.46 s and 60 MB, as "a root is cleared by powers
of what it is the root of: write a square of the root as what the root is of; the statement asks for more work than
its size allows: ...". With r^20 and 12 squares, 1.7 KB, it was taken after 21 s and 821 MB, and is refused in 1.1 s
and 90 MB. Each was checked alone in a process, on CPython 3.14.2, on a machine running other work at the same time;
a test holds the first. The bound grows with the file's size, as for every statement under ADR 129: a file of 40
copies of the first proof, 28 KB, runs to the cap on the terms of a formula, in 9.5 s and 556 MB, as the same file with
`always` and `throughout` does at the base, in 9.4 s and 550 MB. A site that needs less sets `most_work`.

## Decided against

- **A `before` proof of each claim of `so` in an answer from later**, from what the method knows of the moments
  before its moment, `named` and `when`. It would be sound, and nothing needs it yet.
- **`so` with `when` in what `goes` assumes.** A link would need an argument of its own for a fact that is so only at
  some moments.
- **Only `abs`.** It says the same only for a strict comparison and a claim with `>=`, as above.
- **One list of pairs.** `so` and `when` are written as `lasts` writes them, so a reader of one reads the other.

## What is not done

- `so` and `when` in an answer from later, in what `goes` assumes, and with `first`.
- An event in `goes`, which would tie the occurrences of one motion together: the time since the last of them, or
  a count of them. A claim about one occurrence at a time is a `goes` from a state at which it begins, with a clock
  from 0, cut where it ends by `throughout`.
- A question (`whether`) about a part with `so` and `when` after a moment of `once`. From the start on, it fails at
  a moment at which `when` holds and a claim of `so` does not, and E of a question may say `so` and `when` itself
  ([ADR 132](0132-questions-about-how-a-motion-goes.md)).
