# 134. Definitions whose rates divide

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

A motion that defines numbers ([ADR 119](0119-numbers-a-motion-defines.md)) may have rates that divide by its
unknowns, as a planet has about the sun: the pull is `1 / r^2`. The second checker takes such rates. The prover could
not build them: at module level `1 / r` is refused, since r could be zero, and a `with given(...)` stands only inside
a claim. It also took some definitions that the second checker refuses, such as the rate `sqrt(1 + x^2)`.

And `lasts_for`, which shows that such a motion goes on, asked that its rates are smooth on the whole box
([ADR 115](0115-methods-that-follow-the-motion.md)). A box around the centre of a turn holds the centre, where `1 / r`
has no value. So nothing that goes round a centre could be shown to go on.

## Decision 1: rates and an end that are built where they have a value

- **`rates` and `until` of `follow` may be functions of no arguments**, and `where` may speak of the unknowns as well
  as the arguments: `lambda: [(x, 1 / x), (s, 1)], where=[x > 0]`. The functions, and the derivatives of `along`, are
  worked out with `where` taken for true.
- **Nothing rests on `where`.** The definition is its rates as written. The motion obeys them where they have a value,
  and ends where one has none.
- **`d.rises()`** is the claim that the formula at which the motion ends rises, which `once` of the theorem cited as
  `first` has to hold.
- **`follow` asks the second checker's own rule.** It writes the definition as a proof file has it, and runs
  `certificates.follows._check_definition` on it, the function that the checker runs on each definition of a
  statement. What that refuses, `follow` refuses, in its words: a rate that may have no derivative where it has a
  value, a name such as `sin`, and a check that asks for more work than the definition's bytes allow ("Work").
  **This refuses some programs that ran before:** those that made such a definition and used only its motion, as in
  `lasts(m.motion, ...)`, and none of its numbers. No proof could name one of its numbers. Write the rates with
  `motion` there, or as the refusal says, `(1 + x^2) / sqrt(1 + x^2)` for `sqrt(1 + x^2)`.
- **What was so at the end is put in with nothing asked.** `ends`, `at_end` and a derivative carry claims from the
  moment at which the motion ends to the numbers that it defines. Each part of such a claim had a value then, and the
  second checker gives it one. So the prover does not ask again that a divisor is not zero. It does ask that a
  divisor written as above zero is above zero, since the checker gives a value and not a sign: from what was given
  before, and only if that is not enough, from what is carried. Everything else that is put in at the arguments, such
  as what a cited theorem was given, is still asked for.
- **A proof has the atoms of both forms.** At `x1 = 1 / b` the prover writes `1 / (x + x1)` as `b / (b x + 1)`, and
  the second checker makes it as `1 / (x + 1 / b)` and looks for that in the list of atoms. So the writer runs the
  checker's own function for this, and puts in each atom that it makes and does not find. Two forms of a division are
  then compared exactly.
- **A fact whose two forms the checker cannot compare is not used.** `sqrt(x + 1 / b)` and `sqrt(b^2 x + b) / b` are the
  same number, and no rule of the checker says so. Nor does one for a log, a wave or e to a power. So before a claim is shown,
  the prover makes each fact with the checker's function, and leaves out one that the checker would not take for its
  own. If the claim is then not shown, the message says which fact, and what to do.

The second checker's rule for a definition is unchanged. Only its place is: one function for each definition.

## Decision 2: `lasts_for` uses the polynomials that last

The proof that the rates are smooth may take for true, beside what it took before, each claim of what lasts that is a
polynomial in unknowns alone, read as `>=`. Both checkers ask this one question of a claim: is each atom in it an
unknown? So a floor such as `x^2 + v^2 >= x1^2 + v1^2` in `never_falls` keeps the motion away from the centre of its
box. The prover first tries without these claims, and takes them only if the box is not enough. So what was shown
before has the same proof.

The refusal says so: "a rate may have no value where the motion may be: in the box, where each claim of what lasts
that is a polynomial is not below 0".

No statement has a new form, no printed word changes, and the format of a proof file is the same.

## Why it is sound

**A definition whose rates divide.** Its motion is the one that starts at the arguments and obeys the rates where
each part of them has a value. The rule asks that whatever a derivative of the rates needs is in the rates, or always
has a value. So where they have a value, each root and log is of what is above zero and each divisor is not zero. Such
states form an open set, on which the rates are smooth. There the motion is the only one, and where it comes near a
zero of a divisor, it ends. A number of it has a value only if the motion gets to its moment and crosses there, and
`ends` shows that by a `lasts_for`. So a claim about a number whose motion ends early is false, and not empty.

**What lasts, in `lasts_for`.** Let K be the box, cut by each of those claims read as `>=`, while the clock is from 0
to h.

1. K is bounded, as it is in the box. It is closed, as each claim is a polynomial, which has a value everywhere and
   has no jump, read as `>=`.
2. The start is in K, and `lasts` shows that the state stays there until the clock is h or the motion ends.
3. The proof shows that on K each part of the rates has a value and each divisor is not zero. So the rates are smooth
   on K.
4. A motion that ends at a finite time leaves every closed and bounded set on which its rates are smooth. This one
   stays in K, so it does not end before the clock is h.

Both conditions on a claim are needed:

- **`>` is read as `>=`.** The motion `x' = -1 / (2 x)` from 1 ends at the time 1, with `x > 0` until then. A proof that
  could take `x > 0` would show that `1 / x` has a value, and that the motion goes on for ever. From `x >= 0` it cannot.
- **Only polynomials.** `1 / x - 1 >= 0` holds for 0 < x <= 1, which is not closed. And a proof that takes a claim
  whole gives each atom in it a value, which an unknown has already.

## Work

The second checker looks at each atom of each claim of what lasts once more, and `smooth` may take a longer list of
claims, each look through which is charged. A definition is checked as before, under the budget of its statement
([ADR 129](0129-bounded-work-for-every-check.md)). Two kinds of hostile file hold this, each checked by the checker's
folder alone, in a process of its own (`tests/test_definitions_that_divide.py`). Measured on CPython 3.14, in CPU
time, with the checker of this change and with the one before it:

| File, written by hand | Size | Before | Now |
| --- | --- | --- | --- |
| a definition whose rate is a chain of 16 parts, each `1 / (1 + c + c^2)` of the one before | 1,615 B | refused, 1.0 s, 286 MB | refused, 1.0 s, 286 MB |
| the same, of 17 parts | 1,668 B | refused, 1.2 s, 371 MB | refused, 1.2 s, 371 MB |
| a `lasts_for` whose `smooth` takes each of its 23 polynomials that last 2,500 times: 57,511 steps | 2.8 MB | refused, 0.5 s, 112 MB | taken, 0.75 s, 114 MB |

The change of each part of the chain has twice the terms of the one before, and the chain is refused in the words of
the budget. It takes about a second and 300 to 370 MB because the budget of a file of that size allows that much
work, as it did before. On a machine loaded with other work it took up to 2.3 s. Each claim that `smooth` takes is
looked for among the 28 that it may, and each comparison is charged, so its work is in proportion to its bytes.
Before this change `smooth` could take none of them, and the same file was refused at the same place.

`follow` runs the same check under a budget sized by the bytes of the definition alone, as a file of it alone would
be, and refuses what runs out with that budget's words. A statement that names one of its numbers has more bytes, so
the second checker may take a definition there that `follow` refuses: one whose check needs more than the first
allowance and no more than the second, which is 10,000 units larger for each byte of the rest of the statement. That
is the safe side. The rate `sin(c) + cos(c)`, 16 times from x, needs 26 million units: `follow` allows it 19.6
million, and a file that names one of its numbers 23 million, so both refuse it in the same words.

## Decided against

- **A rule of the prover's own for which rates have a derivative.** A first one refused `exp(1 / x)`, which the
  second checker takes, and took `sin(1 / x) + 1 / x`, which it refuses.
- **Asking again that each divisor is not zero at the end.** The numbers of a definition have no bounds of their own,
  so nothing could be shown of a divisor before the facts that hold it are there.
- **A `lasts_for` that takes every claim that lasts.** It would show that motions go on past their end, as above.

## What is not done

- **A `where` that is wrong is not refused.** Under `x > 0`, `max(x, -x)` is written `x`, and the rate is then x, also
  where x is below 0. The words print the rate as it is.
- **Nothing can be shown of a motion with such a choice.** `follow` takes `max(x, -x)` or `abs(1 / x)`, but the words
  about motions refuse a formula that was chosen by something that moves, as they always did. Write the formula that
  is meant: `x`, or `1 / x`.
- **A root, a log, a wave or e to a power in what is said of the end** may not be usable at an argument that divides, as
  above. Show the claim at a plain argument, and then use it with `theorem.where([(a, 1 / b)])`. That is refused for an
  argument in the angle of a wave, so there is no way round it there yet.
- **An `until` that divides by an unknown cannot be used yet.** `follow` takes `1 - 2 x1 / x >= 0`. But a first moment
  needs `throughout` to say why it has a value at each moment, and `ends` takes no theorem with a `throughout`. Write
  it multiplied through, as `x - 2 x1 >= 0`.
- **The same motion built under another `where`** may be written otherwise, as `x / x^2` for `1 / x` under `x != 0`,
  and is then another definition.
- **A rate such as `sqrt(1 + x^2)`** is refused, though it has a derivative everywhere, unless one over the root is in
  the rates too. The rule looks at what is written.
- **A goal that divides by a number that a motion defines** cannot be written. Write it multiplied through.
- **The faces of a box** are polynomials in what is fixed, so a bound on a speed such as `sqrt(2 / r1)` needs a number
  of its own.
- **`stays`** of a method, and the other words about motions, build such rates under a `with given(...)`, as before.
