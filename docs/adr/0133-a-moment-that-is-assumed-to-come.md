# 133. A moment that is assumed to come

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

What `goes` assumes with `once` ([ADR 111](0111-what-a-motion-does-for-the-rest-of-its-life.md)) holds of each motion
that, unless it ends first, has a moment at which `once` is so. A motion that ends first meets it whatever it does. So
it leaves out only motions that go on for ever. A motion ends where its rates lose their value, as at a collision,
where it blows up, or where a claim of `throughout` first fails.

Texts often assume that something happens at some moment of a stretch that may be finite:

- A puck slides at speed w from the edge of a table of length L. If it is still on the table at t = 5, then
  L >= 5 w. The table is `throughout=[L - x >= 0]`.
- If a ball thrown up in a room touches the ceiling before it lands, it was thrown at least as fast as sqrt(2 g H).
- "Take a motion that exists for all t >= 0": for each N there is a moment with t > N.

With `once=[t >= 5]`, the first claim is false as `goes` reads it. With w = 1 and L = 1 the puck falls off at t = 1. It
ends first, so it meets the assumption, and L - 5 w = -4.

## Decision

- **`says(once=[...], always=[...], for_each=[...], sure=True)`** in `assuming` of `goes`, alone or in an `ending`
  with `some`. For each number of `for_each`, it speaks only of motions that get to a moment, at the start or later,
  at which all of `once` is so, and from which all of `always` is so for as long as the motion goes on. A motion that
  ends, or is cut by `throughout`, before such a moment is not spoken of.
- **It needs `once`**, and has no `by`, no `first`, and no moments one after another, as no assumption has.
- **It is refused in a way of `goes` and in an ending of `tells`.** There it would claim that the moment comes, and
  nothing shows that yet.
- **The words** are one line in place of today's: "the motion gets to a moment, at the start or later, at which:
  t - 5 >= 0", with "for each number N" or "for all numbers N and T" before it. "From that moment on" follows as before.
- **The file** has `"sure": true` in the part. It is absent when it is false, so an old file, and what is printed of
  it, is the same. Written false, or as anything but true, it is refused, so a part has one form in a file. An older
  checker refuses the field, so it never reads such a part as one without it.
- **A proof takes from such a part exactly what it takes from one without `sure`.** `rules_joined._assume` does not
  look at the flag. No fact, no wait and no claim comes from it.
- **No chosen number or field is in the `once` of such a part**, at any depth, inside `same_for_all`. With
  `once=[t >= C]`, a C past the end of every motion would leave none to speak of, and "there is C with which this is
  so" would be true and say nothing. The prover asks the checker's own function (`_choosing_a_moment`) of its table.
- **What an ending says is compared by six tagged entries**: for each number, goal, always, moment, sure, and last
  `so` with `when` ([ADR 131](0131-claims-at-the-moments-at-which-something-is-so.md)). Every part has all six in this
  order, whatever it says. The moment is none; today's deadline or first moment, under a tag of its own; or moments one
  after another ([ADR 130](0130-moments-one-after-another.md)), under another. So no part of one form is taken for one
  of another, and a form added later has a tag of its own.
- **A question about motions** ([ADR 132](0132-questions-about-how-a-motion-goes.md)), whose answer "no" is one motion
  that meets the assumptions and goes none of the ways, shows that each assumed moment comes: by a deadline D in its
  answer, made of fixed numbers, with 0 < D at the point and D not past the time to which the motion is shown to go
  on, or, with none, by a motion that goes on for ever. A deadline for a part without `sure`, or with `for_each`, or
  two for one part, is refused.

**The word.** `sure` is the checker's own name for "the moment comes". `comes` is left for the weaker thing that a way
could say of a later moment, "it comes, unless the motion ends first". An assumption takes `sure` and a way does not.

## Why it cannot let a false claim through

Let G be a `goes`, some of whose assumptions have `sure`, and G0 the same statement with each `sure` taken out. A
motion that meets a part with `sure` has the moment, so it meets that part without `sure` too. This is so of each part,
under `some` and under `for_each`. So each motion that G speaks of is one that G0 speaks of, and G0 implies G.

The checker checks G by exactly the proof that it would check for G0, as nothing in the check of a proof reads the
flag. A checked G0 is true (ADR 111). So G is true.

It is the same through a split. A side of `either` or `either_fixed` is an earlier `goes` with these assumptions, the
flags among them, and is true as its own G0 is. The split itself, on P or on the fixed numbers, reads no assumption.
What the checker makes of P for a side has no `sure`. A side without a flag that is here would be true of the motions
here too, and is still refused: sides are matched word for word.

And it is the same inside `same_for_all`. Its numbers and fields are chosen before the motion is spoken of, so G0 with
one choice implies G with that choice.

A side assumption may be met by no motion, and then the claim says nothing, as for any assumption. The words print it.
Such a claim is no easier to show than before, as its proof is that of G0.

## Limits

- **It can be stated but not yet shown where it matters.** Where `sure` changes what is claimed, G0 is false, or its
  proof needs what comes later. So no proof of such a claim checks until some rule uses the moment. In the puck's
  claim, `once=[L - 5 w >= 0]` is shown at the moment itself, and the text's `always=[L - 5 w >= 0]` is not.
- **No proof takes a claim of fixed numbers from the assumed moment back to the start.** That is sound with `sure`:
  the moment comes, and what never changes is the same at both. But it is a new rule, needs an argument of its own,
  and would break the one above.
- **A moment that `throughout` puts out of reach** leaves no motion. With `throughout=[f - d > 0]` the motion ends
  where f = d, so `once=[d - f >= 0]` never comes. Write `>=`. The words print both lines, and nothing refuses it.
- **Only the `once` is asked for chosen numbers**, so a choice can still leave no motion to speak of: a rate C that
  makes each motion end soon; `throughout=[C - t >= 0]`; a start that gives a moving unknown the value C; `w == C` in
  `given`, with w in the `once`; an `always=[t >= C]` in the same part; or another assumption that names C. The words
  print each of those lines. The proof is still that of G0, so nothing false is shown.
- **No `sure` in a way or an ending**, and no `by`, `first`, or moments one after another in an assumption. A
  link that takes an assumption knows its `once` and its `always`, and the `always` of moments one after another
  is so only from the last of them on.
- What `either` makes for its sides keeps its meaning: a moment that comes unless the motion ends first.

## For who states such a claim

1. Can the motion get to the moment inside `throughout`?
2. Is each moment free of numbers that are chosen, and does no choice cut the motion before it?
3. Does `throughout` cut the motion where the text's stretch ends, and not later?
4. Is it meant to be stated while no rule can show it?

## Examples

- **The puck**, as above, stated. With the way `once=[L - 5 w >= 0]` it is shown: x = w t lasts, the proof waits for
  the assumed moment, and L - 5 w = (L - x) + (x - w t) + w (t - 5) there.
- **The ball and the ceiling.** `throughout=[y >= 0]` and `assuming=[says(once=[y >= H], sure=True)]`: a ball that
  lands first is not spoken of.
- **For ever.** `says(once=[t > N], for_each=[N], sure=True)`. For x' = x^2 from x = a, "from the start on: -a >= 0"
  is true with it, as each start with a > 0 blows up at t = 1/a. Without `sure` it is false.

## For later

- If assumptions ever take moments one after another, a `sure` part after one needs, in the answer no of a question, a
  motion that goes on for ever, as every moment that must come with no deadline does.
- A deadline for a `sure` part with `for_each`, one D for every value. It would be sound; so far such a part needs, in
  the answer no of a question, a motion that goes on for ever.
- A rule that uses the assumed moment, and a way that says that a moment comes.

## Tests

[`tests/test_moments_that_are_assumed.py`](../../tests/test_moments_that_are_assumed.py): the words of each form, the
same proof with the flag and without it, the flag in a way, in an ending, beside no `once`, beside `by` and `first`,
written false or as any value but true, missing on a side or here, on what `either` makes, a moment waited for after
another one, a chosen number in the moment, and moments one after another in an assumption, in each form.

[`tests/test_questions_about_moments.py`](../../tests/test_questions_about_moments.py): the side no of a question that
assumes a moment comes, with a deadline, with none and so for ever, with a deadline past the horizon, a true question
whose answer no is refused for that, forged entries, the forms that say nothing, two entries in either order, and a
part with `for_each`.
