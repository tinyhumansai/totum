# 130. Moments one after another

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

[ADR 109](0109-moments-by-a-deadline-and-the-first-one.md)'s `first=g >= 0` names "the first moment, at the start
or later, at which g >= 0", and asks `-g >= 0` at the start. Three things that a physicist says had no words:

- **The first moment after the start, for a start on the level.** A ball thrown up from the floor (y = 0, v = u > 0)
  lands as fast as it left. With `first=-y >= 0`, the first moment is the start itself, and the words say so exactly
  ("at the start or later"): the claim at the landing cannot be shown, as it fails at the start.
- **A moment after a moment.** "The first time it turns back, and then the first time it is at the floor again";
  "from the first moment at which x reaches 1/2 on, x > 1/4". `always` was refused with `first`, and no link could
  wait in a join with `first`.
- **Words without "if"**, and **what holds up to the moment**: "the ball does land, and at every moment up to it
  y >= 0". `first` said only "if at some moment", and `throughout` cuts the whole statement.

## Decision

### The words

`says` (an ending of `tells`, a way of `goes`) and `joined` take, beside `first=` as before:

- `after=True`: the first moment *after* the moment before at which `g >= 0`, not at it. Only with `first`, and `>=`.
- `comes=True` in `says`, `comes=theorem` in `joined`: the moment comes, unless the motion ends first. The theorem
  waits for a goal from which the checker can show that `g` is above zero (with `after`) or not below it. `comes` is
  the weak form ("unless the motion ends first"): a way takes `comes`, and not a stronger form that what `goes`
  assumes may come to have. `comes=True` in `joined`, or a theorem in `says`, is refused. In `joined`, the theorem
  is put last in the stretch of the moment, and it is the one that waits there: one that does not wait is refused,
  and so is any other theorem of the stretch that waits. In a way or an answer, it is the one theorem of its stretch
  that waits.
- `up_to=[...]`: claims at every moment from the moment before up to that moment, and at it. Only with `first`.
- `then=[moment(...), ...]`: later moments, each from the one before. `moment(once=, first=, after=, comes=, up_to=,
  by=)` is one moment, with the same rules. `always` is said from the last moment on, also after one first moment.

With `then`, the theorems of `joined` (and of each part, in `answers`) are one list for each stretch: those up to the
first moment, those up to each later one, and those for `always`, which begin at the last moment. With one moment, a
flat list is all before it. Every call without the new words means and prints what it did.

Refused, by the prover and the second checker, each with its message: `after`, `comes` or `up_to` without `first`;
`==` with `after` or `comes` (from above zero, `g == 0` may first come from either side); a moment that says nothing;
more than 16 moments in a statement, over all its parts; a field in the formula of an `after` moment (as in the
level of an event, [ADR 117](0117-clocks-that-restart-at-events.md): its change would need its own argument that it
has no jump); moments in what `goes` assumes.

### The words printed

In a part, `{g}` is the formula as printed, and `{at}` is "the start" for the first moment and "that one" for a
later one. The three forms that were there before (a waited moment, `by`, and `first`) print as before; a later
moment of those forms reads "then, at a moment, at that one or later, unless the motion ends first: ...", and so on.
The new forms:

```text
if there is a first moment after {at} at which {g} >= 0, then at it: X
the first moment, at {at} or later, at which {g} >= 0 comes, unless the motion ends first, and at it: X
the first moment after {at} at which {g} >= 0 comes, unless the motion ends first, and at it: X
from that moment on: A
```

With `up_to`, "then at it: X" becomes "then at every moment from {at} up to it: U, and at it: X" (for the form of
ADR 109, "up to the first such moment"), and ", and at it: X" after "comes" becomes "; at every moment from {at} up to
it: U, and at it: X". A moment with `up_to` and no `once` ends after U.

The lines of a part are one claim, read in order. The `for each number N` of the first line covers every later line,
which says "for that N" after "then, ". A later line speaks of a moment that exists only where the line before has its
own. A `joined` prints the same lines, the first with "so, ", and "so, from that moment on: A". `comes` was reserved
for this already, so a `let` cannot be named `comes` ([ADR 124](0124-names-in-the-printed-words.md)).

### The file

A "joined", and a part of an ending or a way, may hold `"moments"`, a list of 1 to 16 moments in order, and then has
no `goal`, `by`, `first` or `at_once` of its own:

```json
"moments": [
  {"goal": [["==", x]], "first": [">=", g1], "after": true, "comes": true, "up_to": [[">=", u]]},
  {"goal": [["==", x2]], "first": [">=", g2], "after": true}
]
```

A moment with `by` is `{"goal": [...], "by": [clock, deadline]}`; one with neither is a moment that a link waits for.
`after`, `comes` and `up_to` are there only when they say something: `false` and `[]` are refused, so that a
statement has one way to be written. So is `moments` when it says what the fields of ADR 109 say: one moment of those
kinds, with no `after`, `comes` or `up_to`, and no `always` after a first moment. In the proof, the links hold a marker
for each moment, `{"moment": k, ...}`, at the end of its stretch, in order, with the proofs of that moment: `sign`,
`value`, `leaves`, `comes`, `up_to` (one for each claim) and `goal` (one for each claim), as its kind needs. A link may
have `"comes": true` only in a stretch whose moment has `comes`. `proofs` at the end prove `always`. A checker without
this change refuses `moments`.

## How the second checker checks it

**When a statement is read** (`_ask_its_moments`, for each part and for the "joined" itself): for each moment, the
checks of `by` of ADR 109; for `first`, `>=` (or `==` without `after` and `comes`), the formula made of what moves,
what is fixed and the part's own numbers, no integral in it that may jump (`_ask_held_still`), no number that a motion
defines ([ADR 126](0126-numbers-a-motion-defines-in-claims.md)), no field with `after`, and every whole number fixed,
through `_said`; `up_to`, `after` and `comes` only with `first`; something said at each moment; the one way to write
it. At most 16 moments in all are counted as they are written, beside the fields, before any part is read, so that a
statement of many is refused for the price of reading its file. `_ending_key` keys each part in six tagged entries,
in a fixed order whatever it holds: the numbers it is said for each of, `goal`, `always`, its moment, whether that
moment is sure to come, which none is yet, and last what is so at the moments of `when`, with those moments, of
[ADR 131](0131-claims-at-the-moments-at-which-something-is-so.md). The moment is None, `("today", by, first)` for a
deadline or a first moment as they were written before, or `("moments", ...)`, with each field of each moment in a
place of its own, by its value. So no key of one form equals a key of another, and a side of `either` or a method of
`goes_by` matches a chain only if each moment is the same; a test lists the fields of a part and of a moment against
the key. An answer from `later` takes no part with a first moment; it takes chains of waited and `by` moments, as it
takes one, and their `always`, so from the last moment on, which is at the method's moment or later, needs no proof
for before it.

**When a "joined" with moments is checked** (`_Chain` in `certificates/moments.py`, stretch by stretch). It keeps, as
before, `ever` (claims true from the moment reached on), `now` (true at it) and `begun` (the start); and, for the
stretch of a first moment, `held`, the claims of links that hold up to it, in a list of its own that no run of a link
reads; and `known`, what was known at the moment that the stretch begins at. For stretch k, from the moment reached τ
to moment k:

1. **A first moment (formula g).**
   - **Sign** (without `after`): `-g >= 0` at τ, from `given`, `throughout`, and what was known at τ, and from no
     link of the stretch, as ADR 109 asks at the start.
   - **Value:** `g * g >= 0` from `given` and `throughout` alone, its atoms valued; with `after`, also the atoms of
     its change and what that needs, and each unknown of both has a rate or is fixed (`_check_fixed`), as ADR 117
     asks of the level of an event.
   - **Links:** each begins at τ (its start from `begun` or `now`, `ever` and what is so at every moment; never from
     `held`), and none waits, but the one link marked `comes`. A link marked `first` holds up to the moment: its
     `throughout` is exactly `-g >= 0`, as ADR 109 asks. What it says from its start on goes to `held`; what it says at
     its start is not kept. The claims of the others go to `ever` and `now`, as before.
   - **Comes:** with `comes`, exactly one link of the stretch is marked so, and not also `first`. It waits: it has a
     `goal` and is not `at_once` (an enclosure only from the start). Its start, `given` and `throughout` are shown as
     any link's. Its goal and its `always` go nowhere but the `comes` proof, which shows `g > 0` (with `after`) or
     `g >= 0` from that goal, what is so at every moment, and `ever`. With `after`, `leaves` shows at τ, from what was
     known there and no link of the stretch, either `-g > 0`, or `-g >= 0` and minus its change `> 0`, as ADR 117's
     `leaves` does after an event.
   - **Up to:** each claim of `up_to` from what is so at every moment, `-g >= 0`, `ever` and `held`; not from `now`.
   - **At it:** each claim of `goal` from what is so at every moment, `g == 0`, with `after` also that its change is
     not below zero, the claims of `up_to`, `ever` and `held`; not from `now` or `begun`.
   - **Then:** `now` becomes the claims of `goal` and `up_to`, `held`, `g == 0` (and the change); `held` is emptied;
     `begun` is empty.
2. **A moment that a link waits for, or one by a deadline:** as for a "joined" with a goal, or with `by`. A link of the
   stretch waits; the moment is the one that the last of them reaches; `goal` is shown there from `now`, `ever` and
   what is so at every moment. By a deadline, each link that waits has the clock of the moment and a deadline shown not
   to be after it (`_ask_its_deadline`).

The links after the last marker begin at the last moment, and none waits; `always` is shown from what is so at every
moment and `ever`. Each marker counts as a link that waits, for an enclosure, which begins only at the start. There is
no limit, no `at_once`, no link that waits for an assumption, and `sure` is false. No link is a statement with
moments, and `comes_back` takes none, as no link is one with `first`.

`_say` gives the "joined" that it makes for a part the part's moments, so a way of `goes` and an answer of `tells`
are checked by this one path.

## Why it cannot let a false claim be checked

Take one motion that the statement speaks of: it obeys the rates, meets `given`, `start` and `throughout`, and is cut
where a claim of `throughout` first fails. Let τ_0 be the start. Moment by moment: if τ_k is there (it comes, or the
words say "if"), all of `now` holds at τ_k and all of `ever` at every moment from τ_k on, and the moment's claims hold
as the words say.

- **Links from τ.** A link is about every motion that obeys its rates and meets what it takes for true at every
  moment, from a state that meets its start. The rates do not name the time, so the rest of this motion from τ is one
  of those, and its start is shown at τ. So its claims hold from τ on, for a link that is not held. Nothing that holds
  only up to τ_k is used to show that a link fits, so no claim that holds from τ on rests on one that holds only up to
  τ_k.
- **Up to a first moment.** g has a value at every moment and no jump. Without `after`, τ_k is the least moment at or
  after τ at which g >= 0: those moments are closed, so if there are any there is a least one. g <= 0 at τ by the
  sign, g < 0 between, and g = 0 at τ_k. With `after`, τ_k is the least moment after τ at which g >= 0, if there is
  one: g < 0 on (τ, τ_k), so g <= 0 at τ and g = 0 at τ_k by continuity, and its change there, its derivative, is not
  below zero, as g came up to 0 from below. No sign is needed: if g > 0 at τ there is no first moment after it. Either
  way g <= 0 on [τ, τ_k], so a held link is about this motion there, and its claims hold there. `up_to` is shown from
  what is so at every moment of [τ, τ_k], and `goal` from what is so at τ_k. Neither reads `now`, of τ alone.
- **It comes.** The link marked `comes` waits from τ: unless the motion ends first, at some t' >= τ its goal holds,
  so g(t') > 0 (or >= 0). Without `after`, the moments at or after τ at which g >= 0 hold t', so τ_k is there and is at
  most t'. With `after`, g(τ) <= 0 < g(t'), so t' > τ; `leaves` gives g < 0 for a while after τ (at once if g(τ) < 0;
  by its derivative if g(τ) = 0), so the moments after τ at which g >= 0 begin no sooner than some τ + e, and have a
  least one. That link's claims are of t', which may be later than τ_k, so they are used for nothing else.
- **Waits and deadlines** are the arguments of ADR 68 and ADR 109, from τ. **`always`** holds from the last moment
  on, from claims that hold from their own moment on.

The words say, moment by moment, what this gives: a claim under "if" where the moment may not come, and "unless the
motion ends first" where a link shows that it comes.

**The breaks, each a refusal and a test that changes a written file** (`tests/test_moments_one_after_another.py` and
`tests/test_first_moments.py`): a link that waits in a first stretch, other than the one marked `comes`; two marked
`comes`; the goal of the `comes` link
taken at the moment, or by a later link's start; with `after`, a `comes` proof of `g >= 0` only (t' could be τ);
`after` and `comes` without `leaves`, or `leaves` from a link of the stretch; the sign from a held link, which could
list `-g >= 0` from its own `throughout`; a claim at the moment from `now` or `begun`; `up_to` from `g == 0`, which
holds only at the moment; a held link that takes more for true than `-g >= 0`; the change at a moment without
`after`, where the moment may be τ and what came before it is not known; `always`, or a later link, from `held`; a
key that leaves out a field of a moment; a formula that names only a chosen number, a number that a motion defines, a
whole number that moves, an integral that may jump, or, with `after`, a field; a chain as a link, or under
`comes_back`, or as an answer from `later` with a first moment; 17 moments; a link marked `comes` in a stretch whose
moment has no `comes`, or one that does not wait; `moments` that say what the fields of ADR 109 say; a marker out of
order, or twice, or missing.

**What is loosened, caller by caller.** `always` after a first moment, shown from claims that hold from it on.
One link marked `comes` may wait in a stretch with a first moment, and nothing of what it says is used but its goal in
the `comes` proof. `_say` passes moments on. Every other change refuses more. Held links keep ADR 109's exact
`throughout`.

**Vacuity.** The "if" forms say nothing when the moment does not come, and say so. With `after`, that includes a
start that is not left at once: a ball at rest on the floor has no first moment after the start at which `-y >= 0`.
A goal that some motion does something there has to use `comes`, and `comes` says "unless the motion ends first": a
motion that collides before the moment meets the part. Such a goal needs a floor that keeps collisions out, as a part
of its own, from the start. An `always` after a moment, or an `up_to`, says nothing of a motion that collides before
that moment, so neither is a floor; nor is `throughout`, whose cut is an end.

## Cost

Every new step spends from the statement's budget of [ADR 129](0129-bounded-work-for-every-check.md): each
comparison that a proof's last step makes, each placement of a link, each change of a formula, and each pass of
`_ending_key` and of the words go through the charged primitives. A statement holds at most 16 moments, each with a
fixed number of proofs: sign, value, up to two of `leaves`, `comes`, and one for each claim of `up_to` and `goal`.

Measured with this change, each file alone in a process on CPython 3.14.2, in CPU time, on a machine running other
work at the same time. Each is a test in `tests/test_moments_one_after_another.py`, with 2 s and 100 MB as its limit
but the one marked.

| File, changed by hand from one the prover wrote | Size | Now |
| --- | --- | --- |
| a claim at a first moment after another, r^20 u >= 0, given r^18 p u >= 0, r the root of p, a sum of 12 squares | 3.6 KB | refused for its work, 1.1 s, 91 MB |
| the formula of a first moment after another with r^160 u in it, r the root of 21 squares | 3.6 KB | refused for its work, 0.4 s, 61 MB |
| 2,000 links that hold up to a first moment, in its one stretch | 788 KB | taken, 0.5 s, 46 MB |
| 16 moments of 64 claims each, at formulas of 101 terms, in a way of each of three `goes` that `either_fixed` splits | 188 KB | taken, 0.1 s, 36 MB |
| 17 moments | 7.3 KB | refused as it is read |
| 200 ways of 16 moments each, at formulas of 51 terms | 2.9 MB | refused as its moments are counted, 0.2 s |
| with `after` and `comes`, the proof that the formula is left at once ends in y + (r^20 - p r^18) u > 0, for y > 0, 12 squares (limit 8 s, 300 MB) | 4.2 KB statement | refused for its work, 2.7 s, 173 MB |

A statement may spend in proportion to its bytes, as ADR 129 has every statement: the second file, with the link of
the "joined" it was made from left in, 4.7 KB, is refused at 2.4 s and 189 MB; and the last one, which needs the hit
that shows that its moment comes, spends what a comparison that clears a root may in 4.2 KB of any rule. The same
formula in the first moment of ADR 109, with its goal and sign given whole so that its value proof is reached, 2.7
KB, is refused at 0.45 s and 60 MB, by the checker before this change and by this one.

No proof that the prover writes changes. The proof files of the 58 examples and of the 17 layers of `src/lib` but
`cosmos` print the same bytes by `python -I -S certificates` before this change and with it.

## How every reader treats it

| Reader | What it does with moments |
| --- | --- |
| joined links, `Placed` | refuses a statement with moments as a link, as one with `first` |
| `goes_by`, `either`, `either_fixed` | match endings and ways by `_ending_key`, which holds every field of every moment |
| `comes_back`, `handover` | refuse a statement with moments: `comes_back` by its rule, `handover` as it is not sure |
| a link that is a method | takes from a method's endings only what each says from the start on, and a part with moments says nothing from the start on |
| `same_for_all` | the formula of each first moment names what moves; deadlines as before; a moment, of the statement itself or of a part, names its numbers and fields as any claim does |
| `goes`, `tells` | ways and endings may have moments; assumptions may not; a number of `some` or `for_each` may be named by a moment alone: the formula of its first moment, what is so up to it, or its deadline |
| `later` | refuses a part with a first moment; takes chains of waited and `by` moments |
| `in_start` | unchanged: its blocks are derivatives at the same time after a moved start, not at a moment, which moves with the start |
| numbers a motion defines | refused in every formula of a first moment and every deadline; taken in `goal`, `up_to` and `always` |
| the printed words | new lines for the new forms only; every statement without them prints as before, byte for byte |

## For questions about motions

A question about a motion is answered "no" by a motion F that goes for ever, or until a horizon, with a way E that is
the other side ([ADR 132](0132-questions-about-how-a-motion-goes.md)), which builds the rows below, and a `never` of
a moment that a link waits for, after first moments; `never_when` there would need `so` after moments one after
another, and is refused. What the forms here say of such a motion:

1. A first moment with "if" says nothing if the motion ends before it, or never meets it; if it comes, `once` holds
   at it and `up_to` up to it. With `comes`, a motion that ends before the moment meets the part; one that goes on for
   ever has the moment. `always` holds from the last moment on, as long as the motion goes on.
2. After any moment that must come with no deadline (a `comes` moment, a moment that a link waits for), the horizon
   is for ever: a motion that ends after a finite horizon but before such a moment meets E and the asked part alike.

| Asked part | E |
| --- | --- |
| the first moment of a part, `once` O | as a part of its own from the start, a moment `once [g >= 0]` (`[g > 0]` with `after`) by the horizon or for ever; and, as a part of its own from the start, the "if" moment with `once [not o]`; with `after`, the claim that it leaves the level at the point; with `==`, that g is not above zero at the point |
| a later first moment, all before it first moments | the moments before it, each with `comes`, then this one with `comes` and `once [not o]`; for ever |
| `always` A after first moments | the moments with `comes`, then a moment that a link waits for, with `once [not a]`; for ever |
| `comes`, `once` O | as the rows above: `comes` is written only for a later moment, for ever; the part's first moment is the first row |
| `comes` without `after` | the moments before it with `comes`, then `always [-g > 0]`; for ever |
| `comes` with `after`, `up_to` | none so far: only the `never` of a `comes` part with `after` is refused; its `once` is answered by the first two rows |
| a place after a moment that a link waits for, or one by a deadline | none |

## What was decided against

- **A sign proof for `after` without `comes`.** "If there is" is exact: a start that leaves the level only at the
  second order has its first moment after it, or none.
- **Held links that take more for true at every moment than `-g >= 0`.** A convenience for proofs that no statement
  needs; it would need its own argument.
- **`up_to` meaning "until it comes, or as long as the motion goes on".** Sound where a sign or `leaves` is shown,
  but not for "if" with `after`; one meaning for every form is simpler.
- **64 moments.** Nothing needs more than five.
- **One `_ending_key` entry for each field, by position, as before.** A key of one form could then equal a key of
  another; tagged entries in a fixed order cannot.

## What is not done

- Moments in what `goes` assumes, and in a motion with an event that has to happen.
- A statement that builds on a chain; `first` with `>`; `==` with `after` or `comes`; a field in an `after` formula.
- A deadline on a `comes` moment ("comes by T, if the motion is still going on then"): ADR 109's `by` argument with
  the `comes` link. It would let a question use a finite horizon after `comes` moments.
- `comes` with `after` from a start that leaves the level only at the second order. The "if" form covers it.
- A split of the motions by a claim at a moment; `either` splits by a whole life only.
- Moments that move with the start: their derivatives in the start ([ADR 125](0125-higher-derivatives-in-the-start.md)).
- A prover warning when the `example` start is on the level of a `first` without `after`, or above it with `after`.
