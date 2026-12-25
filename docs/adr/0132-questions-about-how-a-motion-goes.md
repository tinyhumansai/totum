# 132. Questions about how a motion goes

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

`whether` poses a question about numbers in words that are the same whichever side is shown, so that a site can pin it
before anyone knows the answer ([ADR 118](0118-either-side-of-a-question.md)). A question about a motion could be posed
only as one of its sides: a stated `goes` ([ADR 111](0111-what-a-motion-does-for-the-rest-of-its-life.md)) says
"yes", and if the truth is "no", nothing could answer it. Its side no is a start from which a motion exists that meets
all that is assumed and goes none of the ways. A motion that ends, or one that is cut short, meets every way that only
waits ("unless the motion ends first"), so the side no has to say that the motion goes on long enough.

## Decision

**`whether` takes a function of `by` that says one `goes`.** It states what is asked with `by=None`, and shows it with
`by=yes`, in the same words:

```python
x, w, a, c = unknown("x"), unknown("w"), unknown("a"), unknown("c")
behind = ending("it stays behind the mark", says(always=[1 - x >= 0]))
failing = [fails("moment", claim=0, deadline=2)]
crossed = other_side([behind], failing, clock=c)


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

`yes` takes how it goes, as `answers(...)`, or an earlier theorem that shows the same `goes`. Inside `stated`, the
question is posed and answered by neither. The second checker prints, from a real run of
`tests/test_questions_about_motions.py`:

```text
the question, whether all that follows, up to the answer, is so
x changes at the rate w
w, a never change
given: -a + 1 >= 0
at first: x - a == 0
for each motion from such a start, it goes one of these ways, which is then true of it:
the way 'it stays behind the mark' says that all of this is so
from the start on: -x + 1 >= 0
answer: no, as the motion from the point w = 1, a = 0, x = 0 meets all that is given and assumed, and goes none of these ways
```

The first line says where what is asked ends, as the answer follows it too; no other statement prints it. The lines
between are the words of what is asked, unchanged, and the open question prints all but the last. A side yes prints
`answer: yes, all of it is so`. A site pins the lines up to `answer:` and reads the side from its prefix, as in ADR 118.

**The file.** The question has an `asked` field: an open `goes` in the question's own atoms, with no proof, not open
itself, with no names of its own (the question holds them), and read by the rule `goes`, never by the question's: so
no floor, least or field of a claim about numbers comes in with it. The question's own claims are empty. A file
without `asked` reads and prints as before.

**A side yes** is an earlier `goes` that says all that is asked. One predicate, `_says_what_is_asked`, compares every
field that the words of a `goes` read, by the keys of its formulas, as a side of a split is compared: what is given, the
start, what holds at every moment, the rates, what is fixed, the ways in order, the assumptions, `exact`, the motions
that define numbers, and that it takes no premise and no derivative in the start. Each bound that its proofs took is a
bound of what is asked, of an unknown that is the same there, bound and all. A test holds the two lists of
`motion_questions.py`, of fields compared and fields that the words do not read, to every field of a statement, and
another holds every field of a part and of an ending to `_ending_key`, so a field added later is placed.

**A side no** has three parts. `point` gives an exact value to each fixed unknown, and to each moving one at the start,
and to nothing else: within its declared bound, whole where it is whole, and meeting what is given and the start,
worked out exactly. `statement` names F, an earlier `goes` about the one motion from the point: its rates are those
asked and a fresh clock c with the rate 1; it is given the pin `w - 1 == 0` of each fixed unknown, and starts at the
pin of each moving one and `c == 0`; what holds at every moment, what is fixed and the motions that define numbers are
those asked; it assumes nothing and is not `exact`; and its one way is E, which the checker forms, compared by its key
less the name. `lasting` names H, an earlier `lasts_for` with F's rates and clock, by the names of the unknowns: each
claim of its start and of what it is given holds at the point, and what it keeps holds each claim of what holds at
every moment asked, the same claim or one with `>` for one with `>=`. Each bound that F or H took is one that the
point meets. F and H are read as premises, so the question rests on what they rest on.

**E, the other side.** It is what is assumed, as written, with the numbers that the assumptions say there are as its
own; then, for each way, the parts that `fails` makes false of it. For c the clock, `not q` the other side of a claim,
D a deadline made of what is fixed, and T a fresh unknown:

| part of the way | form | parts of E | needs the motion to go on |
| --- | --- | --- | --- |
| from the start on: A, and S at the moments of W | `moment` | `once [not a]`, or `once [W, not s]`, by D or not | until D, or for ever |
| once O, then always A | `never` | `always [not o]` | for ever |
| once O of two claims or more | `never_when` | `so [not o]` at the moments of the rest of O | for ever |
| once O, then always A | `again` | for each T: `once [c - T > 0, not a]` | for ever |
| once O, then always A | `then_never` | `once [not a]`, then `always [not o]` | for ever |
| at the first moment g >= 0 (or == 0): O | `first` | `once [g >= 0]`, by D or not; first g: `once [not o]`; with `==`, g <= 0 at the point | until D, or for ever |

For each number that the failing part is said for each of, `each` gives a formula of what is fixed and of the numbers
that the way and what is assumed say there are, put in where it is a plain factor; a number inside another atom is
refused. Each claim then keeps every atom that it is made of and that may have no value (`_has_a_value`), as a root, one
over something or a log may: a formula that is 0, or cancels a term, could take such an atom away, and E's claim would
then have a value where the asked one has none. A claim has a value where each of its atoms has one, so an atom with a
value everywhere, as a plain unknown or a whole number has, may go: with N := 0, `1 + N a - x` is `1 - x`. So E's claims
are the asked ones, for those numbers, wherever either has a value. The way's own numbers become numbers that E's parts
are said for each of, so the part fails for every value of them, and such a part needs the motion to go on for ever, as
its moment may be later for each value. `never_when` uses `so` and `when` ([ADR
131](0131-claims-at-the-moments-at-which-something-is-so.md)), and takes no number that a motion defines in the rest of
O, as `when` takes none.

**Moments one after another** ([ADR 130](0130-moments-one-after-another.md)). `moment` names the moment of a chain that
fails, by its place, or is left out for what is so from the last moment on. Each moment before the failing place is a
first moment of a claim with `>=`, and none at or before it says what is so up to it: a moment by a deadline, or one
that a link waits for, is some moment, and E would fail only the one that F's link chose. So:

| failing place | form | parts of E | needs the motion to go on |
| --- | --- | --- | --- |
| the first moment, first g (`after` or not), at it O | `first` | from the start, `once [g >= 0]` (`[g > 0]` with `after`), by D or not; and from the start, the first moment of g with `once [not o]`; with `==`, g <= 0 at the point | until D, or for ever |
| a later first moment, at it O | `first` | the moments before it, each as it is and with `comes`; then this one, with `comes` and `once [not o]` | for ever |
| what is so from the last moment on, A | `moment` | the moments, each with `comes`; then a moment that a link waits for, with `once [not a]` | for ever |
| a moment that comes, not one after another | `never` | the moments before it, with `comes`; then `always [-g > 0]` | for ever |
| a moment that a link waits for, at it O | `never` | the moments before it, with `comes`; then `always [not o]` | for ever |
| the first moment, one that a link waits for, at it O | `never_when` | `so [not o]` at the moments of the rest of O | for ever |

With `after` on the first moment, g leaves the level at the point: `-g > 0`, or `-g >= 0` and `-g' > 0`, worked out
exactly. Otherwise g could come back to zero at moments that close in on the start, there would be no first moment of g
after the start, the part of E that speaks of it would say nothing, and the way would say nothing either. With `==`, and
no `after`, g <= 0 at the point, worked out exactly: from a start above the level, g may never come back to it, E's
first part holds at the start and its second says nothing. That is what F says, and not only what a proof of it asks, as
F may be stated. For the same reason the formula of what is asked, and so E's, as each formula put in leaves it one, is
a polynomial of unknowns alone, which has a value at every moment: of one that may have none, as 1 / (x - 1), g >= 0 may
hold from a moment on but not at it, and there is no first such moment. A moment that comes is one that F says comes,
which says that it is there.

**A moment that is assumed to come** ([ADR 133](0133-a-moment-that-is-assumed-to-come.md)). E copies an assumption
with `sure` without it, as F's way can say no `sure`, and the copy says that its moment comes unless the motion ends
first, which a motion that ends before the moment meets. So the answer gives the copy a deadline, `"sure":
[{"assumption": i, "part": j, "deadline": D}]`, made of what is fixed, with 0 < D at the point and D at most h0; a copy
with none needs a motion that goes on for ever. A deadline is for a part with `sure` that is not said for each of a
number, one for each part, and the field is there only when it holds one: empty or null, it is refused. Its entries may
come in any order, as the pairs of the point may: each is keyed by its assumption and part.

**How long.** H's time at the point is h0, made of what is fixed. Each deadline D of a failing part is 0 or more, and
of a copy of a moment that is assumed to come above 0, and each is at most h0. H goes on for ever if its time is one
unknown h, plain, not whole, with no bound, of a name that the question does not have and not the clock, in exactly
one claim of what it is given, `h > 0` as written, and in no rate and no claim of its start. Then H holds at the point
for every h > 0, so the motion goes on for ever.

**Refused, so far.** A way with a deadline, or with `so` after a moment of `once`, has no other side yet; nor has a
part whose first moment is by a deadline, or says what is so up to it, a failing place after a moment that is not a
first moment, a first moment with `==` that would have to come, or `never` of a moment that comes one after another.
What holds at every moment is of `>` and `>=` alone, and no number that a motion defines is in what is given, at first
or at every moment, which the point and H work out. No premise at every point, no derivative in the start, nothing that
moves with a bound of its own, and the atoms that ADR 118 refuses: a root of a box, an unknown named pi, a bound below,
a range. Claims at the point are polynomials in what the point gives.

**The prover.** `fails(form, part=, claim=, then=, each=, deadline=, after=, moment=)` says how one way fails,
`fails_at(point, clock=, fails=, shown_by=, lasting=, sure=)` is the side no, and `other_side(ways, fails, clock=,
assuming=, sure=)` forms E for the theorem that shows F. Before it answers, `whether` writes the question with its sides as the file will
have them, and checks it with the checker's own session (`Book`): what the checker refuses, the prover refuses, in its
words.

## Why it cannot let a false claim be checked

Let G be what is asked: for every value K of the fixed numbers that meets what is given and the printed bounds, every
state s that meets the start, and every motion M from s, cut where a claim of what holds at every moment first fails,
if M meets each assumption then some way is true of M.

**Yes.** The side is a `goes` checked by its own rule, which says G of the same rates, start, cut, assumptions and
ways, under bounds that the question prints. So G is true.

**No.** The point (K0, s0) meets what is given, the bounds and the start. By H, a motion M0 from s0 exists, as H's box
keeps the rates smooth there, and goes on at least until its clock is h0, or for ever, keeping each claim of what holds
at every moment, so it is not cut before. F speaks of every motion from s0 with K = K0, and the same cut; its clock is
fresh, starts at 0, has the rate 1 and is in no other rate, so F speaks of M0, and M0 goes the way E. So M0 meets each
assumption, and for each way the parts of E that make it false: a moment by D comes, as M0 goes on past D; one with no
deadline comes, as M0 goes on for ever; `never` makes O's moment never come; `never_when` makes O never hold, as at each
moment at which the rest holds, o fails; `again` makes a fail after any moment, so A holds from no moment on;
`then_never` makes a fail at t*, and o fail from t* on; `first` makes g >= 0 come, and g has no jump and is not above
zero at the start (for `==`, as the point shows), and is a polynomial, so g comes to its level, at a first moment, and o
fails there. In a chain, each moment before the failing place is a first moment, so it is one moment of the motion, the
same in what is asked and in E: E says that each comes, as M0 goes on for ever, with what is so at it as asked, and then
that the failing place fails. So G is false at K0, s0 and M0, and both sides cannot be shown.

| attack | what stops it |
| --- | --- |
| a side yes cut shorter by `throughout`, which says less | every field that the words read is compared |
| a side yes with a bound that the question does not print | each bound it took is one of what is asked |
| a motion that ends or is cut, for a way that only waits | such forms need H for ever; H keeps what holds at every moment |
| a deadline that does not come | 0 <= D <= h0 at the point, and 0 < D for a copy of a moment that is assumed to come |
| a point from which no motion begins | H's box puts it where the rates are smooth |
| a chain failed at the moment that F's link chose, after some moment | each moment before the failing place is a first moment |
| a first moment after the start that the motion never has | g leaves the level at the point, or F says that it comes |
| a first moment of g == 0 that a stated F says nothing of, from a start above the level | g <= 0 at the point |
| a first moment of a g that has no value at its level, so that there is none | the asked g is a polynomial of unknowns |
| a formula of `each` that takes a division away, so that E's claim has a value where the asked one has none | each claim keeps its atoms that may have no value |
| F about other numbers, another cut, or another way | F's given, start, rates, cut and way are formed and compared |
| H about another motion, other states, or other numbers | H's rates and clock are F's; its start and given hold at the point; what it fixes is fixed in what is asked |
| a time that is not for ever: bounded by a hidden claim | `_for_ever`'s exact conditions |
| a failing part chosen for each value of the way's numbers | one part for every value; formulas made of what is fixed, never of what moves |

The tests in `tests/test_questions_about_motions.py` and `tests/test_questions_about_moments.py` hold each of these, of
files that the prover wrote and that were then changed, and each refusal of the prover.

## Bounded work

The point, H's start and given, and each deadline are worked out exactly with the primitives that spend from the
statement's budget ([ADR 129](0129-bounded-work-for-every-check.md)): a power is asked by its size before it is made,
and each product and sum after. Each atom, claim and part that is compared or formed is charged too. A point that makes
w^1000 at w = 3^200, in a file of 10 KB, is refused for the size of its number in 0.01 s and 35 MB; sixty powers near
w^1000 at w = 2^120, in 13 KB, are refused for work in 0.01 s and 28 MB, each checked alone in a process. The file of
the puck, with the open question, the answered one and their sides, costs 36,386 units of work in all, and no
statement of it comes within 1% of its allowance. F and H are checked by their own rules, as any statement. The
prover checks the question with its sides before it answers, and so F, H and what they cite are checked twice there:
a question costs the prover about twice its sides.

## Decided against

- **The question's own claims holding what is asked.** Read under the rule `whether`, they would let in floors and
  least atoms, and every reader of a question about numbers would have to tell the two apart.
- **E written by the prover.** The checker would then trust that it is the other side. It forms E from what is asked
  and the forms alone, and only compares F's way with it.
- **H inside F.** `lasts_for` is checked as it is, and a time of its own is the one way to say "for ever".
- **Comparing the atoms of F and H by their places.** They are separate statements, written by separate theorems; they
  are compared by the keys of their formulas, as a side of a split is.

## What is not done

- A way with a deadline, or `so` after a moment of `once`. In a chain: `up_to`, a failing place after a moment by a
  deadline or one that a link waits for, `never` of a moment that comes after another, and `never_when` after first
  moments, which would need `so` after moments one after another.
- An answer no for a chain of 16 moments that fails at what is so from its last moment on. E's part has one moment
  more than the chain, each moment of it and then one that a link waits for, and a part holds at most 16 moments, and
  a statement 16 in all. So such a way has no answer no, nor have two ways of 8 moments that both fail so. The cap
  stays: no text needs more than five.
- What holds at every moment with `==` or `!=`; premises, fields and derivatives in the start; a number that a motion
  defines in what is given, at first or at every moment.
- Numbers the same for all around what is asked: a point would give the lists alone, with formulas for the rest.
- A failing part that depends on the value of the way's numbers, or a pattern of failure outside the table.
- A horizon from anything but `lasts_for`, and for ever for a motion that grows faster than every power, whose box has
  no faces that are polynomials in h.
- A question as a fact that another proof may use.
- In the prover, a side no whose point gives a whole unknown its value: `fails_at` refuses it ("cannot put a formula in
  for n: it is not free"), though the checker takes such a point.
