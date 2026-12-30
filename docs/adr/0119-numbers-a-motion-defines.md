# 119. Numbers that a motion defines

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

Many claims speak of a number that a motion defines: how long a ball thrown at u is in the air, as a function of
u; where a forced oscillator is after one period of its force, as a function of its start; the mean of a quantity
over one turn of an orbit. Inside one statement about one motion, totum could say what holds at a moment that
the motion defines (`first`, [ADR 109](0109-moments-by-a-deadline-and-the-first-one.md)). It could not say the
number as a function of the start, usable at other arguments, or differentiated in them. And its words are too weak
to define one: "if at some moment ..., then at the first such moment" is no number when the moment may never come.
So the main decision is when such a number has a value at all. The design note and its independent review
(`design-F9-numbers-a-motion-defines.md`, `reviews/F2-F9-review.md`) are the source of this record; this change
builds its Decisions 1, 2 and 4.

## Decision 1: `follow`, and what such a number is

`follow(name, rates, of=[a...], start=[(x, X)...], clock=s, until=g >= 0)` (or `at_time=tau`) names a motion
whose unknowns at the end are numbers: `flight.end(x)(A)` is x at t*, the first moment at which g >= 0 on the motion
from the start at the arguments A. In a statement about numbers it is a `follows` entry and an atom of the kind
`follow`, with the definition, the unknown, and the arguments. The second checker asks, before any proof:

- **shape:** a plain name, one per definition; its unknowns and arguments are distinct unknowns of no other
  definition, with no declared bound; one clock, with the rate the number 1, the start 0, in no other rate;
- **closed:** rates and g are made of its unknowns and arguments, the start of the arguments; so each number is made
  of A alone;
- **smooth (review M1):** every atom of the rates and g is an unknown, pi, a wave, a root, one over something, e, a
  log, atan or erf (no Gamma, floor, least, integral, whole number or field); each atom that their derivatives along
  every unknown and every argument need, and each atom of g, is in the rates or always has a value. So the rates and
  g are C^1 in the state and the arguments together where the rates have a value. The start and tau are sums of
  products of the arguments, numbers and pi;
- **fresh:** no unknown or argument of a definition is anywhere else in the statement, and what is given speaks of
  no such number (review M2: no exact case of what is given can work one out).

**What an atom is (review B2).** An atom's key is the whole definition, as written (`_key`: name, each rate,
start, the clock, g, `at_time`, and the derivatives in arguments, with the unknowns named by their place), the
unknown, and the arguments. Wherever a statement is read with formulas put in (`Placed`), such an atom stands only for
one of a definition with the same key, at the arguments put in. So S1 about `flight` with v' = -1 says nothing of a
`flight` with v' = -2. `_vanishes` takes it for an opaque atom, and `_change` gives it no rate while its arguments
move.

**When it has a value.** Exactly where the motion from the start at A begins with g < 0, goes on until t*, and the
rate of g is above 0 at t*. A start on the level, or a moment at which g only touches 0, gives none: the number would
have a corner or jump there.

## Decision 2: the proof step `ends`

`["ends", d, A, first, names, given, goes, names, given, start, below]` cites two statements and gives the numbers
at A a value, with the facts: the clock at the end is above 0, not past the time h of `goes`, and each claim of
`first` with the numbers put in. `first` is a `joined` with `first=g >= 0`; `goes` a `lasts_for` whose `at_end` has
`g >= 0`. `names` says which unknown there is each unknown and argument of the definition.

- **Equal as written (review B1).** The cited motion is the definition's exactly: its rates, start and g have the same
  shape (`_shape`), the same atoms in the same polynomial, unknown by unknown. Not `run.same`, which is equal where
  both have a value: with y' = v (v - 5)/(v - 5) the motion from u = 10 ends at v = 5 and never lands, and a theorem
  written with y' = v would give it a flight time. Its fixed unknowns are exactly the arguments that are in it,
  nothing else is in it, and it takes nothing for true at every moment.
- **A crossing.** One claim of `first` is, there, the rate of g above zero, unless that rate is a number above zero.
- **What it puts in (review M3).** A cited claim is carried over only if it is made of the unknowns and arguments,
  numbers, pi, and atoms of the smooth kinds above, each made again here (`_carried`); an integral, a whole number, a
  jet or a least there is refused, as it would mean nothing here.
- Shown here, at A: what each cited statement is given, the start of `goes` (but the clock) at the definition's start,
  and that g is below 0 there.

`["at_end", d, A, first, names, given]` gives the claims of another such `joined`, once the numbers at A have a value.
F4's rule that nothing builds on a `first` statement stays for every other reader.

## Decision 4: derivatives in an argument, with the moving moment

`along=[(a, [(x, w)...])]` adds, for an argument a, a tangent w for each unknown but the clock: its rate is the change
of x's rate as each such y moves at its w and a at 1, its start the change of x's start in a. The checker asks it as
F6 does ([ADR 116](0116-derivatives-in-the-start.md)): it vanishes less what `_change` gives, and every atom of it is
in the rates of the motion itself or always has a value, so the tangents go on exactly as long as the motion. The
step `["jet", atom]` gives the derivative J of a number in a, at the end, with G = grad g, f the rates:

- for the clock (J = dt*/da): `J (G . f) + G . w + dg/da == 0`;
- for another unknown: `J - w_x - f_x J_s == 0`, after the clock's.

Amended by [ADR 155](0155-derivatives-in-the-start-said.md): in an open statement a first derivative is said and needs
no tangents, as no `jet` step runs there; a shown one still needs them.

This is F9's own form of the tangent, with the argument held and the term df/da in the rate, and not F6's, which
makes a parameter an unknown of rate 0 (review m5). The equations are the same; this one needs no unknown per
argument, and its start is the change of a formula of the arguments. Only first derivatives.

## Why it cannot let a false claim be checked

**Values and facts.** Let A meet what `ends` shows. The start at A is one state; the rates are C^1 where they have a
value, so the motion from it is the only one (Picard and Lindelof). By `goes` it goes on at least until the clock
is h, and g >= 0 then. At the start g < 0. g has a value along the motion (its atoms are in the rates) and no jump,
so the moments at which g >= 0 are closed and have a first one, t*, with 0 < t* <= h. `first` speaks of this motion:
its rates, start and g are the definition's as written, so its motion is this one, and not one that goes on where
this one ends. It takes nothing for true at every moment, so its claims hold at t*, and one says that g rises there.
So A is where the numbers have a value, each is its unknown at t*, and each claim carried over says of them what it
said of the motion then. Each atom of such a claim had a value at t* in its proof there.

**The set D where they have a value is open, and they are C^1 on it.** Near A, the start and the rates move
continuously with the arguments; on [e, t* - e] g < 0 stays so for nearby arguments, and near t* the rate of g is
above 0, so the implicit function theorem gives one moment near t* at which g = 0, C^1 in the arguments. Near 0, g < 0
at the start stays so. So for arguments near A the first moment is that one. The flow is C^1 in its start and its
parameters (Hartman, *Ordinary Differential Equations*, V, Theorem 3.1), so each number is C^1 on D.

**Jets.** Differentiate x(t*(a), a) in a: the derivative of the flow in a at a fixed time is the tangent w (its rates
are the variational equations with df/da, from the derivative of the start), and g(x(t*(a), a), a) = 0 gives
(G . f) dt*/da + G . w + dg/da = 0. So each jet fact is the derivative. At the end each atom of the rates has a
value, as the motion obeys them there, and each atom that the derivative of g needs is in the rates or always has
one.

**Readers.** An atom is read only as one of the same whole definition, so a fact about one definition is never used
of another: in `Placed` its own entry is the same number at the arguments put in, and an atom made of it, such as
its sine, is the same only if the key of the number (`_atom_key`, with the whole definition as written) is.
A claim of `show` is used by `use` with its numbers put in for the same numbers here; they then have a value, which
its proof there showed wherever what it is given holds. Every other rule refuses a statement with these atoms at
read time: a definition is read only by "numbers", and an atom of the kind only there, but for the rates of the five
rules of [ADR 120](0120-numbers-a-motion-defines-in-rates.md).

## The words

```text
motion flight of (u1, h1): y changes at the rate v, v changes at the rate -1, s changes at the rate 1 (its clock); at first: y - h1 == 0 and v - u1 == 0 and s == 0; it ends at the first moment at which -y >= 0
flight.y, flight.v, flight.s of (u1, h1) are y, v, s at that moment; each has a value only where -y is below 0 at the start, the motion goes on until that moment, and the rate of -y is above 0 then
given: u >= 0 and h > 0
so: -2 * u * flight.s(u, h) - 2 * h + flight.s(u, h)**2 == 0
```

A definition prints once, whole, before what is given, with every part of its key. With derivatives, a line says
what each tangent is, and one what `[jet u1=1]` means. With `at_time`: "it ends at the moment c is t2", and "each has
a value only where t2 is above 0, and the motion goes on until that moment". What `ends` gives is never printed.
Every statement without a definition prints as before.

## What was decided against

- **Comparing the cited motion with `run.same`** (B1), and **keying atoms by name**, as F8 keys jets (B2).
- **Defining the number by a hypothesis** ("for every T that is the first return time"): empty where none exists,
  and not applied at another state or differentiated.
- **Values at a touch, or at a start on the level** without `leaving`: D would not be open.
- **Running an integrator in the checker.** A number at one exact start says nothing of the others.
- **F6's form of the tangent**, see Decision 4.

## What is not done

- **Decision 5**, these numbers in the rates of another motion, is [ADR 120](0120-numbers-a-motion-defines-in-rates.md);
  in its claims it is not done. **`leaving`** (Decision 3), for a
  motion that starts on its level; **Decision 6**, fields in a definition and these numbers in premises.
- A start or a time with roots, divisions or other atoms: then `ends` would have to show at A that what their
  derivatives need has a value (M1). They are sums of products of the arguments and pi, so far.
- `reaches`, and a `joined` with `by`, as what shows that the motion goes on; only `lasts_for`.
- Derivatives of a tangent, or of order two; a jet of a tangent.
- These numbers in `given`, in an example, in what holds at every point, in `same_for_all`, and in a law.
- A theorem that is open about such a motion: `first` and `goes` are shown theorems.

## Consequences

- `numbers` statements have a `follows` field; atoms have the kind `follow`; proofs have the steps `ends`, `at_end`
  and `jet` (`certificates/follows.py`). The prover has `follow`, `ends` and `at_end` (`prover/motions/follows.py`).
- Two of the eight problems that this feature is for need Decision 5 too; none can be stated by this change alone.
