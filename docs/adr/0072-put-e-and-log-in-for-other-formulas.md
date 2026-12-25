# 72. Put e to a power and a log in for other formulas

- **Status:** Accepted
- **Date:** 2026-12-17

## Context

A proof may build on another statement, with formulas in for its atoms. That is `Placed` in `certificates/placed.py`. It
had a rule for an unknown, for a root, for one over something, and for the atoms that may stand only for
themselves. For e to a power and for a log it had none, and refused with "e to a power, or a log, is not put in for
another value yet". That was a rule never written. It was not a law of mathematics.

The refusal had two causes that look alike. The prover also refused to put such a power in for another name, in
`where` and in `joined`, so it never wrote a file that needed the rule. But it did write one where nothing was
renamed: a theorem about a motion with `exp(-2 * w * t)` in it, used in `joined` as it was, was written with the
entry `exp(-2 * w * t)` for itself, and the checker refused that. So the prover said yes and the checker no, for a
file that was true. A drift bound of 15 theorems met it as its last one.

## Decision

For an atom of the kind `exp` or `log` that is of `P` there, the entry has to be exactly one atom here: the number
1, the power 1, of the same kind, whose own formula is `P` with the formulas put in (`self.put(P)`). Anything else is
refused, and the message says what is wrong:

- "e to a power may stand only for e to a power, by itself", or the same for a log, for an entry that is another
  formula or another kind of atom;
- "it is e to another power", or "it is another log", for an entry of the right kind with another formula in it.

The entry is read as every entry is, so it has a value here. A log has one in only three ways, as
[the page of e and log](../specs/certificates/functions.md) says: `exists` with a fact `>` of what it is the log of,
being taken for true with a value, or being in the rates of a motion. Integrals, leasts, and floors are refused as
they were.

The prover writes it for `where` and `joined`: `_replaced` is asked to make e and logs again there, as `intervals.py`
asks it already, and `_Writer.into` writes the entry that way. `repeats` and an event are not changed, and the
prover still refuses an `exp` or `log` there. The checker takes a file for them, and tests write those by hand.

## Why it is sound

A statement says: for every value of its atoms that each atom allows, if what is given is true, so is what is
always. Putting formulas in for its atoms is a use of that for one such value, and it is sound if each atom has, here,
the value that its kind says it has. For an unknown, any number. For `exp` of `P`, only e to the power `P`, with
`P` as it is there for the numbers put in. The entry is e to the power `Q`, an atom by itself, and `Q` is `P` with the
formulas put in, by `run.same`, which asks that the two are one formula. So the entry has the value that the
atom has there. It is nothing else: not 2 times it, not its square, not a plain unknown, as the entry has to be
one atom with the number 1 and the power 1.

For a log, the same, and the log there has a value where its formula is above zero, as a step showed there. Here
the entry is a log atom that `run.read` takes only if it has a value here by one of those three ways, and by the
first of them that is where its formula `Q` was shown above zero. `Q` is `P` put in, so the log there has a value
for the values put in.

**Nested.** `self.by` is filled atom by atom, and an atom is made only of atoms before it, so `put(P)` has the entry
of each atom that `P` is made of. An e of a log, a log of an e, one over an e, and a root of an e are each asked of
what is put in. One over `e^x` has the entry `1 / e^(x + y)` only if the entry times `put(e^x)` is 1, as it was.

**In an angle, a root, or a denominator.** An atom that a wave's angle is made of may stand only for itself, as
before, and the loop over `_wave_angle_atoms` runs after the entry is read, so an e in an angle is still held to it.
An e in a root or under one over something is put in as the formula `put(P)` says. The checks of the root and of one
over something are asked of the formulas, which now have the entry of the e in them.

**Each caller.**

- `use` (`_use`) takes `placed.put(shown)` as a fact, after the claims that are given and the bounds are shown here.
  They are put in with the same entries.
- An event and `repeats` ask that each unknown has the entry that the event or the step says, and put the claim in
  with them. An atom of the kind `exp` or `log` is judged by its formula, in which those unknowns are put in. If it is
  not the entry that the event gives, the rule above refuses it.
- A link of `joined` puts in the rates and the claims. The rate of each unknown there is `put(rate)`, and it has to
  be the change here of what is put for it, which is worked out by the rule for e (`exp P` changes by `exp P` times
  the change of `P`). The statement there is about every motion that obeys its rates, so the motion here, with the
  unknowns put for them, is one of them, if all the atoms have the values that they have there. They have, by the
  rule above.

The rule asks nothing of the other statement beyond what it asks of any: that its atoms are read as they are. It adds
no fact and no step, so a statement that was shown with e and log in it is no more than it said.

## Consequences

- A theorem about a motion that has `exp` or `log` in it may be used in `joined` as it is, and with other names.
  `where` may put `x + 1` for `x` in a theorem about `exp(x)` or `log(x)`, if a log is shown above zero here.
- A file that the prover wrote and the checker refused is accepted now: `the_drift_bound` of the drift of three
  bodies, in 15 theorems. The files of `src/lib` print as they did.
- The tests forge each entry that the rule has to refuse: another power, a plain unknown, 1, 0, 2 times it, its
  square, it plus 1, minus it, a log for an exp and an exp for a log, a root and one over something. A file with the
  end claim "e^y stays at 1 or above while y falls" is refused: it is the file of an e that stands for another power.
- Each message of the old refusal is gone, so tests that looked for it look for the new one.

## What we decided against

- **Taking only an entry that is the atom there, as for sine and cosine.** It is simpler. But then `where` could
  never rename the unknown of an e, and the prover's own `where` would stay as refused as it was.
- **Taking any formula that the checker can show is e to the power `Q`.** A search in the checker. The entry is one
  atom and the power is compared with `run.same`, so nothing is searched.
- **A rule for a log that is not the same as for e.** The same two lines serve for both, and the log is only there
  where `run.read` finds a value for it.
- **Letting the prover write `repeats` and event entries too.** The checker takes them, but the prover would have to
  show for each that a log is above zero at a step and after an event, and no use asks for it yet.

## Left for later

- `repeats` and an event with an e or a log, in the prover.
- Bernoulli as one theorem, the case in [ADR 61](0061-a-power-that-is-not-a-whole-number.md) that the checker refused
  with the old message. It was tried again with the hints of that ADR and for `y >= 1`, and the prover did not show
  it in 95 s. So it is not known whether the checker would take its file, and no test is written for it.
