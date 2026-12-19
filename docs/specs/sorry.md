---
description: Leave a piece of a proof open with sorry, so the plan around it can be checked and shared before it is finished.
---

# Unfinished proofs

By default, the command requires a program with theorems to check at least one claim. A checked
instance, a theorem with no unfinished steps, or a passing top-level assertion is enough. If every theorem
rests on an unfinished step, including steps inherited from other theorems, and the program
checks no instance or assertion, it exits with 1. Add a checked instance, a proved lemma, or an
assertion that tests the goal on concrete values.

A hard claim is easier to attack in pieces. `sorry` stands in for a piece that nobody has shown yet, so the plan
around it can be written, checked, and shared before it is complete. Each open piece says what it has to show, and
the checker lists them all. The name and the idea come from [Lean](https://lean-lang.org/).
[ADR 17](../adr/0017-let-a-proof-be-unfinished.md) says why it works this way.

```python totum
known = [methane, ethane, propane, butane, isobutane, ethylene, acetylene, benzene]


@theorem
def carbon_holds_few_hydrogens():
    """A molecule of n carbons holds at most 2 n + 2 hydrogens."""
    seen = all(count(H, m) <= 2 * count(C, m) + 2 for m in known)
    return seen and sorry("one more carbon makes room for at most two more hydrogens")


@theorem
def methane_burns_the_most_oxygen():
    """For each of its carbons, and compared with molecules of up to 99 of them.

    With h hydrogens for each carbon it takes 1 + h / 4 of O2, and h is at most 2 + 2 / n.
    """
    return carbon_holds_few_hydrogens() and all(1 + (2 + 2 / n) / 4 <= 2 for n in range(1, 100))
```

`totum --sorries plan.totum.py` prints:

```text
plan.totum.py: not finished (2 theorems; resting 2 on sorry)
  plan.totum.py:8: theorem 'carbon_holds_few_hydrogens'
    to show: one more carbon makes room for at most two more hydrogens
    waiting for it: theorem 'methane_burns_the_most_oxygen'
```

## The words

| Write | Meaning |
| --- | --- |
| `sorry("what is still to be shown")` | a missing step, which counts as true |
| `other_theorem()` | a step that another theorem shows, inside a theorem or an `assert` |
| `plan.other_theorem()` | the same, for a theorem of a program that came from `use("plan")` |

- The steps beside a gap are checked. `sorry("...") and 1 + 1 == 3` is false. So try the claim on cases
  first, as above: a wrong plan then fails before anyone works on it.
- What a claim rests on is passed on. A theorem that uses another rests on its gaps, and also on its
  measurements, agreements, reductions, and steps in time.
- A gap belongs to a claim. Write `sorry`, and the use of a theorem, in the body of the theorem or `assert`
  itself. A lambda, a comprehension, or a function written inside the body counts as the body. Elsewhere both are
  errors: in a helper function, at the top of a program, and in `@main`. A helper that remembers its answer would
  run only for the first claim that calls it, and the next would look finished. If several claims need one step,
  make the step a theorem, and let each call it. For the same reason a theorem has to be a plain function, with no
  other decorator on it.
- This is no guard against cheating. A function that is written inside one claim, remembers its answer, and is
  handed to another claim through a list still hides its gap from the second.
- A gap still counts if its theorem was replaced by another of the same name, or was made inside another claim.
  That other claim then rests on it too, whether or not it needed it.
- A gap that is not reached does not count. `True or sorry("x")` never asks for it, and neither does a loop over
  nothing.
- A gap in another program counts for the claims that use its theorem. Using the rest of that program leaves
  nothing open here.
- Questions and simulations have no gaps. A `@question` judges the guesses of a search, and the raw side of a
  `@reduction` judges a formula. So `sorry` in either is an error.

## Stating a piece

`sorry` stands for a missing step, but says nothing that a proof can use: it is only `True`. So nobody can check
that the pieces of a plan give its goal. `stated` can. Inside `with stated(why):`, `show` and `tells` say their
claim for every case, and look for no proof. The claim is a gap, as with `sorry(why)`, and the rest of the plan is
shown from it, by `using`, or by `goes_by`:

```python
@theorem
def for_a_fast_one():
    with stated("a fast one goes past every mark"):
        with given(w > 0):
            return tells(slide, [x == a], [gets_away])


@theorem
def for_a_slow_one():
    with given(w <= 0):
        return tells(slide, [x == a], [stays], answers(stays, [it_stays_behind], some=[(R, a)]))


@theorem
def it():
    return tells(
        slide, [x == a], BOTH, asks(w > 0, goes_by(for_a_fast_one), goes_by(for_a_slow_one))
    )
```

`it` is shown, for every case, from the statement of `for_a_fast_one` and the proof of `for_a_slow_one`. With
`--proofs`, the stated piece is written as an open statement, which has no proof, and the second checker says
that `it` holds if that one does ([open statements](certificates.md#open-statements)). It never counts `it`
among the theorems that are shown. Once someone shows the piece, in the same words, the plan holds with
nothing open.

- A stated piece has the words of the same claim shown, so it can be pinned and answered by itself.
- A stated method has no `method`, nor `begins`, `keeps`, `counts_down`, or `by`: it says only that there is one.
- A stated claim uses nothing. Only `show` and `tells` can be stated, so far.
- A claim is stated once: one `stated` holds all that it says.

## The command

| Run | What it does |
| --- | --- |
| `totum FILE` | says `not finished` and exits with 0 for a plan that checks at least one claim, or exits with 1 if it checks none |
| `totum --sorries FILE` | lists each gap, what it has to show, and which claims wait for it |
| `totum --no-sorry FILE` | makes each gap an error, does not start the program, and exits with 1 |

CI checks the library and the examples with `--no-sorry`, so neither can hold an unfinished proof.

## Breaking a problem down

1. State the goal as a theorem, with the whole claim in its docstring.
2. Split it into theorems that would together show it, each ending in a `sorry`, and let the goal use them.
3. Try each on cases. One that fails shows that the plan is wrong.
4. Take a gap from `totum --sorries`. Fill it, or split it again. Different people and agents can take
   different ones.

## What it does not do

- It cannot tell whether a gap was filled well. A theorem about chosen numbers is checked by computing
  it, so replacing `sorry("true for every n")` with a test of ten cases passes, and the file says `ok`.
  To claim every case, write the piece with unknowns, so that it needs a proof
  ([Proofs for every case](every-case.md)). Read what replaced a `sorry` as carefully as any proof.
- It does not know whether the pieces together imply the goal. `a() and b()` says that the author thinks so.
  [Stated pieces](#stating-a-piece) are the way to have that checked.
- A law is a test and not a claim, so `sorry` in one is an error.
