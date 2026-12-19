---
description: Show a claim that holds for each n by taking one n that is large enough, with for_each_n.
---

# For each n, and an n that is large enough

Some proofs have a step that reads: "this holds for each n, so take one n that is large enough". A number `G` with
`G 2^n <= c` for each n is at most 0, as `2^n` passes every number. This step used to be left to the reader.
`for_each_n` says it, and `certificates.py` checks it again.

```python totum
# A number G, a cap c, and 2^n, which passes every number as n grows.
gap, cap = unknown("G"), unknown("c")
count = unknown("2^n", above=0)


@theorem
def what_is_below_each_margin_is_not_above_zero():
    """If G 2^n is at most c for each n, G is at most 0."""
    # Above zero, G 2^n would pass 2 c, and so c, for an n large enough.
    if gap > 0:
        return for_each_n(
            count, gap <= 0, each=[gap * count <= cap], large=[gap * count - 2 * cap >= 0]
        )
    return show(gap <= 0)
```

## What the words say

| Argument | Meaning |
| --- | --- |
| `count` | one unknown, without a unit. It is `2^n`, or any number that passes every number as n grows |
| `claim` | what is shown. It is about no number that changes with n |
| `each=[...]` | what is true for each n. These claims may be about numbers that are other numbers for each n |
| `varying=[...]` | those other numbers, such as the n-th term of a row. `count` is one of them |
| `large=[...]` | how large `count` has to be: claims `count * a + b >= 0`, or `> 0`, with `a` above 0 |
| `using`, `example` | as in `show` and `given` |

What is given outside is true of one number each, the same for each n. So is `claim`.

## Why it is enough

Let the numbers that do not change with n meet what is given. Suppose that for each n there are numbers that meet
`each`, with `count` as large as you like. Take a claim of `large`, `count * a + b >= 0`. It was given that `a` is
above 0, so `count >= -b / a` is enough. And `a` and `b` are made of numbers that do not change with n, so that is
one number, and there is an n for which `count` passes it (Archimedes). Take the largest of these numbers for all
claims of `large`. At that n, all of `given`, `each`, and `large` are true. The proof takes no more than these for
true, so the claim is true.

If `a` may be 0 or below, there may be no n. With `G` of any sign, `G 2^n <= c` for each n is true for `G = -1`
and `c = 0`, and no `2^n` makes `-2^n` large. So the prover asks for `a > 0`, as `if G > 0:` above, and the
other side of the `if` is its own claim. A claim of `large` with a constant `a` above 0 needs no sign.

## What it refuses

- `large` that is not of the first degree in `count`, with a division or a root in it, or `==`.
- A `large` where `a` is not given above 0, or where `a` or `b` is about a number that changes with n.
- A claim, or something given, that is about a number that changes with n.
- A `count` that has a unit, or that is not one unknown.

## What it does not do

- It does not show that the row exists. If nothing meets `each` for large `count`, the claim is true and says
  nothing, as with `given`. A case that meets `given` and `each` is looked for, and `example=[...]` names one.
  One case does not show that `count` can be large.
- Other theorems cannot use it. There is no claim about one number to build on, so `show(using=[...])` and
  `joined` refuse it, and say so. A theorem that needs it states what it takes for each n and uses `for_each_n`
  itself.
- `for_each_n` does not take a margin to zero. For an ordinary number claim, theorem substitution can choose half
  the gap under the opposite case; see [from every positive margin to the limit](every-case.md#from-every-positive-margin-to-the-limit).
  This does not identify the limit of a motion: each margin may have its own end time, and the motion may stop first.
  [ADR 29](../adr/0029-show-a-claim-for-each-n.md) explains this limit.
  [`settles_at`](every-case/in-the-end.md#approach-a-named-equilibrium) can take the margin to
  zero when it proves continuation and convergence of the motion itself.
- It needs no `n` as a whole number, only that `count` passes every number.

The rule is checked by `_check_each_n` in [`certificates.py`](../../src/totum/certificates.py).
[The checker's page](certificates.md) says what the file holds.
