---
description: How the prover handles exp and log of an unknown, which facts it knows, when a log is refused, and the pages on powers and bounds.
---

# E to a power and the log of an unknown

`exp(x)` and `log(x)` work on an unknown as they do on a number. `exp(x)` is e to the power `x`, for any
`x`. `log(x)` is the natural log, and it is made only where the proof shows that `x` is above zero.

```python totum
x, y = unknown("x"), unknown("y")


@theorem
def e_to_a_power_is_above_zero_and_above_one_more_than_the_power():
    """e^x is above zero, and at least 1 + x, for every x."""
    return show(exp(x) > 0) and show(exp(x) >= 1 + x)


@theorem
def e_to_a_sum_is_a_product():
    """e^(x + y) is e^x times e^y."""
    return show(exp(x + y) == exp(x) * exp(y))


@theorem
def a_log_is_below_the_number_less_one():
    """For x above zero, log x is at most x - 1."""
    with given(x > 0):
        return show(log(x) <= x - 1)


@theorem
def a_power_that_is_larger_gives_a_larger_e():
    """A larger power of e is a larger number."""
    with given(x > y):
        return show(exp(x) > exp(y))
```

All four pass, and each is written to a file that [the second checker](certificates.md) goes through.

The rest of this page lists what the prover knows and what it refuses. The parts that need more room are
on their own pages:

- [Names that the claim does not have](exp-log/names.md): how the prover makes the names a law needs, and
  why `e^x * e^(-x) = 1` is shown.
- [The log of a number](exp-log/exact-log.md): `exact_log(2)`, a log with no digits.
- [A power that is not a whole number](exp-log/powers.md): `p ** y` as `exp(y * log(p))`.
- [Rates, bounds, and integrals](exp-log/rates.md): `change`, `increases`, and `integral` with `exp` and `log`.

## What it knows

These facts are the whole of it. The prover finds them, and the checker has a step for each, so that it
does not take them from the prover.

| Fact | When |
| --- | --- |
| `exp(x) > 0` | always |
| `exp(x) >= 1 + x` | always |
| `exp(a + b) == exp(a) * exp(b)` | always, for products of any number of them |
| `exp(a) * exp(-a) == 1` | the two are in the claim |
| `exp(a) <= 1`, and `<` | `a <= 0` (or `<`) follows from what is given |
| `exp(log(x)) == x` | `log(x)` is in the claim, so `x > 0` is shown |
| `log(exp(x)) == x` | always |
| `exp(a) > exp(b)`, and `>=` | `a - b > 0` (or `>=`) is given, or a short search shows it from what is given |
| `log(a) > log(b)`, and `>=` | the same for `a - b` |
| `log(x * y) == log(x) + log(y)` | both logs have a value. Also for a quotient, a whole power, and a root |
| `log(x) >= 0`, and `>` | `x >= 1` (or `>`) follows from what is given |
| `log(x) <= x - 1` | `log(x)` is in the claim |
| `exp(0)` is 1, and `log(1)` is 0 | always. These are written as the numbers before the checker sees them |

A law is a fact between names. "E to a sum is a product" uses three names, and "a larger power gives a
larger e" uses two. Where a claim does not have all of them, the prover makes the missing ones, as
[the next page](exp-log/names.md) says.

## What is refused

- `log(x)` where `x > 0` is not shown. `x >= 0` and `x != 0` are not enough, and the refusal says so. There is
  no log of zero or of a number that may be below it. A log made inside `with given(x > 0):` and used
  where `x > 0` is no longer given has no value there, and a claim about it is refused.
- `exp` or `log` of something with a unit. Divide by a unit first.
- A claim that is false: `exp(x) >= 1`, `exp(x) > 1 + x`, `exp(x + y) == exp(x) + exp(y)`, `exp(x) > exp(y)` from
  `x >= y`. The prover finds a case in which it fails, or finds no proof.
- A log that cancels still counts. `log(x) - log(x)` is 0 only where `x` is above zero, and a claim about it,
  or a motion with it in a rate, asks for that as for any log. See
  [what cancels](every-case-trust.md#what-cancels-still-counts).
- A proof in which a step is changed. The checker works out each step again. A log that is moved to
  another number than the one that was shown above zero, or whose proof is cut, is refused.

## What it does not do

- It puts `exp(u)` or `log(u)` in for another name in `where` and `joined`, and the second checker takes it
  ([ADR 72](../adr/0072-put-e-and-log-in-for-other-formulas.md)): `exp(u)` becomes `exp` of what `u` is put for,
  and a log becomes the log of it, where that is shown above zero. These are still refused by the prover: an event
  whose step has one, and `repeats` or `for_each_n` with one in them. The checker would take a file for all three,
  and refuses `kept` with one.
- [`encloses`](flows.md) checks bounds on exponential and logarithmic rates in each state box.
  [`reaches`](orbits.md) checks Taylor models for them in tubes. Both require a positive
  log argument where they follow the motion, even if the log cancels.
- It makes e to the opposite power only for a sum of logs. `exp(x) * (1 - x) <= 1` for `x < 1` needs
  `exp(-x) >= 1 - x`, and `show` finds it only with `exp(-x)` in the claim. It does not find
  `log(x) >= 1 - 1 / x` either.
- `show` knows no more of e than the facts above. `exp(x) >= 1 + x + x ** 2 / 2` for `x >= 0` is true, and so
  is `(exp(x) + exp(y)) / 2 >= exp((x + y) / 2)`. `show` finds neither alone. Each is shown by
  [the mean value step](exp-log/rates.md#bounds-from-the-rate), where you write the formula whose rate gives it.
- The names are few. At most 12 are made for one search, and a goal with more than 6 logs on its two sides,
  counted with their numbers, gets no sides. An order of two powers is found only if a sum of known facts,
  each times a product of names, shows it, and only if a case that meets what is given is found in 400 tries.
- A claim that is not shown takes a little longer to give up. The four claims above took 0.9, 3.2, 30.3
  and over 40 seconds before the names were made, and take 0.9, 4.0, 33.4 and over 40 with them.
- It is not a bound on the error of the number. `exp(1)` as a number keeps its [guaranteed bound](language/numbers.md#error-bounds).
  An `exp` of an unknown has no number until the unknown has one.
- `log` of a number is still for a positive number, and still has digits and a bound. `log(0)` is an
  error, as before. The log of a number with no digits is [`exact_log`](exp-log/exact-log.md).

## How it is checked

An `exp` atom is `{"exp": P}`, e to the power of the polynomial `P` of earlier atoms. A `log` atom is `{"log": P}`.
The checker keeps both as names that it does not look inside. Two formulas with them are the same only if they
are the same with each as a name. So `exp(x + y)` and `exp(x) * exp(y)` are different until the step
`exp_add` says that they are the same. All steps are in [the certificate file](certificates/format.md).

The reason that each step is sound, and what was decided against, is
[ADR 36](../adr/0036-exp-and-log-of-an-unknown.md). The names that a proof may have beside those of its claim
are in [ADR 59](../adr/0059-a-name-for-e-to-the-power-zero.md) and
[ADR 55](../adr/0055-names-that-the-laws-of-e-and-log-need.md). That the mean value step takes both is
[ADR 58](../adr/0058-one-step-for-every-function-with-a-rate.md). That an integral takes them is
[ADR 60](../adr/0060-integrals-of-e-logs-division-and-roots.md).
