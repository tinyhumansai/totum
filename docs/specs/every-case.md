---
description: Prove a claim about numbers that nobody has chosen, so that it holds for every mass, distance, or speed at once.
---

# Proofs for every case

A theorem about methane says nothing about ethane. `unknown` gives a number that nobody has chosen, so a claim
shown with it holds for every number it could be:

```python totum
# Two masses above zero, that nobody has chosen.
m, n = unknown("m", "kg", above=0), unknown("n", "kg", above=0)

# Their reduced mass is below either, and their mean is at least the
# root of their product.
assert m * n / (m + n) < m
assert (m + n) / 2 >= sqrt(m * n)
```

An unknown can also carry its range from its declaration. `above` and `below` are strict bounds;
`between` includes both ends. `whole=True` makes a unitless unknown a whole number:

```python totum
x = unknown("x", "m", between=(1, 3))
k = unknown("k", whole=True)
assert x >= quantity("1 m") and x <= quantity("3 m")
```

A whole unknown has one fact that a real one has not: none lies above 0 and below 1, so from `k > 0` a proof takes
`k - 1 >= 0`. It may be a fixed number of a motion, as in "for every whole n, x' = -n x ...": it never changes, and
the words say so ([ADR 108](../adr/0108-whole-numbers-in-motions.md)).

Give an unknown a role and a short meaning when declaring it. `state` is a value that changes in a
motion, `parameter` is chosen freely for a claim, `constant` names a fixed value, and `tolerance`
names an allowed error. `--evidence` groups unknowns by role and includes their descriptions.
A motion claim treats the values it gives rates to as states. For a theorem about numbers, the report
flags local unknowns absent from all its assumptions and conclusions. The library index in
`totum --llms` also shows literal declarations beside their theorems. Use `--evidence` to see
descriptions computed by helpers and roles inferred from the rates in a motion.

```python totum
distance = unknown("distance", "m", role="parameter", description="distance between two bodies")
```

Use `role="derived", definition=formula` when a name is only a formula of other unknowns. It
returns that formula, so a proof substitutes it directly and does not assume an independent value.

Unknowns go into the laws of the library like any other quantity, with their units.
[`every_case.totum.py`](../../examples/every_case.totum.py) uses the gravity of the library to show that three
bodies keep their energy, whatever they weigh and wherever they are.

## The words

| Write | Meaning |
| --- | --- |
| `unknown(name, unit, above=, below=, between=, whole=, role=, description=, definition=)` | an unknown with a name, role, meaning, and unit. It can have bounds or be whole. A derived name stands for its definition |
| `measured_unknown(name, value)` | an unknown within a measured quantity's closed bounds; proofs that use it rest on the measurement |
| `with given(x > y, y > 0):` | what is assumed inside the block |
| `show(claim, using=[...])`, `show(claim, sos=[(weight, polynomial), ...])`, `show(claim, sos=True)` | shows a claim with hints, checks supplied weighted squares, or asks the optional solver to find weighted squares for exact checking |
| `if x > 0:` in a theorem | [takes cases](cases.md): the theorem has to hold where it is so, and where it is not |
| `change(formula, [(x, v), (v, a)])` | how fast a formula changes, if `x` changes at the rate `v`, and `v` at `a` |
| `lasts(rates, always=[...], never_falls=[...])` | [what is true at the start is true at every later time](every-case/lasts.md) |
| `event(steps, when=[...])` | [a sudden change](every-case/lasts.md#through-sudden-changes), such as a bounce, for `lasts` to take in `events=[...]` |
| `event(steps, first=g >= 0)` | [an event that has to happen](every-case/lasts.md#events-that-have-to-happen-and-clocks-that-start-again), each time `g` comes up to 0, so that a clock it starts again is the time since the last one |
| `reasons(rates, always=[...], start=[...])` | [looks for](discovery.md) what `lasts` needs in `never_falls` |
| `reaches(rates, start=[...], goal=[...], within=2)` | [follows](orbits.md) every motion from a box, in steps with a bound on each error |
| `encloses(rates, start=[...], time=1, always=[...])` | [holds](flows.md) the one motion from an exact start in boxes, for a stretch of time |
| `happens(goal, rates, counts_down=..., by=...)` | [the goal comes true in the end](every-case/in-the-end.md), if the motion goes on |
| `eventually(goal, rates, by=..., throughout=[...])` | [`happens` with the distance to the goal as what counts down](every-case/in-the-end.md#when-the-goal-itself-counts-down-eventually), which falls at a fixed rate `by` above zero while the goal is not met |
| `hits(level, rates, rising_by=..., clock=..., deadline=...)` | [a first hit](first-hits.md): what starts below zero comes to zero, and by when |
| `settles(formula, rates, at=w, within=e, never_below=...)` | [what never rises and has a floor](every-case/in-the-end.md#what-it-settles-at) comes as near as you like to one number `w` |
| `show(claim, using=[a, b], rates=..., start=[...])` | [a comparison at the last moment](every-case/joining.md#what-each-proof-contributes) of a chain of motion proofs |
| `settles_at(formula, rates, at=[...], within=e, lyapunov=V, box=[...], always=[...])` | [a bounded polynomial motion approaches a named equilibrium](every-case/in-the-end.md#approach-a-named-equilibrium) |
| `joined([a, b], rates, start=[...], always=[...])` | [theorems about one motion, put together](every-case/joining.md), with each join checked |
| `follow(name, rates, of=[...], start=[...], clock=s, until=g >= 0)`, `ends(...)` | [numbers that a motion defines](every-case/numbers-a-motion-defines.md), such as how long a ball is in the air, as functions of the start, with their derivatives |
| `joined([a, b], rates, once=[...], by=(t, T))`, `joined([a], rates, once=[...], first=g >= 0)` | [a moment by a deadline, or the first moment of something](every-case/joining.md#by-a-deadline-and-the-first-moment-of-something) |
| `comes_back(theorem, rates, clock=t)` | [a motion that is back where it began](rounds.md) goes round for ever |
| `tells(rates, start=[...], endings=[...], method=...)` | [one method](methods.md) says how a motion ends, for every exact start, and always stops |
| `goes(rates, start=[...], ways=[...], assuming=[...], by=...)` | [each motion goes one of some ways](goes.md) for the rest of its life, with no method |
| `theorem.where([(x, 2 * y)])` | a theorem with [formulas in for its unknowns](every-case/joining.md#formulas-for-unknowns), for `joined` and for `using` |
| `gronwall(g, rates, grows_by=K, adds=c, starts_below=a, growth=E, total=W)` | [how fast two motions drift apart](growth.md): if `g' <= K g + c`, then `g < a E + W` |
| `lift_angle(x, z, rates, theta, throughout=[...])` | [an angle that moves with a point](angle-lift.md) that stays off the origin: a match `x = e cos theta`, `z = e sin theta` at the start lasts |
| `repeats(steps, start=[...], keeps=[...])` | [what is true at the start, and is kept by each step, is true after any number of steps](every-case/steps.md) |
| `no_closed_orbit(rates, weight, where=[...])` | [no path closes](closed-orbits.md) in a region of the plane, where the divergence of the weighted rates keeps one sign (Bendixson and Dulac) |
| `for_each_n(count, claim, each=[...], large=[...])` | [what holds for each n](each-n.md), and one n that is large enough, show a claim |

A comparison of unknowns is a claim, and asking whether it is true asks for a proof:

- True if it holds in every case.
- False if it fails in every case.
- An error otherwise. If the search finds a case where the claim fails, the error names it, as in
  `'x^2 > 0' does not hold in every case: it fails for x = 0`. If it finds none, the error says that nothing
  was shown, which does not mean that the claim is false. In a theorem, an `if` does not stop there: it
  [takes cases](cases.md).

## From every positive margin to the limit

For ordinary number claims, an open statement about every positive margin can be used at a margin chosen from
the gap. If `x > y`, choose `(x - y) / 2`; the premise then says `x <= y + (x - y) / 2`, which contradicts
`x > y`. The existing theorem substitution and number proof are enough, so the certificate checker replays this
as an ordinary derivation:

```python totum
x, y = unknown("x"), unknown("y")
margin = unknown("margin", above=0)


@theorem(example=[x == 1, y == 2, margin == 1])
def every_positive_margin():
    with stated("x is at most y plus every positive margin"):
        with given(margin > 0):
            return show(x <= y + margin)


@theorem(example=[x == 1, y == 2, margin == 1])
def x_is_at_most_y():
    if x > y:
        half_gap = (x - y) / 2
        return show(x <= y, using=[every_positive_margin.where([(margin, half_gap)])])
    return show(x <= y)
```

The first theorem is an open premise, not a proved fact. The second theorem is therefore checked conditionally: its
certificate says that `x <= y` follows if the premise holds. For motions,
[`settles_at`](every-case/in-the-end.md#approach-a-named-equilibrium) first proves continuation and
convergence. Its `at_limit` passes a closed polynomial comparison to the point approached.

Checking the file writes the derivation, then runs the independent checker. It reports:

```text
margin_to_zero.totum.py: not finished (2 theorems; resting 2 on sorry, 1 on assumptions)
proofs.json: ok (0 theorems about every case, 2 resting on what is open, checked again)
proofs.json: 11,827 units of work, and at most 1% of a statement's allowance
```

The open premise is why the plan is not finished; the line `proofs.json: ok` shows that the conditional derivation
was checked, and the last how much work that took ([ADR 129](../adr/0129-bounded-work-for-every-check.md)).

## What the search finds

A proof is a list of things that are not below zero and add up to the claim. The search builds them from what
is given, from names whose sign is known, and from squares. An exact linear program says how much of each to
take. What it finds this way is not everything that is true.

- Signs. A name below zero is used as one above zero: from `x < 0` and `y < 0`, `x * y > 0`. Any two given
  facts are multiplied: from `a >= b` and `c >= d`, `(a - b) * (c - d) >= 0`.
- Not zero, and equal. Given `x != y`, `(x - y)**2 > 0`. What is given as equal may be put in for either
  side: given `x == y + 1`, `x**2 == y**2 + 2 * y + 1`.
- Squares. A sum that is a square is found by completing the square, as in `(x + y + z)**2 + 1 > 0`.
- Supplied sums of squares. `show(claim, sos=[(weight, polynomial), ...])` checks an exact decomposition
  before it records the ordinary proof. For example, `x**4 + x**2 * y**2 + y**4 >= 0` follows from the
  three squares `x**2`, `x * y`, and `y**2`. Each weight must be a positive rational number, each term a
  polynomial in plain unknowns, and every square must have the claim's unit. The terms must add up exactly.
  This lets a program use a decomposition found elsewhere without trusting how it was found; `--proofs`
  checks the resulting standard proof again. [The optional search](#finding-a-sum-of-squares) can supply the squares.
- Bigger term by term. When a claim `x <= y` is refused, the search reads how the two sides were written
  and tries what Lean's `gcongr` does. A sum is larger if its parts are. A product is larger if its factors are
  and none is below zero, and so are powers and roots. A quotient is larger if its top is larger and its bottom is
  smaller and above zero. From `a >= 0`, `a <= b`, `c >= 0`, `c <= d`, `e >= 0` and `e <= f`, it shows
  `(a + c)**3 * (e + c)**3 <= (b + d)**3 * (f + d)**3`, which multiplying facts (below) does not reach. This
  comes last, and a refused claim pays for it with up to a minute. Each part is a claim of its own, shown by the
  same search and then given, as if it stood in `using=[...]`, so the written proof has no new rule.
  [ADR 31](../adr/0031-bigger-term-by-term.md) says why, and where it stops.
- Products of given facts. If all else fails, up to four given facts are multiplied, and each product is one
  more fact. Given `x >= y`, `(x - y)**3 >= 0`. Given `a >= b`, `c >= d`, `e >= f`,
  `(a - b) * (c - d) * (e - f) >= 0`. Five are not tried. `exp` and `log` of an unknown have
  [facts of their own](exp-log.md), and are names here.
- A case first. Before a long search, 400 cases are tried, and a claim that fails in one is refused with
  it. If no case drawn at random fits, some are read from what is given: a number between the two ends that it
  leaves a name, and a name worked out from what it is equal to. So `P2 * V2 == n * R * T` can be given beside
  `P1 * V1 == n * R * T`, and nobody has to name an `example`.

[ADR 26](../adr/0026-search-further-for-proofs.md) and [ADR 32](../adr/0032-multiply-the-given-facts.md) say why, and
[a benchmark](../research/proof-search/README.md) has the times.

### Finding a sum of squares

Install `totum[sos]` to ask a numerical solver to find squares for a polynomial claim. Save this as
`quartic.totum.py`:

```python
x, y = unknown("x"), unknown("y")


@theorem
def quartic_is_nonnegative():
    return show(x**4 + 2 * x**3 * y + 3 * x**2 * y**2 + 2 * x * y**3 + y**4 >= 0, sos=True)
```

```sh
totum --certified --proofs quartic.json quartic.totum.py
```

```text
quartic.totum.py: ok (1 theorems)
quartic.json: ok (1 theorems about every case, checked again)
```

The solver searches for a matrix whose quadratic form in monomials gives the polynomial.
Totum turns the matrix into a candidate with rational coefficients and checks that the weighted
squares add up exactly. The theorem is certified on replay. The proof file can be checked on a
machine with only the standard library.

The search is for nonnegative polynomials in plain unknowns. It uses monomials of at most half
the degree of the claim, or exactly half for a homogeneous polynomial, and considers at most 48
monomials before filtering by units. It may fail when the matrix has a zero eigenvalue or when
the rounded matrix cannot be made exact and nonnegative. Failure to find squares gives no verdict
about the claim's truth. Use `sos=[...]` when you already have exact squares. This search uses
no multipliers from `given`; the ordinary search still handles products of premises.

## The parts

Each of these has a page of its own:

- [What lasts](every-case/lasts.md): `lasts`, for a fact that stays true while things move, and `event`, for
  a sudden change such as a bounce.
- [What never runs out](every-case/never-runs-out.md): an amount that shrinks in proportion to itself stays above zero.
- [What happens in the end](every-case/in-the-end.md): `happens`, for a goal that comes true, `eventually`, for one whose distance to it counts down, and `settles`, for a
  formula that comes as near as you like to one number.
- [Joining theorems](every-case/joining.md): `joined` and `where`, which put theorems together and check that they fit.
- [Any number of steps](every-case/steps.md): `repeats`, which is induction.
- [What to trust](every-case-trust.md): what `totum --evidence` lists, what a second program checks, and what the
  words cannot do.
