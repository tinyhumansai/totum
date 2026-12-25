---
description: How to write a claim with assert, and the seven things a passing claim can rest on.
---

# Claims

A claim is a statement that the checker tests. This page is for your first checks: it shows the plainest kind, an
`assert`, and then lists what a claim that passes can rest on. It is part of [the language reference](../language.md).

## Unit tests

Write a plain `assert` for each thing that should be true. There is nothing to import or set up:

```python totum
phases = use("phases")

# Water is two hydrogens bonded to one oxygen, and weighs 18.015 u.
assert water == H - O - H
assert mass(water) == exact("18.015")

# What each is in a room. The second is false, and says why after the comma.
assert phases.state(water) == phases.liquid
assert phases.state(oxygen) == phases.liquid, "oxygen is a gas in a room"
```

Run the file with `totum`. Every false line is reported, not only the first, with the reason
after the comma if you gave one:

```text
water.totum.py:9: error: this is false: phases.state(oxygen) == phases.liquid (oxygen is a gas in a room)
```

Use `@theorem` instead when a claim needs a name or takes several steps.

A theorem that speaks of unknowns has to show something about them. `return x is not y` is true of two Python
objects, and says nothing of two numbers, so it is refused with "theorem 'it' speaks of unknowns, or of a word
that proves, but shows nothing: no claim about unknowns was shown on any way through it. Show one, as in `return
show(x != y)`, or say it with numbers". So is `return all(show(q > 5) for q in [])`. A theorem of numbers alone,
and one that shows something on at least one path, is as before. See
[ADR 67](../../adr/0067-a-theorem-has-to-show-what-it-speaks-of.md).

An `assert` outside a function must be `True` or `False`, like a theorem. Python alone would
also accept `assert mass(water)`, because a number counts as true, but Totum does not.
[`examples/common_molecules.totum.py`](https://github.com/tinyhumansai/totum/blob/main/examples/common_molecules.totum.py)
is a longer example.


## Claims about indexed families

[`indexed`](../series.md#indexed-families-sums-and-products) proves comparisons of sums and
products for every nonnegative integer length. It uses an empty-prefix proof and a step proof
for arbitrary family values. A proof file records and checks the folds as part of that induction.

## Existential claims and refutations

Use `there_is` to exhibit values that meet a comparison. This chooses a larger number for every `x`:

```python totum
x, y = unknown("x"), unknown("y")


@theorem
def every_number_has_a_larger_one():
    return there_is(y > x, witness=[(y, x + 1)])
```

Each pair binds one unknown to an exact constant or polynomial in the remaining unknowns.
Givens involving a bound unknown, its declared bounds, and the claimed comparison must all hold
after substitution. The proof may assume the other givens and the domains of the remaining
unknowns. A theorem example for a witness term supplies the remaining unknowns. For example, under `given(x > 0, y > x)`, a witness for `y` must meet `y > x` for every
`x > 0`. The certificate checker performs the substitutions and checks the resulting proofs.

With no `witness`, `there_is` searches for a single exact rational point. To refute a theorem
with one numerical claim, give an exact point such as `refutes(theorem, witness=[(x, 1 / 2)])`
or let `refutes(theorem)` search. The point must meet all the theorem's givens and declared
bounds and make its comparison false. The theorem may be a goal recorded with `stated`.

See [the limits on witness terms and point search](limits.md#existential-claims).

## Numbers the same for all

`same_for_all` says that there are numbers, each made of the unknowns of its list alone, with which a claim is so.
Here one bound holds for every start of a spring, with a number C that is made of k alone:

```python totum
x, v, x0, v0 = unknown("x"), unknown("v"), unknown("x0"), unknown("v0")
k, C = unknown("k", above=0), unknown("C")
spring = [(x, v), (v, -k * x)]


@theorem
def it_keeps_its_energy():
    return lasts(spring, always=[], never_falls=[k * x0**2 + v0**2 - k * x**2 - v**2 >= 0])


@theorem
def one_bound_for_every_start():
    return same_for_all(
        [(C, 1 + 1 / k)],
        of=[k],
        show=lambda: joined(
            [it_keeps_its_energy],
            spring,
            start=[x == x0, v == v0],
            always=[C * (x0**2 + v0**2) - x**2 >= 0],
        ),
    )
```

With `--proofs`, the second checker prints:

```text
k never changes
given: k > 0
there is a number C, made of k alone, with which all that follows is so
x changes at the rate v
v changes at the rate -x * k
x0, v0 never change
at first: x - x0 == 0 and v - v0 == 0
so, from then on: -x**2 + x0**2 * C + v0**2 * C >= 0
```

`numbers` pairs each number with its formula, and `of` is one list for all of them, or a pair of each number with
its own list, as `of=[(delta, [eps, T]), (zeta, [eps, eta])]`. `show` is a function that says one claim, with
`show`, `lasts`, `happens`, `hits`, `eventually`, `settles`, `joined`, `tells`, or `goes`. It runs with each number given as
its formula. The formula is in the file of proofs and not in the words, so a proof with C = 2 + 1/k prints the same
text. Inside `stated`, `numbers` are the numbers alone, as `[C]`, and the stated goal prints that text too.

- What is given of the lists alone, as `k > 0`, is printed first, and a formula has to have a value wherever it
  holds.
- What is given of the numbers and nothing outside their lists, as `delta > 0`, and the bound of a number, is
  claimed: it is printed with the numbers, and shown with the formulas put in. Any other given is printed after them.
- What is taken for true at every moment or at first, and names a number, has to name something that moves, and so
  does the comparison of `first` in `joined`.
- A `with everywhere(...)` block may stand around it, for every field that meets its premises: "there is a number C,
  made of k alone, with which all that follows is so: field F ..., at every point y: eps**2 - F(y)**2 >= 0, ...".
  Its premises are in the statement inside and are checked with their example, from what is given but the formulas.
  None names a number. The epsilon-delta form is said through one more fixed number d: `F(y)**2 <= d` at every
  point, with `delta - d >= 0` given ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)).
- No other theorem can build on it yet: `using`, `where`, `joined`, `goes_by`, `refutes`, and laws refuse it.

See [the limits](limits.md#numbers-the-same-for-all) and [ADR 110](../../adr/0110-numbers-the-same-for-all.md).

## Fields in motions

A [field](../language.md#fields-of-unknown-shape) may be in the rates and claims of `lasts`, `happens`, `hits`, `eventually`, `joined`,
`tells`, and `goes`. The claim is then about every motion, for every field of the declaration. Here the energy
is kept in a potential `V` of any shape:

```python totum
@theorem
def the_energy_in_any_potential_is_kept():
    x, v, E, q = unknown("x"), unknown("v"), unknown("E"), unknown("q")
    V = field("V", "1", of=[q], order=2)
    falls = [(x, v), (v, -partial(V(x), x))]
    return lasts(falls, [], never_falls=[E - v**2 / 2 - V(x) >= 0])
```

The proof says "field V of (q) through order 2, defined at every point". A field in a rate needs
one order more than its derivatives there, so that there is one motion from each start: `V'` in a
rate needs order 2. See [ADR 112](../../adr/0112-fields-in-motions.md).

## What holds at every point

`with everywhere(claims, at=[y], where=[...], example=[(F, polynomial)]):` takes for true that
the claims hold at every point `y` at which `where` holds, for the fields of the motion claims in
the block. A decay with any push `F` that is never more than `eps` stays below `2 eps`:

```python totum
@theorem
def a_decay_with_any_small_push_stays_small():
    x, y, eps = unknown("x"), unknown("y"), unknown("eps")
    F = field("F", "1", of=[y], order=1)
    with given(eps > 0):
        with everywhere([F(y) ** 2 <= eps**2], at=[y], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * eps**2 - x**2 > 0])
```

Each claim is a polynomial in unknowns, whole numbers and fields, and may have whole powers of fixed
numbers, as `p ** (2 * N)` for `integer("N")` inside `given(p > 0)`, which prints as
`exp(2 * N * log(p))` ([ADR 123](../../adr/0123-whole-numbers-in-premises.md)); its proof shows that
each has a value wherever it holds. The points are unknowns with no bound that the
motion claim does not speak of; the other unknowns are fixed. The example gives each field a
polynomial with which every claim holds, as `given` needs an example, so that the premise can be
met. A proof uses a claim at the arguments of each application of the same field, such as `F(x)`.
An equation where `where` is `>` or `!=` only is also used differentiated, so `H(a, b) ==
K(P(a, b))` gives the slopes of `H` from those of `K` and `P`. A theorem that builds on one takes
its premises too. See [ADR 113](../../adr/0113-what-holds-at-every-point.md) and
[ADR 114](../../adr/0114-differentiate-an-identity-on-an-open-set.md).

## Fields that are known to exist

`same_for_all` may choose a field too, paired with its witness: a polynomial in the field's coordinates and its
list. Inside `show`, `claimed_everywhere(claims, at=[...], where=[...], show=...)` says what is claimed of it at
every point. Here there is a function U, made of k alone, with U' = k y + 4 y^3 on the band |y| < 1, with which the
energy never falls while the motion stays there:

```python totum
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def an_energy_is_kept_on_the_band():
    with given(k > 0):
        return same_for_all(
            [(U, k * q**2 / 2 + q**4)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y - 4 * y**3 == 0],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts(
                    spring, [], throughout=[1 - x**2 > 0], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
```

With `--proofs`, the second checker prints:

```text
k never changes
given: k > 0
there is a field U of (q) through order 2, made of k alone besides (q), defined at every point, with which at every point y with -y**2 + 1 > 0: -k * y - 4 * y**3 + U(y) [jet q=1] == 0, and all that follows is so
x changes at the rate v
v changes at the rate -x * k - 4 * x**3
E never changes
at every moment: -x**2 + 1 > 0
at first: -(1/2) * v**2 + E - U(x) >= 0
so, from then on: -(1/2) * v**2 + E - U(x) >= 0
```

While `show` runs, the field is its witness at every point, so a proof inside may use that, and what is claimed.
The witness is in the file of proofs and not in the words, so another witness prints the same text, and inside
`stated` `numbers` takes the field alone, as `[U]`.

- The witness is a polynomial in the coordinates and the list, with no division, root, or other function but whole
  powers of exact numbers, so it is a field defined at every point.
- What is claimed names a field or a number that is chosen, and nothing but its own points, those numbers, and what
  their lists hold. It is shown with the witness put in, from what is given of the lists alone.
- A premise about another field is taken for true with `with everywhere(...)` around the word, with its example, and
  is printed after the "there is" line. A premise around the word may not name a chosen field or number. Such
  premises may stand around numbers alone too, with no field chosen
  ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)): "there is a number C, made of k alone, ...,
  and all that follows is so: field F ..., at every point y: eps**2 - F(y)**2 >= 0, ...".
- What is taken for true of the motion and names a chosen field names something that moves too.
- No other theorem can build on it yet. A theorem that the statement inside builds on may take a claimed premise,
  word for word at the same points.

A list may hold a whole number, and the witness may be made of it: its coefficients are polynomials in it, and it may
hold whole powers of exact numbers, as `2 ** -N`, which is a fraction for each N. For the mode N of a spring there is
a U, made of N alone, with U'(y) = N^2 y at every point:

```python totum
x, v, E, q, y = (unknown(n) for n in ("x", "v", "E", "q", "y"))
N = integer("N")
U = field("U", "1", of=[q], order=2)
mode = [(x, v), (v, -(N**2) * x)]


@theorem
def each_mode_keeps_an_energy():
    return same_for_all(
        [(U, N**2 * q**2 / 2)],
        of=[N],
        show=lambda: claimed_everywhere(
            [partial(U(y), y) - N**2 * y == 0],
            at=[y],
            show=lambda: lasts(mode, [], never_falls=[E - v**2 / 2 - U(x) >= 0]),
        ),
    )
```

With `--proofs`, the second checker prints:

```text
N is a whole number
N never changes
there is a field U of (q) through order 2, made of N alone besides (q), defined at every point, with which at every point y: -N**2 * y + U(y) [jet q=1] == 0, and all that follows is so
x changes at the rate v
v changes at the rate -x * N**2
E never changes
at first: -(1/2) * v**2 + E - U(x) >= 0
so, from then on: -(1/2) * v**2 + E - U(x) >= 0
```

A witness whose degree grows with N, as `q ** N`, or one built from the one for N - 1, is not a polynomial of one
shape for all N, and cannot be one; such a goal can still be stated, with the field alone in `numbers`. A power in a
witness is of an exact number above zero, to a power with whole coefficients in whole numbers of the list: not
`c ** N` for an unknown c, nor `2 ** (N / 2)`. A chosen number is a plain factor of what is claimed, and not inside
such a power. See [ADR 123](../../adr/0123-whole-numbers-in-premises.md).

See [the limits](limits.md#numbers-the-same-for-all) and [ADR 121](../../adr/0121-fields-known-to-exist.md).

## Names in the printed words

`let(name, formula)` gives a formula a name that the printed words use. It is the formula itself: every proof, and
the second checker, read it written out. Only the words print the name, with a line for it first:

```python totum
m, vx, vy, vz = unknown("m", above=0), unknown("vx"), unknown("vy"), unknown("vz")
v2 = let("v2", vx**2 + vy**2 + vz**2)
speed = let("speed", sqrt(v2))


@theorem
def the_energy_and_the_momentum_are_never_below_zero():
    return show(m * v2 / 2 >= 0) and show(m * speed >= 0)
```

With `--proofs`, the second checker prints:

```text
v2 stands for vx**2 + vy**2 + vz**2
given: m > 0
so: (1/2) * m * v2 >= 0

v2 stands for vx**2 + vy**2 + vz**2
speed stands for sqrt(v2)
given: m > 0
so: m * speed >= 0
```

- A name stands for its formula wherever it is printed, so a name of what moves moves with it, as the unknowns in
  it do. A statement about a motion says so above its names: "each name stands for its formula at each moment".
- A statement has the names of sums and products that it was built with, and names of one atom that the code of its
  theorem made before it, of its own atoms. So a root that a law of the library writes takes a name too, and a hint
  or another part adds no name of a sum or a product. A hint, a helper or an earlier part that names a root does
  name it in the statement's words.
- A name of one atom, such as a root, prints wherever that atom is. Any other name prints where the checker finds
  its formula, times something, in a formula, and that prints it shorter. It does that from the checked formula
  alone. Put each name's formula back, in brackets, and the words are those without names, but for the order of the
  terms. To compare two statements, compare them without names: `in_words(replace(statement, lets=()))`.
- Only names that the words use are printed, each with the names before it.

### The limits of names

[ADR 124](../../adr/0124-names-in-the-printed-words.md) says why each of these is so.

- A name stands for its formula wherever it is printed, so a name of what moves moves with it, as the unknowns do.
  A statement about a motion says so in a line above its names: "each name stands for its formula at each moment".
- A name is one word of ASCII letters, digits and `_`, that begins with a letter. It is no word of the name of an
  unknown, a field or a motion of the statement, no word of a formula, such as `sqrt` or `pi`, no word that the lines
  print, such as `so`, `given`, `n`, `each`, `stands` or `for`, or that the lines planned next will print, such as
  `comes`, `none` or `greatest`, and no `d` before the parameter of an integral. It stands for more than a number or
  one unknown, and two names stand for two formulas.
- A statement has at most 256 names. A formula is weighed in its terms and their factors, one for each term and
  one for each factor of it. The formula of each name weighs at most 20,000 while it is worked out, a name is a
  factor of one of its terms at most 64 times, and the formulas of all the names weigh 50,000 together. Printing
  the words with names may take two million in work, weighed the same way; a file that asks for more is refused.
  A power of an atom in a name's formula is at most 1,000, as in every formula.
- A name may not stand for a formula of what a part of the words binds inside it: the parameter of an integral, a
  number that an ending says there is or is said for each of, a number or field of `same_for_all`, the point of a
  premise, the root of `root_between`, a value of `there_is` with a witness, what a step has anew, what may be other
  for each n, a coordinate of a field, an unknown of a motion that defines numbers, the position or a family value
  of a sum over indices, or the clock of `emerges`. Write such a formula out where it is bound.
- A name of a sum or a product comes only from how the statement was built. A name of one atom, such as a root that
  a law writes, may come from the code of the theorem before it. So a hint, a helper run before the statement, or an
  earlier part that names a root of the statement adds that name to its words. In
  `show(let("r", sqrt(x**2 + y**2)) > 0) and show(sqrt(x**2 + y**2) + x**2 > 0)` the second part prints
  `x**2 + r`, and in the other order `x**2 + sqrt(x**2 + y**2)`. That changes what is shown, not what is said: to
  compare two statements, compare them without names.
- The rules whose words are made while they are checked, or from data of their own, take no name: `partials`,
  `handed_over`, and the network, gene, state, spectrum, Hopf and linear-program claims. A statement about a motion
  followed in boxes (`reaches`) prints without names, and so does a theorem in the words of a law.
- The checker puts each name in where it prints a formula shorter, one name at a time: it does not find the shortest
  form. It never hides the formula that was checked: `r * ir` is printed where the prover wrote a formula over its
  denominator `r`.
- Names hold the atom numbers of their file. A program that reads a statement and numbers its atoms again numbers
  the names too, or prints without them: `in_words(replace(statement, lets=()))`.

## Questions

A question is posed before anyone knows its answer. `whether(claim, ...)` asks whether a claim holds
in every case that meets what is given, and answers it on one side: `yes=True` shows the claim, as
`show` does, and `no=[(x, 1)]` gives an exact point that meets what is given and every declared bound,
at which the claim fails (`no=True` searches for one):

```python totum
x = unknown("x")


@theorem
def the_cubic_stays_above_zero():
    with given(x >= 1):
        return whether(x**3 - 3 * x + 3 >= 0, yes=True, using=[x - 1])


@theorem
def the_cubic_dips_below_zero():
    with given(x >= 1):
        return whether(x**3 - 3 * x + 1 >= 0, no=[(x, 1)])
```

The second checker prints the words of the question, which are the same whichever side is shown, and
then the side, in one more line:

```text
the_cubic_dips_below_zero
  given: x - 1 >= 0
  the question, whether in every case: -3 * x + x**3 + 1 >= 0
  answer: no, as it fails at the point x = 1, which meets all that is given
```

Inside `stated`, `whether(claim)` poses the question and answers nothing: it prints the same lines but
the last, so they can be pinned, and either answer taken later. The second checker forms the other
side of the claim itself, and takes only a proof of the claim, or a point at which it fails, as an
answer. A question is not a fact that another proof may use; use the theorem that shows its side.
It is about numbers, with one claim, and no unknown with a bound below or a range, so far
([ADR 118](../../adr/0118-either-side-of-a-question.md)). A question about how each motion from a set of starts goes
takes a function of `by` that says one `goes` ([questions about how a motion goes](../goes.md#questions-about-how-a-motion-goes)).

## What a result rests on

Not every claim that passes is equally strong. `totum` counts the claims that rest on more than the numbers
in the program:

```text
decay.totum.py: ok (2 laws, 12 theorems; resting 12 on measurements, 1 on agreement)
```

- On measurements: the claim looked at a number that came from `measured`, however far
  back. It holds only if that number is within its bound.
- On agreement: `agrees` found two inexact numbers consistent, which does not show that they
  are equal.
- On reductions: a formula stood in for raw physics that it was compared with in a few cases.
- On steps in time: it looked at a [world](laws.md#worlds) that had moved, whose error has no bound.
- On the trig circle: it used a sine or cosine of a symbolic angle, which rests on [the exact wave rule](../../adr/0034-exact-waves-at-a-symbolic-angle.md).
- On sorry: a step of it, or of a theorem that it uses, is [still missing](../sorry.md).
- On assumptions: a proof [for every case](../every-case.md) took something as given.

A claim can rest on several. `totum --evidence FILE...` says which rest on what, and lists the paths of a claim that
[took cases](../cases.md). It cannot know where a number came from if the program writes it with `exact` or `quantity`, or
takes the `.value` of a measured quantity outside a theorem, so use `measured` for what was measured.
