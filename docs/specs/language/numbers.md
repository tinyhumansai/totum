---
description: Quantities with units, error bounds on inexact numbers, and exact amplitudes made of turns.
---

# Numbers

This page is for anyone who works with measured or computed numbers. It covers numbers with units, numbers with a
bound on their error, and exact complex numbers, and says when a comparison is an answer and when it is an error.
It is part of [the language reference](../language.md).

```python totum
energy = quantity("2 kJ/mol")
ruler = source("bench-ruler", "Illustrative bench ruler calibration")
radius = measured("1.000(1) m", ruler.key)

assert energy.to("J/mol") == 2000
assert agrees(radius, quantity("1 m"))
```

## Quantities

A quantity keeps its unit through arithmetic. Adding or comparing different kinds, such as metres and
seconds, is an error. `energy.to("kJ/mol")` gives the plain number, and `energy.show("kJ/mol")` prints it.

Units are SI, plus `g`, `L`, `bar`, `atm`, `cal`, `eV`, `min`, `h`, `day`, `yr` (365.25 days),
`au`, and `ly`, with SI prefixes from `q` to `Q`. The ohm is written `ohm`, molar
concentration can use `M`, and an ångström is `Å`. Write one unit after each `/`, as in
`J/mol/K`, or use powers as in `J mol^-1 K^-1`.
The radian `rad` and steradian `sr` have the dimensions of a plain number.

Some units have named quantity kinds in addition to dimensions. `Hz` is frequency and `Bq` is activity;
`J` is energy, while `N m` can be energy or torque. Those named kinds cannot be combined or converted into
one another by dimensions alone. For example, `quantity("1 Hz") + quantity("1 Bq")` is an error. Use
`quantity("1 N m", kind="torque")` to create torque, and `q.as_kind("activity")` or `q.as_kind("torque")`
for an explicit change of interpretation. `.as_kind(...)` does not change a number or rescale it. An
expression whose unit does not name a kind remains dimension-only; such a quantity keeps its existing
dimension-based behavior, including combining with a named quantity (the result keeps the named kind). To
convert a named quantity to an ambiguous unit expression, pass its interpretation as `kind=`, as in
`quantity("1 J").to("N m", kind="energy")`.

A dalton (`Da`) converts to kilograms with a measured scale. Totum uses
1.66053906892 × 10⁻²⁷ kg with a bound of three times the quoted standard uncertainty,
5.2 × 10⁻³⁷ kg. Quantities such as `quantity("1 kDa")` carry this source and bound into
their arithmetic. [2022 CODATA values](https://physics.nist.gov/cuu/pdf/all.pdf#page=6)

## Size of exact results

Python stores a fraction as a reduced numerator and denominator. A fraction close to one can
still take a great deal of space if both parts are large.

For example, `quantity("0.5") ** 2_000_000` is refused because its denominator needs
2,000,001 bits. The [limits example](limits.md#limits) shows the diagnostic.

Totum allows up to 2,000,000 bits per integer, numerator, or denominator when it evaluates
exact `/` and `**` in a program, creates an exact `Quantity`, or converts one with `.to(...)`.
The limit applies to the reduced result, so factors that cancel in one step can keep it small.
Every accepted result is exact. For a calculation that only needs a bound, you can choose
bounded arithmetic, for example `exp(y * log(x))` for a positive base and a suitable exponent.
The size check covers these operations. Ordinary Python arithmetic, parsing with `exact`,
symbolic proof arithmetic, and the endpoints of inexact quantities have their own behavior.

## Error bounds

Most quantities are exact. Measured numbers, roots, and waves are not, so each carries a
bound on its error: the true value is never further away than that. Arithmetic widens the
bound as needed, and printing shows it, as in `1.414213562 ± 3.8e-10`.

- `<`, `>`, and `==` answer only when the bounds settle the question. If they overlap, the comparison is an
  error, and never a guess.
- `agrees(x, y)` asks whether the bounds overlap. This is weaker than equality, so
  `agrees(sqrt(2) ** 2, 2)` is true, and `sqrt(2) ** 2 == 2` is an error.
- A large error would make `agrees` easy to pass. So if the bounds overlap, but the two errors
  add up to over a tenth of the larger value, it is an error. If that is close enough, say how
  much you accept: `agrees(x, y, within=quantity("3 m"))`. There is no such limit when comparing
  with an exact zero, where nothing says how small is small, so `within` matters most there.
- To check that two numbers are close, compare the gap:
  `abs(x - y) < quantity("0.1 pm")`.
- In `measured`, the digits in brackets are the standard uncertainty in the last digits. The
  bound is three times that. This is an assumption, not a guarantee: results hold if the true
  value is no further off, and measurements of the same thing have disagreed by more.

- If only rounding leaves a question open, work with more digits, inside
  `with digits(100):`.
- Bounds still assume the worst, but a `Quantity` remembers bounded causes that it shares with
  later calculations. Reusing `x` in `x - x` cancels those causes exactly. Separate quantities
  are independent even when their centers and errors match. Linear operations preserve shared
  causes; nonlinear products add a fresh bounded remainder for their cross terms. This is a
  deterministic bound, not a probability distribution or standard deviation.
- A quantity prints ten digits, and an error prints two, rounded up, with the digits left out
  added to it. This is done on the exact fraction, not on a float, so `exp(-1000)` prints
  `5.075958898e-435 ± 4.6e-445` and not `0 ± 0`, and `10**400` as a quantity prints `1e+400`.
- A bound is not a spread. The mean of ten readings of `1.000(1) m` is still bounded by 3 mm, as all
  ten may be off alike. If their errors are independent, the mean is usually off by only 0.3 mm.
  The library program `errors` works with spreads, offsets that readings share, and errors that
  cancel, and its `bound(value, spread)` turns a spread into a quantity.

## Sources and conditions

`measured(text, source_key)` accepts a registered key or its `Source` value.
Call `source(key, title, edition=..., year=..., doi=...)` to register a publication.
Use `url=` for a web address in place of a DOI. `source(key)` retrieves the registered entry.
Unknown keys raise an error. The library's shared catalogue is available after `use("sources")`.
The key `nist-codata-2022` is built in because daltons use that conversion.

A program can use its own declarations and those of programs loaded with `use`.
Two declarations for the same key must agree on all fields. Give distinct cited editions
their own keys. The registry is also available when `@main` runs.

Use `temperature=quantity("298.15 K")` and `ph=exact("7.5")` for exact reported conditions.
Use `organism=` for the reported organism and `sample=` for a specimen or catalogue identifier.
Supply the fields reported by the reference. These annotations travel through quantity arithmetic
and appear with the citations in theorem evidence. Use `measured_unknown(name, reading)` to
carry a reading and its citation into a symbolic proof. Symbolic coefficients and bounds reduced
to plain fractions before a claim runs lose their citations.

## Exact amplitudes

Quantum states are full of roots, which have a bound on their error, so `probability == 1 / 2` would
never be settled. Make such numbers from turns instead, and nothing is rounded:

```python
root_2 = turn(1 / 8) + turn(-1 / 8)
left = turn(0) / root_2  # passes through a half-silvered mirror
right = turn(1 / 4) / root_2  # is reflected, a quarter turn behind

assert root_2 * root_2 == 2
assert left.probability == 1 / 2
assert left * left + right * right == 0
```

- `turn(share)` is the point of a circle of size one at that share of the way around, so
  `turn(1 / 2)` is -1. The share is an exact number, and not an angle.
- Adding, multiplying, and dividing them, also with whole numbers and fractions, stays exact. Equality and the
  order of real ones are facts, not guesses.
- With a unit, a measured number, or anything that has an error, the result is a quantity or an
  amplitude with a bound, as everywhere else.
- `matrices.root(x)` is the exact square root of a fraction. `sqrt(x)` still has a bound.
- `phase(angle)` takes radians, and has a bound because pi does.
- `.re`, `.im`, `.conjugate`, and `.probability` work for these, for an `amplitude`, and for a quantity.
- `sin(angle("u"))` and `cos(angle("u"))` are exact, and change by the chain rule; for an
  `integer("k")`, `2 * pi_angle * k` is a whole turn, with sine 0 and cosine 1. `pi_angle` is
  the exact pi. A product such as `pi * u` uses this exact angle if `u` is a formula. Numeric
  products such as `2 * pi` carry a bound. See [exact waves](../../adr/0034-exact-waves-at-a-symbolic-angle.md).
  A proof may use rational bounds on the exact pi, so `show(7 - 2 * pi_angle > 0)` holds. They are used
  only for a theorem or assert that is not shown without them. See [bounds on pi](../../adr/0135-bounds-on-the-exact-pi.md).
- A wave of a sum, of the opposite angle, or of a whole multiple is written with the waves of the
  angle itself: `sin(-u)` is `-sin(u)`, and `sin(2 * u)` is `2 * sin(u) * cos(u)`. A multiple
  past ten stays one wave, and a half angle is not related to the angle. See
  [waves of a multiple](../../adr/0057-a-wave-of-a-multiple-is-made-of-the-waves-of-the-angle.md).
- A printed one ends in `...`, to show that digits were left out: `1.414213562...`.
