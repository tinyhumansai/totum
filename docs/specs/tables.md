---
description: Read CSV data as columns with units, bounded measurements, and citations.
---

# Tables

`read_csv_table` reads a CSV file into columns. Each heading names its unit in square brackets;
write `[text]` for a label column and `[1]` for a dimensionless number. Numeric cells become
`Quantity` values. A number with an uncertainty in parentheses keeps its bound and the source
you gave the reader.

For example, `measurements.csv` can hold:

```csv
sample [text],mass [kg]
bead,1.20(3)
```

Read it beside the program that uses it:

```python
paper = source("bead-masses", "Masses measured for this example", year=2026)
measurements = read_csv_table("measurements.csv", paper)
print(measurements["mass"].cells[0].show("kg"))
```

The output is:

```text
1.2 ± 0.091 kg
```

The uncertainty in brackets is a standard uncertainty. `measured` bounds the true value by three
times that amount, so `1.20(3)` has an error of `0.09 kg`; the printed bound rounds out to `0.091 kg`.
Exact cells such as `2` stay exact.
Empty cells are `None`; a nonempty cell that cannot be read raises `ChemError` with the file and
row. A heading without a unit, a duplicate heading, a row of the wrong length, or an unknown unit
is refused. Text columns keep their contents as strings and have no numerical unit.

Pass a registered source key or `Source` for every measured column, or a mapping when columns come from different sources:
`read_csv_table("data.csv", {"mass": ame, "half_life": nubase})`. Exact values do not claim a
measurement source. `Table.sources` lists the registered sources that actually contributed to
its measured cells.

The library's nuclide data is the first large table read this way. It keeps AME2020 masses separate
from NUBASE2020 half-lives, cites their 2021 editions separately, and preserves unknown values as
empty cells. The original isotope records still decide which properties are known and how each
decay mode is represented.
In three fresh Python 3.14 processes, checking `src/lib/nuclei/nuclides.totum.py` and its imports
took about 0.19 seconds with the inline data and 0.75 seconds with typed CSV cells on the development
machine. Both checks ran the same seven theorems.

## NIST energy levels

Download CSV from the [NIST ASD Levels form](https://physics.nist.gov/cgi-bin/ASD/levels_form.html)
with configuration, term, J, level in cm⁻¹, and uncertainty enabled. Register the database release
as a source and pass its key to `read_nist_levels(path, source)`. The table keeps the original
configuration, term and J labels as text and separates the level from its reported standard
uncertainty. Every level has its source and row identity. A reported zero uncertainty, such as
the ground-state zero, gives a sourced exact value.

With `allow_rounding=True`, a blank uncertainty leaves the uncertainty cell empty and bounds
only the rounding of the displayed level by half its last digit. The experimental uncertainty
in such a row is unknown. The reader accepts unqualified fixed-point decimals and reports the
row of a qualified or unreadable level.

## Fitting a formula

`@fit(using=...)` records the exact table cells that selected an already fitted formula. The fitting
calculation is supplied by the program; `fit` does not choose coefficients. Pass the whole table to
record every numeric cell, or pass only the cells used:

```python
@fit(using=(measurements["mass"].cells[0],))
def fitted_mass():
    """The fitted mass of the bead."""
    return quantity("1.2 kg")


print(fitted_mass().show("kg"))
```

It prints:

```text
1.2 kg
```

A theorem cannot compare a prediction from this formula with any cell used to fit it. Table cells
have identities separate from their citations, so another row from the same source is valid test
data. Arithmetic on a cell keeps its identity, and comparing against a transformed copy is refused
too. Use `read_csv_table` for fitted data; a citation by itself does not identify which data points
were used.
