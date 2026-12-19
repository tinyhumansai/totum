"""A limit comparison can choose a positive margin from the gap itself."""

import json
from textwrap import dedent

from totum import certificates
from totum.checker import check
from totum.witness import Book

PROGRAM = """
x, y = unknown("x"), unknown("y")
margin = unknown("margin", above=0)


@theorem(example=[x == 1, y == 1, margin == 1])
def every_positive_margin():
    with stated("x is at most y plus every positive margin"):
        with given(margin > 0):
            return show(x <= y + margin)


@theorem(example=[x == 1, y == 1])
def x_is_at_most_y():
    if x > y:
        half_gap = (x - y) / 2
        return show(x <= y, using=[every_positive_margin.where([(margin, half_gap)])])
    return show(x <= y)
"""


def test_margin_to_zero() -> None:
    """The certificate checker replays the substituted half-gap proof from its open premise."""
    result = check("from totum import *\n" + dedent(PROGRAM), "margin_to_zero.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all(book.add(one) for one in result.theorems)
    data = json.loads(json.dumps(book.data()))

    checked = certificates.check(data)

    assert checked.problems == []
    assert checked.theorems == []
    assert [name for name, _, _ in checked.resting] == ["every_positive_margin", "x_is_at_most_y"]
    assert checked.resting[1][1][-1] == ["so: -x + y >= 0"]
    assert all(
        opened[0] == "every_positive_margin" for _, _, rests in checked.resting for opened in rests
    )
