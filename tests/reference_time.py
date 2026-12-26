"""CPU time as the reference machine would take it, so that a limit in seconds holds on any machine.

A test that a hostile file is refused, or a large formula read, before it holds the checker for long
gives a limit in seconds. What a check may do is held by its units of work (ADR 129), which are the
same everywhere, so the limit only has to stop a check that runs away. But the CPU time of one check
is three times as long on a busy CI runner as where the limits were measured. So the same arithmetic
is timed just before and just after, and the time is divided by how much slower that ran.

A machine that is faster than the reference counts as the reference: a limit is never made shorter.

`checked_alone.py` runs this file by its path, in a process that has nothing else of Totum. It
imports the standard library only.
"""

from collections.abc import Callable, Iterator
from contextlib import contextmanager
from fractions import Fraction
from time import process_time

REFERENCE = 0.023
"""The CPU seconds that `_arithmetic` takes on the reference machine, an AMD EPYC 9455 with CPython
3.14 and little else to do. Most limits were measured there, or on a laptop of about its speed."""

Clock = Callable[[], float]


def _arithmetic() -> int:
    """What the checker does most: products of polynomials, as dicts of fractions by monomial."""
    one = {((0, i), (1, 40 - i)): Fraction(2 * i + 1, i + 2) for i in range(40)}
    total: dict[tuple[tuple[int, int], ...], Fraction] = {}
    for a, p in one.items():
        for b, q in one.items():
            powers = dict(a)
            for atom, power in b:
                powers[atom] = powers.get(atom, 0) + power
            monomial = tuple(sorted(powers.items()))
            total[monomial] = total.get(monomial, Fraction(0)) + p * q
    return len(total)


def _time_of_arithmetic(clock: Clock) -> float:
    began = clock()
    for _ in range(10):
        _arithmetic()
    return clock() - began


class Timed:
    """How long something took: `seconds` on the reference machine, `here` on this one, and
    `slowness`, how many times slower this one is. They are set once it has ended."""

    seconds: float
    here: float
    slowness: float

    def __repr__(self) -> str:
        """The three numbers, for the message of a limit that is passed."""
        return (
            f"{self.seconds:.3f} s on the reference machine: {self.here:.3f} s here, "
            f"which is {self.slowness:.2f} times as slow"
        )


@contextmanager
def timed(clock: Clock = process_time) -> Iterator[Timed]:
    """Time what is inside, in CPU time, which other processes lengthen less than the time on a
    clock."""
    found = Timed()
    before = _time_of_arithmetic(clock)
    began = clock()
    yield found
    found.here = clock() - began
    after = _time_of_arithmetic(clock)
    found.slowness = max(1.0, (before + after) / 2 / REFERENCE)
    found.seconds = found.here / found.slowness


@contextmanager
def within_seconds(most: float, clock: Clock = process_time) -> Iterator[None]:
    """Refuse what is inside if it takes `most` seconds of the reference machine's CPU or more."""
    with timed(clock) as took:
        yield
    assert took.seconds < most, f"{took}; the limit is {most} s"
