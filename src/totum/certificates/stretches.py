"""The rule `lasts_for`: a motion that goes on for a time, and where it is at the end of it.

A `lasts` with a clock shows that, while the clock is at most h, the state stays in a closed and
bounded box where the rates have a value and change smoothly. Then the motion cannot end before
the clock is h, and the claims that hold up to then hold at that moment too. Each fact that the
proof of smoothness is looked through for, for each root and log of a rate, is charged before it
is (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from dataclasses import replace

from .atoms import Atom, _atoms_in
from .core import Claim, Json, Polynomial, _ask
from .formulas import _has_a_value, _reachable
from .polynomials import _add, _ask_unknowns, _atom, _polynomial
from .rules_cases import _check_fixed
from .rules_motion import _check_lasts
from .statements import Statement
from .steps import Run
from .witnesses import _allow, _run, _shows
from .work import _TERM, _spend

_SMOOTH_HERE = ("unknown", "pi", "sin", "cos", "root", "inverse", "exp", "log")
"""The kinds of atom that a rate here may be made of. Each is smooth wherever it has a value,
but a root and a log only where what they are of is above zero, and one over something only
where that is not zero."""


_NO_VALUE = (
    "a rate may have no value where the motion may be: in the box, where each claim of what lasts "
    "that is a polynomial is not below 0"
)
"""Why `smooth` of a `lasts_for` does not do. The prover says so too."""


def _plain(s: Statement, of: Polynomial) -> bool:
    """Whether a formula is made of fixed unknowns and numbers alone."""
    return all(s.atoms[atom].kind == "unknown" and atom in s.fixed for atom in _atoms_in(of))


def _is_closed_here(atoms: Sequence[Atom], of: Polynomial) -> bool:
    """Whether a claim that `of >= 0` holds on a closed set of states, and gives no value.

    It is so of a polynomial in unknowns alone. The set is closed, as a polynomial has a value
    everywhere and has no jump: `1/x - 1 >= 0` holds for 0 < x <= 1, which is not closed. And a
    proof that takes a claim whole gives each atom of it a value (`Run._given`), which an unknown
    has already, and one over something need not. Pi, whole numbers and what is made of others are
    left out, though some would do. An unknown is made of no other atom, so no more than the atoms
    of the claim itself is looked at. The prover's `lasts_for` takes no other claim (ADR 134).
    """
    return all(atoms[atom].kind == "unknown" for atom in _atoms_in(of))


def _check_lasts_for(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """From a start at which the clock is 0, the motion goes on until the clock is h, at least.

    The statement has a clock: an unknown with the rate 1, in no other rate, that `start` says is
    0. Beside that, `start` holds claims with `>` and `>=`, which are those of a `lasts` that is
    checked here, with `h - clock >= 0` as all that it takes for true at every moment. Its `always`
    has them, and a box: for each other unknown that moves, that it is between two formulas of
    the fixed unknowns. Six things are checked:

    1. `h > 0`, from `given`.
    2. The `lasts`, from its proofs in `invariant` and `values`.
    2a. `inside`: each face of the box, from `given`, the claims of `start`, and the clock at 0,
       with no step that leans on the motion. So each state that meets `start` is in the box.
    3. `smooth`: from `given`, the box, the clock between 0 and h, and each claim of what lasts
       that is a polynomial in unknowns, read with `>=` (`_is_closed_here`), each atom of the rates
       has a value; what a root or a log in them is of is above zero; and one over something in them
       is one over what is not zero. No step may lean on the motion for it.
    4. Each claim of `goal`, from `given`, the claims of the `lasts`, and the clock at h.
    5. Each unknown in the rates that does not move is fixed, so that they do not change in time.

    **Why that is enough.** Take a state that meets `start`. By 2a it is in the box, where by 3
    the rates are smooth, so a motion from it begins (Picard and Lindelof). Without 2a, the
    `lasts` could show the faces from `moving` alone, the claim that the rates have a value,
    for rates that have none anywhere, and the words would say that a motion goes on where none
    begins. Take a motion from such a state, and say that it ends at
    a time T at which the clock is at most h. The clock is the time since the start, as it begins
    at 0 and has the rate 1. Up to T the clock is below h, so the `lasts` holds of the motion, and
    the state is in the box, with the clock between 0 and h, and each claim of what lasts holds.
    Take the part K of the box where each such claim that is a polynomial P has P >= 0. A claim
    `P > 0` is read so too, as its own set need not be closed, and the state is in K all the same.
    K is closed, as each P has no jump, and bounded, as the box is; and the start is in it. By
    3 the rates have a value at each of its points and are continuously differentiable on an open
    set around K: each atom is smooth where it has a value, and what a root, a log, or one over
    something is of is above zero, or not zero, on the set, so near it too, as it is continuous
    and the set is closed and bounded. A motion of rates like that which ends at a finite time
    leaves every closed and bounded set of that open set (the continuation theorem). So it does
    not end before the clock is past h. At every moment up to that one, the clock is at most h,
    so the claims of the `lasts` hold; at the moment the clock is h they give `goal`.

    This is the argument of `_check_settles_at`, for a stretch of time and a box that a `lasts`
    with the clock shows. So `sure` is set: the moment of `goal` comes. No claim at every moment
    is taken for true, as one could stop being true first and end the motion there.
    """
    n = len(s.atoms)
    _ask(bool(s.rates), "what lasts for a time is about a motion")
    _ask(not s.throughout, "what lasts for a time takes nothing for true at every moment")
    _ask(not s.always and bool(s.goal), "what lasts for a time says what is so at its end")
    clock = data["clock"]
    _ask_unknowns(s.atoms, [clock])
    _ask(clock in s.rates, "the clock has a rate")
    rate = s.rates[clock]
    # The number 1 itself, and not what is 1 only where it has a value.
    _ask(set(rate) == {()} and rate[()] == 1, "a clock has the rate 1")
    others = [rate for atom, rate in s.rates.items() if atom != clock]
    _ask(clock not in _reachable(s.atoms, *others), "a clock is in no other rate")
    h = _polynomial(data["until"], n)
    _ask(bool(h) and _plain(s, h), "how long it lasts is made of fixed unknowns")
    _ask(bool(s.start) and s.start[0] == ("==", _atom(clock)), "the clock is 0 at the start")
    lasting = s.start[1:]
    _ask(bool(lasting), "say what lasts, beside the clock")
    _ask(all(kind in (">", ">=") for kind, _ in lasting), "only > and >= can last")
    box = data["box"]
    _ask(isinstance(box, list), "a box is a list of each unknown and its two ends")
    ends: dict[int, tuple[Polynomial, Polynomial]] = {}
    for entry in box:
        _ask(isinstance(entry, list) and len(entry) == 3, "a box gives an unknown and its two ends")
        atom, low, high = entry[0], _polynomial(entry[1], n), _polynomial(entry[2], n)
        _ask_unknowns(s.atoms, [atom])
        _ask(atom not in ends, "a box bounds an unknown twice")
        _ask(_plain(s, low) and _plain(s, high), "the ends of a box are made of fixed unknowns")
        ends[atom] = low, high
    _ask(
        ends.keys() == s.rates.keys() - {clock},
        "a box bounds each unknown that moves, but the clock",
    )
    faces: list[Claim] = [
        face
        for atom, (low, high) in ends.items()
        for face in ((">=", _add(_atom(atom), low, -1)), (">=", _add(high, _atom(atom), -1)))
    ]
    left: Claim = (">=", _add(h, _atom(clock), -1))
    since: Claim = (">=", _atom(clock))
    # 1. It lasts for a time.
    run = _run(s, data["long"], before)
    _allow(run, s.given)
    _shows(run, ">", h)
    # 2. The `lasts` that keeps it in the box while the clock is at most h.
    invariant = replace(
        s,
        rule="lasts",
        start=list(lasting),
        always=[*lasting, *faces],
        throughout=[left],
        goal=[],
        events=[],
        bounds=set(),
    )
    proofs: dict[str, Json] = {"proofs": data["invariant"]}
    if "values" in data:
        proofs["values"] = data["values"]
    _check_lasts(invariant, proofs, before)
    s.bounds |= invariant.bounds
    # 2a. Each state that meets `start` is in the box. Nothing moves in this proof.
    inside = data["inside"]
    _ask(
        isinstance(inside, list) and len(inside) == len(faces), "each face of the box needs a proof"
    )
    begins = [*s.given, *s.start]
    for (kind, face), steps in zip(faces, inside, strict=True):
        _ask(isinstance(steps, list), "a proof is a list of steps")
        _ask(
            all(not (isinstance(step, list) and step[:1] == ["moving"]) for step in steps),
            "nothing moves here",
        )
        run = Run(s.atoms, before, set())
        run.go(steps)
        s.bounds |= run.bounds
        _allow(run, begins)
        _shows(run, kind, face)
    # 3. The rates are smooth on the box. Nothing moves in this proof, so it may not lean on that.
    steps = data["smooth"]
    _ask(isinstance(steps, list), "a proof is a list of steps")
    _ask(
        all(not (isinstance(step, list) and step[:1] == ["moving"]) for step in steps),
        "nothing moves here",
    )
    smooth = Run(s.atoms, before, set())
    smooth.go(steps)
    s.bounds |= smooth.bounds
    closed: list[Claim] = [(">=", of) for _, of in lasting if _is_closed_here(s.atoms, of)]
    _allow(smooth, [*s.given, *faces, since, left, *closed])
    found = _reachable(s.atoms, *s.rates.values())
    _ask(
        all(s.atoms[atom].kind in _SMOOTH_HERE for atom in found),
        "a rate here is made of unknowns, roots, one over, e, logs, and waves only",
    )
    _ask(
        all(atom in smooth.exist or _has_a_value(s.atoms, atom, s.values) for atom in found),
        _NO_VALUE,
    )
    for atom in sorted(found):
        if s.atoms[atom].kind in ("root", "log"):
            of = s.atoms[atom].of
            _spend(_TERM * len(smooth.facts))
            _ask(
                any(kind == ">" and smooth.same(shown, of) for kind, shown in smooth.facts),
                "a root or a log in a rate is of what is above zero in the box",
            )
    # 4. At the end of the time.
    at_end: Claim = ("==", _add(_atom(clock), h, -1))
    _ask(len(data["proofs"]) == len(s.goal), "each claim needs a proof")
    for (kind, goal), proof in zip(s.goal, data["proofs"], strict=True):
        one = _run(s, proof, before)
        _allow(one, [*s.given, *lasting, *faces, at_end])
        _shows(one, kind, goal)
    _check_fixed(
        s,
        h,
        *s.rates.values(),
        *(of for _, of in lasting),
        *(of for pair in ends.values() for of in pair),
    )
    s.stretch = clock, h
    s.sure = True
