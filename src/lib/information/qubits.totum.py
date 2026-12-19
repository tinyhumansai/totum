"""Qubits: systems with two states, the gates that turn them, and circuits made of gates.

Anything with two states is a qubit, such as a spin that is up or down. A state of several is a
dictionary from each outcome, such as (0, 1), to its amplitude. It names only the outcomes that can
happen, so many qubits with few outcomes cost little. All gates here are exact, apart from those
that turn by an angle with an error.

    q = use("qubits")
    pair = q.run(q.start(2), q.hadamard(0), q.controlled_not(0, 1))
    q.chances(pair)  # {(0, 0): 1/2, (1, 1): 1/2}

Qubits are counted from 0, and the first one comes first in an outcome and in `together`.
Use `openqasm` to write a circuit of standard gates for an OpenQASM 3 toolchain.
"""

from itertools import product as _product

_counting = use("counting")
_m = use("matrices")
_spin = use("spin")
_superposition = use("superposition")

MOST = 4096
"""How many outcomes a state may have: those of 12 qubits. Each further qubit would double them."""


MOST_IN_MATRIX = 8
"""How many qubits a matrix may be about. It has 256 rows then, and takes about a second."""


def _must_fit(size):
    """Refuses a state with more outcomes than
    `MOST`, so that no run grows without bound.
    """
    if size > MOST:
        raise ChemError(f"this state has {size} outcomes, and at most {MOST} can be followed")


def basis(*bits):
    """The state in which each qubit surely has this value."""
    if not bits or not set(bits) <= {0, 1}:
        raise ChemError(f"a qubit is found as 0 or 1, so {bits} names no state")
    return {bits: turn(0)}


def start(count):
    """That many qubits, all 0."""
    if not isinstance(count, int) or isinstance(count, bool) or count < 1:
        raise ChemError(f"a state is about a whole number of qubits from 1 up, not {count}")
    return basis(*[0] * count)


def gate(name, matrix, *places):
    """A gate: what it does to the qubits at these places, as a matrix over their outcomes."""
    if not all(
        (isinstance(place, int) and not isinstance(place, bool)) and place >= 0 for place in places
    ):
        raise ChemError(
            f"gate '{name}' needs a whole number from 0 up for each qubit, not {places}"
        )
    size = 2 ** len(places)
    if matrix.shape != (size, size):
        raise ChemError(f"a gate on {len(places)} qubits needs a matrix of {size} rows")
    if len(set(places)) != len(places):
        raise ChemError(f"gate '{name}' uses one qubit twice: {places}")
    if not _m.unitary(matrix):
        raise ChemError(f"gate '{name}' would not keep the chances adding up to 1")
    return thing(name, matrix=matrix, places=places)


# The amplitudes 1 and 0, as exact turns: a gate's entries
# are made of these. The Hadamard matrix: each row and column
# is an even mixture, scaled by 1/sqrt(2) to stay unitary.
_one, _none = turn(0), turn(0) * 0
_H = _m.Matrix([[1, 1], [1, -1]]) * _m.root(1 / 2)


def hadamard(place):
    """Turns 0 and 1 into two even mixtures, which differ only in a sign, and back."""
    return gate("hadamard", _H, place)


def flip(place):
    """Swaps 0 and 1, as NOT does (the X gate)."""
    return gate("flip", _m.Matrix([[_none, _one], [_one, _none]]), place)


def phase_by(place, share):
    """Turns the phase of 1 by a share of a whole turn, and leaves 0 alone."""
    return gate(f"phase by {share}", _m.diagonal(_one, turn(share)), place)


def sign_flip(place):
    """Reverses the sign of 1 (the Z gate)."""
    return phase_by(place, 1 / 2)


def quarter(place):
    """Turns the phase of 1 by a quarter (the S gate)."""
    return phase_by(place, 1 / 4)


def eighth(place):
    """Turns the phase of 1 by an eighth. With the others it can come near any gate (T)."""
    return phase_by(place, 1 / 8)


def turned(place, share, around="y"):
    """Turns a qubit around an axis of its ball, by a share of a whole turn.

    Around y, a whole turn takes 0 past 1 and back, with its sign reversed, as for any spin.
    """
    if around not in ("x", "y", "z"):
        raise ChemError(f"a qubit turns around 'x', 'y', or 'z', not {around!r}")

    # A turn by an angle around an axis is cos(angle/2) times
    # the identity, minus i sin(angle/2) times the Pauli matrix
    # of that axis. `half` is the turn by half the angle, so its
    # parts are that cosine and that sine, and turn(1 / 4) is i.
    half = turn(share / 2)
    across = _m.pauli["xyz".index(around)] * (-half.im * turn(1 / 4))
    return gate(f"turned by {share} around {around}", _m.identity(2) * half.re + across, place)


def controlled(what, *controls):
    """The gate done only where all of these qubits are 1."""
    # The matrix is the identity everywhere except its last block,
    # where all the controls are 1. That block is the gate itself.
    inside = what.matrix.shape[0]
    size = inside * 2 ** len(controls)
    first = size - inside

    def entry(i, j):
        """The entry of the controlled matrix in row i and column j."""
        if i >= first and j >= first:
            return what.matrix.rows[i - first][j - first]
        return _one if i == j else _none

    matrix = _m.Matrix([entry(i, j) for j in range(size)] for i in range(size))
    return gate(f"controlled {what.name}", matrix, *controls, *what.places)


def controlled_not(control, target):
    """Flips the target where the control is 1. It is what entangles two qubits (CNOT)."""
    return controlled(flip(target), control)


def swap(first, second):
    """Trades two qubits."""
    # The outcomes 01 and 10 trade places; 00 and 11 stay where they are.
    rows = [[int(i == {0: 0, 1: 2, 2: 1, 3: 3}[j]) for j in range(4)] for i in range(4)]
    return gate("swap", _m.Matrix(rows) * _one, first, second)


def undone(*circuit):
    """The circuit that undoes this one: each gate reversed, from the last to the first."""
    return tuple(
        thing(f"undone {g.name}", matrix=g.matrix.dagger, places=g.places)
        for g in reversed(circuit)
    )


# Match the unitary itself, including its phase. A gate's name is only a label.
_qasm_gates = (
    ("h", hadamard(0)),
    ("x", flip(0)),
    ("z", sign_flip(0)),
    ("s", quarter(0)),
    ("t", eighth(0)),
    ("sdg", undone(quarter(0))[0]),
    ("tdg", undone(eighth(0))[0]),
    ("cx", controlled_not(0, 1)),
    ("swap", swap(0, 1)),
    ("ccx", controlled(flip(2), 0, 1)),
)


def _same_gate_entry(expected, entry):
    """Compare exactly after ruling out different exact values without combining their turns."""
    if isinstance(entry, Algebraic):
        fraction = entry.fraction
        if fraction is not None:
            entry = fraction
        elif hash(expected) != hash(entry):
            return False
    return expected.agrees(entry) is True


def openqasm(number, *circuit, measure=False):
    """Write an OpenQASM 3.0 program with `number` qubits, all set to 0 first.

    The supported matrices are H, X, Z, S, T, the inverses of S and T, CNOT, SWAP, and
    Toffoli, as defined in the OpenQASM standard gate library (`stdgates.inc`). A gate
    must match one exactly, including its phase. Give a circuit built from these gates
    when a custom matrix or a rotation lies outside this set.

    With `measure=True`, the program ends by measuring qubit `q[i]` into bit `c[i]`.
    The result is source text for a toolchain, with no hardware mapping or compilation.
    """
    if not isinstance(number, int) or isinstance(number, bool) or number < 1:
        raise ChemError(f"a circuit needs a whole number of qubits from 1 up, not {number}")
    if not isinstance(measure, bool):
        raise ChemError("OpenQASM measure must be True or False")

    lines = ["OPENQASM 3.0;", 'include "stdgates.inc";', f"qubit[{number}] q;"]
    if measure:
        lines.append(f"bit[{number}] c;")
    lines.append("reset q;")

    for what in circuit:
        if not isinstance(what, Thing) or not {"matrix", "places"} <= what.properties.keys():
            raise ChemError("use a gate from qubits in the OpenQASM circuit")
        places = what.places
        if (
            not isinstance(places, tuple)
            or not all(type(place) is int and 0 <= place < number for place in places)
            or len(set(places)) != len(places)
        ):
            raise ChemError(f"gate '{what.name}' needs distinct qubits from 0 to {number - 1}")
        if not isinstance(what.matrix, _m.Matrix):
            raise ChemError("use a gate from qubits in the OpenQASM circuit")
        for name, standard in _qasm_gates:
            if (
                len(places) == len(standard.places)
                and what.matrix.shape == standard.matrix.shape
                and all(
                    _same_gate_entry(expected, entry)
                    for given, row in zip(what.matrix.rows, standard.matrix.rows, strict=True)
                    for entry, expected in zip(given, row, strict=True)
                )
            ):
                operands = ", ".join(f"q[{place}]" for place in places)
                lines.append(f"{name} {operands};")
                break
        else:
            raise ChemError(
                f"gate '{what.name}' has no supported exact OpenQASM gate; "
                "rewrite it using H, X, Z, S, T, the inverses of S or T, CNOT, SWAP, or Toffoli"
            )

    if measure:
        lines.append("c = measure q;")
    return "\n".join(lines) + "\n"


def count(state):
    """How many qubits a state has."""
    if not state:
        raise ChemError("nothing is in this state, so it has no qubits")
    if len({len(bits) for bits in state}) != 1:
        raise ChemError("the outcomes of this state are not all about the same number of qubits")
    return len(next(iter(state)))


def apply(state, what):
    """The state after one gate."""
    # Each column of the gate's matrix says
    # what one outcome of its qubits becomes.
    places, columns = what.places, tuple(zip(*what.matrix.rows, strict=True))
    size_ = count(state)
    if not all(0 <= place < size_ for place in places):
        raise ChemError(f"gate '{what.name}' needs qubits {places}, of {size_}")
    found = {}

    # Read the bits at the gate's places as a number, to find that
    # outcome's column, then spread its amplitude over every row
    # the column reaches. Amplitudes that land on one outcome add.
    for bits, size in state.items():
        column = 0
        for place in places:
            column = 2 * column + bits[place]
        for row, entry in enumerate(columns[column]):
            if _m.is_zero(entry):
                continue
            after = list(bits)
            for k, place in enumerate(reversed(places)):
                after[place] = row >> k & 1
            after = tuple(after)
            found[after] = found[after] + entry * size if after in found else entry * size

    # Amplitudes that cancel to zero leave the state,
    # so it names only outcomes that can happen.
    found = {bits: x for bits, x in found.items() if not _m.is_zero(x)}
    _must_fit(len(found))
    return found


def run(state, *circuit):
    """The state after a circuit: one gate after another, from left to right."""
    for what in circuit:
        state = apply(state, what)
    return state


def chances(state):
    """How likely each outcome is when every qubit is measured. `sample` draws from it."""
    return _superposition.chances(state)


def measure(state, *places):
    """Measure only these qubits: for each result, its chance and the state it leaves behind."""
    size_ = count(state)
    if len(set(places)) != len(places) or not all(
        not isinstance(place, bool) and place in range(size_) for place in places
    ):
        raise ChemError(f"cannot measure qubits {places}, of {size_}")
    if not _superposition.state_is_complete(state):
        raise ChemError("the chances of this state do not add up to 1")

    # Group the outcomes by what the measured qubits show. Each group is what is
    # left after that result, scaled back up so that its chances add up to 1.
    kept = {}
    for bits, size in state.items():
        kept.setdefault(tuple(bits[p] for p in places), {})[bits] = size
    found = {}
    for result, branch in sorted(kept.items()):
        chance = sum(chances(branch).values())
        if isinstance(chance, Quantity) and chance.least <= 0:
            raise ChemError(
                f"result {result} may be impossible, so nothing says what follows it; use "
                "`chances`, or gates without an error"
            )
        found[result] = chance, _superposition.normalized(branch)
    return found


def beside(first, second):
    """Two groups of qubits taken as one. They share nothing yet."""
    _must_fit(len(first) * len(second))
    return {a + b: x * y for a, x in first.items() for b, y in second.items()}


def outcomes(number):
    """Every outcome of that many qubits, in order."""
    _counting.no_truth_values(number=number)
    return list(_product((0, 1), repeat=number))


def rows(number):
    """Every outcome of that many qubits, to name the rows of a matrix about them."""
    _counting.no_truth_values(number=number)
    if number > MOST_IN_MATRIX:
        raise ChemError(
            f"a matrix can be about at most {MOST_IN_MATRIX} qubits, not {number}: each further "
            "one makes it four times as large"
        )
    return outcomes(number)


def as_matrix(number, *circuit):
    """A whole circuit on that many qubits as one matrix, from what it does to each outcome."""
    _counting.no_truth_values(number=number)
    names = rows(number)
    columns = [run(basis(*bits), *circuit) for bits in names]
    return _m.Matrix([column.get(name, _none) for column in columns] for name in names)


@law
def circuits_do_the_same(number, first, second):
    """Two circuits are the same if they do the same to every outcome: the rest follows.

    A state is a sum of outcomes, and a gate acts on each on its own. So this covers every state.
    """
    _counting.no_truth_values(number=number)
    return _m.same(as_matrix(number, *first), as_matrix(number, *second))


# Two qubits made to match: a Hadamard on the first, then a controlled
# flip onto the second. This is a Bell pair, used by the theorems below.
_pair = run(start(2), hadamard(0), controlled_not(0, 1))


@theorem
def two_gates_entangle_two_qubits():
    """Each qubit alone is a coin toss, and yet they always match."""
    return chances(_pair) == {(0, 0): 1 / 2, (1, 1): 1 / 2}


@theorem
def measuring_one_qubit_settles_the_other():
    """Measuring the first qubit of the pair
    leaves both 0 or both 1, each half the time.

    Once one qubit is read, the other is no longer uncertain: it shows the same.
    """
    results = measure(_pair, 0)
    return {result: (chance, after) for result, (chance, after) in results.items()} == {
        (0,): (1 / 2, basis(0, 0)),
        (1,): (1 / 2, basis(1, 1)),
    }


@theorem
def some_gates_undo_themselves_and_some_need_eight():
    """Hadamard, flip and sign flip, done twice, do
    nothing; a quarter needs four, an eighth eight.

    So the eighth (T) is the finest of these
    turns: four of them are not yet a whole turn.
    """

    def same(*first):
        """Whether these gates on one qubit together do nothing."""
        return circuits_do_the_same(1, first, ())

    return (
        all(same(g(0), g(0)) for g in (hadamard, flip, sign_flip))
        and same(*[quarter(0)] * 4)
        and same(*[eighth(0)] * 8)
        and not same(*[eighth(0)] * 4)
    )


@theorem
def a_hadamard_turns_one_kind_of_flip_into_the_other():
    """A flip between two Hadamards is a sign flip, and not a flip.

    The Hadamard swaps the two axes along which
    these gates act, so each flip becomes the other.
    """
    between = (hadamard(0), flip(0), hadamard(0))
    return circuits_do_the_same(1, between, (sign_flip(0),)) and not circuits_do_the_same(
        1, between, (flip(0),)
    )


@theorem
def a_circuit_can_be_undone():
    """A circuit followed by its undone circuit
    does nothing, as every gate can be reversed.
    """
    circuit = (hadamard(0), eighth(0), controlled_not(0, 1), turned(1, 1 / 3, "x"), swap(0, 1))
    return circuits_do_the_same(2, (*circuit, *undone(*circuit)), ())


@theorem
def a_gate_on_one_qubit_leaves_the_others_alone():
    """It is the gate put side by side with nothing, as `together` says."""
    one = _m.identity(2)
    return _m.same(as_matrix(2, hadamard(0)), _m.together(_H, one)) and _m.same(
        as_matrix(2, hadamard(1)), _m.together(one, _H)
    )


@theorem
def three_controlled_flips_swap_two_qubits():
    """Three controlled flips, the middle one turned around, swap two qubits.

    It is the trick of swapping two numbers
    by XOR three times, done with qubits.
    """
    steps = (controlled_not(0, 1), controlled_not(1, 0), controlled_not(0, 1))
    return circuits_do_the_same(2, steps, (swap(0, 1),))


@theorem
def which_qubit_controls_depends_on_how_you_look():
    """With a Hadamard on both before and after, the target controls the control."""
    both = (hadamard(0), hadamard(1))
    return circuits_do_the_same(2, (*both, controlled_not(0, 1), *both), (controlled_not(1, 0),))


@theorem
def two_controls_can_be_built_from_one():
    """The gate that computes AND (Toffoli), from six controlled flips and gates on one qubit."""
    # The Hadamards and eighths turn the flip of the third
    # qubit into phases that the controlled flips add up, so
    # that only the outcome with both controls 1 is flipped.
    back = undone(eighth(2))[0]
    steps = (
        hadamard(2),
        controlled_not(1, 2),
        back,
        controlled_not(0, 2),
        eighth(2),
        controlled_not(1, 2),
        back,
        controlled_not(0, 2),
        eighth(1),
        eighth(2),
        hadamard(2),
        controlled_not(0, 1),
        eighth(0),
        undone(eighth(1))[0],
        controlled_not(0, 1),
    )
    return circuits_do_the_same(3, steps, (controlled(flip(2), 0, 1),))


@theorem
def a_qubit_is_a_spin():
    """Turning a qubit and then asking for 0 or 1 is measuring a spin along a tilted axis."""

    def agrees_at(share):
        """Whether turning by this share gives the
        chances of a spin measured along that axis.
        """
        found = chances(run(start(1), turned(0, share)))
        spin = _spin.measure(_spin.up, _spin.axis(share))
        return found.get((0,), 0) == spin["up"] and found.get((1,), 0) == spin["down"]

    return all(agrees_at(x) for x in (0, 1 / 8, 1 / 3, 1 / 2, 4 / 5))


@theorem
def a_whole_turn_reverses_the_sign():
    """Alone that cannot be seen. If a second qubit decides whether to turn, it shows."""
    whole = turned(1, 1)
    seen = run(start(2), hadamard(0), controlled(whole, 0), hadamard(0))
    return chances(run(start(2), whole)) == {(0, 0): 1} and chances(seen) == {(1, 0): 1}


@theorem
def forty_qubits_cost_little_if_few_outcomes_can_happen():
    """What counts is how many outcomes have an amplitude, and here there are two."""
    # A chain of controlled flips copies the first
    # qubit into all 40: a "cat state", all 0 or all 1.
    chain = [controlled_not(k, k + 1) for k in range(39)]
    cat = run(start(40), hadamard(0), *chain)
    return chances(cat) == {(0,) * 40: 1 / 2, (1,) * 40: 1 / 2}
