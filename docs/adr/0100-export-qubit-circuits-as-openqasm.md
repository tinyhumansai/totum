# ADR 100. Export qubit circuits as OpenQASM

A Totum program can call `openqasm(number, *circuit)` from `use("qubits")` to get the
OpenQASM 3.0 source for its circuit. This keeps file handling and target selection in
the caller. A CLI command would also need to decide which of the circuits a Totum
program constructs to write out. A new language word would expose a library-specific
operation to programs that have no circuits.

The initial set is H, X, Z, S, T, inverse S and T, CNOT, SWAP, and Toffoli from
`stdgates.inc`. This supports both phase-sensitive circuits and entangling gates.
Export compares matrices exactly, including global phase. A label can name any matrix,
and a global phase becomes observable when a gate is controlled. Synthesizing arbitrary
matrix gates or choosing an approximation for rotations would require separate
decomposition and error rules.

The program resets the declared register to match `start(number)`. Final readout is
explicit through `measure=True`, with each qubit's result written at the same index
in a classical register. OpenQASM 3 supplies the register measurement syntax.
[OpenQASM initialization and measurement](https://openqasm.com/versions/3.0/language/insts.html)
