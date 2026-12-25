"""Laws that are derived from other laws: each use of a premise, and the implication.

`_check_laws` reads each derived law, checks each premise application, and then checks the
implication from those premises to the conclusion with `Run`: each law by `_check_law`, under a
budget of its own (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from dataclasses import dataclass, replace
from functools import partial
from itertools import chain

from .atom_reader import _read_atoms
from .atoms import _ANALYTIC, _COMPLEX_GAMMA, Atom, _atoms_in
from .core import _KINDS, Claim, Json, _ask, _ask_shallow, _only
from .formulas import _unknowns
from .names import _theorem_name
from .placed import Placed
from .polynomials import _atom, _polynomial, _put_atoms
from .printing import _formula_in_words
from .statements import Statement, _Cited, _pi_twice
from .steps import Run
from .witnesses import _allow, _shows
from .words import in_words
from .work import _LAW_TOO_MUCH, _budget_for, _opened, _record


@dataclass(frozen=True)
class _LawFormula:
    name: str
    atoms: list[Atom]
    parameters: tuple[int, ...]
    range: list[Claim]
    claim: Claim | None


def _law_claim(data: Json, atoms: Sequence[Atom]) -> Claim:
    _ask(isinstance(data, list) and len(data) == 2 and data[0] in _KINDS, "a law needs a claim")
    return data[0], _polynomial(data[1], len(atoms))


def _law_proof(atoms: list[Atom], steps: Json, allowed: Sequence[Claim], goal: Claim) -> None:
    _ask(isinstance(steps, list), "a law proof is not written as its steps")
    run = Run(atoms, []).go(steps)
    _allow(run, allowed)
    _shows(run, *goal)


def _law_run(atoms: list[Atom], steps: Json, allowed: Sequence[Claim]) -> Run:
    _ask(isinstance(steps, list), "law placement steps must be a list")
    run = Run(atoms, []).go(steps)
    _allow(run, allowed)
    return run


def _law_applications(
    uses: Json, atoms: list[Atom], earlier: Sequence[_LawFormula], valid: Sequence[Claim]
) -> tuple[list[Claim], list[Claim], list[str]]:
    ranges: list[Claim] = []
    claims: list[Claim] = []
    words: list[str] = []
    for entry in uses:
        _ask(isinstance(entry, list) and len(entry) in (2, 4), "a law application needs bindings")
        number, binding = entry[:2]
        _ask(
            type(number) is int and 0 <= number < len(earlier), "a law may use only an earlier law"
        )
        law = earlier[number]
        _ask(
            isinstance(binding, list) and len(binding) == len(law.parameters),
            "a law application must bind every argument",
        )
        by = {
            atom: _polynomial(of, len(atoms))
            for atom, of in zip(law.parameters, binding, strict=True)
        }
        _ask(law.claim is not None, "a law without a symbolic declaration cannot be a premise")
        assert law.claim is not None
        if len(entry) == 4:
            into, steps = entry[2:]
            run = _law_run(atoms, steps, valid)
            template = Statement("numbers", law.atoms, [], [], [], [], [], {}, set())
            placed = Placed(run, template, into, law=True)
            _ask(
                all(placed.by[n] == run.read(raw) for n, raw in zip(by, binding, strict=True)),
                "a law placement changes its stated binding",
            )
            put = placed.put
        else:
            _ask(
                all(atom.kind == "unknown" for atom in law.atoms)
                and all(atoms[n].kind == "unknown" for f in by.values() for n in _atoms_in(f)),
                "an analytic law application needs a checked placement",
            )
            put = partial(_put_atoms, by=by)
        ranges.extend((kind, put(of)) for kind, of in law.range)
        kind, of = law.claim
        claims.append((kind, put(of)))
        arguments = ", ".join(_formula_in_words(atoms, value) for value in by.values())
        words.append(f"from law {law.name}({arguments})")
    return ranges, claims, words


def _law_theorem(
    entry: Json,
    atoms: list[Atom],
    valid: Sequence[Claim],
    theorems: Json,
    statements: list[Statement],
    rests: Sequence[frozenset[int]],
) -> tuple[Claim, list[str]]:
    _only(entry, ("theorem", "claim", "proof"), "a theorem premise has a field that is not read")
    index = entry["theorem"]
    _ask(type(index) is int and 0 <= index < len(theorems), "a law premise must name a theorem")
    theorem = theorems[index]
    steps = entry["proof"]
    _ask(
        isinstance(steps, list)
        and bool(steps)
        and isinstance(steps[-1], list)
        and len(steps[-1]) == 6
        and steps[-1][0] == "use",
        "a theorem premise needs a checked application",
    )
    number = steps[-1][1]
    _ask(
        type(number) is int and number in theorem["shows"],
        "a law premise must use its named theorem",
    )
    _ask(not any(rests[n] for n in theorem["shows"]), "a law premise theorem must be proved")
    cited = _Cited(statements)
    run = Run(atoms, cited).go(steps)
    _ask(cited.read == {number}, "a law theorem application may use only its named statement")
    _allow(run, valid)
    claim = _law_claim(entry["claim"], atoms)
    _shows(run, *claim)
    kind, of = claim
    # Without the theorem's names (ADR 124): its words go beside formulas of the law's own atoms,
    # in which a name of the theorem could be the name of an unknown of the law.
    said = in_words(replace(statements[number], lets=()))
    return claim, [
        f"from theorem {theorem['name']}: " + "; ".join(said),
        f"as {_formula_in_words(atoms, of)} {kind} 0",
    ]


def _check_laws(
    data: Json,
    theorems: Json,
    statements: list[Statement],
    rests: Sequence[frozenset[int]],
    words: list[tuple[str, list[str]]],
) -> list[tuple[str, str]]:
    """Check each premise application, then the implication from those premises."""
    _ask(isinstance(data, list), "laws are not a list")
    earlier: list[_LawFormula] = []
    checked: list[tuple[str, str]] = []
    for number, one in enumerate(data):
        checked.append(_check_law(one, number, earlier, theorems, statements, rests, words))
    tables = chain((statement.atoms for statement in statements), (law.atoms for law in earlier))
    _ask(not _pi_twice(tables), "an unknown is named pi, and so is the angle")
    return checked


def _check_law(
    one: Json,
    number: int,
    earlier: list[_LawFormula],
    theorems: Json,
    statements: list[Statement],
    rests: Sequence[frozenset[int]],
    words: list[tuple[str, list[str]]],
) -> tuple[str, str]:
    """Check one law, the `number`-th of its file: its fields, each premise application, each
    proof, and the words of the theorems that it uses. It gives the law's name and standing, adds
    the law to `earlier`, the laws before it, and its words to `words`.

    A law nests no deeper than a statement may (`core._ask_shallow`), and it has a budget of its
    own, sized by its bytes as a statement's is (`work._budget_for`), a part of the budget that is
    current, so that one law that asks too much is refused in its own words, whatever the laws and
    statements around it spend. What it spent is recorded (`work.recording`). The prover's book
    checks each law that it writes so, one at a time, with the laws written before it.
    """
    _ask(isinstance(one, dict), "a law is not written as its fields")
    _ask_shallow(one)
    budget = _budget_for(one, _LAW_TOO_MUCH)
    with _opened(budget):
        try:
            _only(
                one,
                (
                    "name",
                    "file",
                    "standing",
                    "source",
                    "atoms",
                    "parameters",
                    "arguments",
                    "caller_ranges",
                    "range",
                    "claim",
                    "uses",
                    "domains",
                    "ranges",
                    "proof",
                ),
                "a law has a field that is not read",
            )
            name, standing, source = one["name"], one["standing"], one["source"]
            _ask(_theorem_name(name), "a law name is not one plain name, as Python writes it")
            _ask(
                isinstance(one["file"], str) and isinstance(source, str), "a law source is not text"
            )
            _ask(standing in ("core", "empirical", "derived"), "unknown law standing")
            atoms = _read_atoms(one["atoms"])
            _ask(
                all(
                    atom.kind
                    in (
                        "unknown",
                        "pi",
                        "sin",
                        "cos",
                        "exp",
                        "log",
                        "root",
                        "inverse",
                        *_ANALYTIC,
                        *_COMPLEX_GAMMA,
                    )
                    and atom.above is None
                    and atom.below is None
                    and atom.range is None
                    for atom in atoms
                ),
                "law atoms must be unbounded unknowns or supported analytic atoms",
            )
            parameters = one["parameters"]
            _ask(
                isinstance(parameters, list)
                and all(type(n) is int for n in parameters)
                and sorted(parameters)
                == [n for n, atom in enumerate(atoms) if atom.kind == "unknown"],
                "law parameters must list each unknown exactly once",
            )
            valid = [_law_claim(condition, atoms) for condition in one["range"]]
            raw_claim = one["claim"]
            claim = _law_claim(raw_claim, atoms) if raw_claim is not None else None
            arguments = one.get("arguments", len(parameters))
            caller = one.get("caller_ranges", len(valid))
            _ask(
                type(arguments) is int
                and 0 <= arguments <= len(parameters)
                and type(caller) is int
                and 0 <= caller <= len(valid),
                "invalid law arity or caller range",
            )
            public = set(parameters[:arguments])
            if claim is None:
                _ask(not atoms and not valid, "a concrete declaration has no symbolic formulas")
            else:
                _ask(
                    all(_unknowns(atoms, of) <= public for _, of in [claim, *valid[:caller]]),
                    "a caller claim or range cannot depend on proof context",
                )
                _ask(
                    all(_unknowns(atoms, of).isdisjoint(public) for _, of in valid[caller:]),
                    "a proof context cannot constrain a public argument",
                )
            uses, range_proofs, proof = one["uses"], one["ranges"], one["proof"]
            _ask(
                all(isinstance(part, list) for part in (uses, range_proofs, proof)),
                "law proof fields must be lists",
            )
            if claim is not None and (
                any(atom.kind != "unknown" for atom in atoms) or "domains" in one
            ):
                domains = one.get("domains")
                _ask(
                    isinstance(domains, list) and len(domains) == len(valid) + 1,
                    "a law with analytic atoms needs domain proofs",
                )
                for steps, (_, of), allowed in zip(
                    domains, [*valid, claim], [*(() for _ in valid), valid], strict=True
                ):
                    _ask(
                        _atoms_in(of) <= _law_run(atoms, steps, allowed).exist,
                        "a law formula may have no value",
                    )
            else:
                _ask("domains" not in one, "a concrete law has no domains")
            if standing == "derived":
                _ask(
                    claim is not None and bool(uses) and source == "",
                    "a derived law needs a claim and premises",
                )
                assert claim is not None
                ranges, premises, spoken = _law_applications(
                    [entry for entry in uses if not isinstance(entry, dict)], atoms, earlier, valid
                )
                for entry in uses:
                    if isinstance(entry, dict):
                        premise, describes = _law_theorem(
                            entry, atoms, valid, theorems, statements, rests
                        )
                        premises.append(premise)
                        spoken.extend(describes)
                _ask(len(range_proofs) == len(ranges), "each dependency range needs its own proof")
                for steps, needed in zip(range_proofs, ranges, strict=True):
                    _law_proof(atoms, steps, valid, needed)
                _law_proof(atoms, proof, [*valid, *premises], claim)
                words.append(
                    (
                        name,
                        [
                            *(
                                f"given {_formula_in_words(atoms, of)} {kind} 0"
                                for kind, of in valid
                            ),
                            *spoken,
                            *(
                                f"uses {_formula_in_words(atoms, _atom(n))}"
                                for n, atom in enumerate(atoms)
                                if atom.kind != "unknown"
                            ),
                            f"shows {_formula_in_words(atoms, claim[1])} {claim[0]} 0",
                        ],
                    )
                )
            else:
                _ask(
                    bool(source.strip())
                    and not uses
                    and not range_proofs
                    and not proof
                    and arguments == len(parameters)
                    and caller == len(valid),
                    "a core or empirical law needs a source and no proof",
                )
            earlier.append(_LawFormula(name, atoms, tuple(parameters), valid, claim))
            return name, standing
        finally:
            _record("law", number, budget)
