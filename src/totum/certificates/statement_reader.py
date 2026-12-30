"""Reading a statement and its construction from a proof file.

Checks that a statement has exactly the fields its rule reads (`_FIELDS`), reads each claim and
the construction that says how its formulas are made from the atoms, and refuses what is not
well formed. A construction is rebuilt by `constructions`, before any proof is read.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence, Set
from dataclasses import replace
from fractions import Fraction

from .atom_reader import _read_atoms
from .atoms import Atom, _at_least
from .bounded_partials import _ask_bounds_in_rule, _check_bounds
from .constructions import _read_construction
from .core import (
    _FIELDS_IN_MOTION,
    _KINDS,
    _NUMBERS,
    _PREMISES_IN,
    _PREMISES_REFUSED,
    _SAME_FOR_ALL,
    Claim,
    Json,
    Polynomial,
    _ask,
    _ask_shallow,
    _only,
    _read_number,
)
from .endings import (
    _MOST_MOMENTS,
    _ask_how_it_goes,
    _ask_the_chain,
    _ask_what_it_tells,
    _read_assumed,
    _read_endings,
    _read_moment,
    _read_moments,
    _read_past,
)
from .events_in_goes import _ask_goes_event
from .follows import _IN_RATES, _check_definitions, _read_definitions
from .formulas import _has_derivative_jet, _reachable, _unknowns
from .lets import _read_lets
from .names import _ask_short
from .polynomials import _ask_fixed, _ask_unknowns, _atom, _polynomial
from .premises import _read_examples, _read_premises
from .statements import Definition, Emergence, Jump, Statement
from .tangents import (
    _SAID_ONLY_OPEN,
    _check_in_start,
    _check_said_in_start,
    _read_in_start,
    _read_tangent,
)
from .words import _said
from .work import _TERM, _spend

_CLAIM_FIELDS = ("given", "always", "start", "throughout", "goal")


_CLAIMS = frozenset(("rule", "atoms", "witness", "construction", "let", *_CLAIM_FIELDS))
"""The fields that every rule reads. `let` is the names that the words print (ADR 124), which no
rule reads, and which `_read_statement` reads last, of the statement as a whole."""


_WHOLE_IN_MOTION = (
    "lasts",
    "happens",
    "hits",
    "settles",
    "eventually",
    "returns",
    "joined",
    "tells",
    "goes",
)
"""The rules about a motion in which a whole number may be one of the fixed numbers.

Each reads `fixed`, works out changes with `_change`, which gives a whole number no rate, and puts
formulas in for another statement's numbers only through `Placed`, which keeps a whole number whole.
"goes" counts a whole number as fixed wherever it asks what a formula is made of
(`_ask_how_it_goes`, its splits, the numbers of a way, and what a way assumes, `_assume`), and the
numbers of its ways are plain unknowns.
The others follow numbers in boxes, or step, or read what they take in their own ways, and are not
argued for yet: `reaches`, `periodic_orbit`, `encloses`, `emerges`, `settles_at`, `no_closed_orbit`,
`comes_back`, `handover`, `repeats`, `root` and `each_n`.
"""
_MOTION = frozenset(("rates", "fixed"))


_DEFINED_IN = ("numbers", *_IN_RATES, "tells")
"""The rules whose statements may speak of numbers that a motion defines (ADRs 119, 120, 126).

Each rule of `follows._IN_RATES` argues for every motion that obeys its rates, from one moment to
the next, with facts about the numbers at that moment (ADR 120); none needs the rates to be C^1 or
the motion to be unique (ADR 137, `follows._POLYNOMIAL_ARGUMENTS`). "goes" and "tells" show what
their ways and endings say by a `joined` from the start, so they may say what a `joined` may
(`follows._check_definitions` asks which part may hold one); `tells` takes none in its rates, as a
method works its numbers out exactly. Numbers the same for all may say there are numbers for a
statement of one of these, by its rule."""


_EVERYWHERE = frozenset(("everywhere", "examples", "examples_shown", "everywhere_defined"))
"""What holds at every point, the example fields that meet it (ADR 113), and that it has a value
wherever it holds (ADR 123)."""


_GATED = _MOTION | _EVERYWHERE
_GATED |= {"at_once", "limits", "time", "back", "each", "large", "varies", "grows"}


_FIELDS = {
    "finite_states": {"graph", "finite_claim"},
    "gene_reaction": {"gene_reaction"},
    "linear_program": {"linear_program"},
    "finite_spectrum": {"finite_spectrum"},
    "hopf": {"hopf"},
    "network_production": {"production"},
    "numbers": {"proofs", "matrix_rank", "follows"},
    "partials": {"proofs", "matrix_rank", "residuals", "given_residuals"},
    "cases": {"on", "proofs"},
    "each_n": {"each", "large", "varies", "grows", "proofs"},
    "eventually": {*_MOTION, "counts", "proofs", "follows"},
    "lasts": {*_MOTION, "events", "values", "proofs", "when", "follows"},
    "happens": {*_MOTION, "counts", "proofs", "follows"},
    "returns": {*_MOTION, "counts", "proofs"},
    "hits": {*_MOTION, "counts", "clocked", "proofs", "follows"},
    "settles": {*_MOTION, "limits", "margin", "bound", "falls", "proofs"},
    "settles_at": {
        *_MOTION,
        "box",
        "point",
        "formula",
        "margin",
        "lyapunov",
        "order",
        "at_limit",
        "invariant",
        "proofs",
    },
    "root": {"by", "at", "of", "low", "high", "rise", "proofs"},
    "repeats": {"first", "after", "new", "proofs", "indexed"},
    "joined": {
        *_MOTION,
        "limits",
        "at_once",
        "links",
        "proofs",
        "by",
        "first",
        "moments",
        "tangent",
        "in_start",
        "follows",
    },
    "reaches": {*_MOTION, "many", "most", "bits", "when", "gaps", "steps"},
    "periodic_orbit": {*_MOTION, "many", "most", "bits", "when", "gaps", "steps", "section"},
    "encloses": {*_MOTION, "time", "steps"},
    "lasts_for": {
        *_MOTION,
        "clock",
        "until",
        "box",
        "long",
        "inside",
        "invariant",
        "values",
        "smooth",
        "proofs",
        "events",
    },
    "emerges": {*_MOTION, "clock", "until", "series", "errors", "remainders"},
    "comes_back": {*_MOTION, "back"},
    "handover": {"links"},
    "tells": {*_MOTION, "endings", "method", "tangent", "in_start", "follows"},
    "goes": {
        *_MOTION,
        *("ways", "assuming", "before", "exact", "by", "tangent", "in_start", "follows"),
        "events",
    },
    "no_closed_orbit": {*_MOTION, "weight", "proofs"},
    "there_is": {"witness"},
    "there_is_by": {"terms", "proofs"},
    "refutes": {"witness", "of"},
    "same_for_all": {
        "chosen",
        "chosen_fields",
        "inner",
        "choice",
        "defined",
        "claimed",
        "field_choice",
        "field_claimed",
    },
    "whether": {"answer", "asked"},
}
"""The fields of a statement that each rule reads, beside those in `_CLAIMS` and `_GATED`."""


_EXPLICIT_WORDS = frozenset(
    (
        "finite_spectrum",
        "finite_states",
        "gene_reaction",
        "linear_program",
        "hopf",
        "network_production",
    )
)
"""The rules that write their own words from data that the file gives, such as a network or a
genetic code. Their words name every premise that the rule replays: what the rule reads, beside
the witnesses that only show how a claim holds. Two such statements in the same words rest on
the same data, and a file cannot hold two that seem to contradict each other."""


_OPEN = {
    "numbers": frozenset({"proofs", "matrix_rank"}),
    "tells": frozenset({"method"}),
    "goes": frozenset({"by"}),
    "same_for_all": frozenset({"choice", "defined", "claimed", "field_choice", "field_claimed"}),
    "whether": frozenset({"answer"}),
}
"""The rules whose statements can be open (`stated`), with the fields of their proofs, which an
open one is without. The statement inside an open "same_for_all" is open too. A question that
is open has no answer yet."""


_ASSUMED_LINK = frozenset(("assumed", "each", "value"))
"""The fields of a link that takes an assumption of "goes" for true. Only the "joined" that shows a
part of one of its ways has such links (`_check_joined`)."""


_PARTS = {
    "lasts": (
        "events",
        {"steps", "when", "proofs", "witness", "first", "value", "leaves", "choose", "cases"},
    ),
    # The one event of a "goes" says what it does and when, and has no proofs (ADR 143).
    "goes": ("events", {"steps", "choose", "first"}),
    # That of a "lasts_for" is the event of the "lasts" that it checks, with its proofs (ADR 144).
    "lasts_for": (
        "events",
        {"steps", "when", "proofs", "witness", "first", "value", "leaves", "choose", "cases"},
    ),
    "joined": (
        "links",
        {
            "statement",
            "fits",
            "into",
            "changes",
            "given",
            "throughout",
            "bounds",
            "start",
            "begins",
            "goal",
            "always",
            "first",
            "deadline",
            "comes",
            *_ASSUMED_LINK,
        },
    ),
    "reaches": ("steps", {"time", "grow", "tubes", "turned"}),
    "periodic_orbit": ("steps", {"time", "grow", "tubes", "turned"}),
    "encloses": ("steps", {"time", "box", "end"}),
    "handover": ("links", {"statement", "into"}),
    "repeats": ("proofs", {"steps", "into"}),
}
"""For a rule whose statement has a list of parts, the fields that it reads of each."""


_MARKER = frozenset(("moment", "sign", "value", "leaves", "comes", "up_to", "goal"))
"""The fields of the marker that ends the stretch of a moment, among the links of a "joined" with
moments (ADR 130): the number of the moment, and the proofs of what is so at it."""


def _read_fields(data: Json) -> None:
    """Refuse each field of a statement, and of its parts, that its rule does not read."""
    _ask(isinstance(data, dict), "a statement is not written as its fields")
    rule = data.get("rule")
    _ask(type(rule) is str and rule in _FIELDS, f"there is no rule {rule!r}")
    # `_read_statement` reads those of `_GATED` for each rule, and refuses them where they do not
    # belong, with a message that says why. "repeats" has no motion, and never asks of one.
    gated = _GATED - _MOTION if rule == "repeats" else _GATED
    read = _CLAIMS | gated | _FIELDS[rule]
    if "open" in data:
        _ask(
            rule in _OPEN,
            "only a claim about numbers, a method, how a motion goes, a question, or numbers the "
            "same for all of one of them, can be left open",
        )
        why = data["open"]
        _ask(
            type(why) is str and bool(why.strip()),
            "an open statement says what is still to be shown",
        )
        _ask(not data.keys() & _OPEN[rule], "an open statement has no proof")
        read = (read - _OPEN[rule]) | {"open"}
    _only(data, read, "a statement has a field that its rule does not read")
    if rule in _PARTS:
        word, fields = _PARTS[rule]
        what = {"links": "a link", "events": "an event"}.get(word, "a step")
        for part in data.get(word, []) if isinstance(data.get(word), list) else []:
            # A marker that ends the stretch of a moment, among links, has fields of its own.
            if word == "links" and rule == "joined" and isinstance(part, dict) and "moment" in part:
                _only(part, _MARKER, "a moment has a proof that is not read")
                continue
            _only(part, fields, f"{what} has a field that is not read")
    if rule == "lasts" and isinstance(data.get("proofs"), list):
        for proof in data["proofs"]:
            _only(
                proof, ("lasts", "share", "rest", "value"), "a proof has a field that is not read"
            )
    if rule in ("lasts", "lasts_for") and isinstance(data.get("events"), list):
        for event in data["events"]:
            # An event that chooses has its proofs in one entry for each case (ADR 142).
            cases = event.get("cases") if isinstance(event, dict) else None
            entries = [event] if not isinstance(cases, list) else [event, *cases]
            for entry in entries:
                if entry is not event:
                    _only(entry, ("proofs", "leaves"), "a case of an event has a field not read")
                for word in ("proofs", "leaves"):
                    if isinstance(entry, dict) and isinstance(entry.get(word), list):
                        for proof in entry[word]:
                            _only(proof, ("steps", "into"), "a proof has a field that is not read")
    # The moments of all its parts are counted before any is read, so that a statement of many
    # is refused for the price of reading its file (ADR 130).
    _ask(
        _moments_written(data) <= _MOST_MOMENTS,
        f"a statement has at most {_MOST_MOMENTS} moments one after another, in all its parts",
    )


def _moments_written(data: Json) -> int:
    """How many moments one after another a statement writes, in its own list and in the parts
    of its endings, ways and assumptions, and of what it says of the past (ADR 141), which refuses
    them once read: as they are written."""

    def listed(found: Json) -> list[Json]:
        return found if isinstance(found, list) else []

    count = len(listed(data.get("moments")))
    for word in ("endings", "ways", "assuming", "before"):
        for one in listed(data.get(word)):
            for part in listed(one.get("says") if isinstance(one, dict) else None):
                count += len(listed(part.get("moments") if isinstance(part, dict) else None))
    return count


_FIELDS_IN = ("numbers", "partials", *_FIELDS_IN_MOTION)


def _ask_rates_have_one_motion(atoms: Sequence[Atom], rates: dict[int, Polynomial]) -> None:
    """Each jet in the rates has a derivative more than it is, within its field's order.

    Then the rates are continuously differentiable where they have a value, and there is one motion
    from each start (Picard and Lindelof). A field of order 1 may be in a rate by its value alone,
    and one of order 2 by its first derivatives.
    """
    for atom in _reachable(atoms, *rates.values()):
        jet = atoms[atom].jet
        _ask(
            jet is None or _at_least(jet.order, sum(jet.index) + 1),
            "a field in a rate needs one order more than the derivatives of it there",
        )


def _read_given_witness(witness_data: Json) -> dict[int, Fraction]:
    """Read a list of exact assignments, without duplicate atoms."""
    _ask(isinstance(witness_data, list), "a witness is a list of exact values")
    witness: dict[int, Fraction] = {}
    for pair in witness_data:
        _ask(
            isinstance(pair, list) and len(pair) == 2 and type(pair[0]) is int,
            "a witness gives each unknown one exact value",
        )
        atom, value = pair
        _ask(atom not in witness, "a witness gives each unknown only once")
        witness[atom] = _read_number(value, "a witness value is not exact")
    return witness


def _constructed_bounds(statement: Statement, data: Json) -> set[int]:
    """The bounds that a statement's construction gives, read as the driver reads them once the
    statement is checked: its claims, and for "each_n" what holds for each n and for n large
    enough. The prover reads them so too, to print a statement with names as the checker does."""
    claims = {field: getattr(statement, field) for field in _CLAIM_FIELDS}
    if statement.rule == "each_n":
        claims.update(each=statement.each, large=statement.large)
    _ask("construction" in data, "a claim is missing its construction")
    return _read_construction(
        statement.atoms,
        data["construction"],
        claims,
        variable_inverses=statement.rule in ("numbers", "partials"),
    )


def _read_statement(data: Json) -> Statement:
    """Read one statement of a file, and for "same_for_all" the statement inside it too.

    How deep it nests is asked first, by a walk that makes no call for a level (`_ask_shallow`,
    ADR 127). The names that its words print (`let`, ADR 124) are read last, of the statement that
    was read without them: so what every rule reads is the same with them or without.
    """
    _ask_shallow(data)
    statement = _read_parts(data)
    if "let" in data:
        statement.lets = _read_lets(data["let"], statement, _EXPLICIT_WORDS)
    return statement


def _read_parts(data: Json) -> Statement:
    """Read all of a statement but its names."""
    _read_fields(data)
    atoms = _read_atoms(data["atoms"])
    if data["rule"] == "whether" and "asked" in data:
        return _read_question(data, atoms)
    if data["rule"] != "same_for_all":
        return _read_claims(data, atoms, data["rule"])
    inner = data.get("inner")
    if isinstance(inner, list):
        return _read_claims_under_one_choice(data, atoms)
    _ask(isinstance(inner, dict), "numbers the same for all are said of one statement, in `inner`")
    _ask("atoms" not in inner, "the statement inside has the atoms of the one around it")
    _ask(
        "let" not in inner,
        "names are given to the statement around the one inside, whose words they print",
    )
    _read_fields(inner)
    _ask(
        inner["rule"] in _SAME_FOR_ALL,
        f"numbers the same for all are not said of what the rule {inner['rule']!r} shows",
    )
    _ask(
        ("open" in inner) == ("open" in data),
        "the statement inside is open if the one around it is, and only then",
    )
    # The atoms are those of the statement inside, so they are asked to fit its rule.
    statement = _read_claims(data, atoms, inner["rule"])
    statement.inner = _read_claims(inner, atoms, inner["rule"])
    statement.chosen = _read_chosen(data.get("chosen"), atoms)
    statement.fields_chosen = _read_chosen_fields(
        data.get("chosen_fields", []), atoms, statement, "open" in data
    )
    # The driver checks what holds at every point of a statement that it is given, and not of
    # one inside it. `_check_same_for_all` and `_check_open_same_for_all` check it of the one
    # inside, with numbers alone too (ADR 122); the one around takes nothing at every point, as
    # its rule is not a motion's.
    _ask("construction" in inner, "a claim is missing its construction")
    statement.inner.bounds |= _read_construction(
        atoms,
        inner["construction"],
        {field: getattr(statement.inner, field) for field in _CLAIM_FIELDS},
        variable_inverses=inner["rule"] in ("numbers", "partials"),
    )
    return statement


def _read_question(data: Json, atoms: list[Atom]) -> Statement:
    """A question about a motion, and what it asks, read by its own rule (ADR 132).

    What it asks shares its atoms, which are asked to fit `goes`: so no floor, no least and no
    field of a claim about numbers is let in by the question's rule. It has no names of its own
    (the question holds them), no proof, and is not open: the question is open, or answered.
    """
    asked = data["asked"]
    _ask(isinstance(asked, dict), "what a question asks is written as its fields")
    _ask("atoms" not in asked, "what a question asks has the atoms of the question")
    _ask("let" not in asked, "names are given to the question, whose words they print")
    _read_fields(asked)
    _ask(asked["rule"] == "goes", "a question about a motion asks how it goes, so far")
    _ask(
        "open" not in asked and "by" not in asked,
        "what a question asks has no proof, and is not open itself",
    )
    statement = _read_claims(data, atoms, "goes")
    statement.asked = _read_claims(asked, atoms, "goes")
    _ask("construction" in asked, "a claim is missing its construction")
    statement.asked.bounds |= _read_construction(
        atoms,
        asked["construction"],
        {field: getattr(statement.asked, field) for field in _CLAIM_FIELDS},
        variable_inverses=False,
    )
    return statement


def _ask_premises_outside_definitions(s: Statement) -> None:
    """A premise at every point speaks of no unknown or argument of a definition that holds a field
    (ADR 146): its points and its claims are outside the definition, and a derivative of the field
    at the definition's state is that definition's own atom."""
    held = [d for d in s.follows if d.fields]
    if not held:
        return
    own = {x for d in held for x in (*d.unknowns, *d.arguments)}
    formulas = [_atom(x) for premise in s.everywhere for x in premise.at]
    formulas += [of for premise in s.everywhere for _, of in (*premise.where, *premise.claims)]
    _spend(_TERM * (len(own) + len(formulas)))
    _ask(
        not _reachable(s.atoms, *formulas) & own,
        "an unknown or an argument of a motion that defines numbers is in another part of the "
        "statement",
    )


def _read_chosen(data: Json, atoms: Sequence[Atom]) -> dict[int, list[int]]:
    """The numbers of "same_for_all", in order, each with the list of what it is made of."""
    _ask(isinstance(data, list), "numbers the same for all name at least one")
    chosen: dict[int, list[int]] = {}
    for pair in data:
        _ask(
            isinstance(pair, list) and len(pair) == 2 and isinstance(pair[1], list),
            "a number is named with the list of what it is made of",
        )
        number, members = pair
        _ask(
            all(type(atom) is int and 0 <= atom < len(atoms) for atom in (number, *members))
            and atoms[number].kind == "unknown"
            and all(atoms[atom].kind in ("unknown", "whole") for atom in members),
            "a number is a plain unknown, and each that it is made of is a plain unknown or a "
            "whole number",
        )
        _ask(number not in chosen, "a number is named twice")
        _ask(len(set(members)) == len(members), "a list names an unknown twice")
        chosen[number] = list(members)
    _ask(
        not any(set(members) & chosen.keys() for members in chosen.values()),
        "a list holds a number, so far: list what that number is made of instead",
    )
    return chosen


_ONE_KIND = (
    "the claims under one choice are of one rule, all with `exact` or none, and all about a "
    "motion or none, so far: the words of what is chosen are said once, for all of them"
)
"""Why several claims under one choice are refused where they differ in what the words above
them read (ADR 140): its rule, `exact`, and whether there is a motion. The prover says the same."""

_MOST_CLAIMS = 32
"""The most claims under one choice (ADR 140). Each is read and checked with a walk of the whole
table of atoms, which the file shares: so without a bound the work would grow as the claims times
the atoms, both of which grow with the bytes, while the allowance grows with the bytes alone (ADR
129). Thirty-two is far more than a claim of physics needs, and keeps the walks a small multiple
of one statement's."""

_TOO_MANY_CLAIMS = f"there are more than {_MOST_CLAIMS} claims under one choice"

_A_CLAIM = frozenset({"inner", *_OPEN["same_for_all"]})
"""What each claim under one choice holds: its statement inside, and the proofs that one claim of
"same_for_all" holds beside `chosen` (ADR 140)."""


def _ask_inside(inside: Json, data: Json) -> str:
    """What a statement inside "same_for_all" is, as written: its rule, which it gives back."""
    _ask(isinstance(inside, dict), "numbers the same for all are said of one statement, in `inner`")
    _ask("atoms" not in inside, "the statement inside has the atoms of the one around it")
    _ask(
        "let" not in inside,
        "names are given to the statement around the one inside, whose words they print",
    )
    _read_fields(inside)
    _ask(
        inside["rule"] in _SAME_FOR_ALL,
        f"numbers the same for all are not said of what the rule {inside['rule']!r} shows",
    )
    _ask(
        ("open" in inside) == ("open" in data),
        "the statement inside is open if the one around it is, and only then",
    )
    rule: str = inside["rule"]
    return rule


def _read_claims_under_one_choice(data: Json, atoms: list[Atom]) -> Statement:
    """Several claims under one choice (ADR 140): `inner` is a list of two or more, each with its
    statement inside and the proofs that one claim has beside `chosen`.

    Each is read as the statement inside one claim is, into the one table of atoms. The motions
    that define numbers are written once, in the first, and read once: each later claim gets the
    same list, and is asked of it as a statement with definitions is, but for their keys, which
    are worked out once. So no claim can make an atom of another mean another number. Each claim
    is then a statement of "same_for_all" of its own, a view that shares `chosen` and the fields,
    and has its own `witnessed` lists, which its check fills and its words read.
    """
    claims = data["inner"]
    _ask(
        len(claims) >= 2,
        "several claims under one choice are two or more: write one as the statement inside",
    )
    _ask(len(claims) <= _MOST_CLAIMS, _TOO_MANY_CLAIMS)
    _ask(
        not data.keys() & _OPEN["same_for_all"],
        "the proofs of claims under one choice are in each claim, and not around them",
    )
    rules = []
    for one in claims:
        _ask(
            isinstance(one, dict) and "inner" in one,
            "each claim under one choice has its statement inside, in `inner`",
        )
        _only(
            one,
            {"inner"} if "open" in data else _A_CLAIM,
            "a claim under one choice has a field that is not read",
        )
        rules.append(_ask_inside(one["inner"], data))
    _ask(len(set(rules)) == 1, _ONE_KIND)
    # A later claim with motions of its own is refused by `_read_claims`, given the first's.
    rule = rules[0]
    statement = _read_claims(data, atoms, rule)
    parts: list[Statement] = []
    for one in claims:
        # Each claim is a walk of the whole table, charged here as one pass: a floor. What bounds
        # the work of the claims is that there are at most `_MOST_CLAIMS` (ADR 129, 140).
        _spend(_TERM * len(atoms))
        inside = one["inner"]
        part = _read_claims(inside, atoms, rule, parts[0].follows if parts else None)
        _ask("construction" in inside, "a claim is missing its construction")
        part.bounds |= _read_construction(
            atoms,
            inside["construction"],
            {field: getattr(part, field) for field in _CLAIM_FIELDS},
            variable_inverses=rule in ("numbers", "partials"),
        )
        parts.append(part)
    _ask(
        len({one.exact for one in parts}) == 1 and len({bool(one.rates) for one in parts}) == 1,
        _ONE_KIND,
    )
    statement.chosen = _read_chosen(data.get("chosen"), atoms)
    statement.inner = parts[0]
    statement.fields_chosen = _read_chosen_fields(
        data.get("chosen_fields", []), atoms, statement, "open" in data
    )
    statement.inner = None
    statement.under_one_choice = [
        replace(statement, inner=part, witnessed=[], field_witnessed=[], under_one_choice=[])
        for part in parts
    ]
    return statement


_SAID_NOT_SHOWN = "a field made of another field is said, not shown, so far"
"""Why a shown `same_for_all` refuses a field in a list (ADR 157): no witness reads a field yet."""

_LISTS_A_CHOSEN_FIELD = (
    "a list holds a field that same_for_all chooses, so far: list what it is made of instead"
)
"""Why a list holds no chosen field (ADR 157): under one choice, one made of another is made of
what that one is made of."""


def _ask_fields_listed(
    name: str, listed: Sequence[str], names: Set[str], polynomial: bool, stated: bool
) -> None:
    """The fields in the list of the chosen field `name` (ADR 157): each a field of the statement,
    once, not in the list of a polynomial, and only in a stated `same_for_all`."""
    _ask(stated, _SAID_NOT_SHOWN)
    _ask(all(one in names for one in listed), "a field in a list is not a field here")
    _ask(len(set(listed)) == len(listed), "a list names a field twice")
    _ask(not polynomial, "a polynomial is made of no field, so far")


def _read_chosen_fields(
    data: Json, atoms: Sequence[Atom], statement: Statement, stated: bool = False
) -> dict[str, list[int]]:
    """The fields of "same_for_all", in order, each with the list of what it is made of beside
    its coordinates (ADR 121). Each is a field of the statement inside, which is about a motion.
    A list holds plain unknowns and whole numbers (ADR 123), each fixed in the motion, as
    `_ask_numbers` asks. With no number, there is at least one field. A field said to be a
    polynomial is put in `statement.polynomials` (ADR 139).

    In a `stated` one a list may hold fields of the statement too, by name, which are put in
    `statement.fields_listed` (ADR 157): no chosen field, and none of a polynomial."""
    _ask(isinstance(data, list), "the fields of numbers the same for all are not a list")
    inner = statement.inner
    assert inner is not None
    names = {atom.name for atom in atoms if atom.jet is not None}
    fields: dict[str, list[int]] = {}
    for pair in data:
        # A third word "polynomial" says that the field is one, with fractions for its
        # coefficients (ADR 139). Anything else there is refused, as a reader that does not know
        # the mark refuses it too.
        _ask(
            isinstance(pair, list)
            and len(pair) in (2, 3)
            and isinstance(pair[1], list)
            and (len(pair) == 2 or pair[2] == "polynomial"),
            'a field is named with the list of what it is made of, and with "polynomial" if it is '
            "said to be one",
        )
        name, members = pair[0], pair[1]
        _ask(type(name) is str and name in names, "a field that is chosen is not a field here")
        _ask(name not in fields, "a field is named twice")
        # A field of the statement may be in the list too, by its name (ADR 157): it is read
        # apart, so that a list of `fields_chosen` holds atoms alone, as every reader of it takes.
        # A file of before ADR 157 holds none, and reads as it did.
        listed = [member for member in members if type(member) is str]
        members = [member for member in members if type(member) is not str]
        _ask(
            all(
                type(atom) is int
                and 0 <= atom < len(atoms)
                and atoms[atom].kind in ("unknown", "whole")
                for atom in members
            ),
            "each unknown that a field is made of is a plain unknown or a whole number",
        )
        _ask(len(set(members)) == len(members), "a list names an unknown twice")
        _ask(
            not set(members) & statement.chosen.keys(),
            "a list holds a number, so far: list what that number is made of instead",
        )
        fields[name] = list(members)
        if len(pair) == 3:
            statement.polynomials.add(name)
        if listed:
            _ask_fields_listed(name, listed, names, len(pair) == 3, stated)
            statement.fields_listed[name] = listed
    # A field made of a chosen field: the chosen ones are known once all are read.
    _ask(
        not any(one in fields for listed in statement.fields_listed.values() for one in listed),
        _LISTS_A_CHOSEN_FIELD,
    )
    # A chosen field's definition would be of the witness; a choice could leave it with no value,
    # and the words would bind the field after its use (ADR 146). Asked only of the definitions
    # that hold a field, so a statement with none spends what it did.
    holding = [d for d in inner.follows if d.fields]
    if holding:
        _spend(_TERM * len(holding) * len(fields))
        _ask(
            not any(name in d.fields for d in holding for name in fields),
            "a field that same_for_all chooses is in no motion that defines numbers, so far: a "
            "choice could leave its numbers with no value",
        )
    _ask(bool(statement.chosen or fields), "numbers the same for all name at least one")
    _ask(
        not fields or (inner.rule in _FIELDS_IN_MOTION and bool(inner.rates)),
        "a field is said to be there only for a motion, so far",
    )
    return fields


def _read_claims(
    data: Json, atoms: list[Atom], about: str, shared: list[Definition] | None = None
) -> Statement:
    """The claims and the motion of a statement, in atoms that are read. `about` is the rule
    that the atoms are asked to fit: its own, or that of the statement inside "same_for_all".
    `shared` are the motions that define numbers of a claim under one choice after the first,
    which the first holds (ADR 140): this one holds none of its own, and is asked of them."""
    n = len(atoms)
    _ask(
        about in _FIELDS_IN or all(atom.jet is None for atom in atoms),
        "a field is only for a claim about numbers or partials that `show` makes, and for the "
        "motions of " + ", ".join(_FIELDS_IN_MOTION),
    )
    _ask(
        about in _NUMBERS or all(atom.kind != "floor" for atom in atoms),
        "floors are only for what is about numbers: a floor of what moves jumps",
    )
    # As a floor, a least and a number that a motion defines: none in the atoms of a rule that
    # takes none, so that no walk over all of them meets one (ADR 147, review R2-1).
    _ask_bounds_in_rule(atoms, about, data["rule"])
    _ask(
        about in (*_NUMBERS, *_WHOLE_IN_MOTION) or all(atom.kind != "whole" for atom in atoms),
        "this rule takes no whole number. A whole number may be in a claim about numbers, and a "
        "fixed number of a motion by these rules: " + ", ".join(_WHOLE_IN_MOTION),
    )

    # The rule the atoms fit: inside "same_for_all", that of the statement inside, which holds the
    # definitions. The one around it reads them there, as the atoms are one list (ADR 126).
    _ask(
        about in _DEFINED_IN or all(atom.kind != "follow" for atom in atoms),
        "a number that a motion defines is only for a claim about numbers, the rates of "
        + ", ".join(_IN_RATES)
        + ", and what a motion, a way of goes or an ending of tells says, so far",
    )
    # Around a statement inside it, which holds the definitions: one that a question asks, or
    # that numbers the same for all are said of.
    around = data["rule"] == "same_for_all" or (data["rule"] == "whether" and "asked" in data)
    if isinstance(data.get("follows"), list):
        # The name of a motion is printed before the name of each number that it defines, and
        # those names are made as its definitions are read: so it is held to the length of a name
        # first (ADR 127).
        for one in data["follows"]:
            _ask_short(one.get("name") if isinstance(one, dict) else None)
    if shared is not None:
        _ask(
            "follows" not in data,
            "the motions that define numbers of claims under one choice are written once, in the "
            "first claim",
        )
        follows = shared
    else:
        follows = _read_definitions(data["follows"], atoms) if "follows" in data else []
    _ask(
        around or bool(follows) or all(atom.kind != "follow" for atom in atoms),
        "a number is defined by no motion of the statement",
    )

    def claims(word: str) -> list[Claim]:
        found = [(kind, _polynomial(of, n)) for kind, of in data.get(word, [])]
        _ask(all(kind in _KINDS for kind, _ in found), "a claim is of no known kind")
        return found

    stated = {field: claims(field) for field in _CLAIM_FIELDS}
    if data["rule"] == "numbers" and any(atom.jet is not None for atom in atoms):
        _ask(
            not any(_has_derivative_jet(atoms, of) for _, of in stated["given"]),
            "a field derivative premise needs a residual",
        )
    each, large = claims("each"), claims("large")
    rates = {atom: _polynomial(of, n) for atom, of in data.get("rates", [])}
    fixed = set(data.get("fixed", []))
    _ask(
        about in _NUMBERS or all(one.kind != "least" for one in atoms),
        "a least is only for claims about numbers, as it has no rate",
    )
    _ask(
        all(
            type(atom) is not int or not 0 <= atom < n or atoms[atom].kind != "whole"
            for atom in rates
        ),
        "a whole number never changes: only an unknown has a rate",
    )
    _ask_unknowns(atoms, rates)
    _ask_fixed(atoms, fixed)
    _ask_rates_have_one_motion(atoms, rates)
    _ask(not fixed & rates.keys(), "an unknown cannot be fixed and have a rate")
    at_once = data.get("at_once", False)
    _ask(type(at_once) is bool, "a moment is neither the first one nor a later one")
    _ask(not at_once or data["rule"] == "joined", "only what is joined can be so at once")
    limits = {atom: _polynomial(of, n) for atom, of in data.get("limits", [])}
    _ask_unknowns(atoms, limits)
    _ask(len(limits) == len(data.get("limits", [])), "one unknown stands for two limits")
    _ask(not limits or data["rule"] in ("settles", "joined"), "nothing settles by this rule")
    for atom in limits:
        _ask(atoms[atom].above is None, "a limit has a bound that was not shown")
        in_rates = _unknowns(atoms, *rates.values()) | rates.keys()
        _ask(
            atom not in in_rates and atom in fixed, "a limit is a number that the rates are without"
        )
    _ask(
        data["rule"] == "comes_back" or "back" not in data,
        "only a motion that goes round builds on one that is back",
    )
    _ask(
        data["rule"] in ("lasts", "lasts_for") or "values" not in data,
        "only what lasts has `values`",
    )
    time = None
    if data["rule"] == "encloses":
        time = _read_number(data.get("time"), "the time is not an exact number")
        _ask(time > 0, "the time is not above zero")
    else:
        _ask("time" not in data, "only what is enclosed has a time")
    varies = data.get("varies", [])
    grows = data.get("grows")
    _ask(
        data["rule"] == "each_n" or not (each or large or varies or grows is not None),
        "only a proof for each n has what is true for each n",
    )
    if data["rule"] == "each_n":
        _ask(all(type(a) is int for a in varies), "a number that changes with n is no atom")
        _ask(type(grows) is int, "it is not said which number grows")
        _ask_unknowns(atoms, {*varies, grows})
        _ask(grows in varies, "the number that grows changes with n")
    by, first = _read_moment(data, n) if data["rule"] == "joined" else (None, None)
    joined = data["rule"] == "joined"
    moments = _read_moments(data["moments"], n) if joined and "moments" in data else []
    exact = data.get("exact", False)
    _ask(type(exact) is bool, "it is not said whether the fixed numbers are fractions")
    goes = data["rule"] == "goes"
    point_rule = data["rule"] in ("there_is", "refutes")
    serialized_witness = data.get("witness", [])
    statement = Statement(
        data["rule"],
        atoms,
        given=stated["given"],
        always=stated["always"],
        start=stated["start"],
        throughout=stated["throughout"],
        goal=stated["goal"],
        rates=rates,
        fixed=fixed,
        witness={} if point_rule else _read_given_witness(serialized_witness),
        at_once=at_once,
        limits=limits,
        each=each,
        large=large,
        varies=set(varies),
        grows=grows if data["rule"] == "each_n" else None,
        time=time,
        root_at=data["at"] if data["rule"] == "root" and type(data.get("at")) is int else -1,
        events=_read_events(data.get("events", []), atoms) if data["rule"] in _EVENTS else [],
        must=_read_must(data.get("events", []), n) if data["rule"] in _EVENTS else None,
        endings=(
            _read_endings(data["endings"], atoms)
            if data["rule"] == "tells"
            else _read_endings(data["ways"], atoms)
            if goes
            else []
        ),
        assumed=_read_assumed(data.get("assuming", []), atoms) if goes else [],
        past=_read_past(data["before"], atoms) if goes and "before" in data else [],
        exact=exact,
        open=" ".join(data["open"].split()) if "open" in data else "",
        weight=_polynomial(data["weight"], n) if data["rule"] == "no_closed_orbit" else None,
        point_witness=_read_point_witness(serialized_witness) if point_rule else {},
        refuted=data.get("of") if data["rule"] == "refutes" else None,
        by=by,
        first=first,
        moments=moments,
    )
    if follows:
        statement.follows = follows
        # The keys of the numbers of shared motions were worked out with the first claim.
        _check_definitions(statement, keyed=shared is not None)
    if _EVERYWHERE & data.keys():
        _ask(data["rule"] in _PREMISES_IN, _PREMISES_REFUSED)
        statement.everywhere = _read_premises(data.get("everywhere"), atoms)
        statement.examples = _read_examples(data.get("examples"), atoms)
        _ask_premises_outside_definitions(statement)
        _ask(bool(statement.everywhere), "nothing holds at every point")
    if "tangent" in data or "in_start" in data:
        # `tangent` is how ADR 116 wrote one direction of the first order; it is read as that.
        _ask(
            not ("tangent" in data and "in_start" in data),
            "derivatives in the start are written once, in `in_start`",
        )
        statement.in_start = (
            _read_tangent(data["tangent"], atoms)
            if "tangent" in data
            else _read_in_start(data["in_start"], atoms)
        )
        _ask(
            all(
                atoms[atom].kind != "follow"
                for move in statement.in_start.moves
                for atom in _reachable(atoms, *(move.direction or ()))
            ),
            "a number that a motion defines is not in the direction of a derivative in the start, "
            "so far",
        )
        if statement.in_start.said:
            # Said, and not worked out (ADR 155): only in what is open, which nothing reads as
            # shown, and only in the rules whose words say what the blocks are.
            _ask(bool(statement.open) and statement.rule in ("goes", "tells"), _SAID_ONLY_OPEN)
            statement.in_start = _check_said_in_start(statement)
        else:
            statement.in_start = _check_in_start(statement)
    if statement.rule in _WHOLE_IN_MOTION:
        _ask_wholes_fixed(statement)
    if statement.rule in _EVENTS:
        _ask_events_move_what_has_a_rate(statement)
    if statement.rule == "tells":
        _ask_what_it_tells(statement)
    if goes:
        _ask_how_it_goes(statement)
        if statement.events:
            _ask_goes_event(statement)
    if statement.moments:
        _ask_the_chain(statement)
    if statement.rule == "emerges":
        statement.emergence = _read_emergence(data, atoms)
    if statement.rule == "there_is_by":
        statement.witness_terms = _read_witness_terms(data["terms"], atoms)
    if statement.rule in ("there_is", "refutes"):
        _ask(
            not statement.start and not statement.throughout and not statement.goal,
            "a point witness is only about numbers",
        )
    if statement.rule == "refutes":
        _ask(type(statement.refuted) is int, "a refutation names its statement")
    _check_bounds(statement)
    return statement


def _ask_wholes_fixed(s: Statement) -> None:
    """Every whole number that a motion statement speaks of is one of its fixed numbers.

    `_change` gives a whole atom no rate, so each proof takes it for a number that does not change,
    and the words have to say so: a fixed number is printed as one that never changes. Each rule
    that reads `fixed` holds it so: `Placed` puts in for it only a formula that is whole, and an
    event or a method step leaves it where it is. The events of `lasts` are read here, so `_said`
    names what they make of an unknown and this holds of them as well.

    What a statement speaks of is `_said`, the list that its words are made from, so that each
    part that a rule adds to the words is asked of here too: the deadline of `by`, the comparison
    of `first`, and what "goes" assumes. A list of its own here once missed `first`, and a whole
    number in it could then jump. What the rule of `lasts` reads is not read yet here: the `when` of
    `so`, and the level of an event that has to happen. The rule asks the same of them as it reads
    them (`_check_event`, and `_check_fixed` for the level).
    """
    wholes = {atom for atom in _reachable(s.atoms, *_said(s)) if s.atoms[atom].kind == "whole"}
    _ask(wholes <= s.fixed, "a whole number of a motion is fixed: it never changes")


def _read_witness_terms(data: Json, atoms: Sequence[Atom]) -> dict[int, Polynomial]:
    _ask(isinstance(data, list) and bool(data), "a witness binds at least one unknown")
    terms: dict[int, Polynomial] = {}
    for pair in data:
        _ask(isinstance(pair, list) and len(pair) == 2, "a witness gives an atom and a term")
        atom, term = pair
        _ask(type(atom) is int and 0 <= atom < len(atoms), "a witness names no such unknown")
        _ask(atom not in terms, "a witness binds an unknown twice")
        terms[atom] = _polynomial(term, len(atoms))
    return terms


def _read_point_witness(data: Json) -> dict[int, Fraction]:
    """Read exact values for a point witness."""
    _ask(isinstance(data, list), "a witness is a list of exact values")
    found: dict[int, Fraction] = {}
    for pair in data:
        _ask(isinstance(pair, list) and len(pair) == 2, "a witness gives an atom and a value")
        atom, value = pair
        _ask(type(atom) is int and atom >= 0, "a witness names no such unknown")
        _ask(atom not in found, "a witness gives each unknown only once")
        found[atom] = _read_number(value, "a witness value is not exact")
    return found


_EVENTS = ("lasts", "goes", "lasts_for")
"""The rules whose statements have events (ADR 117, ADR 143, ADR 144)."""


_MOST_GUARDS = 8
"""How many guards an event that chooses may have (ADR 142). Case i of it takes i facts, so the
facts of all cases grow with the square of the guards; eight are more than any text needs."""


def _read_events(data: Json, atoms: Sequence[Atom]) -> list[Jump]:
    """What each event of a motion makes of the unknowns, and what holds just before it.

    These are read here, and not only by the rule that checks their proofs, so that a statement
    carries its own jumps. Without it a statement read from a file and put back into words loses
    them: the words then say that what lasts does so through a motion with no jump in it, which is
    another claim than the one the file holds, and a weaker one to assume.

    `_check_event` asks the rest, of a statement that is proved: that an event changes something,
    that the state it makes keeps each claim of `start`, with a proof for each, and that what is
    given, what holds throughout and `when` have a case together. Those stay with the rule, whose
    refusals say more about a forged event than this reading could. It also puts what it read in
    the place of what is read here, because an event with `first` is held to a `when` that the
    checker makes itself.
    """
    _ask(isinstance(data, list), "the events of a motion are a list")
    return [_read_jump(one, atoms) for one in data]


def _read_jump(one: Json, atoms: Sequence[Atom]) -> Jump:
    """One event as a file writes it: the steps that every case shares, and with `choose` the
    guards and what each case makes of each unknown that it chooses for (ADR 142).

    Each case's whole step is made here, the shared steps in each, so that every reader of an
    event finds every formula of it in `Jump.cases`. A guard is a claim with `>=` or `>`; an
    unknown is shared or chosen, not both; and some unknown is made two ways, as a choice that
    makes one state in every case chooses nothing.
    """
    n = len(atoms)
    _ask(type(one) is dict, "an event is written as its fields")
    pairs = one.get("steps", [])
    _ask(
        isinstance(pairs, list)
        and all(isinstance(pair, list) and len(pair) == 2 for pair in pairs),
        "an event gives each unknown it changes one formula",
    )
    steps = {atom: _polynomial(of, n) for atom, of in pairs}
    _ask_unknowns(atoms, steps)
    _ask(len(steps) == len(pairs), "an event changes an unknown twice")
    said = one.get("when", [])
    _ask(
        isinstance(said, list)
        and all(isinstance(claim, list) and len(claim) == 2 for claim in said),
        "what holds before an event is a list of claims",
    )
    when = tuple((kind, _polynomial(of, n)) for kind, of in said)
    _ask(all(kind in _KINDS for kind, _ in when), "a claim is of no known kind")
    cases: tuple[dict[int, Polynomial], ...] = (steps,)
    guards: tuple[Claim, ...] = ()
    if "choose" in one:
        choose = one["choose"]
        _ask(
            type(choose) is dict and choose.keys() == {"guards", "steps"},
            "a choice of an event gives its guards and its steps",
        )
        found = choose["guards"]
        _ask(
            isinstance(found, list)
            and 1 <= len(found) <= _MOST_GUARDS
            and all(isinstance(claim, list) and len(claim) == 2 for claim in found),
            f"a choice of an event has from 1 to {_MOST_GUARDS} guards",
        )
        guards = tuple((kind, _polynomial(of, n)) for kind, of in found)
        _ask(all(kind in (">=", ">") for kind, _ in guards), "a guard is a claim with >= or >")
        chosen = choose["steps"]
        _ask(
            isinstance(chosen, list)
            and bool(chosen)
            and all(
                isinstance(pair, list)
                and len(pair) == 2
                and isinstance(pair[1], list)
                and len(pair[1]) == len(guards) + 1
                for pair in chosen
            ),
            "a choice gives each unknown it chooses for one formula for each case",
        )
        made = {atom: [_polynomial(of, n) for of in formulas] for atom, formulas in chosen}
        _ask_unknowns(atoms, made)
        _ask(len(made) == len(chosen), "an event changes an unknown twice")
        _ask(not made.keys() & steps.keys(), "an event changes an unknown twice")
        cases = tuple(
            {**steps, **{atom: formulas[case] for atom, formulas in made.items()}}
            for case in range(len(guards) + 1)
        )
        _ask(
            any(case != cases[0] for case in cases[1:]),
            "a choice whose cases all make the same state chooses nothing",
        )
    jump = Jump(cases, guards, when)
    reached = _reachable(atoms, *jump.formulas())
    _ask(
        all(atoms[atom].jet is None for atom in reached),
        "a field is not in what an event makes, or in when it happens, yet",
    )
    _ask(
        all(atoms[atom].kind != "follow" for atom in reached),
        "a number that a motion defines is not in what an event makes, or in when it happens, yet",
    )
    return jump


def _read_must(data: Json, n: int) -> Polynomial | None:
    """The level of the one event that has to happen, if a motion has one.

    Read here for the same reason as the events themselves: the words of a statement say something
    else without it. `in_words` prints the level ("at the first moment after the start at which it
    is not below zero ... an event happens, and at no other"), and with no level it prints the other
    branch instead, "at each event, if ... just before it". That branch says the event may be
    skipped, which the file does not say, so a statement read alone claimed that what lasts does so
    through a motion whose reset need never happen.

    The shape rule is the one `_check_lasts` asks as it reads the level. What only a proof needs
    stays there: that the level is held still and has no jump of its own.
    """
    listed = data if type(data) is list else []
    musts = [one for one in listed if type(one) is dict and "first" in one]
    _ask(not musts or len(listed) == 1, "an event that has to happen is the only one of a motion")
    return _polynomial(musts[0]["first"], n) if musts else None


def _ask_events_move_what_has_a_rate(s: Statement) -> None:
    """Only an unknown that moves jumps at an event, as `_check_event` asks of a proved statement.

    It is asked of the statement as well, so that one carrying no proof is held to it.
    """
    for jump in s.events:
        _ask(jump.moved() <= s.rates.keys(), "only what has a rate jumps at an event")


def _read_emergence(data: Json, atoms: Sequence[Atom]) -> Emergence:
    """Read the clock, the series, the boxes, and the remainders of an "emerges" statement."""
    n = len(atoms)

    def atom_of(number: Json) -> int:
        _ask(type(number) is int and 0 <= number < n, "there is no such unknown")
        _ask(atoms[number].kind == "unknown", "only an unknown moves or is a remainder")
        return int(number)

    clock = atom_of(data.get("clock"))
    until = _read_number(data.get("until"), "the end is not an exact number")
    _ask(until > 0, "the clock does not go above 0")
    pairs = data.get("series")
    _ask(isinstance(pairs, list), "the series are not a list")
    series: dict[int, Polynomial] = {}
    for pair in pairs:
        _ask(isinstance(pair, list) and len(pair) == 2, "a series is an unknown and a formula")
        atom = atom_of(pair[0])
        _ask(atom not in series, "an unknown has two series")
        series[atom] = _polynomial(pair[1], n)
    errors = data.get("errors")
    _ask(isinstance(errors, list), "the errors are not a list")
    orders: dict[int, int] = {}
    boxes: dict[int, tuple[Fraction, Fraction]] = {}
    for one in errors:
        _ask(isinstance(one, list) and len(one) == 4, "an error has an unknown, order, and box")
        atom = atom_of(one[0])
        _ask(atom not in orders, "an unknown has two errors")
        _ask(type(one[1]) is int and 1 <= one[1] <= 1000, "an order is a whole number")
        low = _read_number(one[2], "a bound is not an exact number")
        high = _read_number(one[3], "a bound is not an exact number")
        _ask(low < high, "a box has no width, or its ends are the wrong way round")
        orders[atom], boxes[atom] = one[1], (low, high)
    remainders: dict[int, int] = {}
    for pair in data.get("remainders", []):
        _ask(isinstance(pair, list) and len(pair) == 2, "a remainder is two unknowns")
        moved = atom_of(pair[0])
        _ask(moved not in remainders, "an unknown has two remainders")
        remainders[moved] = atom_of(pair[1])
    return Emergence(clock, until, series, orders, boxes, remainders)
