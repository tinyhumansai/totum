"""The rule `tells`: one method that tells how every exact start of a motion ends.

For each answer a method gives, this makes the statement that a `joined` would show, and asks for
the ends to be told apart by the method.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field

from .atoms import _atoms_in
from .core import _KINDS, _OPPOSITE, Claim, Json, Polynomial, _ask, _only
from .follows import _WORKED_OUT, _ask_none_defined
from .formulas import _reachable, _unknowns, _unknowns_and_wholes, _vanishes
from .placed import Placed, _lone_atom, _same_atom
from .points import _premise_formulas
from .polynomials import _add, _ask_unknowns, _atom, _number, _polynomial
from .rules_joined import _check_joined
from .shapes import Shape, _Keys
from .statement_reader import _MARKER, _PARTS
from .statements import Ending, Moment, Says, Statement
from .steps import Key, Run
from .witnesses import _allow, _shows
from .work import _TERM, _spend

_OTHER_WAY = {"==": "!=", "!=": "==", **_OPPOSITE}


_LATER_SO = "an answer from later says nothing at the moments of `when` alone, so far"
"""Why an answer from later is refused with a part that has `so` and `when`."""


def _not(claim: Claim) -> Claim:
    """What is true of numbers exactly where a claim is not."""
    kind, of = claim
    return _OTHER_WAY[kind], of if kind in ("==", "!=") else _add({}, of, -1)


@dataclass
class _Method:
    """A method as it is gone through: what it keeps in mind, and what is known at each step."""

    s: Statement
    before: Sequence[Statement]
    known: set[int]
    """The exact numbers of the start, and those that the method keeps."""
    keeps: list[Claim]
    starts: dict[int, Polynomial]
    count: tuple[Polynomial, Polynomial] | None = None
    """What counts down with each step, and by how much at least."""
    place: list[Claim] = field(default_factory=list)
    """Claims about the state at the method's own moment: where the motion is by then."""
    so_far: list[Claim] = field(default_factory=list)
    """Claims that were true of the state at every moment up to the method's own one."""
    tau: int | None = None
    """The number of the method that is the time of its own moment, if one is."""

    def about(self, steps: Json, facts: Sequence[Claim], taken: Sequence[Claim] = ()) -> Run:
        """A proof about exact numbers. No motion is at hand, so it gives nothing a value.

        What is in `taken` may be taken for true only once all in it has a value by the steps
        before: it gives nothing a value either.
        """
        run = Run(self.s.atoms, self.before)
        run.premises = self.s.everywhere
        run.go(steps)
        _allow(run, facts, taken)
        self.s.bounds |= run.bounds
        return run

    def computes(self, names: set[int], *formulas: Polynomial) -> None:
        """Only what adds, subtracts, multiplies, and divides these numbers can be worked out.

        A whole number of the start is one of them: it is a fraction, and it never changes.
        """
        for atom in _reachable(self.s.atoms, *formulas):
            kind = self.s.atoms[atom].kind
            _ask(
                kind == "inverse" or (kind in ("unknown", "whole") and atom in names),
                "a method works only with sums, products, and divisions of the numbers that it has",
            )

    def have_values(self, steps: Json, facts: Sequence[Claim], *formulas: Polynomial) -> None:
        """Everything in these formulas has a value."""
        run = self.about(steps, facts)
        _ask(all(_atoms_in(one) <= run.exist for one in formulas), "a method divides by zero")

    def put_in(
        self,
        proof: Json,
        facts: Sequence[Claim],
        to: Mapping[int, Polynomial],
        of: Polynomial,
        taken: Sequence[Claim] = (),
    ) -> tuple[Run, Polynomial, set[int]]:
        """A proof, with a formula in which each number in `to` is what it says there.

        It gives the proof, the formula after that, and the atoms that have to have a value too.
        """
        _ask(isinstance(proof, dict), "a proof is not written as its fields")
        _only(proof, ("into", "steps"), "a proof has a field that is not read")
        run = self.about(proof["steps"], facts, taken)
        placed = Placed(run, self.s, proof["into"])
        for atom in _unknowns_and_wholes(self.s.atoms, of):
            _ask(placed.by[atom] == to.get(atom, _atom(atom)), "a step is another one")
        return run, placed.put(of), {atom for one in to.values() for atom in _atoms_in(one)}

    def keeps_all(self, proofs: Json, facts: Sequence[Claim], to: Mapping[int, Polynomial]) -> None:
        """Each claim in `keeps` is true once each number in `to` is what it says there."""
        _ask(len(proofs) == len(self.keeps), "each claim that is kept needs a proof")
        for (kind, of), proof in zip(self.keeps, proofs, strict=True):
            run, after, needed = self.put_in(proof, facts, to, of)
            _shows(run, kind, after, needed)

    def go(self, node: Json, path: list[Claim]) -> None:
        """One place in the method, and all that can follow. `path` is what was answered so far.

        `facts` are about the numbers of the method alone. A proof about those numbers may also
        take the place for true, as it is true of the state at the method's own moment, and some
        state is in it: so `here` has both. Nothing about the motion takes the place for given.
        """
        facts = [*self.s.given, *self.keeps, *path]
        here = [*facts, *self.place]
        # The two lists, as they are made for each place of the method.
        _spend(_TERM + len(facts) + len(here))
        _ask(isinstance(node, dict), "a step of a method is not written as its fields")
        if "ask" in node:
            _only(node, ("ask", "value", "yes", "no"), "a question has a field that is not read")
            kind, of = node["ask"]
            _ask(kind in _KINDS, "a claim is of no known kind")
            claim = (kind, _polynomial(of, len(self.s.atoms)))
            _ask_none_defined(self.s.atoms, _WORKED_OUT, claim[1])
            self.computes(self.known, claim[1])
            self.have_values(node["value"], here, claim[1])
            self.go(node["yes"], [*path, claim])
            self.go(node["no"], [*path, _not(claim)])
        elif "go_on" in node:
            self._go_on(node, facts)
        elif "move_on" in node:
            _move_on(self, node, facts)
        elif "statement" in node:
            self._go_by(node, facts)
        else:
            self._say(node, facts)

    def steps_on(self, node: Json, facts: list[Claim], to: Mapping[int, Polynomial]) -> None:
        """What every step that makes new numbers asks: values, `keeps`, and the count."""
        here = [*facts, *self.place]
        _ask_none_defined(self.s.atoms, _WORKED_OUT, *to.values())
        self.computes(self.known, *to.values())
        self.have_values(node["value"], here, *to.values())
        self.keeps_all(node["keeps"], here, to)
        _ask(self.count is not None, "nothing says that the method stops")
        assert self.count is not None
        count, least = self.count
        _shows(self.about(node["count"], here), ">=", count, _atoms_in(count))
        run, after, needed = self.put_in(node["falls"], here, to, count)
        _shows(run, ">=", _add(_add(count, after, -1), least, -1), needed | _atoms_in(count))

    def changes(self, node: Json, to: Mapping[int, Polynomial], at: str) -> list[Json]:
        """The numbers that a step changes, and the proofs that the place and `so_far` are kept."""
        _ask(len(to) == len(node[at]), "a step changes a number twice")
        _ask(bool(to) and to.keys() <= self.starts.keys(), "a step changes what it may not")
        if not (self.place or self.so_far):
            _ask(not node.get("place") and not node.get("so_far"), "a proof is about nothing")
            return [[], []]
        places, sofar = node.get("place", []), node.get("so_far", [])
        _ask(isinstance(places, list) and isinstance(sofar, list), "a proof is a list of steps")
        _ask(len(places) == len(self.place), "each claim of the place needs a proof")
        _ask(len(sofar) == len(self.so_far), "each claim so far needs a proof")
        return [places, sofar]

    def _go_on(self, node: Json, facts: list[Claim]) -> None:
        """The method changes what it keeps in mind, and begins again at the top.

        The motion is where it was, and the moment is the same one. So, if the place or `so_far`
        speaks of a number that changes, the new claims follow from the old ones, for every state.
        """
        fields = ("go_on", "value", "keeps", "count", "falls", "place", "so_far")
        _only(node, fields, "a step of a method has a field that is not read")
        to = {atom: _polynomial(of, len(self.s.atoms)) for atom, of in node["go_on"]}
        places, sofar = self.changes(node, to, "go_on")
        _ask(self.tau not in to, "only a step that moves on changes the time of the method")
        self.steps_on(node, facts, to)
        for (kind, of), proof in zip(self.place, places, strict=True):
            run, after, needed = self.put_in(proof, [*facts, *self.place], to, of)
            _shows(run, kind, after, needed)
        for (kind, of), proof in zip(self.so_far, sofar, strict=True):
            run, after, needed = self.put_in(proof, [*facts, *self.so_far], to, of)
            _shows(run, kind, after, needed)

    def _go_by(self, node: Json, facts: list[Claim]) -> None:
        """The method goes by that of a statement before it, about the same motion and start.

        That one is a method for all exact numbers of which what it was given is true. So it is
        enough that this is true here. Each of its endings has to be one of those here, word for
        word, so what it answers is an answer here. Formulas are compared by the names in them, and
        a name is one unknown in each statement.
        """
        fields = ("statement", "into", "given", "bounds", "steps")
        _only(node, fields, "a step of a method has a field that is not read")
        s, number = self.s, node["statement"]
        _ask(type(number) is int and 0 <= number < len(self.before), "no such statement yet")
        other = self.before[number]
        _ask(other.rule == "tells", "only a method can go on for another")
        ours, theirs = _Keys(s.atoms), _Keys(other.atoms)
        _ask(
            _moves_alike(other, theirs) == _moves_alike(s, ours),
            "that method is for another motion",
        )
        here = [_ending_key(ours, ending) for ending in s.endings]
        there = [_ending_key(theirs, ending) for ending in other.endings]
        _spend(_TERM * len(here) * len(there))
        _ask(all(one in here for one in there), "that method gives an answer that is not one here")
        run = self.about(node["steps"], [*facts, *self.place])
        placed = Placed(run, other, node["into"])
        # The other method runs on these same numbers: its rates, start and endings are compared
        # by name. So each unknown of what it was given, of its bounds, and of what it takes for
        # true at every point, its points too, stands for itself here, and nothing is put in for
        # it. Else a premise there would be another one here: eps put in as 2 eps would make
        # `F(y)^2 <= eps^2` there out of `F(y)^2 <= 4 eps^2` here, and a claim shown for the
        # smaller pushes would be said of the larger. (In `joined`, what is put in is what the
        # link means, as the rates and claims there are put in by it too, and a premise put in by
        # it is a premise of the motion here.)
        premised = {point for premise in other.everywhere for point in premise.at}
        # A whole number of a premise too (ADR 123): with N := N - 1, `F(y)^2 <= C^2 p^(2 N)`
        # there would be the weaker `F(y)^2 <= C^2 p^(2 N - 2)` here, for p < 1.
        premised |= _unknowns_and_wholes(
            other.atoms, *(of for premise in other.everywhere for of in _premise_formulas(premise))
        )
        # A whole number of the start too: `Placed` would take any whole formula for it, and the
        # other method was shown for its own number, not for another one.
        given = _unknowns_and_wholes(other.atoms, *(of for _, of in other.given))
        for atom in given | other.bounds | premised:
            value = placed.by[atom]
            _ask(
                value is not None and _same_atom(placed, atom, value),
                "an exact number of the start stands for another one",
            )
        placed.ask_for_premises(s.everywhere)
        placed.ask_for(other.given, node["given"])
        placed.ask_for_bounds(node["bounds"])

    def _say(
        self,
        node: Json,
        facts: list[Claim],
        word: str = "say",
        throughout: Sequence[Claim] = (),
        assumed: Sequence[Ending] = (),
    ) -> None:
        """The method stops with an answer, and what that says is shown of the motion.

        "goes" shows one of its ways so, with `word` "way", and with what holds at every moment and
        what it assumes of the motion, which a `joined` of its own may take (`_check_joined`).

        With `later`, it is shown of every motion from a state in the place, which the motion from
        the start is in at the method's own moment. The rates do not change with time, so from
        then on it is one of those. What an ending says from the start on is shown of the moments
        before by `so_far`, in `before`, one proof for each claim. What it says of a moment at the
        start or later holds of a moment then or later, which is so too. Only a method has a place:
        a way of "goes" has no `later`. An answer from later has no part with `so`: what that says
        from the start on, at the moments of its `when`, would be unshown before the method's
        moment, and no `before` proof is asked for it.

        A part with `so` and `when` gives them to its joined, whose proofs end with one for each
        claim of `so`, shown at each moment of `when` (`_check_joined`).
        """
        fields = (word, "some", "value", "says", *(["later"] if word == "say" else []))
        _only(node, fields, "an answer has a field that is not read")
        later = node.get("later", False)
        _ask(type(later) is bool, "an answer is neither from the start nor from later")
        s, which = self.s, node[word]
        _ask(type(which) is int and 0 <= which < len(s.endings), "there is no such ending")
        ending = s.endings[which]
        # From later, the first moment after the method's own one is shown, and nothing says that
        # the first from the start did not come before it.
        _ask(
            not later or all(part.first is None for part in ending.says),
            "an answer from later says no first moment of something, so far",
        )
        _ask(
            not later or all(one.first is None for part in ending.says for one in part.moments),
            "an answer from later says no first moment of something, so far",
        )
        # Nor what is so at the moments of `when` from the start on: its joined is shown from the
        # method's moment on, and nothing shows it of the moments before.
        _ask(
            not later or all(not part.so for part in ending.says),
            _LATER_SO,
        )
        chosen = {atom: _polynomial(of, len(s.atoms)) for atom, of, _ in node["some"]}
        _ask(len(chosen) == len(node["some"]), "a number of an ending is chosen twice")
        _ask_none_defined(
            s.atoms,
            "a number of an ending, or of a way, is a formula of exact numbers, and not of a "
            "number that a motion defines, so far",
            *chosen.values(),
            *(_polynomial(less, len(s.atoms)) for _, _, less in node["some"]),
        )
        # From later, the joined takes the place whole at its start, and the place holds none
        # (`_where_it_is`): else it would give such a number a value where it has none.
        _ask_none_defined(s.atoms, _WORKED_OUT, *(of for _, of in self.place) if later else ())
        _ask(chosen.keys() == ending.some, "an ending needs a number that is not chosen")
        _ask(
            _unknowns_and_wholes(s.atoms, *chosen.values()) <= self.known,
            "a number of an ending is chosen from what is not known by then",
        )
        # That each is the number that was chosen for it, as the proofs below write it: it less that
        # number, perhaps as one fraction. Where both have a value they are the same formula.
        named = [("==", _polynomial(less, len(s.atoms))) for _, _, less in node["some"]]
        for (atom, of), (_, less) in zip(chosen.items(), named, strict=True):
            gap = _add(less, _add(_atom(atom), of, -1), -1)
            _ask(_vanishes(s.atoms, gap), "a number of an ending is another one in its proof")
        here = [*facts, *self.place]
        self.have_values(node["value"], here, *chosen.values(), *(less for _, less in named))
        _ask(len(node["says"]) == len(ending.says), "each thing that an ending says needs a proof")
        for part, proof in zip(ending.says, node["says"], strict=True):
            read = ("at_once", "limits", "links", "proofs", *(["before"] * later))
            _only(proof, read, "a proof has a field that is not read")
            # With moments, `always` is so from the last of them on, which comes after the
            # method's moment, and needs no proof for before then.
            if later and not part.goal and not part.moments:
                before = proof["before"]
                _ask(len(before) == len(part.always), "each claim needs a proof for before then")
                for (kind, of), steps in zip(part.always, before, strict=True):
                    _shows(self.about(steps, [*facts, *named, *self.so_far]), kind, of)
            else:
                _ask("before" not in proof, "a proof is about nothing")
            for link in proof["links"]:
                if isinstance(link, dict) and "moment" in link and part.moments:
                    _only(link, _MARKER, "a moment has a proof that is not read")
                    continue
                _only(link, _PARTS["joined"][1], "a link has a field that is not read")
            _ask(type(proof["at_once"]) is bool, "a moment is neither the first nor a later one")
            fixed = self.known | ending.some | part.each
            limits = {atom: _polynomial(of, len(s.atoms)) for atom, of in proof["limits"]}
            _ask_unknowns(s.atoms, limits)
            _ask(len(limits) == len(proof["limits"]), "one unknown stands for two limits")
            # Nor is it a number of an assumption, which a link may put another formula in for,
            # nor a point of a premise at every point, which is in no other part (ADR 113, 122).
            assumes = {n for one in assumed for n in one.some.union(*(p.each for p in one.says))}
            assumes |= {point for premise in s.everywhere for point in premise.at}
            _ask(
                not limits.keys() & (fixed | s.rates.keys() | assumes), "a limit is not any number"
            )
            _ask(all(s.atoms[n].above is None for n in limits), "a limit has a bound")
            one = Statement(
                "joined",
                s.atoms,
                given=[*facts, *named],
                always=part.always,
                start=self.place if later else s.start,
                throughout=list(throughout),
                goal=part.goal,
                rates=s.rates,
                fixed=fixed | limits.keys(),
                at_once=proof["at_once"],
                limits=limits,
                assumed=list(assumed),
                by=part.by,
                first=part.first,
                moments=part.moments,
                so_when=part.when,
                so=part.so,
                everywhere=s.everywhere,
                examples=s.examples,
                # Its proofs may give the numbers that a motion defines a value by `ends`, at a
                # moment, as any joined (ADR 126). Those of the method itself do not.
                follows=s.follows,
                # The event of a "goes" (ADR 143): its links follow the motion with it.
                events=s.events,
                must=s.must,
            )
            _check_joined(one, proof, self.before)
            s.bounds |= one.bounds


def _where_it_is(one: _Method, method: Json) -> None:
    """The place, `so_far`, and the time of a method that follows the motion, and that they hold.

    At first the method's moment is the start, and the time is 0. So the place and `so_far` are
    shown of the state that `start` names, with the first numbers put in.

    That state is made of the exact numbers, and nothing says that it has a value where `given` is
    true: `x == 1 / a` has none at a = 0. So the claims of `start` are taken for true only once
    what is in them was shown to have a value, from `given`. Else the place would give `1 / a` a
    value, every proof about the method's numbers could take it, and the method could divide by
    zero at a = 0, where it still has to stop.
    """
    s, n = one.s, len(one.s.atoms)
    for word in ("place", "so_far"):
        written = method.get(word, [])
        _ask(isinstance(written, list), f"`{word}` is a list of claims")
        _ask(
            all(isinstance(claim, list) and len(claim) == 2 for claim in written),
            f"a claim of `{word}` is a kind and a formula",
        )
        found = [(kind, _polynomial(of, n)) for kind, of in written]
        _ask(all(kind in _KINDS for kind, _ in found), "a claim is of no known kind")
        _ask_none_defined(s.atoms, _WORKED_OUT, *(of for _, of in found))
        # A whole number too: one that the method does not have may be any number at each moment.
        inside = _unknowns_and_wholes(s.atoms, *(of for _, of in found))
        _ask(inside <= one.known | s.rates.keys(), "where a method is, is made of what it has")
        setattr(one, word, found)
    tau = method.get("tau")
    if tau is not None:
        _ask(type(tau) is int and tau in one.starts, "the time of a method is a number it keeps")
        _ask(not one.starts[tau], "the time of a method is 0 at first")
        one.tau = tau
    claims = [*one.place, *one.so_far]
    proofs = method.get("placed", [])
    _ask(isinstance(proofs, list), "`placed` is a list of proofs")
    _ask(len(proofs) == len(claims), "each claim of where the method is needs a proof")
    for (kind, of), proof in zip(claims, proofs, strict=True):
        run, after, needed = one.put_in(proof, s.given, one.starts, of, taken=s.start)
        _shows(run, kind, after, needed)


def _move_on(one: _Method, node: Json, facts: list[Claim]) -> None:
    """The method follows the motion for a time `by`, to a new place, and begins again at the top.

    It cites two statements about every motion from a state in the place, with the method's
    numbers put in for theirs: `stays`, a `lasts` that takes for true at every moment only that
    its clock is at most `by`, and `arrives`, a `lasts_for` for the time `by`. Each has the rates
    of this motion, and one more unknown: a clock, with the rate 1, that is `clock` here, an
    unknown of nothing else. It stands for the time since the method's moment, which is 0 when
    their starts are shown from the place.

    Then, at the method's moment plus `by`, the motion from the start is still going on, by
    `arrives`, and the new place follows from what `arrives` says then. The new `so_far` follows
    from the old one at each moment up to the method's moment, and from what `stays` says at each
    moment from then on. The time of the method grows by `by`. The rest is as for `go_on`.
    """
    s = one.s
    fields = ("move_on", "by", "clock", "stays", "arrives", "value", "keeps", "count", "falls")
    _only(node, (*fields, "place", "so_far"), "a step of a method has a field that is not read")
    n = len(s.atoms)
    to = {atom: _polynomial(of, n) for atom, of in node["move_on"]}
    places, sofar = one.changes(node, to, "move_on")
    by = _polynomial(node["by"], n)
    _ask_none_defined(s.atoms, _WORKED_OUT, by)
    one.computes(one.known, by)
    # The time is one of the new numbers, so `value` shows that `by` has a value too: what the
    # step takes for true at its end, that the clock is `by`, is then about a number.
    _ask(one.tau is not None, "a method that moves on says which of its numbers is its time")
    assert one.tau is not None
    _ask(
        one.tau in to and _vanishes(s.atoms, _add(to[one.tau], _add(_atom(one.tau), by), -1)),
        "a step that moves on makes the time of the method that much later",
    )
    _ask(
        _atoms_in(by) <= _atoms_in(to[one.tau]),
        "a step that moves on makes the time of the method that much later",
    )
    clock = node["clock"]
    _ask_unknowns(s.atoms, [clock])
    spoken = s.rates.keys() | one.known
    for ending in s.endings:
        spoken |= ending.some.union(*(part.each for part in ending.says))
    atom = s.atoms[clock]
    _ask(
        clock not in spoken and atom.above is None and atom.below is None and atom.range is None,
        "the clock of a step is an unknown of nothing else",
    )
    one.steps_on(node, facts, to)
    here = [*facts, *one.place]
    stayed = _step(one, node["stays"], "lasts", facts, here, clock, by)
    arrived = _step(one, node["arrives"], "lasts_for", facts, here, clock, by)
    then = [*facts, *arrived, ("==", _add(_atom(clock), by, -1))]
    for (kind, of), proof in zip(one.place, places, strict=True):
        run, after, needed = one.put_in(proof, then, to, of)
        _shows(run, kind, after, needed)
    for (kind, of), pair in zip(one.so_far, sofar, strict=True):
        _ask(isinstance(pair, list) and len(pair) == 2, "a claim so far needs two proofs")
        for proof, known in zip(pair, ([*facts, *one.so_far], [*facts, *stayed]), strict=True):
            run, after, needed = one.put_in(proof, known, to, of)
            _shows(run, kind, after, needed)


def _step(
    one: _Method,
    link: Json,
    rule: str,
    facts: list[Claim],
    here: list[Claim],
    clock: int,
    by: Polynomial,
) -> list[Claim]:
    """A statement about each motion from the place, for the time `by`: what it says, put in here.

    Each unknown that moves there is one that moves here, all of them, or the clock. A root or one
    over something there is that same root, or one over that same formula, here, so no sign is
    chosen for it. Each other unknown there is made of the numbers of the method. Those formulas,
    what it was given, its bounds, and its start are shown in `steps`, which leans on nothing of
    the motion: from what is known of the numbers, the place, and the clock at 0. So what it says
    is put in here in the same way wherever that statement is about, also where this motion is not.

    `fits` may lean on the motion, and on the method's numbers. It shows only that the rates there,
    with all of that put in, have a value at each moment of this motion. They are this motion's
    rates where both have a value, so this motion obeys them too.
    """
    s = one.s
    _ask(isinstance(link, dict), "a step of a method is not written as its fields")
    fields = ("statement", "into", "given", "bounds", "start", "steps", "fits")
    _only(link, fields, "a link has a field that is not read")
    number = link["statement"]
    _ask(type(number) is int and 0 <= number < len(one.before), "no such statement yet")
    other = one.before[number]
    why = "a step that moves on stays by a lasts" if rule == "lasts" else "it arrives by lasts_for"
    _ask(other.rule == rule, why)
    # One with an event follows a motion with jumps, which a method does not (ADR 144).
    _ask(rule != "lasts_for" or not other.events, "a method arrives by a lasts_for without events")
    # Its claims are put in here and taken whole for `so_far` and the new place (ADR 126).
    _ask(
        not other.follows,
        "a step that moves on cites no statement with numbers that a motion defines, so far",
    )
    # Its premises would have to be asked here, and its fields to be argued for: neither is, yet.
    _ask(
        not other.everywhere
        and all(other.atoms[n].jet is None for n in _reachable(other.atoms, *other.rates.values())),
        "a step that moves on takes no field in the rates there, and no premise at every point, "
        "yet",
    )
    # Nothing of the motion: what is put in is so wherever the other statement is about.
    plain = one.about(link["steps"], [*here, ("==", _atom(clock))])
    # Only that the rates have a value along this motion, as it obeys its own rates.
    fits = Run(s.atoms, one.before, {atom for rate in s.rates.values() for atom in _atoms_in(rate)})
    fits.go(link["fits"])
    _allow(fits, facts)
    s.bounds |= fits.bounds
    placed = Placed(fits, other, link["into"])
    clocks, moved = [], set()
    for there, atom in enumerate(other.atoms):
        value = placed.by[there]
        if value is None:
            # Nothing there that moves may be left out: it could end that motion first.
            _ask(
                there not in other.rates, "each unknown that moves there is one here, or the clock"
            )
            continue
        if atom.kind in ("root", "inverse"):
            lone = _lone_atom(value)
            _ask(
                lone is not None
                and s.atoms[lone].kind == atom.kind
                and plain.same(s.atoms[lone].of, placed.put(atom.of)),
                "a root or one over something there is the same one here",
            )
            continue
        if atom.kind == "whole":
            # `Placed` put in a whole formula for it. It is a number that never changes there, so
            # here it is made of the numbers of the method, which do not change during the step.
            _ask(
                _unknowns_and_wholes(s.atoms, value) <= one.known
                and _atoms_in(value) <= plain.exist,
                "what does not move there is made of the numbers of the method",
            )
            continue
        if atom.kind != "unknown":
            continue
        if there in other.rates:
            if value == _atom(clock):
                clocks.append(there)
                # The number 1 itself, and not what is 1 only where it has a value.
                _ask(_is_one(other.rates[there]), "a clock has the rate 1")
                continue
            lone = _lone_atom(value)
            _ask(lone in s.rates and lone not in moved, "it is about another motion")
            assert lone is not None
            moved.add(lone)
            # Each atom of this rate was put in by an entry that `Placed` read in `fits`, so it has
            # a value at each moment of this motion. Where both have a value they are the same.
            rate = placed.put(other.rates[there])
            _ask(_vanishes(s.atoms, _add(rate, s.rates[lone], -1)), "it is about another motion")
        else:
            # One that is fixed there never changes, and one that is neither may be any number at
            # each moment: a number that the method has is either.
            _ask(
                _unknowns_and_wholes(s.atoms, value) <= one.known
                and _atoms_in(value) <= plain.exist,
                "what does not move there is made of the numbers of the method",
            )
    _ask(
        moved == s.rates.keys() and len(clocks) == 1 and clocks[0] in other.rates,
        "it is about another motion",
    )
    [tick] = clocks
    if rule == "lasts":
        _ask(not other.events, "a step that moves on stays by a lasts without events")
        left = _add(by, _atom(clock), -1)
        # The same formula, made of the same atoms: one that is so only where it has a value
        # would not be so at every moment of the step.
        taken = placed.put(other.throughout[0][1]) if len(other.throughout) == 1 else {}
        _ask(
            len(other.throughout) == 1
            and other.throughout[0][0] == ">="
            and _atoms_in(taken) <= _atoms_in(left)
            and _vanishes(s.atoms, _add(taken, left, -1)),
            "what a step stays by takes for true only that its clock is at most the time",
        )
        # What a `lasts` says only at the moments of its `when` is not so at every moment.
        said = other.always[: len(other.start)] if other.so_when else other.always
    else:
        _ask(other.stretch is not None and other.sure, "it arrives by lasts_for")
        assert other.stretch is not None
        until = _add(placed.put(other.stretch[1]), by, -1)
        _ask(other.stretch[0] == tick and _vanishes(s.atoms, until), "it lasts for another time")
        said = other.goal
    placed.ask_for(other.given, link["given"], plain)
    shown = dict(link["bounds"])
    for atom in sorted(other.bounds):
        bound = other.atoms[atom].above
        _ask(bound is not None and atom in shown, "a bound was used there, and is not shown here")
        assert bound is not None
        placed.ask_for([(">", _add(_atom(atom), _number(bound), -1))], [shown[atom]], plain)
    placed.ask_for(other.start, link["start"], plain)
    return [(kind, placed.put(of)) for kind, of in said]


def _is_one(rate: Polynomial) -> bool:
    """Whether a formula is the number 1, as it is written."""
    return set(rate) == {()} and rate[()] == 1


def _claim_keys(keys: _Keys, claims: Iterable[Claim]) -> list[Key]:
    """Claims in a form that says whether another statement has the same ones: each formula by
    its key, of the atoms of `keys`."""
    return [(kind, keys.formula(of)) for kind, of in claims]


_SAID_MATCHED = "a motion whose derivatives in the start are said is matched with no other, so far"


def _moves_alike(s: Statement, keys: _Keys) -> tuple[dict[str, Shape], set[Key], Key]:
    """How a motion goes and where it begins, by the names of its unknowns, and its events (ADR
    143): the level, each case's steps and the guards. `keys` are those of its atoms.

    A motion whose derivatives in the start are said (ADR 155) is matched with none: its blocks
    have no rate, so a motion in which they are fixed numbers would have the same rates, start and
    events, and a step that went by it would read the open claim of a derivative as one of a
    number. Asked here, so that each step that compares two motions so refuses it.
    """
    _ask(s.in_start is None or not s.in_start.said, _SAID_MATCHED)
    rates = {s.atoms[atom].name: keys.formula(rate) for atom, rate in s.rates.items()}
    return rates, set(_claim_keys(keys, s.start)), _events_key(s, keys)


def _events_key(s: Statement, keys: _Keys) -> Key:
    """The events of a statement, by the names of their unknowns and the keys of their formulas:
    the level, each case's steps, and the guards. Only an event that has to happen is compared
    (in `goes` and `lasts_for`, ADR 143 and 144), whose `when` the checker makes from its level,
    so `when` is not compared: a `goes` has none written."""
    level = None if s.must is None else keys.formula(s.must)
    jumps = tuple(
        (
            tuple(
                tuple(sorted((s.atoms[atom].name, keys.formula(of)) for atom, of in case.items()))
                for case in jump.cases
            ),
            tuple(_claim_keys(keys, jump.guards)),
        )
        for jump in s.events
    )
    return level, jumps


def _ending_key(keys: _Keys, ending: Ending) -> Key:
    """What an ending says, and what it is called, of the atoms of `keys`.

    Each part has one key of six entries, each tagged, in this order whatever the part holds:
    the numbers it is said for each of, `goal`, `always`, its moment, whether that moment is sure
    to come (`sure`, which only what "goes" assumes may say, ADR 133), and what is so at the
    moments of `when`, with those moments (ADR 131). The moment is None; `("today", by, first)`, a
    deadline or the first moment of something; or `("moments", ...)`, moments one after another
    (ADR 130), each moment with each of its fields in a place of its own, keyed by its value. So
    no key of one form is the key of another, and two parts have one key only if each moment of
    them is the same.
    """
    atoms = keys.atoms

    def names(found: Iterable[int]) -> Key:
        return tuple(sorted(atoms[atom].name for atom in found))

    def claims(found: Iterable[Claim]) -> Key:
        return tuple(_claim_keys(keys, found))

    def deadline(by: tuple[Polynomial, Polynomial] | None) -> Key | None:
        return None if by is None else tuple(keys.formula(one) for one in by)

    def first(claim: Claim | None) -> Key | None:
        return None if claim is None else claims([claim])

    def one(at: Moment) -> Key:
        """One moment of a chain, each field in its place."""
        return (
            ("by", deadline(at.by)),
            ("first", first(at.first)),
            ("after", at.after),
            ("comes", at.comes),
            ("up_to", claims(at.up_to)),
            ("goal", claims(at.goal)),
        )

    def moment(part: Says) -> Key | None:
        """A deadline or the first moment of something, as they were written before moments one
        after another ("today"), or those moments."""
        if part.moments:
            return "moments", tuple(one(at) for at in part.moments)
        if part.by is not None or part.first is not None:
            return "today", deadline(part.by), first(part.first)
        return None

    says = [
        (
            ("each", names(part.each)),
            ("goal", claims(part.goal)),
            ("always", claims(part.always)),
            ("moment", moment(part)),
            ("sure", part.sure),
            ("so", claims(part.so), claims(part.when)),
        )
        for part in ending.says
    ]
    return ending.name, names(ending.some), tuple(says)


def _check_tells(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """One method that stops for each start, and gives an ending that is then true.

    **What a method is.** It keeps some numbers in mind, which `starts` makes from the exact numbers
    of the start. Then it goes down a tree. At `ask` it asks whether a comparison is true, and takes
    one of two ways. At `go_on` it makes new numbers of those that it has, all at once, and begins
    again at the top. At `statement` it does what the method of a statement before it does, and
    gives what that one gives. At `say` it stops and gives an ending. All that it works out is a
    sum, a product, or a division of numbers that it has. So if it begins with fractions it has only
    fractions, and each of its steps can be carried out exactly. Fractions and these steps are
    enough for any computation, so "there is a method" says that a program can do it.

    **What is asked here.**

    1. `starts` has a value wherever `given` is true, and then so does each formula of the tree that
       the method gets to. So no step divides by zero.
    2. `keeps` is true of the first numbers, and of the numbers after each `go_on`, if it was true
       before. This is proof by induction, so it is true whenever the method is at the top.
    3. At each `go_on` the first formula of `count` is at least zero, and the step makes it less by
       the second one at least. That one is made of the exact numbers of the start alone, so it does
       not change, and it is above zero.
    4. At each `say`, `given`, `keeps`, and all that was answered on the way are true of the numbers
       that the method has by then. With that, all that the ending says is shown of the motion, as
       `_check_joined` asks for any theorem about it.
    5. At each `statement`, what that one was given follows from what is known of the numbers of the
       start by then. It is for the same motion from the same start, and gives no other answers.
    6. A method that follows the motion keeps a place, `so_far`, and a time (`_where_it_is`). They
       are shown of the start; each `go_on` shows them again with its numbers; each `move_on`
       follows the motion to a new place (`_move_on`); and an answer with `later` is shown from the
       place, with `so_far` for the moments before (`_Method._say`). ADR 115 argues why.

    **Why that is enough.** Take fractions of which `given` is true. By 1 and 2 the method never has
    to stop for want of a value. By 3 it takes no more steps than `count` at first, divided by how
    much it falls, and one more. So it gets to a `say`, or to another method, which stops and is
    right. At a `say` the numbers that it has are numbers like any others, so 4 holds for them.
    That says it of every motion from the start, so also of this one. And what the ending chooses
    for `some` is made of numbers that are there before any in `each` is chosen, as nothing that is
    taken for true in 4 is about one in `each`.

    A proof about the numbers is made without a motion. The method has to stop also for a start at
    which a rate has no value, and where nothing moves then.
    """
    # A "tells" that is not open has no other field to show it by, and is refused by name.
    method, n = data.get("method"), len(s.atoms)
    fields = ("starts", "value", "keeps", "first", "count", "sure", "tree")
    _ask(isinstance(method, dict), "there is no method")
    _only(
        method,
        (*fields, "place", "so_far", "tau", "placed"),
        "a method has a field that is not read",
    )
    starts = {atom: _polynomial(of, n) for atom, of in method["starts"]}
    _ask_unknowns(s.atoms, starts)
    _ask(len(starts) == len(method["starts"]), "a method keeps one number twice")
    spoken = s.rates.keys() | s.fixed
    for ending in s.endings:
        spoken |= ending.some.union(*(part.each for part in ending.says))
    _ask(not starts.keys() & spoken, "a method keeps a number that stands for another")
    _ask(all(s.atoms[atom].above is None for atom in starts), "what a method keeps has a bound")
    known = s.fixed | starts.keys()
    keeps = [(kind, _polynomial(of, n)) for kind, of in method["keeps"]]
    _ask(all(kind in _KINDS for kind, _ in keeps), "a claim is of no known kind")
    _ask_none_defined(s.atoms, _WORKED_OUT, *starts.values(), *(of for _, of in keeps))
    _ask(_unknowns(s.atoms, *(of for _, of in keeps)) <= known, "a method keeps what it has not")
    one = _Method(s, before, known, keeps, starts)
    one.computes(s.fixed, *starts.values())
    one.have_values(method["value"], s.given, *starts.values())
    _where_it_is(one, method)
    one.keeps_all(method["first"], s.given, starts)
    if method["count"] is not None:
        count, least = (_polynomial(of, n) for of in method["count"])
        _ask_none_defined(s.atoms, _WORKED_OUT, count, least)
        _ask(_unknowns(s.atoms, count) <= known, "a count is made of what the method has not")
        _ask(_unknowns(s.atoms, least) <= s.fixed, "how much a count falls has to be fixed")
        _shows(one.about(method["sure"], s.given), ">", least)
        one.count = count, least
    else:
        _ask(not method["sure"], "a proof is about nothing")
    one.go(method["tree"], [])
    _ask(s.bounds <= s.fixed, "a bound is used of what is not fixed")
