"""The `totum` command."""

import argparse
import gzip
import io
import json
import sys
from collections.abc import Sequence
from contextlib import nullcontext
from pathlib import Path
from runpy import run_path

from totum import certificates
from totum.checker import OLD_SUFFIX, SUFFIX, Problem, Result, run
from totum.errors import ChemError
from totum.evidence import Evidence, Sorry
from totum.language import Law, Theorem
from totum.library import check_once, forget
from totum.questions import REJECTED
from totum.records import Record, frozen, take_written
from totum.reductions import Reduction
from totum.units import printed
from totum.witness import Book, NotWritten


def guide() -> str:
    """The text of `llms-full.txt`: the guide, the core documents, and an index of the library.

    The wheel carries it, made when the wheel was built (`hatch_build.py`). A checkout does not
    keep a copy, which would go old with every program, so it makes the text from its own pages.
    """
    packaged = Path(__file__).parent / "llms-full.txt"
    if packaged.is_file():
        return packaged.read_text(encoding="utf-8")
    generator = Path(__file__).parent.parent.parent / "site/scripts/llms.py"
    if not generator.is_file():
        raise ChemError(
            "this copy of totum has neither llms-full.txt nor the pages to make it from; "
            "install it from PyPI, or read https://tinyhumansai.github.io/totum/llms-full.txt"
        )
    return str(run_path(str(generator))["full"]())


def main(arguments: Sequence[str] | None = None) -> int:
    """Check programs, print what is wrong with them, and return 1 if anything is."""
    parser = argparse.ArgumentParser(
        prog="totum",
        description=f"Check *{SUFFIX} programs, and start each from its @main. "
        "Checking a program runs it.",
    )
    parser.add_argument("paths", nargs="*", type=Path, help="programs, or folders of them")
    parser.add_argument(
        "--llms",
        action="store_true",
        help="print the guide for an agent that writes programs, and check nothing",
    )
    parser.add_argument(
        "--evidence", action="store_true", help="say what each assertion and theorem rests on"
    )
    parser.add_argument(
        "--certified",
        action="store_true",
        help="fail if a theorem is not checked from a proof file",
    )
    parser.add_argument(
        "--reductions", action="store_true", help="say how each formula compares with raw physics"
    )
    parser.add_argument("--laws", action="store_true", help="say what each law rests on")
    parser.add_argument(
        "--records", action="store_true", help="say which claims of a search were not rejected"
    )
    parser.add_argument(
        "--frozen", action="store_true", help="fail if a search would change its record"
    )
    parser.add_argument(
        "--sorries", action="store_true", help="say which steps of proofs are still missing"
    )
    parser.add_argument(
        "--no-sorry", action="store_true", help="fail if a step of a proof is missing"
    )
    parser.add_argument(
        "--proofs",
        type=Path,
        metavar="FILE",
        help="write down each proof about every case, and check them all again from that file",
    )
    parser.add_argument(
        "--cache-verdicts",
        type=Path,
        metavar="DIR",
        help="reuse successful replay verdicts for identical proof bytes in this directory",
    )
    options = parser.parse_args(arguments)
    if options.llms:
        try:
            text = guide()
        except ChemError as error:
            print(f"error: {error}", file=sys.stderr)
            return 1
        sys.stdout.write(text)
        return 0
    if options.cache_verdicts and not options.proofs:
        parser.error("--cache-verdicts goes with --proofs")
    if not options.paths:
        parser.error("the following arguments are required: paths")
    with frozen() if options.frozen else nullcontext():
        return _check(options)


def _check(options: argparse.Namespace) -> int:
    forget()
    take_written()
    failed = False
    book = Book()
    for path in options.paths:
        # Programs with the old suffix are listed too, so that each is refused and not passed over.
        found = (file for end in (SUFFIX, OLD_SUFFIX) for file in path.rglob(f"*{end}"))
        files = sorted(found) if path.is_dir() else [path]
        if not files:
            print(f"{path}: error: no *{SUFFIX} programs here", file=sys.stderr)
            failed = True
        for file in files:
            result = check_once(file)
            problems = result.problems
            if (
                not problems
                and result.checks_no_claim
                and not (options.sorries or options.no_sorry)
            ):
                filename = str(file.resolve())
                gap_line = next((gap.line for gap in result.unproved if gap.file == filename), 1)
                problems = [
                    Problem(
                        gap_line,
                        "this program checks no claim; add a checked instance, a lemma, "
                        "or an assertion",
                    )
                ]
            trust = (
                {
                    id(theorem.evidence): _trust_labels(theorem, theorem.evidence, result, file)
                    for theorem in result.theorems
                }
                if (options.evidence or options.certified) and not problems
                else {}
            )
            uncertified = [
                theorem
                for theorem in result.theorems
                if options.certified
                and not problems
                and (
                    "certified" not in trust[id(theorem.evidence)]
                    or bool(theorem.evidence.outside_modules or theorem.evidence.sorry)
                )
            ]
            # A program that is refused for its gaps is not started. Its @main can have more.
            refused = result.unproved if options.no_sorry and not problems else []
            problems = problems or ([] if refused or uncertified else run(result))
            if options.no_sorry and not problems:
                refused = result.unproved
            for problem in problems:
                print(f"{file}:{problem.line}: error: {problem.message}", file=sys.stderr)
            for gap in refused:
                message = f"{gap.claim} is not finished, still to show: {gap.why}"
                print(f"{_place(gap, file)}: error: {message}", file=sys.stderr)
            for theorem in uncertified:
                outside = (
                    f" and imports {', '.join(sorted(theorem.evidence.outside_modules))}"
                    if theorem.evidence.outside_modules
                    else ""
                )
                print(
                    f"{file}: error: theorem '{theorem.name}' is not certified{outside}",
                    file=sys.stderr,
                )
            if not problems and not refused and not uncertified:
                laws = f"{len(result.laws)} laws, " if result.laws else ""
                n = len(result.reductions)
                reductions = f"{n} reductions, " if n else ""
                n = len(result.questions)
                questions = f"{n} question{'s' * (n > 1)}, " if n else ""
                n = len(result.assertions)
                assertions = f"{n} assertions, " if n else ""
                theorems = f"{len(result.theorems)} theorems"
                counts = f"{laws}{reductions}{questions}{assertions}{theorems}"
                outcome = "not finished" if result.unproved else "ok"
                print(f"{file}: {outcome} ({counts}{_rests_on(result)})")
                if options.evidence:
                    for evidence in result.evidence:
                        modules = (
                            f"; outside modules: {', '.join(sorted(evidence.outside_modules))}"
                            if evidence.outside_modules
                            else ""
                        )
                        labels = trust.get(id(evidence))
                        if labels is None:
                            labels = _trust_labels(None, evidence, result, file)
                        summary, line, details = str(evidence).partition("\n")
                        print(f"  {summary} [{', '.join(labels)}{modules}]{line}{details}")
                        if evidence.unknowns:
                            for role in ("state", "parameter", "constant", "tolerance", "derived"):
                                members = [one for one in evidence.unknowns if one.role == role]
                                if members:
                                    print(
                                        f"    {role}: "
                                        + ", ".join(
                                            f"{one.name} ({one.description or 'no description'})"
                                            + (
                                                " [fixed by a given equation; consider deriving it]"
                                                if one.fixed
                                                else ""
                                            )
                                            + (" [unused in the claim]" if one.unused else "")
                                            for one in members
                                        )
                                    )
                if options.sorries:
                    for line in _missing(result, file):
                        print(f"  {line}")
                if options.records:
                    for record in result.records:
                        print(_kept(record))
                if options.reductions:
                    for reduction in result.reductions:
                        print(f"  {_compared(reduction)}")
                if options.laws:
                    for law in result.laws:
                        print(f"  {_described_law(law)}")
            for name, n in take_written().items():
                print(f"  {n} {'entry' if n == 1 else 'entries'} written to {name}")
            failed = failed or bool(problems or refused or uncertified)
            if options.proofs and not problems:
                failed = not _written(result, file, book) or failed
    if options.proofs:
        failed = not _proved_again(book, options.proofs, options.cache_verdicts) or failed
    return int(failed)


def _described_law(law: Law) -> str:
    """Report the standing and the declared source or dependency applications."""
    label = f"law '{law.name}': {law.standing or 'unclassified'}"
    declaration = law.declaration
    if declaration is not None and declaration.applications:
        uses = ", ".join(
            f"{one.law.name}({', '.join(map(str, one.arguments))})"
            for one in declaration.applications
        )
        return f"{label} from {uses}"
    if law.source:
        return f"{label}, {law.source}"
    return label


def _certified(theorem: Theorem, result: Result, file: Path) -> bool:
    """Whether a directly written proof is accepted independently."""
    if result.direct_proofs.get(id(theorem)) is not theorem:
        return False
    book = Book()
    try:
        book.add(theorem, str(file))
    except NotWritten:
        return False
    checked = certificates.check(book.data())
    return not checked.problems and any(name == theorem.name for name, _ in checked.theorems)


def _trust_labels(
    theorem: Theorem | None, evidence: Evidence, result: Result, file: Path
) -> list[str]:
    """Classify a claim by its checked proof and the premises it uses."""
    labels = (
        ["certified"] if theorem is not None and _certified(theorem, result, file) else ["computed"]
    )
    if evidence.outside_modules:
        labels.append("outside")
    if evidence.measured or evidence.reduction or evidence.law:
        labels.append("law")
    if evidence.sorry:
        labels.append("open")
    return labels


def _written(result: Result, file: Path, book: Book) -> bool:
    """Write down the proofs of a program, and say which of them could not be."""
    good = True
    for theorem in result.theorems:
        try:
            book.add(theorem, str(file))
        except NotWritten as error:
            print(f"{file}: error: the proof of {theorem.name}: {error}", file=sys.stderr)
            good = False
    for law in result.laws:
        if law.standing is not None:
            try:
                book.add_law(law, str(file))
            except NotWritten as error:
                print(f"{file}: error: the proof of law {law.name}: {error}", file=sys.stderr)
                good = False
    return good


def _proved_again(book: Book, file: Path, cache_dir: Path | None = None) -> bool:
    """Write a file of proofs, and check what is in it as anyone who is given it would."""
    if file.suffix == ".gz":
        with (
            file.open("wb") as raw,
            gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as compressed,
            io.TextIOWrapper(compressed, encoding="utf-8") as stream,
        ):
            json.dump(book.data(), stream)
            stream.write("\n")
    else:
        with file.open("w", encoding="utf-8") as stream:
            json.dump(book.data(), stream)
            stream.write("\n")
    checked = certificates.check_file(file, cache_dir=cache_dir)
    for problem in checked.problems:
        print(f"{file}: error: {problem}", file=sys.stderr)
    if not checked.problems:
        resting = f", {len(checked.resting)} resting on what is open" * bool(checked.resting)
        shown = f"{len(checked.theorems)} theorems about every case{resting}"
        if checked.laws:
            shown += f", {len(checked.laws)} law declarations"
        replay = "cached verdict" if checked.reused else "checked again"
        print(f"{file}: ok ({shown}, {replay})")
    return not checked.problems


def _place(gap: Sorry, file: Path) -> str:
    """Where a step is missing. The file being checked is named as it was given."""
    return f"{file if Path(gap.file) == file.resolve() else gap.file}:{gap.line}"


def _missing(result: Result, file: Path) -> list[str]:
    """Each step that is still missing, and the other claims that can only be as good as it."""
    lines = []
    for gap in result.unproved:
        lines += [f"{_place(gap, file)}: {gap.claim}", f"  to show: {gap.why}"]
        waiting = [e.claim for e in result.evidence if gap in e.sorry and e.claim != gap.claim]
        if waiting:
            lines.append(f"  waiting for it: {', '.join(waiting)}")
    return lines


def _kept(record: Record) -> str:
    """What a record holds, with every claim that no case broke. The rest are in its file."""
    lines = [f"record '{record.question.name}': {record}"]
    lines += [f"  {entry}" for entry in record if entry.verdict.fate != REJECTED]
    lines += [f"  known, but never tried: {claim}" for claim in record.missed]
    return "\n".join(f"  {line}" for line in lines)


def _compared(reduction: Reduction) -> str:
    """How far a formula was from the raw physics at worst, and how much work it saves."""
    worst = max(trial.gap.most for trial in reduction.trials)
    # Round up, so that "at most" stays true.
    shown = printed(worst, 2, up=True)
    return (
        f"reduction '{reduction.name}': {len(reduction.trials)} cases tried, off by at most "
        f"{shown}, about {float(f'{reduction.speedup:.1g}'):,.0f} times faster"
    )


def _rests_on(result: Result) -> str:
    """How many claims rest on more than the numbers in the program, and on what."""
    measured = sum(evidence.measured for evidence in result.evidence)
    agreement = sum(evidence.agreement for evidence in result.evidence)
    reduced = sum(evidence.reduction for evidence in result.evidence)
    steps = sum(evidence.steps for evidence in result.evidence)
    trig = sum(evidence.trig for evidence in result.evidence)
    missing = sum(bool(evidence.sorry) for evidence in result.evidence)
    counts = [f"{measured} on measurements"] * bool(measured)
    counts += [f"{agreement} on agreement"] * bool(agreement)
    counts += [f"{reduced} on reductions"] * bool(reduced)
    counts += [f"{steps} on steps in time"] * bool(steps)
    counts += [f"{trig} on the trig circle"] * bool(trig)
    counts += [f"{missing} on sorry"] * bool(missing)
    assumed = sum(bool(evidence.assumed) for evidence in result.evidence)
    counts += [f"{assumed} on assumptions"] * bool(assumed)
    return f"; resting {', '.join(counts)}" if counts else ""
