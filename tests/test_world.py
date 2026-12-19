"""The map in `docs/specs/` and the library must tell the same story."""

import ast
import re
from graphlib import TopologicalSorter
from pathlib import Path

import pytest
from conftest import Tried

from totum.library import LIBRARY, check_once

EXPERIMENT_PROGRAMS = Path(__file__).parent.parent / "examples/experiments"
DOCS = Path(__file__).parent.parent / "docs"
MAP = (DOCS / "specs/world.md").read_text(encoding="utf-8")
CHECKED = (DOCS / "specs/ranges.md").read_text(encoding="utf-8")
AUDIT = DOCS / "research/coverage"
NAME = re.compile(r"`(\w+)`")
USE = re.compile(r'use\("(\w+)"\)')


def table_rows(text: str) -> list[list[str]]:
    """The cells of every table row, without headings and rulers."""
    lines = [line for line in text.splitlines() if line.startswith("| ")]
    rows = [[cell.strip() for cell in line.strip("|").split("|")] for line in lines]
    return [
        row for row in rows if row[0] not in {"Program", "Experiment", "Law", "Reduction", "---"}
    ]


THEORY_TEXT, EXPERIMENT_TEXT = MAP.split("## Experiments")
THEORIES = table_rows(THEORY_TEXT)
EXPERIMENTS = table_rows(EXPERIMENT_TEXT)
GAPS = (DOCS / "specs/world/gaps.md").read_text(encoding="utf-8")
PLANNED_TEXT = GAPS.split("## Planned programs\n", 1)[1].split("\n## ", 1)[0]
PLANNED_LAYERS = [
    (section.partition("\n")[0].strip(" `"), table_rows(section))
    for section in PLANNED_TEXT.split("\n### ")[1:]
]
PLANNED = table_rows(PLANNED_TEXT)
REDUCTIONS, RANGES = (table_rows(part) for part in CHECKED.split("## Ranges that are checked"))
STATUS = {row[0].strip("`"): row[-1] for row in THEORIES}


def test_each_program_has_one_row_in_the_readme_of_its_folder() -> None:
    """These pages are how someone who browses a folder finds what is in it."""
    folders = sorted({path.parent for path in LIBRARY.rglob("*.totum.py")})
    assert len(folders) > 10
    for folder in (*folders, EXPERIMENT_PROGRAMS, EXPERIMENT_PROGRAMS.parent):
        text = (folder / "README.md").read_text(encoding="utf-8")
        rows = re.findall(r"^\| \[`(\w+)(?:\.totum\.py)?`\]\((\S+)\) \| \S", text, re.M)
        programs = [path.name for path in folder.glob("*.totum.py")]
        listed = [link for _, link in rows if "/" not in link]
        assert sorted(listed) == sorted(programs), folder.name
        assert all(link == f"{name}.totum.py" for name, link in rows if "/" not in link), (
            folder.name
        )


def test_each_program_has_one_complete_row() -> None:
    assert len(STATUS) == len(THEORIES)
    for row in THEORIES:
        assert len(row) == 6, row[0]
        assert all(row), row[0]
        assert row[-1] in {"defined", "partial", "planned"}, row[0]


def test_every_planned_row_names_its_layer_and_what_it_needs() -> None:
    assert PLANNED
    assert len(PLANNED) == sum(len(rows) for _, rows in PLANNED_LAYERS)
    names = {row[0].strip("`") for row in PLANNED}
    assert len(names) == len(PLANNED)
    assert not names & STATUS.keys()
    known = set(STATUS) | names
    layers = {path.name for path in LIBRARY.iterdir() if path.is_dir()}
    for layer, rows in PLANNED_LAYERS:
        assert layer in layers, layer
        assert rows, layer
        for row in rows:
            assert len(row) == 6, row
            assert all(row), row[0]
            assert row[-1] == "planned", row[0]
            assert NAME.fullmatch(row[0]), row[0]
            deeper = set(NAME.findall(row[4]))
            assert row[4] == "-" or deeper, row[0]
            assert deeper <= known, row[0]


def test_the_map_and_the_library_hold_the_same_programs() -> None:
    written = [path.name.removesuffix(".totum.py") for path in LIBRARY.rglob("*.totum.py")]
    assert len(written) == len(set(written)), "library names must be unique"
    assert set(written) == {name for name, status in STATUS.items() if status != "planned"}


def test_deeper_theories_are_on_the_map_and_never_circular() -> None:
    deeper = {row[0].strip("`"): NAME.findall(row[4]) for row in THEORIES}
    assert {name for names in deeper.values() for name in names} <= set(STATUS)
    TopologicalSorter(deeper).prepare()


def test_each_theory_is_tied_to_its_deeper_theory() -> None:
    """Either program may hold the comparison, so one of the two must use the other."""
    used = {
        path.name.removesuffix(".totum.py"): set(USE.findall(path.read_text(encoding="utf-8")))
        for path in LIBRARY.rglob("*.totum.py")
    }
    pairs = [(row[0].strip("`"), name) for row in THEORIES for name in NAME.findall(row[4])]
    untied = [
        (name, deeper)
        for name, deeper in pairs
        if {name, deeper} <= used.keys() and deeper not in used[name] and name not in used[deeper]
    ]
    assert not untied


def test_the_whole_world_is_defined() -> None:
    """No experiment may be written until this holds."""
    assert {name for name, status in STATUS.items() if status != "defined"} == set()


def test_experiments_need_only_programs_on_the_map() -> None:
    assert EXPERIMENTS
    for experiment, needs in EXPERIMENTS:
        assert NAME.findall(needs), experiment
        assert set(NAME.findall(needs)) <= set(STATUS), experiment


def test_each_experiment_is_a_program_that_uses_what_the_map_says() -> None:
    planned = {re.sub(r"\W", "_", name.lower()): needs for name, needs in EXPERIMENTS}
    written = {
        path.name.removesuffix(".totum.py"): path.read_text(encoding="utf-8")
        for path in EXPERIMENT_PROGRAMS.glob("*.totum.py")
    }
    assert planned.keys() == written.keys()
    for name, needs in planned.items():
        assert set(NAME.findall(needs)) <= set(USE.findall(written[name])), name


@pytest.mark.xdist_group("library")
def test_each_range_is_on_the_map_and_is_seen_to_hold_and_to_stop(
    tried_by_the_library: Tried,
) -> None:
    """A range that is wrong, or never refuses anything, is worse than none.

    The words on the map must be those of the code, and the library must try each law that has
    a range on both sides of it.
    """
    ranges = []
    for path in sorted(LIBRARY.rglob("*.totum.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        if not any(
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "law"
            and any(keyword.arg == "when" for keyword in node.keywords)
            for node in ast.walk(tree)
        ):
            continue
        result = check_once(path)
        assert result.ok, (path.name, result.problems)
        for law in result.laws:
            file = law.test.__code__.co_filename
            if law.when is None or Path(file).resolve() != path.resolve():
                continue
            words = first_paragraph(law.when.__doc__)
            ranges.append([f"`{law.name}`", f"`{path.name.removesuffix('.totum.py')}`", words])
            assert tried_by_the_library[file, law.name] == {True, False}, f"{path.name}: {law.name}"
    assert sorted(ranges) == sorted(RANGES)


def test_law_reasons_are_cataloged_and_reviewed_layers_declare_their_range() -> None:
    """Reviewed layers require a range, and the catalog lists each explicit reason."""
    always: dict[tuple[str, str], str] = {}
    for path in sorted(LIBRARY.rglob("*.totum.py")):
        reviewed = path.parent.name in {"foundations", "motion"}
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            for decorator in node.decorator_list:
                if reviewed and isinstance(decorator, ast.Name) and decorator.id == "law":
                    pytest.fail(f"{path.name}:{node.name} has a bare @law")
                if not (
                    isinstance(decorator, ast.Call)
                    and isinstance(decorator.func, ast.Name)
                    and decorator.func.id == "law"
                ):
                    continue
                keywords = {item.arg: item.value for item in decorator.keywords}
                reason = keywords.get("always")
                if "when" in keywords:
                    assert "always" not in keywords, f"{path.name}:{node.name} has both"
                elif (
                    isinstance(reason, ast.Constant)
                    and isinstance(reason.value, str)
                    and reason.value.strip()
                ):
                    always[path.stem.removesuffix(".totum"), node.name] = reason.value
                elif reviewed:
                    pytest.fail(f"{path.name}:{node.name} needs @law(when=...) or @law(always=...)")

    section = CHECKED.split("## Laws with no narrower range", 1)[1].split("\n## ", 1)[0]
    catalog = {
        (program, name): reason
        for name, program, reason in re.findall(
            r"^- `([^`]+)` \(`([^`]+)`\): (.+)$", section, re.MULTILINE
        )
    }
    assert catalog == always


@pytest.mark.xdist_group("library")
def test_each_foundation_range_is_tried_inside_and_outside(
    tried_by_the_library: Tried,
) -> None:
    """Every foundation range has a checked case on each side."""
    ranges = []
    for path in sorted((LIBRARY / "foundations").glob("*.totum.py")):
        if "@law(when=" not in path.read_text(encoding="utf-8"):
            continue
        result = check_once(path)
        assert result.ok, (path.name, result.problems)
        for law in result.laws:
            if law.when is not None:
                assert tried_by_the_library[str(path.resolve()), law.name] == {True, False}
                ranges.append(
                    [
                        f"`{law.name}`",
                        f"`{path.name.removesuffix('.totum.py')}`",
                        first_paragraph(law.when.__doc__),
                    ]
                )
    programs = {
        path.stem.removesuffix(".totum") for path in (LIBRARY / "foundations").glob("*.totum.py")
    }
    catalog = [row for row in RANGES if row[1].strip("`") in programs]
    assert sorted(ranges) == sorted(catalog)


def first_paragraph(text: str | None) -> str:
    return " ".join((text or "").split("\n\n")[0].split())


@pytest.mark.xdist_group("library")
def test_each_reduction_is_on_the_map_and_is_seen_to_hold_and_to_stop(
    tried_by_the_library: Tried,
) -> None:
    """The map names the raw physics behind each formula, in the words of the code."""
    found = []
    for path in sorted(LIBRARY.rglob("*.totum.py")):
        if "@reduction(" not in path.read_text(encoding="utf-8"):
            continue
        result = check_once(path)
        assert result.ok, (path.name, result.problems)
        for one in result.reductions:
            found.append(
                [
                    f"`{one.name}`",
                    f"`{path.name.removesuffix('.totum.py')}`",
                    first_paragraph(one.raw.__doc__),
                    f"{float(one.within):g}",
                    first_paragraph(one.when.__doc__) if one.when else "Always.",
                ]
            )
            if one.when:
                answers = tried_by_the_library[one.formula.__code__.co_filename, one.name]
                assert answers == {True, False}, f"{path.name}: {one.name}"
    assert sorted(found) == sorted(REDUCTIONS)


def test_the_audit_proposes_only_planned_programs() -> None:
    """The audit orders work already on the map and drops it when written."""
    text = (AUDIT / "README.md").read_text(encoding="utf-8")
    section = text.split("## What to build, in order")[1].split("\n## ")[0]
    rows = [line.split("|")[1] for line in section.splitlines() if line.startswith("| `")]
    proposed = [name for cell in rows for name in NAME.findall(cell)]
    assert proposed
    assert len(proposed) == len(set(proposed))
    assert not set(proposed) & STATUS.keys()
    assert set(proposed) <= {row[0].strip("`") for row in PLANNED}


def test_the_audit_names_programs_that_exist() -> None:
    subjects = (AUDIT / "README.md").read_text(encoding="utf-8").split("## Magnetism")[0]
    tables = subjects.split("## Subject by subject")[1]
    cells = [line.split("|")[3] for line in tables.splitlines() if line.startswith("| ")]
    laws = (AUDIT / "named-laws.md").read_text(encoding="utf-8")
    covered = laws.split("## Covered")[1].split("\n## ")[0]
    named = {name for text in [*cells, covered] for name in NAME.findall(text)}
    assert named
    assert named <= set(STATUS)


def test_the_audit_counts_the_laws_it_lists() -> None:
    laws = (AUDIT / "named-laws.md").read_text(encoding="utf-8")
    covered, part, missing = (
        re.split(r"\n## ", laws.split(f"## {title}\n")[1])[0]
        for title in ("Covered", "In part", "Missing")
    )
    counts = (
        covered.count("\n| ") - 2,
        part.count("\n| ") - 2,
        missing.count("\n- "),
    )
    stated = re.search(r"\*\*(\d+) are covered, (\d+) in part, and (\d+) not at all", laws)
    assert stated
    assert counts == tuple(int(count) for count in stated.groups())
    listed = re.findall(r"^\| ([^|]+?) \|", covered + part, re.M)
    listed = [law for law in listed if law.strip("- ") and law != "Law"]
    listed += re.findall(r"^- (.+)", missing, re.M)
    assert len(listed) == sum(counts)
    assert len(listed) == len(set(listed)), "a law is in the lists twice"
