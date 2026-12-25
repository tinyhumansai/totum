"""The programs in the documentation must do what the text around them says."""

import ast
import re
from pathlib import Path

import pytest

import totum
from totum import certificates
from totum.checking.checker import check, run
from totum.cli import main

DOCS = Path(__file__).parent.parent / "docs"
README = (DOCS.parent / "README.md").read_text(encoding="utf-8")
# The tour, and its second part on proofs, which the first one leads to.
LEARN = "\n".join((DOCS / name).read_text(encoding="utf-8") for name in ("learn.md", "prove.md"))
# The title of each section, whether its program is marked as failing, and the program.
_LEARN_SECTIONS = list(re.finditer(r"^## ([^\n]+)$", LEARN, re.M))
PROGRAMS = [
    (section.group(1), fails, source)
    for index, section in enumerate(_LEARN_SECTIONS)
    for fails, source in re.findall(
        r"^```python totum( fails)?\n(.*?)^```",
        LEARN[
            section.end() : _LEARN_SECTIONS[index + 1].start()
            if index + 1 < len(_LEARN_SECTIONS)
            else None
        ],
        re.M | re.S,
    )
]


README_PROGRAMS = re.findall(r"^```python totum\n(.*?)^```", README, re.M | re.S)


def test_every_word_of_the_language_is_in_the_reference() -> None:
    pages = [DOCS / "specs/language.md", *sorted((DOCS / "specs/language").glob("*.md"))]
    reference = "\n".join(page.read_text(encoding="utf-8") for page in pages)
    code = " ".join(re.findall(r"`[^`\n]+`", reference))
    # The elements are named by their symbols. Names of classes are what the words give back.
    words = [word for word in totum.__all__ if word[0].islower()]
    assert not [word for word in words if not re.search(rf"\b{word}\b", code)]


def test_every_kind_of_value_is_in_its_reference() -> None:
    reference = (DOCS / "specs/values.md").read_text(encoding="utf-8")
    code = " ".join(re.findall(r"`[^`\n]+`", reference))
    # A word such as `given` is a class too, and the reference of the language has the words.
    kinds = [
        name
        for name in totum.__all__
        if name[0].isupper() and isinstance(getattr(totum, name), type)
    ]
    assert len(kinds) > 20
    assert not [kind for kind in kinds if not re.search(rf"\b{kind}\b", code)]


def test_every_option_of_the_command_is_in_its_reference(
    capsys: pytest.CaptureFixture[str],
) -> None:
    reference = (DOCS / "specs/command.md").read_text(encoding="utf-8")
    with pytest.raises(SystemExit):
        main(["--help"])
    options = set(re.findall(r"--[a-z][a-z-]+", capsys.readouterr().out)) - {"--help"}
    assert len(options) >= 7
    assert not [option for option in options if f"| `{option}" not in reference]


def test_every_program_is_found() -> None:
    assert len(PROGRAMS) == LEARN.count("```python")
    assert len(README_PROGRAMS) == README.count("```python")


@pytest.mark.parametrize(
    ("fails", "source"),
    [(bool(fails), source) for _, fails, source in PROGRAMS],
    ids=[title for title, _, _ in PROGRAMS],
)
def test_the_programs_to_learn_from_pass_or_fail_as_marked(fails: bool, source: str) -> None:
    result = check(source)
    problems = result.problems or run(result)
    assert bool(problems) is fails, problems


# What the text tells the reader to change in each program that fails.
REPAIRS = {
    "Balance a reaction": [("+ oxygen", "+ 2 * oxygen"), ("+ water", "+ 2 * water")],
    "Claim something": [("mass(ethanol) < mass(water)", "mass(ethanol) > mass(water)")],
    "Respect the limits of a law": [("100000 km/s", "100 km/s")],
}


def test_the_repairs_in_the_text_work() -> None:
    failing = {title: source for title, fails, source in PROGRAMS if fails}
    assert failing.keys() == REPAIRS.keys()
    for title, source in failing.items():
        for wrong, right in REPAIRS[title]:
            assert wrong in source
            source = source.replace(wrong, right)
        result = check(source)
        assert not result.problems, title
        assert not run(result), title


def test_the_program_that_specifies_mechanisms_proves_its_theorem() -> None:
    page = (DOCS / "specs/mechanisms.md").read_text(encoding="utf-8")
    (source,) = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    result = check(source)
    assert not result.problems, result.problems
    assert len(result.theorems) == 1


def test_the_programs_on_the_pages_of_the_language_pass(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Every program on a page of the reference, but the one that is meant to fail."""
    pages = sorted((DOCS / "specs/language").glob("*.md"))
    sources = [
        source
        for page in pages
        if page.name != "claims.md"
        for source in re.findall(
            r"^```python totum\n(.*?)^```", page.read_text(encoding="utf-8"), re.M | re.S
        )
    ]
    assert len(sources) == 8
    for source in sources:
        result = check(source)
        assert not result.problems, result.problems
        assert not run(result)
    printed = capsys.readouterr().out
    limits = (DOCS / "specs/language/limits.md").read_text(encoding="utf-8")
    assert f"```text\n{printed}```" in limits


def test_a_link_to_a_part_of_a_page_finds_its_heading() -> None:
    """A merge once left out two sections of a page, and only links to them were left."""

    def parts(page: Path) -> set[str]:
        text = re.sub(r"^ *```.*?^ *```", "", page.read_text(encoding="utf-8"), flags=re.M | re.S)
        names = re.findall(r"^#+ (.+)$", text, re.M)
        plain = [re.sub(r"\[([^]]+)\]\([^)]+\)", r"\1", name).lower() for name in names]
        return {re.sub(r"[^\w\- ]", "", name).strip().replace(" ", "-") for name in plain}

    checked = 0
    for page in sorted(DOCS.rglob("*.md")):
        links = re.findall(r"\]\(([^)#\s:]*)#([^)\s]+)\)", page.read_text(encoding="utf-8"))
        for name, part in links:
            target = (page.parent / name).resolve() if name else page
            if target.suffix == ".md":
                assert part in parts(target), f"{page.relative_to(DOCS)}: {name}#{part}"
                checked += 1
    assert checked > 50


def test_the_gravity_papers_link_to_library_theorems() -> None:
    research = DOCS / "research"
    assert "(gravity/papers.md)" in (research / "README.md").read_text(encoding="utf-8")
    page = (research / "gravity/papers.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| \[.*? \| ([^|]+) \|", page, re.M)
    assert len(rows) == 17

    cosmos = DOCS.parent / "src/lib/cosmos"
    theorems = {}
    for path in cosmos.glob("*.totum.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        theorems[path.name.removesuffix(".totum.py")] = {
            node.name
            for node in tree.body
            if isinstance(node, ast.FunctionDef)
            and any(
                (isinstance(mark, ast.Name) and mark.id == "theorem")
                or (
                    isinstance(mark, ast.Call)
                    and isinstance(mark.func, ast.Name)
                    and mark.func.id == "theorem"
                )
                for mark in node.decorator_list
            )
        }
    reference = re.compile(r"`(\w+)\.(\w+)`")
    for row in rows:
        assert reference.search(row), row
    for program, theorem in reference.findall(page):
        assert theorem in theorems.get(program, set()), f"{program}.{theorem}"


def test_each_rule_of_a_proof_file_has_one_row() -> None:
    """Two rows for one rule would say two things about what a checker has to ask."""
    page = (DOCS / "specs/certificates/rules.md").read_text(encoding="utf-8")
    rules = re.findall(r"^\| \[?`(\w+)`", page, re.M)
    assert "happens" in rules
    assert len(rules) == len(set(rules)), rules


def test_the_programs_that_specify_intervals_pass() -> None:
    pages = [DOCS / "specs/intervals.md", *sorted((DOCS / "specs/intervals").glob("*.md"))]
    page = "\n".join(path.read_text(encoding="utf-8") for path in pages)
    sources = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    assert len(sources) == 6
    for source in sources:
        result = check(source)
        assert not result.problems, result.problems
        assert result.theorems


def test_the_programs_that_specify_integrals_pass() -> None:
    pages = [DOCS / "specs/integrals.md", *sorted((DOCS / "specs/integrals").glob("*.md"))]
    page = "\n".join(path.read_text(encoding="utf-8") for path in pages)
    sources = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    assert sources
    for source in sources:
        result = check(source)
        assert not result.problems, result.problems
        assert not run(result)


def test_the_programs_that_specify_exp_and_log_pass() -> None:
    pages = [DOCS / "specs/exp-log.md", *sorted((DOCS / "specs/exp-log").glob("*.md"))]
    page = "\n".join(path.read_text(encoding="utf-8") for path in pages)
    sources = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    assert sources
    for source in sources:
        result = check(source)
        assert not result.problems, result.problems
        assert not run(result)


@pytest.mark.parametrize("source", README_PROGRAMS)
def test_each_program_in_the_readme_works_on_its_own(
    source: str, capsys: pytest.CaptureFixture[str]
) -> None:
    """If it prints something, the program says so in a comment."""
    result = check(source, "burn.totum.py")
    assert not result.problems, result.problems
    assert not run(result)
    for line in capsys.readouterr().out.splitlines():
        assert line in source


def test_the_readme_stays_an_introduction() -> None:
    """Each change once added a sentence for its feature, until nobody could read the whole."""
    where = "put it on the page of its feature; see 'The README' in AGENTS.md"
    assert len(README.splitlines()) <= 300, f"README.md is too long: {where}"
    prose = re.sub(r"^```.*?^```", "", README, flags=re.M | re.S)
    # What a reader sees: the words of a link, without its address.
    seen = re.sub(r"\]\([^)]*\)", "]", prose)
    blocks = [block for block in re.split(r"\n\s*\n", seen) if block and block[0] not in "|<-"]
    long = [block[:60] for block in blocks if len(block) > 600]
    assert not long, f"these paragraphs of README.md are too long: {long}; {where}"


def test_the_readme_repeats_what_the_eclipse_prints() -> None:
    program = DOCS.parent / "examples/experiments/eclipse_of_1919.totum.py"
    printed = re.findall(r"^#     (.*)$", program.read_text(encoding="utf-8"), re.M)
    assert "```text\n" + "\n".join(printed[:4]) + "\n```" in README


def test_the_finite_state_switch_proves_reachability_and_the_attractor(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    page = (DOCS / "specs/finite-states.md").read_text(encoding="utf-8")
    source = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)[0]
    monkeypatch.chdir(tmp_path)
    Path("switch.totum.py").write_text(source, encoding="utf-8")
    assert main(["--proofs", "switch.json", "switch.totum.py"]) == 0
    proof = certificates.check_file("switch.json")
    assert not proof.problems
    assert [claim[-1] for _, claims in proof.theorems for claim in claims] == [
        "1 can be reached from {0}",
        "the attractors are {1}",
    ]


def test_the_cell_walkthrough_replays_gene_enablement_and_the_network_claim(
    tmp_path: Path,
) -> None:
    page = (DOCS / "specs/cell-model-limits.md").read_text(encoding="utf-8")
    (source,) = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    program = tmp_path / "adh1.totum.py"
    program.write_text(source, encoding="utf-8")
    proofs = tmp_path / "proofs.json"
    assert main(["--no-sorry", "--proofs", str(proofs), str(program)]) == 0
    proof = certificates.check_file(proofs)
    assert not proof.problems
    theorems = dict(proof.theorems)
    (gene,) = theorems["adh1_enables_ethanol_oxidation"]
    (production,) = theorems["oxidation_cannot_sustain_acetaldehyde_output"]
    assert any(step.startswith("exact translation: the 'ADH1' coding sequence") for step in gene)
    assert any(step.startswith("exact Boolean rule: ") and "enabled" in step for step in gene)
    assert any(step.startswith("cited: 'Saccharomyces cerevisiae") for step in gene)
    assert "reaction 1: 'NAD+' + 'ethanol' -> 'NADH' + 'acetaldehyde' + 'proton'" in production
    assert production[-1].startswith(
        "'acetaldehyde' is not weakly producible from 'ethanol' by conservation of "
    )


def test_the_readme_shows_what_the_checker_says(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """The first program, as it is and with the mistake that the text describes."""
    monkeypatch.chdir(tmp_path)
    right = "burn = reaction(methane + 2 * oxygen >> carbon_dioxide + 2 * water)"
    wrong = "burn = reaction(methane + oxygen >> carbon_dioxide + water)"
    source = README_PROGRAMS[0]
    assert right in source
    assert f"`{wrong}`" in README
    for text, code in ((source, 0), (source.replace(right, wrong), 1)):
        Path("burn.totum.py").write_text(text, encoding="utf-8")
        assert main(["burn.totum.py"]) == code
        printed = capsys.readouterr()
        assert f"```text\n{(printed.out + printed.err).rstrip()}\n```" in README


@pytest.mark.parametrize(("page", "programs"), [("values", 4), ("command", 2), ("networks", 5)])
def test_the_programs_that_specify_values_networks_and_the_command_pass(
    page: str, programs: int
) -> None:
    text = (DOCS / f"specs/{page}.md").read_text(encoding="utf-8")
    sources = re.findall(r"^```python totum\n(.*?)^```", text, re.M | re.S)
    assert len(sources) == programs
    for source in sources:
        result = check(source)
        assert not result.problems, result.problems
        assert result.assertions
        assert not run(result)


# The programs behind what `docs/specs/command.md` shows the command printing.
BURN = """burn = balance(methane + oxygen >> carbon_dioxide + water)

assert charge(burn.reactants) == 0


@theorem
def nothing_is_lost():
    return mass(burn.reactants) == mass(burn.products)


@main
def burn_methane():
    print(burn)
"""
WRONG = """assert mass(water) == 18
assert charge(water) == 1, "water has no charge"
heavy = mass(watr)
assert mass(methane) > mass(water)
"""
RESTS = """electron_mass = measured("9.1093837139(28)e-31 kg", "nist-codata-2022")
x = unknown("x")

assert electron_mass < quantity("1e-30 kg")


@theorem
def a_number_above_one_is_below_its_square():
    with given(x > 1):
        return show(x**2 > x)
"""
PLAN = """known = [methane, ethane, propane, butane]


@theorem
def carbon_holds_few_hydrogens():
    \"\"\"A molecule of n carbons holds at most 2 n + 2 hydrogens.\"\"\"
    seen = all(count(H, m) <= 2 * count(C, m) + 2 for m in known)
    return seen and sorry("one more carbon makes room for at most two more hydrogens")
"""
FALL = """
def let_it_fall(height):
    \"\"\"Drop a stone and follow it in 1000 small steps until it lands.\"\"\"
    speed, fallen, time = quantity("0 m/s"), quantity("0 m"), quantity("0 s")
    step = sqrt(height / quantity("9.8 m s^-2")) / 1000
    while fallen < height:
        speed += quantity("9.8 m s^-2") * step
        fallen += speed * step
        time += step
    return time


@reduction(of=let_it_fall, tried=[quantity("1 m"), quantity("80 m")], within=exact("0.001"))
def fall_time(height):
    \"\"\"Without air, the time to fall grows as the square root of the height.\"\"\"
    return sqrt(2 * height / quantity("9.8 m s^-2"))
"""
SEARCH = """
@question(holds=["hydrogen <= 4 * carbon"], fails=["hydrogen >= 2 * carbon"])
def hydrocarbons():
    \"\"\"How many hydrogen atoms can carbon atoms hold?\"\"\"
    known = {"methane": methane, "ethane": ethane, "ethylene": ethylene, "benzene": benzene}
    return {name: {"carbon": count(C, m), "hydrogen": count(H, m)} for name, m in known.items()}


tried = record(hydrocarbons, "hydrocarbons.jsonl")
tried.try_claim("hydrogen <= 2 * carbon")
tried.try_claim("hydrogen <= 2 * carbon + 2")
"""
# Each run of the command that the page shows: its program, its options, and its exit code.
RUNS = [
    ("burn", BURN, [], 0),
    ("wrong", WRONG, [], 1),
    ("rests", RESTS, [], 0),
    ("rests", RESTS, ["--evidence"], 0),
    ("plan", PLAN, ["--sorries"], 0),
    ("search", SEARCH, ["--records"], 0),
]


@pytest.mark.parametrize(
    ("name", "source", "options", "code"),
    RUNS,
    ids=[" ".join([name, *options]) for name, _, options, _ in RUNS],
)
def test_the_command_prints_what_its_page_shows(
    name: str,
    source: str,
    options: list[str],
    code: int,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    reference = (DOCS / "specs/command.md").read_text(encoding="utf-8")
    monkeypatch.chdir(tmp_path)
    Path(f"{name}.totum.py").write_text(source, encoding="utf-8")
    if name == "search":
        # The page shows a record that was written before, as it is in a repository.
        assert main([f"{name}.totum.py"]) == 0
        assert "2 entries written to hydrocarbons.jsonl" in capsys.readouterr().out
        assert "`2 entries written to\nhydrocarbons.jsonl`" in reference
    assert main([*options, f"{name}.totum.py"]) == code
    printed = capsys.readouterr()
    assert f"```text\n{(printed.out + printed.err).rstrip()}\n```" in reference


def test_the_command_page_shows_what_each_option_refuses_and_adds(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    reference = (DOCS / "specs/command.md").read_text(encoding="utf-8")
    monkeypatch.chdir(tmp_path)
    for name, source in (("rests", RESTS), ("plan", PLAN), ("fall", FALL), ("search", SEARCH)):
        Path(f"{name}.totum.py").write_text(source, encoding="utf-8")

    assert main(["--proofs", "proofs.json", "rests.totum.py"]) == 0
    assert capsys.readouterr().out.splitlines()[-1] in reference
    assert main(["plan.totum.py"]) == 1
    assert "this program checks no claim" in capsys.readouterr().err
    assert main(["--no-sorry", "plan.totum.py"]) == 1
    assert "is not finished, still to show" in capsys.readouterr().err
    assert main(["--frozen", "search.totum.py"]) == 1
    assert "would change" in capsys.readouterr().err
    assert not Path("hydrocarbons.jsonl").exists()
    # How much time a formula saves depends on the machine, so only the rest of the line is held.
    assert main(["--reductions", "fall.totum.py"]) == 0
    first, compared = capsys.readouterr().out.splitlines()
    assert first in reference
    assert compared.split(", about")[0] in reference


def test_the_command_prints_the_guide_for_agents_and_checks_nothing(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(["--llms"]) == 0
    printed = capsys.readouterr().out
    assert printed.startswith("# Totum, in full")
    assert "totum --llms" in printed
    assert "### acids" in printed
    assert (
        "- theorem `aggregate_moments_give_exact_normal_equations`\n"
        "  - parameter `count`: number of observations"
    ) in printed


def test_the_guide_for_agents_says_what_to_do_when_the_package_has_no_copy_and_no_pages(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr("totum.cli.__file__", str(tmp_path / "src/totum/cli.py"))
    assert main(["--llms"]) == 1
    error = capsys.readouterr().err
    assert "neither llms-full.txt nor the pages to make it from" in error


def test_the_command_still_asks_for_a_path_without_the_option_for_agents(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with pytest.raises(SystemExit) as stopped:
        main([])
    assert stopped.value.code == 2
    assert "the following arguments are required: paths" in capsys.readouterr().err


def test_the_capability_page_names_every_public_language_word() -> None:
    reference = (DOCS / "specs/capabilities.md").read_text(encoding="utf-8")
    names = reference.split("## Language names\n", 1)[1]
    named = set(re.findall(r"`([A-Za-z][A-Za-z_0-9]*)`", names))
    assert named == set(totum.__all__)


def test_the_causal_structure_decision_shows_a_conditional_first_hit(
    tmp_path: Path,
) -> None:
    index = (DOCS / "specs/README.md").read_text(encoding="utf-8")
    links = re.findall(r"\]\((\.\./adr/\d+-causal-structure\.md)\)", index)
    assert len(links) == 1, "link the causal structure decision from the specifications index"
    page = (DOCS / "specs" / links[0]).read_text(encoding="utf-8")
    (source,) = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    program = tmp_path / "focusing.totum.py"
    program.write_text(source, encoding="utf-8")

    proof = tmp_path / "proofs.json"
    assert main(["--no-sorry", "--proofs", str(proof), str(program)]) == 0
    replay = certificates.check_file(proof)
    assert not replay.problems
    [(_, [lines])] = replay.theorems
    assert lines[-1] == (
        "so, at the start or later, unless the motion ends first: "
        "q == 0 and -lam - 2 * q0 + lam0 >= 0"
    )

    without_convergence = check(source.replace(", ricci >= 0", ""))
    assert [problem.message for problem in without_convergence.problems] == [
        "'q' may rise more slowly than '1/2': its change is 1/2 + q^2 sigma2 + q^2 ricci"
    ]


def test_field_and_first_order_decision_is_linked_from_the_reference_and_index() -> None:
    decision = "0105-fields-of-unknown-shape-and-first-order-parts.md"
    reference = (DOCS / "specs/language.md").read_text(encoding="utf-8")
    # The limits are on two pages, and the limits of proofs for every case hold the decision.
    limits = "".join(
        (DOCS / "specs/language" / page).read_text(encoding="utf-8")
        for page in ("limits.md", "proof-limits.md")
    )
    index = (DOCS / "adr/README.md").read_text(encoding="utf-8")
    assert f"](../adr/{decision})" in reference.split("- [Limits]", 1)[1]
    assert f"](../../adr/{decision})" in limits
    assert f"]({decision})" in index
    assert (DOCS / "adr" / decision).is_file()
