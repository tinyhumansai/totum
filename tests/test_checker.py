import ast
import json
import os
import subprocess
import sys
from pathlib import Path
from textwrap import dedent
from types import ModuleType

import pytest

from totum import certificates
from totum.checker import check, check_file, run
from totum.cli import _certified, main
from totum.exactness import without_floats
from totum.records import frozen
from totum.witness import Book

EXAMPLES = Path(__file__).parent.parent / "examples"
HEADER = "from totum import *\n"


def problems(body: str) -> list[tuple[int, str]]:
    return [(p.line, p.message) for p in check(HEADER + body).problems]


def test_the_command_checks_and_starts_examples(capsys: pytest.CaptureFixture[str]) -> None:
    """The command, on two of them. Every one is checked and started in a test of its own below."""
    assert main([str(EXAMPLES / f"{name}.totum.py") for name in ("combustion", "redox")]) == 0
    output = capsys.readouterr().out
    assert "combustion.totum.py: ok (3 assertions, 2 theorems)" in output
    assert "C3H8 + 5 O2 -> 3 CO2 + 4 H2O" in output
    assert "redox.totum.py: ok (2 assertions, 1 theorems)" in output


def test_a_program_is_given_every_name_of_totum_without_importing_it() -> None:
    burn = "burn = reaction(2 * hydrogen + oxygen >> 2 * water)\n"
    result = check(burn + 'assert mass(water) == exact("18.015")\n')
    assert result.ok
    assert len(result.assertions) == 1


def test_a_program_that_imports_totum_is_checked_as_one_that_does_not() -> None:
    body = "atoms = sorted(name for name, x in vars().items() if isinstance(x, Structure))\n"
    given, imported = check(body), check(HEADER + body)
    assert given.ok and imported.ok
    assert given.names["atoms"] == imported.names["atoms"]
    assert "Fe" in given.names["atoms"]


def test_evidence_says_a_theorem_rests_on_an_outside_module(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    source = (
        "import fractions\nimport random\n"
        "@theorem\ndef a_number_is_positive():\n    return fractions.Fraction(1) > 0\n"
    )
    path = tmp_path / "outside.totum.py"
    path.write_text(source, encoding="utf-8")
    result = check(source)
    assert result.ok
    assert result.imports == {"fractions", "random"}
    [evidence] = result.evidence
    assert evidence.outside_modules == {"random"}
    assert main(["--evidence", str(path)]) == 0
    assert "[computed, outside; outside modules: random]" in capsys.readouterr().out


def test_records_direct_imports_of_integer_math_without_an_outside_label() -> None:
    result = check("from math import comb as choose\nassert choose(4, 2) == 6")
    assert result.ok
    assert result.imports == {"math"}
    assert not result.outside_imports
    mixed = check("from math import comb, sqrt\nassert comb(4, 2) == 6")
    assert mixed.outside_imports == {"math"}


def test_records_qualified_imports_from_an_allowed_package() -> None:
    result = check("import collections.abc\nfrom collections import abc, defaultdict")
    assert result.ok
    assert result.imports == {"collections", "collections.abc"}
    assert not result.outside_imports


def test_records_an_outside_module_reexported_by_an_allowed_package(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setitem(vars(sys.modules["collections"]), "extra", ModuleType("outside"))
    result = check("from collections import extra")
    assert result.ok
    assert result.imports == {"collections", "outside"}
    assert result.outside_imports == {"outside"}


def test_strict_flag_refuses_numpy_through_cached_library_dependencies(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setitem(sys.modules, "numpy", ModuleType("numpy"))
    (tmp_path / "helper.totum.py").write_text("import numpy\n", encoding="utf-8")
    (tmp_path / "bridge.totum.py").write_text('_helper = use("helper")\n', encoding="utf-8")
    path = tmp_path / "checked.totum.py"
    path.write_text(
        dedent(
            """
            _bridge = use("bridge")
            x = unknown("x")

            @theorem
            def a_positive_number_stays_positive_after_adding_one():
                with given(x > 0):
                    return show(x + 1 > 0)
            """
        ),
        encoding="utf-8",
    )

    # The helper and bridge can come from the in-process cache on the second check.
    for _ in range(2):
        result = check_file(path)
        assert result.ok
        assert result.imports == {"numpy"}
        assert result.outside_imports == {"numpy"}
        [theorem] = result.theorems
        assert _certified(theorem, result, path)

    assert main(["--certified", str(path)]) == 1
    message = capsys.readouterr().err
    assert "is not certified" in message
    assert "numpy" in message


def test_certified_replay_rejects_a_proof_mixed_with_python_logic(tmp_path: Path) -> None:
    source = (
        "x = unknown('x')\n"
        "@theorem\ndef mixed():\n"
        "    with given(x > 0):\n"
        "        return show(x > 0) and True\n"
    )
    path = tmp_path / "mixed.totum.py"
    path.write_text(source, encoding="utf-8")
    result = check(source, str(path))
    assert result.ok
    [theorem] = result.theorems
    assert not _certified(theorem, result, path)


def test_certifies_a_direct_proof_with_an_exact_decorator_example(tmp_path: Path) -> None:
    source = (
        'distance = unknown("distance", "m")\n'
        'sample = [distance == quantity("1 m")]\n'
        "@theorem(example=sample)\n"
        "def positive_after_a_step():\n"
        '    with given(distance > quantity("0 m")):\n'
        '        return show(distance + quantity("1 m") > quantity("0 m"))\n'
    )
    path = tmp_path / "decorated.totum.py"
    path.write_text(source, encoding="utf-8")
    result = check(source, str(path))
    assert result.ok
    [theorem] = result.theorems
    assert result.direct_proofs.get(id(theorem)) is theorem
    assert _certified(theorem, result, path)


def test_certified_mode_rejects_a_rebound_proof_word(tmp_path: Path) -> None:
    path = tmp_path / "rebound.totum.py"
    path.write_text(
        dedent(
            """
            x = unknown("x")
            prove = show

            def show(claim):
                return prove(x**2 >= 0)

            @theorem
            def unrelated():
                return show(x < x)
            """
        ),
        encoding="utf-8",
    )
    assert main(["--certified", str(path)]) == 1


def test_strict_flag_refuses_a_theorem_that_rests_on_numpy(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setitem(sys.modules, "numpy", ModuleType("numpy"))
    (tmp_path / "search.totum.py").write_text("search = __import__('numpy')\n", encoding="utf-8")
    path = tmp_path / "claim.totum.py"
    path.write_text(
        "search = use('search')\nx = unknown('x')\n"
        "@theorem\ndef nonnegative():\n    return show(x**2 >= 0)\n",
        encoding="utf-8",
    )
    assert main(["--certified", str(path)]) == 1
    assert "theorem 'nonnegative' is not certified and imports numpy" in capsys.readouterr().err


def test_evidence_labels_a_claim_that_uses_a_law(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    path = tmp_path / "claim.totum.py"
    path.write_text(
        '@law\ndef positive(case):\n    """Check that the input is above zero."""\n'
        "    return case > 0\n"
        "@theorem\ndef positive_here():\n    return positive(1)\n",
        encoding="utf-8",
    )
    assert main(["--evidence", str(path)]) == 0
    assert "theorem 'positive_here': rests on laws [computed, law]" in capsys.readouterr().out


def test_a_name_a_program_defines_takes_the_place_of_the_one_it_was_given() -> None:
    result = check(
        "water = 3\nassert water == 3\n\ndef mass(x):\n    return x\n\nassert mass(2) == 2\n"
    )
    assert result.ok


def test_a_name_that_is_given_to_one_program_is_not_changed_for_the_next() -> None:
    assert check("water = 3\n").ok
    assert check('assert mass(water) == exact("18.015")\n').ok


def test_a_misspelt_name_is_reported_on_its_line() -> None:
    assert [(p.line, p.message) for p in check("x = 1\nburn = molecul(H * 2)\n").problems] == [
        (2, "NameError: name 'molecul' is not defined")
    ]


def test_reports_every_false_theorem() -> None:
    claim = "@theorem\ndef {}():\n    return {}\n"
    body = claim.format("a", False) + claim.format("b", True) + claim.format("c", False)
    result = check(HEADER + body)
    assert [p.message for p in result.problems] == ["theorem 'a' is false", "theorem 'c' is false"]
    assert [t.name for t in result.theorems] == ["b"]


def test_reports_every_false_assertion() -> None:
    result = check(HEADER + "assert mass(O) == 16, 'weigh it'\nassert 1 +  1 == 2\nassert H == O\n")
    assert [(p.line, p.message) for p in result.problems] == [
        (2, "this is false: mass(O) == 16 (weigh it)"),
        (4, "this is false: H == O"),
    ]
    assert len(result.assertions) == 1


def test_a_program_whose_only_theorem_is_sorry_fails_with_what_to_add(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "unfinished.totum.py"
    program.write_text(HEADER + "@theorem\ndef unfinished():\n    return sorry('a proof')\n")
    assert main([str(program)]) == 1
    assert capsys.readouterr().err == (
        f"{program}:4: error: this program checks no claim; add a checked instance, a lemma, "
        "or an assertion\n"
    )


def test_a_program_whose_theorems_only_inherit_or_leave_gaps_fails(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "unfinished.totum.py"
    program.write_text(
        HEADER + "@theorem\ndef unfinished():\n    return sorry('a proof')\n"
        "@theorem\ndef conclusion():\n    return unfinished()\n"
    )
    assert main([str(program)]) == 1
    assert capsys.readouterr().err == (
        f"{program}:4: error: this program checks no claim; add a checked instance, a lemma, "
        "or an assertion\n"
    )
    assert main(["--sorries", str(program)]) == 0
    assert "waiting for it: theorem 'conclusion'" in capsys.readouterr().out


def test_a_sorry_plan_with_one_checked_step_still_passes(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "plan.totum.py"
    program.write_text(
        HEADER + "assert mass(water) > 18\n"
        "@theorem\ndef unfinished():\n    return sorry('a proof')\n"
        "@theorem\ndef conclusion():\n    return unfinished()\n"
    )
    assert main([str(program)]) == 0
    assert capsys.readouterr().out == (
        f"{program}: not finished (1 assertions, 2 theorems; resting 2 on sorry)\n"
    )


def test_a_goal_in_an_uncalled_function_is_reported() -> None:
    result = check(
        HEADER + "def claim_goal():\n    return mass(water) > 18\n"
        "@theorem\ndef unfinished():\n    return sorry('a proof')\n"
    )
    assert [(problem.line, problem.message) for problem in result.problems] == [
        (2, "goal 'claim_goal' is never called by a theorem; call it from a theorem")
    ]


def test_an_assertion_must_be_true_or_false() -> None:
    """Python would accept these, because a number or a pair in brackets counts as true."""
    [(_, number), (_, pair)] = problems("assert mass(O)\nassert (H == O, 'message')\n")
    assert number == "'assert mass(O)' must be True or False, not Fraction(15999, 1000)"
    assert "must be True or False, not (False, 'message')" in pair


def test_an_unbalanced_reaction_stops_the_check_at_its_line() -> None:
    [(line, message)] = problems(
        "x = 1\nbad = reaction(molecule(H * 2) >> molecule(H * 2 + O))\nundefined"
    )
    assert line == 3
    assert message == "not balanced: H2 -> H2O\n  O: 0 on the left, 1 on the right"


def test_reports_python_errors() -> None:
    assert problems("missing") == [(2, "NameError: name 'missing' is not defined")]
    [(line, message)] = problems("def (")
    assert line == 2
    assert message.startswith("invalid syntax")


def test_rejects_floats_before_running_anything() -> None:
    [(line, message)] = problems("undefined\nmass(H * 2 + O) == 18.015")
    assert line == 3
    assert message == '18.015 is a rounded float; write exact("18.015") instead'


def test_dividing_whole_numbers_is_exact() -> None:
    """Python would round each of these to a float, and then give the wrong answer."""
    body = """
        assert 1 / 10 + 2 / 10 == 3 / 10
        assert mass(water) == 18015 / 1000
        assert 10**-1 + 2 * 10**-1 == 3 * 10**-1
        tenth = 1
        tenth /= 10
        small = 10
        small **= -1
        assert tenth + 2 * small == exact("0.3")
        shares = [n / 10 for n in (1, 2)]
        assert sum(shares) == 3 / 10
    """
    assert problems(dedent(body)) == []
    assert problems("assert 1 / 10 + 2 / 10 > 3 / 10") == [
        (2, "this is false: 1 / 10 + 2 / 10 > 3 / 10")
    ]


def test_dividing_part_of_something_in_place_is_spelled_out() -> None:
    [(line, message)] = problems("x = [1]\nx[0] /= 2")
    assert line == 3
    assert message == "write x = x / y in full, because /= works only on a plain name"


def test_division_by_zero_says_so() -> None:
    assert problems("x = 1\nx / 0") == [(3, "division by zero")]
    assert problems("0 ** -1") == [(2, "division by zero")]


def test_a_root_must_be_asked_for_by_name() -> None:
    [(line, message)] = problems("assert 2 ** (1 / 2) > 1")
    assert line == 2
    assert message == "2 to the power 1/2 is not exact; use sqrt(x), or exp(y * log(x)) for x ** y"


@pytest.mark.parametrize(
    "claim",
    [
        'float("0.1") + float("0.2") > float("0.3")',
        "0 < math.sqrt(2) < 2",
        "mass(water) * math.pi != 1",
        "complex(0, 1) ** 2 == -1",
        '[float("0.1") + float("0.2")] > [float("0.3")]',
        '(1, (float("0.1"), 2)) != (1, (2, 2))',
        '{float("0.1"): 1} == {1: float("0.1")}',
        'exact("0.3") not in [float("0.3")]',
        "math.pi in {1: 2}",
    ],
)
def test_a_float_from_anywhere_cannot_be_compared(claim: str) -> None:
    for body in (f"assert {claim}", f"@theorem\ndef t():\n    return {claim}"):
        [(_, message)] = problems(f"import math\n{body}")
        assert "is a rounded float, so it cannot be compared" in message


def test_rejects_imaginary_numbers_before_running_anything() -> None:
    """Python rounds these two to the same number."""
    assert problems("assert 9007199254740992j == 9007199254740993j") == [
        (2, "9007199254740992j is a rounded complex number; write amplitude(0, ...) instead"),
        (2, "9007199254740993j is a rounded complex number; write amplitude(0, ...) instead"),
    ]


def test_a_line_nested_too_deeply_is_reported_at_its_line() -> None:
    [(line, message)] = problems("x = 1\nassert " + " + ".join(["1"] * 900) + " == 900")
    assert line == 3
    assert message == "this is nested too deeply to check; split it into shorter steps"


def test_floats_may_still_be_printed(capsys: pytest.CaptureFixture[str]) -> None:
    assert problems("print(float(mass(water)) / 2)") == []
    assert capsys.readouterr().out == "9.0075\n"


def test_command_reports_location_and_fails(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "bad.totum.py"
    program.write_text(HEADER + "Xx\n")
    assert main([str(program)]) == 1
    assert f"{program}:2: error: NameError: name 'Xx' is not defined" in capsys.readouterr().err


def test_command_rejects_wrong_names_missing_files_and_empty_folders(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "plain.py").write_text("raise SystemExit('this must not run')")
    assert main([str(tmp_path / "plain.py"), str(tmp_path / "no.totum.py"), str(tmp_path)]) == 1
    errors = capsys.readouterr().err
    assert "must end in '.totum.py'" in errors
    assert "cannot read this file" in errors
    assert "no *.totum.py programs here" in errors


def test_refuses_programs_with_the_old_suffix_and_names_the_new_one(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    old = tmp_path / "burn.chem.py"
    old.write_text(HEADER + "raise SystemExit('this must not run')\n")
    [problem] = check_file(old).problems
    assert problem.message == (
        "programs end in '.totum.py' now: rename 'burn.chem.py' to 'burn.totum.py'"
    )

    # A folder that holds only old programs does not pass as empty, or as checked.
    assert main([str(tmp_path)]) == 1
    errors = capsys.readouterr().err
    assert f"{old}:1: error: programs end in '.totum.py' now" in errors
    assert "no *.totum.py programs here" not in errors


def test_the_documented_unit_test_reports_what_the_docs_say(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    guide = (EXAMPLES.parent / "docs/specs/language/claims.md").read_text(encoding="utf-8")
    section = guide.split("## Unit tests")[1].split("\n## ")[0]
    program = section.split("```python totum\n")[1].split("```")[0]
    expected = section.split("```text\n")[1].split("```")[0]
    (tmp_path / "water.totum.py").write_text(program, encoding="utf-8")
    monkeypatch.chdir(tmp_path)
    assert main(["water.totum.py"]) == 1
    assert capsys.readouterr().err == expected


PRINTS = "@main\ndef start():\n    print('started')\n"


def test_main_starts_last_wherever_it_is_written(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "a.totum.py"
    program.write_text(HEADER + "@main\ndef start():\n    print(x)\n\nprint('loading')\nx = 42\n")
    assert main([str(program)]) == 0
    assert capsys.readouterr().out == f"loading\n42\n{program}: ok (0 theorems)\n"


def test_main_does_not_start_if_any_claim_is_false(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    program = tmp_path / "a.totum.py"
    program.write_text(HEADER + PRINTS + "assert 1 == 2\n")
    assert main([str(program)]) == 1
    shown = capsys.readouterr()
    assert shown.out == ""
    assert shown.err == f"{program}:5: error: this is false: 1 == 2\n"


def test_main_starts_only_in_the_program_that_is_run(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Whether another program used it first makes no difference."""
    (tmp_path / "b.totum.py").write_text(HEADER + PRINTS)
    (tmp_path / "a.totum.py").write_text(HEADER + "b = use('b')\n")
    assert main([str(tmp_path / "a.totum.py")]) == 0
    assert "started" not in capsys.readouterr().out
    assert main([str(tmp_path)]) == 0
    assert capsys.readouterr().out.count("started") == 1


def test_an_error_in_main_is_reported_at_its_line_and_stays_there(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Another program that uses this one does not start it, so it is not affected."""
    body = "@main\ndef start():\n    reaction(hydrogen >> water)\n"
    (tmp_path / "a.totum.py").write_text(HEADER + body)
    (tmp_path / "b.totum.py").write_text(HEADER + "use('a')\n")
    assert main([str(tmp_path)]) == 1
    shown = capsys.readouterr()
    assert f"{tmp_path / 'a.totum.py'}:4: error: not balanced: H2 -> H2O" in shown.err
    assert "a.totum.py: ok" not in shown.out
    assert "b.totum.py: ok" in shown.out


def test_a_program_has_one_main_that_is_easy_to_find() -> None:
    message = "a program has only one @main, and it is not inside anything else"
    assert problems(PRINTS + PRINTS) == [(6, message)]
    assert problems("if True:\n    @main\n    def start():\n        pass") == [(4, message)]


def test_main_takes_no_arguments() -> None:
    [(_, message)] = problems("@main\ndef start(steps):\n    pass")
    assert message == "'start' is where the program starts, so it takes no arguments"


def test_claims_do_not_hide_in_main() -> None:
    assert problems("@main\ndef start():\n    for n in (1, 2):\n        assert n == 1") == [
        (5, "move this assert out of @main, which is skipped when another program uses this")
    ]


def test_asking_for_none_does_not_look_through_a_list() -> None:
    """It ran for every number in a long table, in the middle of the busiest loops."""
    assert "__comparable__" not in ast.unparse(without_floats(ast.parse("x is None").body[0]))
    assert "__comparable__" in ast.unparse(without_floats(ast.parse("x is y").body[0]))
    assert problems("import math\nassert (math.pi is None) == False") == []


def test_floats_deep_in_a_collection_are_still_found() -> None:
    for held in ("[1, [2, (3, math.pi)]]", "{1: [math.pi]}", "{math.pi: 1}", "[None, math.pi]"):
        [(_, message)] = problems(f"import math\nassert {held} != 1")
        assert "is a rounded float, so it cannot be compared" in message


def _printed_in_comment(path: Path) -> str:
    """The output a program's comment says it prints, from the line `# Prints:` on."""
    lines = path.read_text(encoding="utf-8").splitlines()
    start = lines.index("# Prints:") + 1
    comment = []
    for line in lines[start:]:
        if not line.startswith("#"):
            break
        comment.append(line.removeprefix("#").removeprefix("     ").rstrip())
    while comment and not comment[-1]:
        comment.pop()
    return "\n".join(comment[1:] if comment and not comment[0] else comment) + "\n"


def test_the_printed_comment_is_read_as_utf8_whatever_the_locale() -> None:
    """Without an encoding, a machine set to ASCII could not read the non-ASCII comments."""
    ascii_locale = {**os.environ, "LC_ALL": "C", "PYTHONUTF8": "0", "PYTHONCOERCECLOCALE": "0"}
    code = (
        "import sys; sys.path.insert(0, sys.argv[1]); from pathlib import Path;"
        "from test_checker import _printed_in_comment;"
        "print(len(_printed_in_comment(Path(sys.argv[2]))))"
    )
    done = subprocess.run(
        [
            sys.executable,
            "-c",
            code,
            str(Path(__file__).parent),
            str(EXAMPLES / "shortcuts.totum.py"),
        ],
        env=ascii_locale,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert done.returncode == 0, done.stderr


@pytest.mark.parametrize("path", sorted(EXAMPLES.rglob("*.totum.py")), ids=lambda path: path.name)
def test_each_example_starts_from_its_main_and_shows_what_it_prints(
    path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Nothing is shown before it starts, so its `@main` is the one place to look.

    The `# Prints:` comment above `@main` is the real output, so a reader need not run it. Some
    examples take seconds, so each runs only once for all of this: what `totum --no-sorry --proofs`
    would refuse is checked here too, so that CI need not run them again.
    """
    with frozen():
        result = check_file(path)
    assert result.problems == []
    assert result.unproved == []  # an example has no step of a proof still missing
    assert result.main is not None
    assert capsys.readouterr().out == ""
    with frozen():  # A record beside an example must already say all that the example finds.
        assert run(result) == []
    assert result.unproved == []  # nor does its @main leave one, as `--no-sorry` checks after it
    printed = capsys.readouterr().out
    assert printed
    # The comment cannot keep spaces at the end of a line, so neither side compares them.
    assert [line.rstrip() for line in printed.splitlines()] == _printed_in_comment(
        path
    ).splitlines()
    # Each proof about every case is written down, and checked again from what was written.
    book = Book()
    for theorem in result.theorems:
        book.add(theorem, str(path))
    assert certificates.check(json.loads(json.dumps(book.data()))).problems == []
