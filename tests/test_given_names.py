import ast
import subprocess
import sys
from pathlib import Path
from textwrap import dedent

import totum


def test_the_stub_lists_every_given_name() -> None:
    stub = Path(totum.__file__).with_name("prelude.pyi")
    tree = ast.parse(stub.read_text(encoding="utf-8"))
    names = {
        alias.asname or alias.name
        for node in tree.body
        if isinstance(node, ast.ImportFrom) and node.module == "totum"
        for alias in node.names
    }

    assert names == set(totum.__all__)


def test_editor_import_preserves_given_for_checked_theorems() -> None:
    # Start before the checker has cached the implicit names.
    result = subprocess.run(
        [
            sys.executable,
            "-c",
            dedent(
                r'''
                import totum.prelude
                from totum.checker import check

                program = """
                x = unknown("x")

                @theorem
                def positive():
                    with given(x > 0, example=[x == 1]):
                        return show(x > 0)
                """

                for source in (program, "from totum.prelude import *\n" + program):
                    result = check(source)
                    assert result.ok, result.problems
                    assert len(result.theorems) == 1
                '''
            ),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr
