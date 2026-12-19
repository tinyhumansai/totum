import ast
from pathlib import Path

import totum
from totum import certificates
from totum.checker import check
from totum.witness import Book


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
    program = (
        'x = unknown("x")\n'
        "@theorem\n"
        "def positive():\n"
        "    with given(x > 0, example=[x == 1]):\n"
        "        return show(x > 0)\n"
    )
    result = check("from totum.prelude import *\n" + program)
    assert result.ok, result.problems
    [theorem] = result.theorems
    book = Book()
    assert book.add(theorem)
    data = book.data()
    assert data["statements"][0]["witness"] == [[0, "1"]]
    assert not certificates.check(data).problems

    result = check("from totum import *\n" + program)
    assert result.ok, result.problems
