"""Makes `llms.txt` and `llms-full.txt`, which tell an agent how to write and check a program.

`llms.txt` is a short map of links, in the form of https://llmstxt.org. It lists documents and not
programs, so it changes rarely, and it is checked in. `llms-full.txt` holds the text of the core
documents and an index of every library program with its laws and theorems, so that an agent can
read all of it at once. It changes with every program, so it is never checked in: the site build
and the build of the wheel make it fresh (`hatch_build.py`), and `totum --llms` prints it.

Everything is made from the documents, the docstrings of the library, and the addresses in
`site/package.json` and `pyproject.toml`. The script uses only the standard library.

    python3 site/scripts/llms.py          write llms.txt after a page it links to changed
    python3 site/scripts/llms.py full     print llms-full.txt

A test checks that the checked-in `llms.txt` is not out of date.
"""

import ast
import json
import re
import sys
import tomllib
from collections.abc import Iterator
from pathlib import Path
from symtable import symtable

ROOT = Path(__file__).parent.parent.parent
SHORT = ROOT / "llms.txt"

SITE = json.loads((ROOT / "site/package.json").read_text(encoding="utf-8"))["homepage"]
REPOSITORY = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"][
    "urls"
]["Repository"]
RAW = REPOSITORY.replace("https://github.com/", "https://raw.githubusercontent.com/") + "/main/"
TREE = REPOSITORY + "/tree/main/"

SUMMARY = (
    "Totum is a programming language, embedded in Python, for stating and checking science. "
    "A program is a `*.totum.py` file that makes claims about chemistry, physics, or biology, "
    "with exact arithmetic, units, bounded errors, and proofs. The `totum` command runs it "
    "and names each false claim by file and line. "
    "The laws of nature come with it, written in the language, in its standard library."
)

GUIDE = """\
## How to write and check a program

1. A program is a Python file whose name ends in `.totum.py`. Every word of Totum, every element
   (`H`, `C`, `O`, ...), and every common molecule (`water`, `methane`, ...) is in scope without an
   import. Another program, or a program of the library, is brought in with `use("name")`.
2. Check it with `totum file.totum.py` (or `uvx totum file.totum.py`, or
   `python -m totum file.totum.py`).
   Each problem is printed as `file:line: error: message`, and the exit code is 1. Fix the program
   and check it again, until the line says `ok`. A folder stands for every program inside it.
3. Stay exact. A float literal such as `18.015` is refused before anything runs: write
   `exact("18.015")`, or `quantity("18.015 g/mol")` for a number with a unit. `/` of whole numbers
   gives an exact fraction. Register a citation with `source("scale", "Scale calibration")`, then
   write `measured("9.1(2) g", "scale")`. The words `sqrt`, `exp`, `log`, `sin`, `cos`, and `pi`
   give bounded quantities.
4. Say what is claimed. `assert` outside a function checks a claim, and every false one is
   reported. `@theorem` marks a function that returns `True` or `False` with a docstring that says
   what it shows. `@law` states a rule of nature, and `@law(when=...)` gives the range in which it
   holds, outside which using it is an error. `@main` marks the one function that starts the
   program.
5. Never make a claim pass by weakening it. Do not widen a tolerance, drop a data point, delete a
   theorem, or use `sorry(...)` for a step that can be shown. If a claim is false, find out
   whether the formula, its range, or the measurement is wrong, and say so. If the user asked
   for something that
   is false, tell the user.
6. `totum --evidence file.totum.py` says what each claim rests on: measurements, assumptions, or
   proofs. The checker says that a claim holds, and not that it is the claim the user meant, so read
   the theorems.
7. Checking a program runs it as Python, with everything the account may do. Check only programs
   that you trust.
8. Find a word in the vocabulary tables, and a law in the library index at the end of this file.
   `totum --llms` prints this whole file, for an agent that has the package and no network.
"""

# Each section of `llms.txt`: its title, then the files in it, each with a description for the case
# where its own front matter has none.
LINKS: list[tuple[str, list[tuple[str, str]]]] = [
    (
        "Start here",
        [
            ("README.md", "What Totum is, with a first program."),
            ("docs/learn.md", ""),
            ("docs/specs/language.md", ""),
            ("docs/specs/tables.md", ""),
            ("docs/specs/networks.md", ""),
        ],
    ),
    (
        "Reference",
        [
            ("docs/specs/language/vocabulary.md", ""),
            ("docs/specs/language/chemistry.md", ""),
            ("docs/specs/language/numbers.md", ""),
            ("docs/specs/language/functions.md", ""),
            ("docs/specs/language/claims.md", ""),
            ("docs/specs/language/laws.md", ""),
            ("docs/specs/language/limits.md", ""),
            ("docs/specs/language/proof-limits.md", ""),
            ("docs/specs/values.md", ""),
            ("docs/specs/linear-motions.md", ""),
            ("docs/specs/rounds.md", ""),
            ("docs/specs/hopf.md", ""),
            ("docs/specs/command.md", ""),
            ("docs/specs/capabilities.md", ""),
            (
                "docs/specs/cell-model-limits.md",
                "What cell models establish, how they compare with data, and genome privacy.",
            ),
            (
                "docs/research/gaps/README.md",
                "A dated audit of current capabilities and open gaps.",
            ),
            ("docs/research/gravity/papers.md", ""),
        ],
    ),
    (
        "The library",
        [
            (
                "docs/specs/world.md",
                "The map of every program in the library: its laws, its range, and its status.",
            ),
            ("docs/specs/world/foundations.md", ""),
            ("docs/specs/world/particles.md", ""),
            ("docs/specs/world/quantum.md", ""),
            ("docs/specs/world/information.md", ""),
            ("docs/specs/world/nuclei.md", ""),
            ("docs/specs/world/atoms.md", ""),
            ("docs/specs/world/chemistry.md", ""),
            ("docs/specs/world/biochemistry.md", ""),
            ("docs/specs/world/genetics.md", ""),
            ("docs/specs/world/cells.md", ""),
            ("docs/specs/world/life.md", ""),
            ("docs/specs/world/bulk.md", ""),
            ("docs/specs/world/fields.md", ""),
            ("docs/specs/world/motion.md", ""),
            ("docs/specs/world/astronomy.md", ""),
            ("docs/specs/world/cosmos.md", ""),
            ("docs/specs/world/earth.md", ""),
            ("docs/specs/ranges.md", ""),
            (
                "docs/specs/ranges/fields.md",
                "Ranges for transmission lines, waveguides, cavities, and Gaussian beams.",
            ),
            ("docs/specs/ranges/radiation-and-plasma.md", ""),
            ("docs/specs/ranges/cosmology.md", ""),
            ("docs/specs/ranges/compressible-flow.md", ""),
            ("src/lib/README.md", "The library's layers, and how `use` finds a program."),
        ],
    ),
    (
        "Examples",
        [
            (
                "examples/README.md",
                "Complete programs, each starting from `@main` and checked in CI.",
            )
        ],
    ),
    (
        "Optional",
        [
            ("docs/prove.md", ""),
            ("docs/specs/every-case.md", ""),
            ("docs/specs/sorry.md", ""),
            ("docs/specs/records.md", ""),
            (
                "AGENTS.md",
                "The rules for working on this repository: what to run, and what never to do.",
            ),
        ],
    ),
]

# The documents of `llms-full.txt`, in order.
CORE = [
    "docs/specs/language.md",
    "docs/specs/language/vocabulary.md",
    "docs/specs/language/chemistry.md",
    "docs/specs/language/numbers.md",
    "docs/specs/language/claims.md",
    "docs/specs/language/laws.md",
    "docs/specs/language/limits.md",
    "docs/specs/language/proof-limits.md",
    "docs/specs/values.md",
    "docs/specs/tables.md",
    "docs/specs/networks.md",
    "docs/specs/command.md",
    "docs/learn.md",
    "docs/prove.md",
]


def _read(path: str) -> str:
    return (ROOT / path).read_text(encoding="utf-8")


def _split(source: str) -> tuple[str, str]:
    """The description in the front matter of a document, and the rest of it."""
    found = re.match(r"---\n(.*?)\n---\n+", source, re.DOTALL)
    if found is None:
        return "", source
    described = re.search(r"^description: (.+)$", found[1], re.MULTILINE)
    return (described[1].strip() if described else ""), source[found.end() :]


def _title(body: str, path: str) -> str:
    found = re.search(r"^# (.+)$", body, re.MULTILINE)
    if found is None:
        raise ValueError(f"{path} has no title")
    return found[1].strip()


def short() -> str:
    """The text of `llms.txt`."""
    lines = ["# Totum", "", f"> {SUMMARY}", ""]
    lines += [
        "Write a program, save it as `name.totum.py`, and check it with `totum name.totum.py` "
        "(`uvx totum` needs no install). Each problem is printed as `file:line: error: message`. "
        'Never weaken a claim to make it pass. Floats are refused: write `exact("18.015")`.',
        "",
        "The whole guide, in one file for a model to read at once: "
        f"[llms-full.txt]({SITE}llms-full.txt). "
        "With the package installed, `totum --llms` prints the same text.",
        "",
    ]
    for section, files in LINKS:
        lines += [f"## {section}", ""]
        for path, fallback in files:
            description, body = _split(_read(path))
            lines.append(f"- [{_title(body, path)}]({RAW}{path}): {description or fallback}")
        lines.append("")
    lines += [
        "## Decisions",
        "",
        f"- [Architecture decision records]({TREE}docs/adr): why the language is the way it is, "
        "one numbered page per decision.",
        "",
        "## Site",
        "",
        f"- [The documentation site]({SITE}): the same pages, with a playground that checks "
        "programs in the browser.",
        f"- [llms-full.txt]({SITE}llms-full.txt): this guide, the core documents, and an index "
        "of the library.",
        "",
    ]
    return "\n".join(lines)


def _sentence(text: str | None) -> str:
    """The first sentence of a docstring, on one line."""
    if not text:
        return ""
    paragraph = " ".join(text.strip().split("\n\n")[0].split())
    return re.split(r"(?<=[.!?])\s+(?=[A-Z`])", paragraph)[0]


def _marked(node: ast.FunctionDef, word: str) -> bool:
    for decorator in node.decorator_list:
        call = decorator.func if isinstance(decorator, ast.Call) else decorator
        if isinstance(call, ast.Name) and call.id == word:
            return True
    return False


def _literal_text(node: ast.AST | None) -> str | None:
    return node.value if isinstance(node, ast.Constant) and isinstance(node.value, str) else None


def _unknown_description(node: ast.AST, constructors: set[str]) -> tuple[str, str, str] | None:
    """Read one direct call's name, role and meaning from literals."""
    if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Name):
        return None
    if node.func.id not in constructors:
        return None
    keywords = {one.arg: one.value for one in node.keywords}
    if None in keywords or any(isinstance(arg, ast.Starred) for arg in node.args):
        return None
    name = _literal_text(node.args[0] if node.args else keywords.get("name"))
    if not name:
        return None
    if node.func.id == "measured_unknown":
        return name, "constant", "measured constant"
    role_arg = node.args[6] if len(node.args) > 6 else keywords.get("role")
    role = "parameter" if role_arg is None else _literal_text(role_arg)
    description = _literal_text(node.args[7] if len(node.args) > 7 else keywords.get("description"))
    meaning = " ".join((description or "").split())
    if role in {"state", "parameter", "constant", "tolerance", "derived"} and meaning:
        return name, role, meaning
    return None


def _in_scope(node: ast.AST) -> Iterator[ast.AST]:
    """Walk a scope without entering nested function or class bodies."""
    yield node
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
        return
    for child in ast.iter_child_nodes(node):
        yield from _in_scope(child)


def _binding_changes(statement: ast.stmt) -> Iterator[str]:
    """Names this module statement can replace or remove."""
    for node in _in_scope(statement):
        if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            yield node.id
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            yield from (alias.asname or alias.name.partition(".")[0] for alias in node.names)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            yield node.name


def _theorems(source: str, tree: ast.Module, filename: str) -> Iterator[str]:
    """The names of the theorems and descriptions available directly from their source."""
    module = symtable(source, filename, "exec")
    constructors = {"unknown", "measured_unknown"} - {
        symbol.get_name() for symbol in module.get_symbols() if symbol.is_assigned()
    }
    functions = {(scope.get_name(), scope.get_lineno()): scope for scope in module.get_children()}
    module_unknowns: dict[str, tuple[str, str, str]] = {}
    plain = []
    for node in tree.body:
        if not isinstance(node, ast.AnnAssign) or node.value is not None:
            for binding in _binding_changes(node):
                module_unknowns.pop(binding, None)
        if isinstance(node, (ast.Assign, ast.AnnAssign)) and node.value is not None:
            entry = _unknown_description(node.value, constructors)
            if entry is not None:
                targets = node.targets if isinstance(node, ast.Assign) else [node.target]
                for target in targets:
                    if isinstance(target, ast.Name):
                        module_unknowns[target.id] = entry
        if not isinstance(node, ast.FunctionDef) or not _marked(node, "theorem"):
            continue
        scope = functions[node.name, node.lineno]
        used = {
            symbol.get_name()
            for symbol in scope.get_symbols()
            if symbol.is_global() and symbol.is_referenced()
        }
        available = (constructors & used) - {
            symbol.get_name() for symbol in scope.get_symbols() if symbol.is_assigned()
        }
        declared = [
            entry
            for statement in node.body
            for part in _in_scope(statement)
            if (entry := _unknown_description(part, available)) is not None
        ]
        unknowns = dict.fromkeys(
            [entry for binding, entry in module_unknowns.items() if binding in used] + declared
        )
        if unknowns:
            yield f"- theorem `{node.name}`"
            for name, role, description in unknowns:
                yield f"  - {role} `{name}`: {description}"
        else:
            plain.append(node.name)
    if plain:
        yield f"- theorems: {', '.join(plain)}"


def _layers() -> dict[str, str]:
    """Each library layer, with its introduction from that layer's README."""
    layers: dict[str, str] = {}
    for readme in sorted((ROOT / "src/lib").glob("*/README.md")):
        lines = readme.read_text(encoding="utf-8").splitlines()
        title = readme.parent.name
        introduction = []
        started = False
        for line in lines:
            if not line.strip() or (line.startswith("# ") and not started):
                continue
            if line.startswith("|") or line.startswith("## "):
                break
            started = True
            introduction.append(line.strip())
        layers[title] = " ".join(introduction) or title
    return layers


def library() -> str:
    """An index of the library: each program, with its laws and theorems."""
    layers = _layers()
    lines = [
        "# The library",
        "",
        "Each program is in `src/lib/<layer>/<name>.totum.py`. Bring one in by name alone, as in "
        '`use("gases")`. Each law has the first sentence of its docstring. Theorems are listed '
        "by name, with declared roles and meanings where the source gives them directly.",
        "",
    ]
    for layer, covers in layers.items():
        programs = sorted((ROOT / "src/lib" / layer).glob("*.totum.py"))
        lines += [f"## {layer}", "", covers, ""]
        for program in programs:
            source = program.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(program))
            lines += [
                f"### {program.name.removesuffix('.totum.py')}",
                "",
                _sentence(ast.get_docstring(tree)),
                "",
            ]
            functions = [node for node in tree.body if isinstance(node, ast.FunctionDef)]
            for node in (node for node in functions if _marked(node, "law")):
                said = _sentence(ast.get_docstring(node))
                lines.append(f"- law `{node.name}`{': ' + said if said else ''}")
            lines.extend(_theorems(source, tree, str(program)))
            if lines[-1] != "":
                lines.append("")
    return "\n".join(lines)


def decisions() -> str:
    """The title of each decision record."""
    lines = ["# Decisions", "", f"Each is a page in `docs/adr/` of {REPOSITORY}.", ""]
    for file in sorted((ROOT / "docs/adr").glob("0*.md")):
        lines.append(f"- {file.name}: {_title(file.read_text(encoding='utf-8'), str(file))}")
    return "\n".join(lines) + "\n"


def full() -> str:
    """The text of `llms-full.txt`."""
    parts = [f"# Totum, in full\n\n> {SUMMARY}\n\n{GUIDE}"]
    for path in CORE:
        _, body = _split(_read(path))
        parts.append(f"<!-- source: {path} -->\n\n{body.strip()}\n")
    parts += [decisions(), library()]
    return "\n---\n\n".join(parts).rstrip("\n") + "\n"


if __name__ == "__main__":
    if sys.argv[1:] == ["full"]:
        sys.stdout.write(full())
    elif sys.argv[1:] == []:
        SHORT.write_text(short(), encoding="utf-8")
    else:
        sys.exit("usage: llms.py [full]")
