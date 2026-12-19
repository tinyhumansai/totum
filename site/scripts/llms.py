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
from pathlib import Path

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
   gives an exact fraction. A number that was measured is written `measured("9.1(2) g", "source")`,
   and its source is required. `sqrt`, `exp`, `log`, `sin`, `cos`, and `pi` give bounded quantities.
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
            ("docs/specs/language/claims.md", ""),
            ("docs/specs/language/laws.md", ""),
            ("docs/specs/language/limits.md", ""),
            ("docs/specs/values.md", ""),
            ("docs/specs/linear-motions.md", ""),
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
        ],
    ),
    (
        "The library",
        [
            (
                "docs/specs/world.md",
                "The map of every program in the library: its laws, its range, and its status.",
            ),
            ("docs/specs/ranges.md", ""),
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
        "by name, to keep this file short; read the program for what each shows.",
        "",
    ]
    for layer, covers in layers.items():
        programs = sorted((ROOT / "src/lib" / layer).glob("*.totum.py"))
        lines += [f"## {layer}", "", covers, ""]
        for program in programs:
            tree = ast.parse(program.read_text(encoding="utf-8"))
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
            proved = [node.name for node in functions if _marked(node, "theorem")]
            if proved:
                lines.append(f"- theorems: {', '.join(proved)}")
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
