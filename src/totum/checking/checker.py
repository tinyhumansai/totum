"""Checking a `*.totum.py` program by running it.

A program is ordinary Python and is executed with full privileges, so only check
programs you trust.
"""

import ast
import builtins
from collections.abc import Iterator
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field
from functools import cache, cached_property
from pathlib import Path
from types import ModuleType, SimpleNamespace
from typing import Any

import totum
from totum.certificates.work import unbounded
from totum.checking.evidence import Evidence, Sorry, gather, left_out
from totum.checking.library_inputs import check_numbers, guard_arguments
from totum.errors import ChemError, TheoremError
from totum.language.laws import Law
from totum.language.programs import Main
from totum.language.theorems import _PROVING, Theorem
from totum.laws.reductions import Reduction
from totum.numbers.balls import PRECISION, Keeping
from totum.numbers.exactness import FUNCTIONS, without_floats
from totum.numbers.sources import Source, _source_scope
from totum.prover import _Choice, refused_here, set_aside
from totum.prover.branches import _Made, every_path
from totum.prover.second_run import with_pi_bounds_if_needed
from totum.search.questions import Question
from totum.search.records import Record, opened

SUFFIX = ".totum.py"
"""What the name of every program ends with."""

OLD_SUFFIX = ".chem.py"
"""What programs ended with before Totum was named, which are refused with the new name to use."""


@cache
def _given() -> dict[str, Any]:
    """Every name of Totum, which each program is given as if it began with `from totum import *`.

    `totum` is read here, when a program is checked, as it is still loading when this module is.
    """
    return {name: getattr(totum, name) for name in totum.__all__}


@dataclass(frozen=True)
class Problem:
    """Something wrong with a program, and the line it is on."""

    line: int
    message: str


@dataclass
class Result:
    """The outcome of checking a program."""

    theorems: list[Theorem] = field(default_factory=list)
    laws: list[Law] = field(default_factory=list)
    reductions: list[Reduction] = field(default_factory=list)
    questions: list[Question] = field(default_factory=list)
    records: list[Record] = field(default_factory=list)
    assertions: list[Evidence] = field(default_factory=list)
    left_out: list[Sorry] = field(default_factory=list)
    """Every step that this program left out, with `sorry`."""
    problems: list[Problem] = field(default_factory=list)
    main: Main | None = None
    """Where the program starts. Checking does not call it; `run` does."""
    names: dict[str, Any] = field(default_factory=dict)
    _sources: dict[str, Source] = field(default_factory=dict, repr=False, kw_only=True)
    choices: list[_Choice] = field(default_factory=list)
    """The comparisons whose answers made the formulas that this program defines. A program that
    uses it takes them on, so that a motion of its own asks them again."""
    imports: set[str] = field(default_factory=set)
    """The qualified module names imported while checking this program and its dependencies."""
    outside_imports: set[str] = field(default_factory=set)
    """The imports outside the documented subset of helpers."""
    main_imports: set[str] = field(default_factory=set)
    """The modules imported while running this program's entry point."""
    main_outside_imports: set[str] = field(default_factory=set)
    """The entry point's imports outside the documented subset of helpers."""
    direct_proofs: dict[int, Theorem] = field(default_factory=dict)
    """Theorem objects that returned a proof directly through the original Totum words."""

    @cached_property
    def public(self) -> SimpleNamespace:
        """What the program defines for others to use: every name that has no leading `_`."""
        shown = {name: value for name, value in self.names.items() if not name.startswith("_")}
        return SimpleNamespace(**shown)

    @property
    def evidence(self) -> list[Evidence]:
        """What each assertion and theorem that passed rests on."""
        return [*self.assertions, *(theorem.evidence for theorem in self.theorems)]

    @property
    def checks_no_claim(self) -> bool:
        """Whether theorems exist but none is finished and no instance or assertion passed."""
        return (
            bool(self.theorems)
            and not self.assertions
            and all(
                theorem.evidence.sorry and not theorem.instance_checked for theorem in self.theorems
            )
        )

    @property
    def unproved(self) -> list[Sorry]:
        """Every step missing here, or in a theorem from elsewhere that a claim here uses."""
        relied = (gap for evidence in self.evidence for gap in evidence.sorry)
        return sorted({*self.left_out, *relied}, key=lambda gap: (gap.file, gap.line, gap.why))

    @property
    def ok(self) -> bool:
        """Whether the program had no problems."""
        return not self.problems


_IMPORT_SCOPE: ContextVar[tuple[set[str], set[str]] | None] = ContextVar(
    "import_scope", default=None
)


@contextmanager
def _import_scope(imports: set[str], outside: set[str]) -> Iterator[None]:
    """Collect imports made during this program's execution, including in another program."""
    token = _IMPORT_SCOPE.set((imports, outside))
    try:
        yield
    finally:
        _IMPORT_SCOPE.reset(token)


def _take_imports(imports: set[str], outside: set[str]) -> None:
    """Record imports in the active program even when a used program's function makes them."""
    scope = _IMPORT_SCOPE.get()
    if scope is not None:
        observed, observed_outside = scope
        observed.update(imports)
        observed_outside.update(outside)


def check_file(path: Path) -> Result:
    """Check the program in a file."""
    if path.name.endswith(OLD_SUFFIX):
        new = path.name.removesuffix(OLD_SUFFIX) + SUFFIX
        message = f"programs end in '{SUFFIX}' now: rename '{path.name}' to '{new}'"
        return Result(problems=[Problem(1, message)])
    if not path.name.endswith(SUFFIX):
        return Result(problems=[Problem(1, f"the name of a program must end in '{SUFFIX}'")])
    try:
        source = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        return Result(problems=[Problem(1, f"cannot read this file: {error}")])
    return check(source, str(path))


@unbounded()
def check(source: str, filename: str = "<totum>") -> Result:
    """Check a program. Every false theorem or assertion is reported; other errors stop it.

    The prover runs here, and calls functions of the second checker as it searches: those calls
    spend no budget (`certificates.work.unbounded`), so that a long session does not weaken its
    proofs. A check of written proofs that a program asks for still has a budget for each
    statement.
    """
    result = Result()
    try:
        tree = ast.parse(source, filename)
    except (SyntaxError, ValueError) as error:
        line = getattr(error, "lineno", None) or 1
        result.problems.append(Problem(line, f"invalid syntax: {error}"))
        return result
    result.problems.extend(_unreached_goals(tree))

    # A float such as 18.015 is not exactly 18.015, so a true theorem would look false.
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            text = ast.get_source_segment(source, node)
            message = f'{text} is a rounded float; write exact("{text}") instead'
            result.problems.append(Problem(node.lineno, message))
        elif isinstance(node, ast.Constant) and isinstance(node.value, complex):
            text = ast.get_source_segment(source, node)
            message = f"{text} is a rounded complex number; write amplitude(0, ...) instead"
            result.problems.append(Problem(node.lineno, message))
    # Found before running anything, because a misplaced `@main` would otherwise just never start.
    start, misplaced = _find_main(tree)
    result.problems += misplaced
    if result.problems:
        return result
    proof_words = {
        node.lineno: words
        for node in tree.body
        if isinstance(node, ast.FunctionDef) and (words := _direct_proof_words(node))
    }
    try:
        tree.body = [without_floats(statement) for statement in tree.body]
    except SyntaxError as error:
        result.problems.append(Problem(error.lineno or 1, error.msg))
        return result

    # Exactly what `from totum import *` would bring in, so a program may start with it or not.
    namespace = result.names = {
        "__name__": "__main__",
        "__file__": filename,
        **_given(),
        **FUNCTIONS,
    }
    from totum.checking.library import LIBRARY

    if Path(filename).resolve().is_relative_to(LIBRARY.resolve()):
        namespace["__library_numbers__"] = check_numbers
        for statement in tree.body:
            if isinstance(statement, ast.FunctionDef) and not statement.name.startswith("_"):
                guard_arguments(statement)
    safe_builtins = dict(vars(builtins))
    original_import = builtins.__import__

    def record_import(
        name: str,
        globals: dict[str, Any] | None = None,
        locals: dict[str, Any] | None = None,
        fromlist: tuple[str, ...] = (),
        level: int = 0,
    ) -> object:
        """Record imports made by the program, including dynamic `__import__` calls."""
        module = original_import(name, globals, locals, fromlist, level)
        qualified = module.__name__ if level else name
        modules = {qualified}
        if isinstance(module, ModuleType):
            modules.update(
                value.__name__
                for word in fromlist or ()
                if isinstance(value := vars(module).get(word), ModuleType)
            )
        untrusted = {
            module_name
            for module_name in modules
            if not _allows_import(module_name, fromlist if module_name == qualified else ())
        }
        _take_imports(modules, untrusted)
        return module

    safe_builtins["__import__"] = record_import
    namespace["__builtins__"] = safe_builtins
    # Others share what is found, so it must not depend on how many digits the first one wanted.
    with (
        Keeping(PRECISION),
        _source_scope(result._sources),
        _import_scope(result.imports, result.outside_imports),
        opened() as records,
        left_out() as result.left_out,
        set_aside() as result.choices,
    ):
        for statement in tree.body:
            try:
                if isinstance(statement, ast.Assert):
                    result.assertions.append(
                        _check_assertion(statement, source, filename, namespace)
                    )
                else:
                    code = compile(ast.Module([statement], type_ignores=[]), filename, "exec")
                    names = proof_words.get(statement.lineno)
                    direct = names and all(namespace.get(name) is _given()[name] for name in names)
                    exec(code, namespace)
                    if direct and isinstance(statement, ast.FunctionDef):
                        candidate = namespace[statement.name]
                        if isinstance(candidate, Theorem):
                            result.direct_proofs[id(candidate)] = candidate
                    if statement is start and isinstance(found := namespace[start.name], Main):
                        result.main = found
            except TheoremError as error:
                result.problems.append(Problem(statement.lineno, str(error)))
            except Exception as error:
                result.problems.append(_problem(error, filename))
                # Later statements may need what this one failed to define, so more errors mislead.
                break
        # A claim that was refused for what it changed outside itself stays refused, even if the
        # program caught the error and went on.
        said = {problem.message for problem in result.problems}
        result.problems += [Problem(line, why) for line, why in refused_here() if why not in said]
    result.records = records
    result.theorems = [value for value in namespace.values() if isinstance(value, Theorem)]
    result.laws = [value for value in namespace.values() if isinstance(value, Law)]
    result.questions = [
        value
        for value in namespace.values()
        if isinstance(value, Question) and value.made_in == filename
    ]
    result.problems += _wrong(records)
    # Programs give the reductions of others names of their own, and those were tried there.
    result.reductions = [
        value
        for value in namespace.values()
        if isinstance(value, Reduction) and value.made_in == filename
    ]
    for evidence in result.evidence:
        evidence.outside_modules.update(result.outside_imports)
    return result


def _unreached_goals(tree: ast.Module) -> list[Problem]:
    """Report goal functions that no theorem calls, directly or through another function."""
    functions = {node.name: node for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)}
    roots = {
        node.name
        for node in functions.values()
        if any(_is_theorem_decorator(decorator) for decorator in node.decorator_list)
    }
    calls = {
        name: {
            node.func.id
            for node in ast.walk(function)
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
        }
        for name, function in functions.items()
    }
    reached = set(roots)
    pending = list(roots)
    while pending:
        for called in calls[pending.pop()] - reached:
            if called in functions:
                reached.add(called)
                pending.append(called)
    return [
        Problem(
            function.lineno, f"goal '{name}' is never called by a theorem; call it from a theorem"
        )
        for name, function in functions.items()
        if name.endswith("_goal") and name not in reached
    ]


def _is_theorem_decorator(decorator: ast.expr) -> bool:
    """Whether this decorator is `theorem`, with or without keyword arguments."""
    target = decorator.func if isinstance(decorator, ast.Call) else decorator
    return ast.unparse(target) in ("theorem", "totum.theorem")


_ALLOWED_IMPORTS = frozenset(
    {
        "array",
        "bisect",
        "collections",
        "copy",
        "dataclasses",
        "fractions",
        "functools",
        "itertools",
        "operator",
        "textwrap",
        "types",
        "zlib",
        "totum",
    }
)

_EXACT_MATH = frozenset({"comb", "factorial", "gcd", "isqrt", "lcm", "perm"})


def _allows_import(module: str, names: tuple[str, ...] = ()) -> bool:
    """Whether an import is inside the trust boundary, including exact integer math helpers."""
    return module.split(".", 1)[0] in _ALLOWED_IMPORTS or (
        module == "math" and bool(names) and all(name in _EXACT_MATH for name in names)
    )


@unbounded()
def run(result: Result) -> list[Problem]:
    """Start a checked program from its `@main`, if it has one, and return what went wrong.

    Keep the entry point's imports apart from the imports observed while checking.
    Other programs can still use this one if its `@main` fails.
    """
    if result.main is None or not result.ok:
        return []
    with (
        _source_scope(result._sources.copy()),
        _import_scope(result.main_imports, result.main_outside_imports),
        opened() as records,
        left_out() as gaps,
    ):
        try:
            result.main.start()
        except Exception as error:
            return [_problem(error, result.names["__file__"])]
    result.records += records
    result.left_out += gaps
    return _wrong(records)


def _wrong(records: list[Record]) -> list[Problem]:
    """What records still say that does not hold up, after the program could try it again."""
    return [
        Problem(
            kept.line,
            f"the record {kept.name} is wrong: {problem}; "
            "take out that line, or try the claim again",
        )
        for kept in records
        for problem in kept.problems
    ]


def _direct_proof_words(function: ast.FunctionDef) -> set[str]:
    """The Totum words that a direct theorem uses, including any enclosing givens."""
    if len(function.decorator_list) != 1:
        return set()
    decorator = function.decorator_list[0]
    if isinstance(decorator, ast.Name) and decorator.id == "theorem":
        pass
    elif (
        isinstance(decorator, ast.Call)
        and isinstance(decorator.func, ast.Name)
        and decorator.func.id == "theorem"
        and not decorator.args
        and len(decorator.keywords) == 1
        and decorator.keywords[0].arg == "example"
        and _simple_example(decorator.keywords[0].value)
    ):
        # This instance is checked at run time, but never stands in for the proof
        # written in the function body or replayed from the certificate.
        pass
    else:
        return set()
    body = function.body
    if ast.get_docstring(function) is not None:
        body = body[1:]
    contexts: list[ast.Call] = []
    while len(body) == 1 and isinstance(body[0], ast.With):
        scope = body[0]
        for item in scope.items:
            context = item.context_expr
            if (
                item.optional_vars is not None
                or not isinstance(context, ast.Call)
                or not isinstance(context.func, ast.Name)
                or context.func.id != "given"
            ):
                return set()
            contexts.append(context)
        body = scope.body
    if len(body) != 1 or not isinstance(body[0], ast.Return):
        return set()
    proof = body[0].value
    if not isinstance(proof, ast.Call) or not isinstance(proof.func, ast.Name):
        return set()
    # The network predicates can also be used in ordinary computed tests.
    if proof.func.id not in (*_PROVING, "cannot_make", "essential"):
        return set()
    words = {"theorem", proof.func.id}
    arithmetic_calls = {"exact", "quantity", "sqrt", "exp", "log", "sin", "cos"}
    for expression in (*contexts, proof):
        for node in ast.walk(expression):
            if isinstance(node, ast.Call):
                if not isinstance(node.func, ast.Name):
                    return set()
                if node is not expression and node.func.id not in arithmetic_calls:
                    return set()
                words.add(node.func.id)
            elif not isinstance(
                node,
                (
                    ast.Name,
                    ast.Load,
                    ast.Constant,
                    ast.keyword,
                    ast.Compare,
                    ast.cmpop,
                    ast.BinOp,
                    ast.operator,
                    ast.UnaryOp,
                    ast.unaryop,
                    ast.List,
                    ast.Tuple,
                    ast.Dict,
                ),
            ):
                return set()
    return words


def _simple_example(value: ast.expr) -> bool:
    """Whether a theorem example is named or a literal list of exact assignments."""
    if isinstance(value, ast.Name):
        return True
    return isinstance(value, ast.List | ast.Tuple) and all(
        isinstance(item, ast.Compare)
        and len(item.ops) == len(item.comparators) == 1
        and isinstance(item.ops[0], ast.Eq)
        and isinstance(item.left, ast.Name)
        and isinstance(item.comparators[0], ast.Constant)
        and isinstance(item.comparators[0].value, int | str)
        for item in value.elts
    )


def _find_main(tree: ast.Module) -> tuple[ast.FunctionDef | None, list[Problem]]:
    """Find the function marked `@main`, and whatever would silently never run."""
    marked = [
        node
        for node in ast.walk(tree)
        if isinstance(node, ast.FunctionDef)
        and any(ast.unparse(mark) in ("main", "totum.main") for mark in node.decorator_list)
    ]
    start = next((node for node in marked if node in tree.body), None)
    problems = [
        Problem(node.lineno, "a program has only one @main, and it is not inside anything else")
        for node in marked
        if node is not start
    ]
    if start is not None:
        message = "move this assert out of @main, which is skipped when another program uses this"
        asserts = (node for node in ast.walk(start) if isinstance(node, ast.Assert))
        problems += [Problem(node.lineno, message) for node in asserts]
    return start, problems


def _problem(error: Exception, filename: str) -> Problem:
    """Describe an error that stopped a program, named by the first public class that it is a kind
    of, as a reader can look that one up: a refusal of the second checker for work or size, of the
    private class `_TooMuchWork`, reads as the `Refused` that it is (ADR 129)."""
    text = str(error) if isinstance(error, ChemError) else f"{_public_name(error)}: {error}"
    return Problem(_line_of(error, filename), text)


def _public_name(error: BaseException) -> str:
    """The name of the first class of an error, its own or one that it derives from, that is not
    private. A private class is a kind of that one, and only that one is documented."""
    return next(kind.__name__ for kind in type(error).__mro__ if not kind.__name__.startswith("_"))


def _check_assertion(
    statement: ast.Assert, source: str, filename: str, namespace: dict[str, Any]
) -> Evidence:
    """Hold an `assert` to the same standard as a theorem: it must be `True`, not just truthy."""
    claim = " ".join((ast.get_source_segment(source, statement.test) or "").split())
    code = compile(ast.Expression(statement.test), filename, "eval")

    def wrong(answer: object) -> str | None:
        if not isinstance(answer, bool):
            return f"'assert {claim}' must be True or False, not {answer!r}"
        if answer:
            return None
        reason = ""
        if statement.msg is not None:
            message = eval(compile(ast.Expression(statement.msg), filename, "eval"), namespace)
            reason = f" ({message})"
        return f"this is false: {claim}{reason}"

    def attempt(made: _Made) -> Evidence:
        with gather(f"assert {claim}", code) as evidence:
            every_path(
                f"'assert {claim}'",
                code,
                evidence,
                lambda: eval(code, namespace),
                wrong,
                (namespace, []),
                made,
            )
        return evidence

    return with_pi_bounds_if_needed(attempt, code, (namespace, []))


def _line_of(error: Exception, filename: str) -> int:
    """The innermost line of the program that an error passed through."""
    line = 1
    trace = error.__traceback__
    while trace is not None:
        if trace.tb_frame.f_code.co_filename == filename:
            line = trace.tb_lineno
        trace = trace.tb_next
    return line
