"""Two audits of the source of the second checker that hold its budgets sound (ADR 129).

A budget can only turn an acceptance into a refusal if nothing catches a refusal and goes on, and
it bounds the work only if every number of a formula is worked out by an operation that is charged.
So these read every module of `certificates/`: each `except` is one of a known few, which refuse
or raise again, and no module but `polynomials` and `work` combines the numbers of a formula
itself, by the idioms that such code takes.
"""

import ast
from collections import Counter
from pathlib import Path

from totum import certificates

FOLDER = Path(certificates.__file__).parent

_CERTIFICATE_CHECKS = (
    ("box_roots", "check_krawczyk_certificate"),
    ("crystallographic", "check_crystallographic_certificate"),
    ("exponentials", "check_exponential_certificate"),
    ("exponentials", "check_linear_motion_certificate"),
    ("finite_states", "check_markov_certificate"),
    ("finite_states", "check_state_certificate"),
    ("linear_programs", "check_linear_program_certificate"),
    ("lyapunov", "check_instability_certificate"),
    ("lyapunov", "check_routh_hurwitz_certificate"),
    ("lyapunov", "check_stability_certificate"),
    ("rank_certificates", "check_partial_derivative_certificate"),
    ("rank_certificates", "check_rank_certificate"),
    ("spectral_certificates", "check_spectral_certificate"),
)
"""The public checks of a certificate that say False for one that is refused, for any reason."""


_HANDLERS = {
    **{
        site: (1, "a certificate that is refused, or not well formed, is False")
        for site in _CERTIFICATE_CHECKS
    },
    ("driver", "_printed"): (2, "a refused print is raised again, with the theorem's name"),
    ("driver", "law"): (2, "a law refused for work is not written; another stops the laws"),
    ("driver", "add"): (1, "a statement that cannot be read is refused, and the next is checked"),
    ("driver", "_checked_file"): (1, "a file that cannot be read is a problem of the file"),
    ("formulas", "_run_change"): (1, "a step of a change that is done gives its rate"),
    ("files", "_check_stream"): (2, "a file that cannot be read, or asks too much, is refused"),
    ("files", "_cached_report"): (1, "a verdict on disk that cannot be read is not used"),
    ("files", "_write_cached_report"): (2, "a verdict that cannot be written is not kept"),
    ("files", "check_file"): (2, "a file that cannot be opened is refused; a verdict is not kept"),
    ("shapes", "_waited"): (1, "a step of a walk that is done gives its answer"),
    ("stream", "_value"): (1, "a statement nested too deep is read past, and then refused"),
    ("printing", "_run_words"): (1, "a step of the words that is done gives them"),
    ("work", "_measured"): (1, "data that json cannot write is measured part by part"),
}
"""Each function of the checker that catches anything, how many handlers it has, and why it may."""


def _functions(tree: ast.Module) -> list[tuple[str, ast.FunctionDef | ast.AsyncFunctionDef]]:
    """Each function of a module, by its name, outer functions first, and nested ones too."""
    found: list[tuple[str, ast.FunctionDef | ast.AsyncFunctionDef]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef | ast.AsyncFunctionDef):
            found.append((node.name, node))
    return found


def _handlers() -> Counter[tuple[str, str]]:
    """How many `except` handlers, and `suppress` blocks, each function of each module has, nested
    functions apart."""
    found: Counter[tuple[str, str]] = Counter()
    for path in sorted(FOLDER.glob("*.py")):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for name, function in _functions(tree):
            inner = {
                id(node)
                for child in ast.walk(function)
                if child is not function and isinstance(child, ast.FunctionDef)
                for node in ast.walk(child)
            }
            for node in ast.walk(function):
                if id(node) in inner:
                    continue
                if isinstance(node, ast.ExceptHandler):
                    found[path.stem, name] += 1
                # `contextlib.suppress` catches too, with no `except` of its own.
                if isinstance(node, ast.withitem) and "suppress" in ast.unparse(node.context_expr):
                    found[path.stem, name] += 1
    return found


def test_each_except_of_the_checker_refuses_or_raises_again() -> None:
    """Nothing turns a refusal into a value: each handler is one of these, and a new one fails."""
    assert _handlers() == Counter({site: count for site, (count, _) in _HANDLERS.items()})


def test_a_public_check_of_a_certificate_says_false_and_nothing_else_when_it_refuses() -> None:
    for module, public in _CERTIFICATE_CHECKS:
        tree = ast.parse((FOLDER / f"{module}.py").read_text(encoding="utf-8"))
        [function] = [node for name, node in _functions(tree) if name == public]
        [handler] = [node for node in ast.walk(function) if isinstance(node, ast.ExceptHandler)]
        assert [ast.unparse(node) for node in handler.body] == ["return False"], public
        assert handler.type is not None and "Refused" in ast.unparse(handler.type), public


# --- Numbers of a formula. --------------------------------------------------------------------


_ARITHMETIC = (ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod, ast.Pow)


def _is_zero(node: ast.AST) -> bool:
    """Whether a node is `Fraction()` or `Fraction(0)`."""
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "Fraction"
        and (not node.args or (isinstance(node.args[0], ast.Constant) and node.args[0].value == 0))
    )


def _is_term(node: ast.AST) -> bool:
    """Whether a node is `terms.get(term, Fraction(...))`: the number of a term of a formula, or
    zero for a term that it has not got yet."""
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Attribute)
        and node.func.attr == "get"
        and len(node.args) == 2
        and isinstance(node.args[1], ast.Call)
        and isinstance(node.args[1].func, ast.Name)
        and node.args[1].func.id == "Fraction"
    )


def _combined() -> set[tuple[str, str, str]]:
    """Each place outside `polynomials` and `work` that combines numbers of a formula itself, by
    module, function and what it does: a term's number added into a dict of terms, or a sum begun
    at zero and added to with `+`, `+=` and the other operators."""
    found: set[tuple[str, str, str]] = set()
    for path in sorted(FOLDER.glob("*.py")):
        if path.stem in ("polynomials", "work"):
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for name, function in _functions(tree):
            zeros = {
                target.id
                for node in ast.walk(function)
                if isinstance(node, ast.Assign) and _is_zero(node.value)
                for each in node.targets
                for target in ast.walk(each)
                if isinstance(target, ast.Name)
            }
            for node in ast.walk(function):
                if isinstance(node, ast.BinOp) and isinstance(node.op, _ARITHMETIC):
                    for side in (node.left, node.right):
                        if _is_term(side):
                            found.add((path.stem, name, "a term's number"))
                        if isinstance(side, ast.Name) and side.id in zeros:
                            found.add((path.stem, name, "a sum from zero"))
                if (
                    isinstance(node, ast.AugAssign)
                    and isinstance(node.op, _ARITHMETIC)
                    and isinstance(node.target, ast.Name)
                    and node.target.id in zeros
                ):
                    found.add((path.stem, name, "a sum from zero"))
    return found


def test_no_module_combines_the_numbers_of_a_formula_itself() -> None:
    """Every number of a formula is worked out by a primitive or by `work`'s charged operations
    (ADR 129): no module adds a term's number in, or sums numbers from zero, itself."""
    assert _combined() == set()
