"""What all tests share."""

import copy
import json
import os
import shutil
import sys
from collections import defaultdict
from collections.abc import Iterator
from pathlib import Path
from types import CodeType
from typing import Any

import pytest
from library_observations import Called, Observations, Tried
from library_partitions import PROFILE, library_partitions

from totum import Law, Reduction, certificates
from totum.checking import library
from totum.checking.checker import Result, check_file


@pytest.fixture(scope="session", autouse=True)
def forget_collection_checks() -> None:
    """Start with a fresh library after collection-time uses."""
    library.forget()


@pytest.fixture(scope="module")
def alone(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The folder of the second checker, copied where nothing else of Totum is, for
    `checker_alone.check_alone`."""
    folder = tmp_path_factory.mktemp("checker")
    shutil.copytree(
        Path(certificates.__file__).parent,
        folder / "certificates",
        ignore=shutil.ignore_patterns("__pycache__"),
    )
    return folder


@pytest.fixture
def tried_by_the_library() -> Iterator[Tried]:
    """Listen to both sides of each range while checking this library partition."""
    answers: Tried = defaultdict(set)

    def listen(kind: type[Any], code: str) -> None:
        applies = kind.applies

        def noted(self: Any, *case: object) -> bool:
            answer: bool = applies(self, *case)
            if library._loading and library._loading[-1].is_relative_to(library.LIBRARY):
                answers[getattr(self, code).__code__.co_filename, self.name].add(answer)
            return answer

        patch.setattr(kind, "applies", noted)

    with pytest.MonkeyPatch.context() as patch:
        listen(Law, "test")
        listen(Reduction, "formula")
        library._checked.clear()
        yield answers


_LISTENER = 4
"""Our number among the tools that may listen to Python. Coverage has 1."""


@pytest.fixture
def called_by_the_library(tried_by_the_library: Tried) -> Iterator[Called]:
    """One call of each public function of the library for each whole number among its arguments.

    They are noted while the programs are checked, so a new program is in here by itself, and what
    the tests call is not. Only a call that gave an answer counts, as one that was refused anyway
    would show nothing. Python tells of each function that starts and ends. The first 200 calls of
    each are looked at for each program that is checked, so the order of checking does not matter.
    Then Python is told to keep quiet about that function until another program starts or ends.
    """
    calls: Called = defaultdict(dict)
    heard: dict[tuple[CodeType, Path], int] = defaultdict(int)
    running: dict[int, dict[str, object]] = {}
    home = str(library.LIBRARY.resolve())
    monitoring = sys.monitoring

    def public(code: CodeType) -> bool:
        return (
            code.co_filename.startswith(home)
            and code.co_qualname == code.co_name
            and not code.co_name.startswith(("_", "<"))
        )

    def started(code: CodeType, offset: int) -> object:
        if not public(code):
            return monitoring.DISABLE
        if not library._loading or not library._loading[-1].is_relative_to(library.LIBRARY):
            return monitoring.DISABLE
        key = code, library._loading[-1]
        if heard[key] == 200:
            return monitoring.DISABLE
        heard[key] += 1
        frame = sys._getframe(1)
        given = {name: frame.f_locals.get(name) for name in code.co_varnames[: code.co_argcount]}
        noted = calls[code.co_filename, code.co_name]
        if any(type(x) is int and name not in noted for name, x in given.items()):
            running[id(frame)] = given
        return None

    def answered(code: CodeType, offset: int, answer: object) -> object:
        if not public(code):
            return monitoring.DISABLE
        if running and (given := running.pop(id(sys._getframe(1)), None)):
            noted = calls[code.co_filename, code.co_name]
            noted.update({n: given for n, x in given.items() if type(x) is int and n not in noted})
        return None

    def failed(code: CodeType, offset: int, error: BaseException) -> None:
        if running:
            running.pop(id(sys._getframe(1)), None)

    def listen_to_program(path: Path) -> Result:
        # Only a change of the program being checked changes the sampling budget.
        monitoring.restart_events()
        try:
            return check_file(path)
        finally:
            monitoring.restart_events()

    events = monitoring.events
    monitoring.use_tool_id(_LISTENER, "calls of the library")
    monitoring.register_callback(_LISTENER, events.PY_START, started)
    monitoring.register_callback(_LISTENER, events.PY_RETURN, answered)
    monitoring.register_callback(_LISTENER, events.PY_YIELD, answered)
    monitoring.register_callback(_LISTENER, events.PY_UNWIND, failed)
    monitoring.restart_events()
    heard_of = events.PY_START | events.PY_RETURN | events.PY_YIELD | events.PY_UNWIND
    monitoring.set_events(_LISTENER, heard_of)
    try:
        with pytest.MonkeyPatch.context() as patch:
            patch.setattr(library, "check_file", listen_to_program)
            yield calls
    finally:
        monitoring.set_events(_LISTENER, 0)
        monitoring.free_tool_id(_LISTENER)


DURATIONS = Path(__file__).parent / "durations.json"
"""How long each test took when it was last measured, in seconds, to balance the shards of CI."""


def pytest_addoption(parser: pytest.Parser) -> None:
    parser.addoption(
        "--shard",
        metavar="I/N",
        help="run only part I of N, the parts as alike in time as durations.json says",
    )
    parser.addoption(
        "--write-durations",
        action="store_true",
        help="measure each test, and write the times to tests/durations.json",
    )
    parser.addoption(
        "--write-library-profile",
        metavar="FILE",
        help="write exclusive library check times and observed program dependencies as JSON",
    )
    parser.addoption(
        "--library-replay-profile",
        metavar="FILE",
        type=Path,
        default=PROFILE,
        help="measured profile for library checks (default: tests/library-profile.json)",
    )
    parser.addoption(
        "--library-replay-partitions",
        metavar="N",
        type=int,
        default=4,
        help="number of library closure partitions (default: 4)",
    )

    parser.addoption(
        "--library-observations",
        type=Path,
        metavar="FILE",
        help="write the range and Boolean cases seen in this shard for CI to combine",
    )


def pytest_configure(config: pytest.Config) -> None:
    """Register the marker that assigns a spot check to its program's library partition."""
    config.addinivalue_line(
        "markers", "library_program(path, argument=None): share the audit of a library program"
    )


def _library_partitions(config: pytest.Config) -> tuple[tuple[tuple[Path, ...], float], ...]:
    profile = config.getoption("--library-replay-profile")
    count = config.getoption("--library-replay-partitions")
    if count < 1:
        raise pytest.UsageError("--library-replay-partitions must be at least 1")
    return library_partitions(profile, count)


def pytest_generate_tests(metafunc: pytest.Metafunc) -> None:
    """Give each closure partition its own test item and worker group."""
    if "library_partition" not in metafunc.fixturenames:
        return
    metafunc.parametrize(
        "library_partition",
        [
            pytest.param(
                (part, roots),
                id=str(part + 1),
                marks=pytest.mark.xdist_group(f"lib-{part}", seconds=seconds),
            )
            for part, (roots, seconds) in enumerate(_library_partitions(metafunc.config))
        ],
    )


_observations = Observations()


@pytest.fixture
def library_observations() -> Observations:
    """Keep evidence from the partitions that completed in this process."""
    return _observations


def _unit(item: pytest.Item) -> str:
    """What a shard takes whole: a group of tests that share a process, or else a file.

    The tests of a file mostly need the same library programs, so a shard that takes them all checks
    each program once. Tests marked with one `xdist_group` need to share a process, so they share a
    shard too.
    """
    group = item.get_closest_marker("xdist_group")
    return f"group {group.args[0]}" if group else f"file {item.path}"


def _group_library_checks(config: pytest.Config, items: list[pytest.Item]) -> None:
    spots = [(item, mark) for item in items if (mark := item.get_closest_marker("library_program"))]
    if spots:
        groups = {
            path.relative_to(library.LIBRARY).as_posix().removesuffix(".totum.py"): f"lib-{part}"
            for part, (paths, _) in enumerate(_library_partitions(config))
            for path in paths
        }
        for item, mark in spots:
            if argument := mark.kwargs.get("argument"):
                assert isinstance(item, pytest.Function)
                path = item.callspec.params[argument]
            else:
                (path,) = mark.args
            if path not in groups:
                raise pytest.UsageError(f"{item.nodeid}: no library program {path!r}")
            item.add_marker(pytest.mark.xdist_group(groups[path]))

    # Audit each closure before spot checks reuse the definitions it loaded.
    items.sort(key=lambda item: "library_partition" not in getattr(item, "fixturenames", ()))


@pytest.hookimpl(trylast=True)
def pytest_collection_modifyitems(config: pytest.Config, items: list[pytest.Item]) -> None:
    """Keep only the tests of this shard. Every process works it out alike, from the same list."""
    _group_library_checks(config, items)
    shard = config.getoption("--shard")
    if not shard:
        return
    number, _, count = str(shard).partition("/")
    if not (number.isdigit() and count.isdigit() and 1 <= int(number) <= int(count)):
        raise pytest.UsageError(f"--shard takes I/N, such as 2/4, with 1 <= I <= N, not {shard!r}")
    known: dict[str, float] = json.loads(DURATIONS.read_text()) if DURATIONS.exists() else {}
    units: dict[str, list[pytest.Item]] = defaultdict(list)
    for item in items:
        units[_unit(item)].append(item)

    def weight(name: str) -> float:
        # A test that was never measured, or took under a tenth of a second, counts as that.
        total = 0.0
        for item in units[name]:
            group = item.get_closest_marker("xdist_group")
            estimate = group.kwargs.get("seconds", 0.1) if group else 0.1
            total += max(0.1, known.get(item.nodeid, estimate))
        return total

    loads = [0.0] * int(count)
    mine: set[str] = set()

    def library_part(name: str) -> bool:
        return name.startswith("group lib-")

    # Seed the shards with library partitions before fitting other test units around them.
    for name in sorted(units, key=lambda name: (not library_part(name), -weight(name), name)):
        least = loads.index(min(loads))
        loads[least] += weight(name)
        if least == int(number) - 1:
            mine.add(name)
    kept = [item for item in items if _unit(item) in mine]
    config.hook.pytest_deselected(items=[item for item in items if _unit(item) not in mine])
    items[:] = kept


_measured: dict[str, float] = {}
_worker_library_seconds: dict[str, float] = {}
_worker_library_dependencies: dict[str, set[str]] = defaultdict(set)


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    _measured[report.nodeid] = _measured.get(report.nodeid, 0.0) + report.duration


@pytest.hookimpl(optionalhook=True)
def pytest_testnodedown(node: Any, error: object) -> None:
    """Collect library check times and dependency edges from each xdist worker."""
    output = getattr(node, "workeroutput", {})
    if "library_observations" in output:
        _observations.merge(output["library_observations"])
    for path, seconds in output.get("library_seconds", {}).items():
        _worker_library_seconds[path] = max(seconds, _worker_library_seconds.get(path, 0.0))
    for path, dependencies in output.get("library_dependencies", {}).items():
        _worker_library_dependencies[path].update(dependencies)


def pytest_sessionfinish(session: pytest.Session) -> None:
    """Write test times, or print the slowest library programs in CI."""
    if hasattr(session.config, "workeroutput"):
        session.config.workeroutput["library_observations"] = _observations.data()
    elif report := session.config.getoption("--library-observations"):
        report.write_text(json.dumps(_observations.data()) + "\n", encoding="utf-8")
    if not hasattr(session.config, "workeroutput") and not session.config.getoption("--shard"):
        count = session.config.getoption("--library-replay-partitions")
        if len(_observations.parts) == count:
            from test_world import documented_ranges

            try:
                _observations.verify(set(range(count)), documented_ranges())
            except AssertionError as error:
                print(f"\nLibrary observations: {error}")
                session.exitstatus = pytest.ExitCode.TESTS_FAILED

    profile = session.config.getoption("--write-library-profile")
    in_ci = os.environ.get("CI")
    if in_ci or profile:
        local = {
            path.relative_to(library.LIBRARY).as_posix(): seconds
            for path, seconds in library._check_seconds.items()
            if path.is_relative_to(library.LIBRARY)
        }
        dependencies = {
            path.relative_to(library.LIBRARY).as_posix(): sorted(
                dependency.relative_to(library.LIBRARY).as_posix()
                for dependency in seen
                if dependency.is_relative_to(library.LIBRARY)
            )
            for path, seen in library._check_dependencies.items()
            if path.is_relative_to(library.LIBRARY)
        }
        if hasattr(session.config, "workeroutput"):
            session.config.workeroutput["library_seconds"] = local
            if profile:
                session.config.workeroutput["library_dependencies"] = dependencies
        else:
            times_by_program = {**local, **_worker_library_seconds}
            if in_ci and times_by_program:
                print("\nSlowest library checks (excluding dependencies):")
                for path, seconds in sorted(
                    times_by_program.items(), key=lambda item: item[1], reverse=True
                )[:10]:
                    print(f"  {path}: {seconds:.2f}s")
            if profile:
                programs = {
                    path: {
                        "seconds": round(seconds, 3),
                        "dependencies": sorted(
                            set(dependencies.get(path, ())) | _worker_library_dependencies[path]
                        ),
                    }
                    for path, seconds in sorted(times_by_program.items())
                }
                Path(profile).write_text(json.dumps(programs, indent=2) + "\n", encoding="utf-8")
    if not session.config.getoption("--write-durations") or hasattr(session.config, "workerinput"):
        return
    times = {name: round(t, 1) for name, t in sorted(_measured.items()) if t >= 0.1}
    DURATIONS.write_text(json.dumps(times, indent=0) + "\n", encoding="utf-8")


def add_normalized_construction(data: dict[str, Any]) -> dict[str, Any]:
    """Give hand-written proof fixtures construction records for their literal polynomials."""
    for statement in data["statements"]:
        fields: tuple[str, ...] = ("given", "always", "start", "throughout", "goal")
        if statement["rule"] == "each_n":
            fields += ("each", "large")
        statement.setdefault(
            "construction",
            [
                [field, index, [["normalized", copy.deepcopy(of)]]]
                for field in fields
                for index, (_, of) in enumerate(statement.get(field, []))
            ],
        )
    return data
