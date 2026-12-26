"""Checks a file with the folder of the second checker alone, in a process of its own.

Hostile files are checked so: nothing else of Totum can be imported, and the process holds only
what the check made, so its CPU time and its memory are the check's own. The time is that of the
reference machine (`reference_time.py`), so that a limit holds on a slow machine too.

The process runs this same file by its path. It is given the folder that holds `certificates`, the
file to check, and how, as `check_alone` says.
"""

import json
import subprocess
import sys
from importlib import import_module
from pathlib import Path
from typing import Any


def _peak() -> int:
    """The most memory that this process has held, in bytes."""
    # Linux keeps the parent's high-water mark in ru_maxrss across fork and exec, so a process
    # started from a large test worker would report the worker's memory. VmHWM is its own.
    try:
        with open("/proc/self/status", encoding="ascii") as status:
            return next(int(line.split()[1]) * 1024 for line in status if line.startswith("VmHWM:"))
    except OSError:
        import resource

        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return peak if sys.platform == "darwin" else peak * 1024


def _main(folder: str, path: str, how: str) -> None:
    """Check the file and print what `check_alone` returns."""
    tests = str(Path(__file__).parent)
    sys.path.insert(0, tests)
    from reference_time import timed

    sys.path[0] = folder
    certificates = import_module("certificates")

    word, _, rest = how.partition(" ")
    with timed() as took:
        if word == "public":
            with open(path, encoding="utf-8") as source:
                data = json.load(source)
            taken = getattr(certificates, rest)(data)
        elif word == "data":
            with open(path, encoding="utf-8") as source:
                data = json.load(source)
            checked = certificates.check(data, most_work=int(rest) if rest else None)
        else:
            checked = certificates.check_file(path, most_work=None if how == "file" else int(how))
    found: dict[str, Any] = {"seconds": took.seconds, "time": repr(took), "peak": _peak()}
    if word == "public":
        found["taken"] = taken
    else:
        found["problems"] = checked.problems
        found["theorems"] = len(checked.theorems)
        found["resting"] = len(checked.resting)
        # Theorems may share the lines of a statement: those are counted once and added each time.
        shared = {id(lines): lines for _, shown, _ in checked.resting for lines in shown}
        long = {key: sum(map(len, lines)) for key, lines in shared.items()}
        found["words"] = sum(long[id(lines)] for _, shown, _ in checked.resting for lines in shown)
    print(json.dumps(found))


def check_alone(
    alone: Path, data: Any, *, seconds: float = 2, megabytes: int = 100, how: str = "data"
) -> dict[str, Any]:
    """What the checker in the folder `alone` says of a file, which it must check within `seconds`
    of the reference machine's CPU and `megabytes`.

    `how` is "data" for `check`, "data N" for `check` with `most_work` N, "file" for `check_file`,
    a number for `check_file` with that `most_work`, or "public NAME" for the public check NAME of
    one certificate. If `data` is bytes, they are a gzip file for `check_file`.

    Its `problems` are what was refused; `theorems` and `resting` how many theorems it took, and
    how many of them rest on what is open; `words` how long the words of the latter are. For
    "public NAME", `taken` is what the check returned, and there are none of these.
    """
    path = alone / ("hostile.json.gz" if isinstance(data, bytes) else "hostile.json")
    if isinstance(data, bytes):
        path.write_bytes(data)
    else:
        path.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
    run = [sys.executable, "-I", __file__, str(alone), str(path), how]
    done = subprocess.run(run, capture_output=True, text=True, check=True, timeout=300)
    found: dict[str, Any] = json.loads(done.stdout)
    assert found["seconds"] < seconds, f"{found}; the limit is {seconds} s"
    assert found["peak"] < megabytes * 2**20, f"{found}; the limit is {megabytes} MB"
    return found


if __name__ == "__main__":
    _main(*sys.argv[1:])
