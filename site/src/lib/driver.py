"""Checks one program for the website, as the `totum` command would, and reports as JSON."""

import json
import sys
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import fields
from io import StringIO
from pathlib import PurePath

sys.path.insert(0, "/totum/src")

from totum import checker
from totum.evidence import Evidence
from totum.prover_motion import Shown

FILENAME = "/programs/program.totum.py"
# The paths of a claim that took cases are how it was shown, and nothing that it rests on.
MARKS = [
    field.name
    for field in fields(Evidence)
    if field.name
    not in (
        "claim",
        "paths",
        "unknowns",
        "fixed_unknowns",
        "outside_modules",
        "sources",
        "contexts",
    )
]


def _claim(kind, name, about="", evidence=None):
    rests = [mark for mark in MARKS if evidence is not None and getattr(evidence, mark)]
    found = {"kind": kind, "name": name, "about": about, "rests": rests}
    if evidence is not None and evidence.paths:
        found["paths"] = len(evidence.paths)
    if evidence is not None and evidence.unknowns:
        found["unknowns"] = [
            {
                "name": one.name,
                "role": one.role,
                "description": one.description,
                "fixed": one.fixed,
                "unused": one.unused,
            }
            for one in evidence.unknowns
        ]
    if evidence is not None and evidence.outside_modules:
        found["outside_modules"] = sorted(evidence.outside_modules)
    if evidence is not None and evidence.sources:
        found["sources"] = sorted({str(source) for source in evidence.sources})
    if evidence is not None and evidence.contexts:
        found["contexts"] = sorted({str(context) for context in evidence.contexts})
    return found


def _theorem(theorem):
    """Describe a theorem and any exhibited assignments."""
    claim = _claim("theorem", theorem.name, theorem.statement, theorem.evidence)
    witnesses = [
        ", ".join(assignments)
        for statement in theorem.shown
        if isinstance(statement, Shown) and (assignments := statement.witness_assignments())
    ]
    if witnesses:
        claim["witnesses"] = list(dict.fromkeys(witnesses))
    return claim


def check_program(source):
    """Library programs stay checked between runs, so only the first use of one is slow."""
    output = StringIO()
    with redirect_stdout(output), redirect_stderr(output):
        try:
            result = checker.check(source, FILENAME)
            problems = result.problems or checker.run(result)
        except BaseException as error:  # A program may call `exit()`, which must not end the page.
            result = checker.Result()
            problems = [checker.Problem(1, f"{type(error).__name__}: {error}")]
    claims = [
        *(_claim("assert", e.claim.removeprefix("assert "), "", e) for e in result.assertions),
        *(_claim("law", law.name) for law in result.laws),
        *(_claim("reduction", reduction.name) for reduction in result.reductions),
        *(_claim("question", q.name, q.statement, q.evidence) for q in result.questions),
        *(_theorem(t) for t in result.theorems),
    ]
    return json.dumps(
        {
            "problems": [{"line": p.line, "message": p.message} for p in problems],
            "claims": claims,
            "unproved": [
                {
                    "line": gap.line,
                    "claim": gap.claim,
                    "why": gap.why,
                    "file": "" if gap.file == FILENAME else PurePath(gap.file).name,
                }
                for gap in result.unproved
            ],
            "output": output.getvalue(),
        }
    )
