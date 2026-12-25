/** Compare the playground driver's results in Pyodide and CPython. */

import assert from "node:assert/strict"
import { execFileSync } from "node:child_process"
import {
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
} from "node:fs"
import { resolve } from "node:path"

import { loadPyodide } from "pyodide"

const root = resolve(import.meta.dirname, "../..")
const read = (file) => readFileSync(resolve(root, file), "utf8")
const driver = resolve(root, "site/src/lib/driver.py")

function snippet(file, heading) {
  const section = read(file).split("\n" + heading + "\n")[1]
  const block = section?.match(/^```python totum\n([\s\S]*?)^```$/m)
  assert(block, `Missing Totum program under ${heading} in ${file}`)
  return block[1]
}

// Keep one interpreter per runtime, as the worker does. The Bell example pays
// for the first use of qubits; the README pays for quantum_algorithms.
// Learn links to quantum_algorithms; its runnable example in that section is the Bell pair.
// Node 22 measured about 3 ms for turn, 670 ms for OpenQASM with cold qubits,
// 1150 ms for the README with cold quantum_algorithms, 20 ms for
// the warm Learn example, and 180 ms for the full state. Allow about 3–4 times
// the cost of the larger checks on shared runners, and 150 ms for the short ones.
// The limits cover the driver call, including first-use library checks.
const programs = [
  [
    "turn",
    150,
    `
phase = turn(1 / 3)
assert phase * phase * phase == 1
assert phase + turn(2 / 3) == -1
`,
  ],
  [
    "Playground Bell circuit and OpenQASM",
    2500,
    read("examples/bell_circuit.totum.py"),
  ],
  [
    "README qubits and quantum_algorithms",
    4500,
    snippet("README.md", "### Qubits"),
  ],
  ["Learn Bell pair", 150, snippet("docs/learn.md", "## Entangle two qubits")],
  [
    "12-qubit superposition",
    750,
    `
q = use("qubits")
state = q.run(q.start(12), *(q.hadamard(place) for place in range(12)))
chances = q.chances(state)
assert len(chances) == 4096
assert set(chances.values()) == {1 / 4096}
`,
  ],
]

const dist = resolve(root, "dist")
mkdirSync(dist, { recursive: true })
const work = mkdtempSync(resolve(dist, "pyodide-"))
const uv = (args, input) =>
  execFileSync("uv", args, {
    cwd: root,
    env: { ...process.env, TMPDIR: work },
    encoding: "utf8",
    input,
    stdio: ["pipe", "pipe", "inherit"],
    timeout: 120_000,
  })

try {
  uv(["build", "--python", "3.14", "--wheel", "--out-dir", work])
  const wheels = readdirSync(work).filter((file) => file.endsWith(".whl"))
  assert.equal(wheels.length, 1, "Expected one wheel from this checkout")
  const wheel = resolve(work, wheels[0])

  const reference = JSON.parse(
    uv(
      [
        "run",
        "--no-project",
        "--isolated",
        "--python",
        "3.14",
        "--with",
        wheel,
        "python",
        "-I",
        "-c",
        `
import json
import runpy
import sys

check = runpy.run_path(sys.argv[1])["check_program"]
print(json.dumps([json.loads(check(source)) for source in json.load(sys.stdin)]))
`,
        driver,
      ],
      JSON.stringify(programs.map(([, , source]) => source))
    )
  )

  const python = await loadPyodide()
  // The driver adds /totum/src to sys.path. The wheel puts the library inside
  // totum/lib, which Totum discovers itself when it imports from the wheel.
  python.unpackArchive(new Uint8Array(readFileSync(wheel)), "zip", {
    extractDir: "/totum/src",
  })
  python.runPython(read(driver))
  const check = python.globals.get("check_program")
  const failures = []
  try {
    for (const [index, [name, limit, source]] of programs.entries()) {
      try {
        const start = performance.now()
        const returned = check(source)
        const elapsed = performance.now() - start
        console.log(`${name}: ${elapsed.toFixed(1)} ms (limit ${limit} ms)`)
        const actual = JSON.parse(returned)
        const expected = reference[index]
        assert.deepEqual(
          actual,
          expected,
          "Pyodide and CPython outcomes differ"
        )
        assert.deepEqual(actual.problems, [], "The program reported problems")
        assert.deepEqual(
          actual.unproved,
          [],
          "The program left unfinished proof steps"
        )
        assert(elapsed <= limit, `Exceeded the ${limit} ms limit`)
      } catch (cause) {
        failures.push(new Error(name, { cause }))
      }
    }
  } finally {
    check.destroy()
  }
  if (failures.length)
    throw new AggregateError(failures, "Playground checks failed")
} catch (error) {
  console.error(error)
  process.exitCode = 1
} finally {
  rmSync(work, { recursive: true, force: true })
}
