/** Checks programs in a worker, which is started by the first one and then kept. */

import { useSyncExternalStore } from "react"

export type UnknownRole =
  "state" | "parameter" | "constant" | "tolerance" | "derived"

export type Outcome = {
  problems: { line: number; message: string }[]
  claims: {
    kind: "assert" | "law" | "question" | "reduction" | "theorem"
    name: string
    about: string
    rests: (
      | "measured"
      | "agreement"
      | "reduction"
      | "law"
      | "steps"
      | "sorry"
      | "assumed"
      | "limits"
    )[]
    outside_modules?: string[]
    sources?: string[]
    contexts?: string[]
    witnesses?: string[]
    /** How many paths it was shown on, if it took cases at an `if`. */
    paths?: number
    /** The theorem's declared unknowns, grouped by role when displayed. */
    unknowns?: {
      name: string
      role: UnknownRole
      description: string
      fixed: boolean
      unused: boolean
    }[]
  }[]
  /** Steps of proofs that are still missing. Not each belongs to a claim in the list. `file` is empty for this program. */
  unproved: { line: number; claim: string; why: string; file: string }[]
  output: string
}

type Message = {
  id: number
  started?: true
  outcome?: Outcome
  failure?: string
}
type Waiting = {
  resolve(outcome: Outcome): void
  reject(reason: Error): void
}

/** Why a check gave no outcome: the reader stopped it. */
export class Stopped extends Error {}

let worker: Worker | undefined
let loaded = false
let last = 0
const waiting = new Map<number, Waiting>()
const listeners = new Set<() => void>()

function setLoaded(value: boolean) {
  loaded = value
  for (const listener of listeners) listener()
}

function end(reason: Error) {
  worker?.terminate()
  worker = undefined
  setLoaded(false)
  for (const { reject } of waiting.values()) reject(reason)
  waiting.clear()
}

function start(): Worker {
  const started = new Worker(new URL("./checker.worker.ts", import.meta.url), {
    type: "module",
  })
  started.onmessage = ({ data }: MessageEvent<Message>) => {
    if (data.started) return setLoaded(true)
    // Python did not start or broke, so the next check begins with a new one.
    if (data.failure) return end(new Error(data.failure))
    waiting.get(data.id)?.resolve(data.outcome!)
    waiting.delete(data.id)
  }
  started.onerror = (event) =>
    end(new Error(event.message || "the checker could not start"))
  return started
}

export function check(source: string): Promise<Outcome> {
  worker ??= start()
  const id = ++last
  return new Promise((resolve, reject) => {
    waiting.set(id, { resolve, reject })
    worker!.postMessage({ id, source })
  })
}

export function stop() {
  end(new Stopped())
}

/** Whether Python is here, or still has to be downloaded and started. */
export function useLoaded(): boolean {
  return useSyncExternalStore(
    (listener) => {
      listeners.add(listener)
      return () => listeners.delete(listener)
    },
    () => loaded,
    () => false
  )
}
