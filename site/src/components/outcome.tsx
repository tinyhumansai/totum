import { CheckIcon, CircleDashedIcon } from "lucide-react"

import type { Outcome as Checked } from "@/lib/checker"
import { sentence } from "@/lib/claims"
import { cn } from "@/lib/utils"

const RESTS = {
  measured: "a measurement",
  agreement: "agreement within the errors",
  reduction: "a formula compared with a simulation",
  law: "a law of nature",
  steps: "steps in time",
  sorry: "a step that is still to be shown",
  assumed: "what it assumes",
  limits: "a number that nobody works out",
  trig: "the trig circle",
}

const UNKNOWN_ROLES = ["state", "parameter", "constant", "tolerance", "derived"]

function count(n: number, thing: string) {
  return `${n} ${thing}${n === 1 ? "" : "s"}`
}

/** What the checker said: violet while anything is wrong, clear once all of it holds and nothing is left to prove. */
export function Outcome({
  outcome: { problems, claims, unproved, output },
  className,
}: {
  outcome: Checked
  className?: string
}) {
  const ok = problems.length === 0
  const open = unproved.length
  const title = !ok
    ? count(problems.length, "problem")
    : open
      ? `Not finished: ${count(open, "step")} still to be shown`
      : claims.length === 0
        ? "No problems"
        : claims.length === 1
          ? "The claim holds"
          : `All ${claims.length} claims hold`
  return (
    <div
      className={cn("solution overflow-auto p-4", className)}
      data-clear={ok && !open}
      tabIndex={0}
    >
      <p className="text-lg font-bold">{title}</p>
      {problems.map(({ line, message }, i) => (
        <p key={i} className="mt-2 font-mono text-sm whitespace-pre-wrap">
          <span className="font-bold">line {line}:</span> {message}
        </p>
      ))}
      {unproved.map(({ line, claim, why, file }, i) => (
        <p key={i} className="mt-2 text-sm">
          <span className="font-bold">
            {file && `${file}, `}line {line}:
          </span>{" "}
          {claim} still has to show: {why}
        </p>
      ))}
      {output && (
        <pre className="mt-3 overflow-x-auto font-mono text-sm leading-normal">
          {output.trimEnd()}
        </pre>
      )}
      {claims.length > 0 && (
        <ul className="mt-4 space-y-1.5 text-[0.9375rem] leading-snug">
          {claims.map(
            (
              {
                kind,
                name,
                rests,
                paths,
                unknowns,
                outside_modules,
                sources,
                contexts,
                witnesses,
              },
              i,
            ) => (
            <li key={i} className="flex gap-2">
              {rests.includes("sorry") ? (
                <CircleDashedIcon
                  className="mt-0.5 size-4 shrink-0"
                  aria-hidden
                />
              ) : (
                <CheckIcon className="mt-0.5 size-4 shrink-0" aria-hidden />
              )}
              <div className="min-w-0 [overflow-wrap:anywhere]">
                {kind === "theorem" ? (
                  sentence(name)
                ) : (
                  <>
                    {kind !== "assert" && `${kind} `}
                    <code className="font-mono text-[0.9em]">{name}</code>
                  </>
                )}
                {paths !== undefined && (
                  <span className="opacity-70">
                    , shown on each of {paths} paths
                  </span>
                )}
                {rests.length > 0 && (
                  <span className="opacity-70">
                    , resting on {rests.map((r) => RESTS[r]).join(" and ")}
                  </span>
                )}
                {witnesses && (
                  <div className="mt-2 text-sm">
                    <p className="font-semibold">Witnesses</p>
                    <ul className="space-y-1">
                      {witnesses.map((witness) => (
                        <li key={witness}>
                          <code>{witness}</code>
                        </li>
                      ))}
                    </ul>
                  </div>
                )}
                {kind === "theorem" && unknowns && unknowns.length > 0 && (
                  <div className="mt-2 space-y-1 text-sm">
                    <p className="font-semibold">Unknowns</p>
                    <ul className="space-y-1">
                      {UNKNOWN_ROLES.map((role) => {
                        const members = unknowns.filter(
                          (one) => one.role === role
                        )
                        return members.length > 0 ? (
                          <li key={role}>
                            <span className="font-medium capitalize">
                              {role}
                            </span>
                            <ul className="ml-4 list-disc space-y-0.5">
                              {members.map((one) => (
                                <li key={one.name}>
                                  <code className="font-mono text-[0.9em]">
                                    {one.name}
                                  </code>{" "}
                                  <span>
                                    ({one.description || "no description"})
                                  </span>
                                  {one.fixed && (
                                    <span className="text-muted-foreground">
                                      {" "}
                                      [fixed by a given equation; consider
                                      deriving it]
                                    </span>
                                  )}
                                  {one.unused && (
                                    <span className="text-muted-foreground">
                                      {" "}
                                      [unused in the claim]
                                    </span>
                                  )}
                                </li>
                              ))}
                            </ul>
                          </li>
                        ) : null
                      })}
                    </ul>
                  </div>
                )}
                {outside_modules && outside_modules.length > 0 && (
                  <span className="opacity-70">
                    , outside code: {outside_modules.join(", ")}
                  </span>
                )}
                {sources && sources.length > 0 && (
                  <span className="opacity-70">, from {sources.join(", ")}</span>
                )}
                {contexts && contexts.length > 0 && (
                  <span className="opacity-70">
                    , measured at {contexts.join(", ")}
                  </span>
                )}
              </div>
            </li>
            )
          )}
        </ul>
      )}
    </div>
  )
}
