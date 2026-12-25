# totum.motions

How things change with time. A motion is a set of rates for unknowns that move, such as
`x' = f(x)`. The prover (`totum.prover`) states what can be said about one: that something lasts,
happens, or settles. This package finds what is true of a motion that has no formula, and puts
such statements together.

Almost every result here is a guess that `certificates/` goes through again with whole numbers.
A mistake in these modules can lose a proof but cannot make a false one. The exceptions say so in
their own docstrings.

## Modules

| Module | Purpose |
| --- | --- |
| `orbits.py` | `reaches` and `arrival`: follow every motion from a box in steps of time, with a bound on each number. Chains the steps. |
| `orbit_steps.py` | One step of `reaches`: what was asked (`_Motion`), the guess (`_Guess`), the start, and the polynomials in time. |
| `orbit_turns.py` | The second box, for the errors, turned along the directions in which they grew (Lohner). |
| `orbit_crossings.py` | The moment within a step at which a followed number is zero. |
| `flows.py` | `encloses`, `enclosure`: one motion from an exact start, in boxes that Picard and Lindelof show hold exactly one path. |
| `centres.py` | `emerges`: the one motion regular at a singular point, from a series plus a bounded remainder. |
| `gaps.py` | Writes the rates of a motion with gaps between unknowns, such as `x - y`, so that close bodies keep small errors. |
| `joins.py` | `joined` and `handed_over`: put theorems about one motion together, checking each place where they meet. |
| `moments.py` | Moments one after another in `joined`, and in the parts of endings and ways: each stretch followed from the moment before, and the proofs of each moment (ADR 130). |
| `comebacks.py` | `comes_back`: from "it is back where it began" to "it goes round for ever". |
| `methods.py` | The words of a method: `ending`, `says`, `asks`, `goes_on`, `goes_by`, `answers`, and the records `tells` returns. |
| `method_proofs.py` | `tells`: shows that a method stops, and that each answer is true when it is given. |
| `goes.py` | `goes`, `either`, `either_fixed`: what each motion does for the rest of its life, as one of some ways, with no method. |
| `questions.py` | `whether` about a motion, `fails`, `fails_at`, `other_side`: a question about how each motion goes, answered yes by a `goes`, or no by a point, the motion from it and how long it goes on (ADR 132). |
| `discovery.py` | `kept`, `rising`, `reasons`: look for what a motion never changes, what only rises, and why something lasts. |
| `linear_motions.py` | `expm`, `linear_motion`: exact or bounded matrix exponentials for `x' = A x`. |
| `stability.py` | `stable_at`, `unstable_at`: Lyapunov and Routh-Hurwitz witnesses, and an unstable eigenpair, at an equilibrium. |
| `periodic.py` | `periodic_orbit`: a nonconstant orbit from a fixed point of a planar return map. |
| `hopf.py` | `hopf_at`: a nondegenerate planar Hopf bifurcation at an exact point. |

## Reading order

1. `orbit_steps.py`, `orbit_turns.py`, `orbit_crossings.py`, then `orbits.py`: the main way a
   motion with no formula is followed. `periodic.py` and `flows.py` reuse it.
2. `flows.py`, `centres.py`, `gaps.py`: other ways to follow a motion, and a rewrite that helps.
3. `joins.py`, `moments.py`, `comebacks.py`, `methods.py`, `method_proofs.py`: putting theorems
   about a motion together, then answers that depend on the start.
4. `discovery.py`: searching for the reasons that `lasts` needs.
5. `linear_motions.py`, `stability.py`, `hopf.py`: motions with an exact algebraic answer.

## How it relates to the rest

- The words `reaches`, `joined`, `tells`, and the others are exported by `totum/__init__.py` and
  `language/`. The records they leave (`Shown`) are in `totum.prover.motion`.
- `certificates/` shares no code with this package. It re-checks `reaches`, `encloses`,
  `emerges`, `joined`, `handover`, `comes_back`, `tells`, `periodic_orbit`, `hopf`, the stability
  witnesses, and the matrix exponentials. See
  [`docs/specs/certificates/rules.md`](../../../docs/specs/certificates/rules.md).
- The proof writer, `totum.prover.witness`, imports `Asked`, `Method`, and the other records of
  `methods.py` and `_method_initial_claims` of `joins.py`.
- `algebra` supplies the exact matrices, roots, and polynomial reading that `linear_motions.py`,
  `stability.py`, `hopf.py`, and `periodic.py` use.
- Specs, in [`docs/specs/`](../../../docs/specs/): `orbits.md`, `flows.md`, `singular.md`, `methods.md`,
  `discovery.md`, `linear-motions.md`, `stability.md`, `closed-orbits.md`, `hopf.md`.
