import GenLimit.Paper34_PolynomialTimeMistakeBounded
import Lean.Util.CollectAxioms

/-!
# Paper 34: logical-dependency audit

Every theorem of the Paper 34 development, and of the three general files it
added under `GenLimit.Support` (`CountingEstimates`, `PermutationPositions`,
`StagedHistories`), uses only the standard logical axioms `propext`,
`Classical.choice` and `Quot.sound`; no declaration in those namespaces is
postulated.

Run from `GenLimitLean`:

```
lake env lean GenLimit/Paper34_PolynomialTimeMistakeBounded/Audit.lean
```
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.PolynomialTimeMistakeBounded.",
    "_private.GenLimit.Paper34_PolynomialTimeMistakeBounded.",
    "GenLimit.Support.CountingEstimates.",
    "GenLimit.Support.PermutationPositions.",
    "GenLimit.Support.StagedHistories.",
    "_private.GenLimit.Support.CountingEstimates.",
    "_private.GenLimit.Support.PermutationPositions.",
    "_private.GenLimit.Support.StagedHistories."]
  let mut count := 0
  let mut failures : Array String := #[]
  for (name, info) in env.constants.toList do
    let s := name.toString
    if prefixes.any (fun p => s.startsWith p) then
      match info with
      | .axiomInfo _ => failures := failures.push s!"{name}: postulated without proof"
      | .thmInfo _ =>
        let axioms ← Lean.collectAxioms name
        let bad := axioms.filter fun ax =>
          !(ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound)
        unless bad.isEmpty do
          failures := failures.push s!"{name}: {bad.toList}"
        count := count + 1
      | _ => pure ()
  if count == 0 then throwError "No Paper 34 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 34 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 34 theorems; only standard logical axioms."
