import GenLimit.Paper46_PACLearningToSample
import Lean.Util.CollectAxioms

/-!
# Paper 46: logical-dependency audit

Every theorem of the Paper 46 development, and of the three general files it
added under `GenLimit.Support` (`TotalVariation`, `DiscreteSampleEstimates`,
`BinomialPascal`), uses only the standard logical axioms `propext`,
`Classical.choice` and `Quot.sound`; no declaration in those namespaces is
postulated.

Run from `GenLimitLean`:

```
lake env lean GenLimit/Paper46_PACLearningToSample/Audit.lean
```
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.PACLearningToSample.",
    "_private.GenLimit.Paper46_PACLearningToSample.",
    "GenLimit.Support.TotalVariation.",
    "GenLimit.Support.DiscreteSampleEstimates.",
    "GenLimit.Support.BinomialPascal.",
    "_private.GenLimit.Support.TotalVariation.",
    "_private.GenLimit.Support.DiscreteSampleEstimates.",
    "_private.GenLimit.Support.BinomialPascal."]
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
  if count == 0 then throwError "No Paper 46 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 46 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 46 theorems; only standard logical axioms."
