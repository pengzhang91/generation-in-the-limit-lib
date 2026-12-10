import GenLimit.Paper45_PrivateUniformGeneration
import Lean.Util.CollectAxioms

/-!
# Paper 45: logical-dependency audit

Every theorem of the Paper 45 development, and of the four general files it
added under `GenLimit.Support` (`ApproximatePrivacy`, `RandomSetEvents`,
`SetFamilies`, `LogarithmEstimates`), uses only the standard logical axioms
`propext`, `Classical.choice` and `Quot.sound`; no declaration in those
namespaces is postulated. The two cited results of Bun, Nissim, Stemmer and
Vadhan are definitions of propositions (`Lemma64InteriorPoint`,
`BNSV15Lemma69`) that the theorems using them take as hypotheses.

Run from `GenLimitLean`:

```
lake env lean GenLimit/Paper45_PrivateUniformGeneration/Audit.lean
```
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.PrivateUniformGeneration.",
    "_private.GenLimit.Paper45_PrivateUniformGeneration.",
    "GenLimit.Support.ApproximatePrivacy.",
    "GenLimit.Support.RandomSetEvents.",
    "GenLimit.Support.SetFamilies.",
    "GenLimit.Support.LogarithmEstimates.",
    "_private.GenLimit.Support.ApproximatePrivacy.",
    "_private.GenLimit.Support.RandomSetEvents.",
    "_private.GenLimit.Support.SetFamilies.",
    "_private.GenLimit.Support.LogarithmEstimates."]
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
  if count == 0 then throwError "No Paper 45 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 45 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 45 theorems; only standard logical axioms."
