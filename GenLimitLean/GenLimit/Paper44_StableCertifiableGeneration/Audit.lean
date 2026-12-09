import GenLimit.Paper44_StableCertifiableGeneration
import GenLimit.Bridges.Paper44ToPaper00A
import GenLimit.Bridges.Paper44ToPaper04
import GenLimit.Bridges.Paper44ToPaper05
import GenLimit.Bridges.Paper44ToPaper27
import Lean.Util.CollectAxioms

/-!
# Paper 44: logical-dependency audit

Checks every theorem of the Paper 44 development (public, private and
nested namespaces) and of its four bridge modules: none may be postulated,
and each may depend only on `propext`, `Classical.choice` and `Quot.sound`.
All failures are listed before the check fails.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.StableCertifiableGeneration.",
    "GenLimit.Bridge.StableCertifiableGeneration.",
    "_private.GenLimit.Paper44_StableCertifiableGeneration.",
    "_private.GenLimit.Bridges.Paper44ToPaper"]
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
  if count == 0 then throwError "No Paper 44 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 44 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 44 theorems; only standard logical axioms."
