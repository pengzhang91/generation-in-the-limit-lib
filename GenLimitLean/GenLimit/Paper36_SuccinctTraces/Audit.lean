import GenLimit.Paper36_SuccinctTraces
import Lean.Util.CollectAxioms

/-!
# Paper 36: logical-dependency audit

Checks every theorem of the Paper 36 development (public, private and nested
namespaces, the bridges to P00, P00A, P14 and P26 and the probes included) and
of the two general support files it introduced (languages over a finite
alphabet, the least index passing a test): none may be postulated, and each may
depend only on `propext`, `Classical.choice` and `Quot.sound`. All failures are
listed before the check fails.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.SuccinctTraces.",
    "_private.GenLimit.Paper36_SuccinctTraces.",
    "GenLimit.Support.StringLanguages.",
    "GenLimit.Support.LeastPassing.",
    "_private.GenLimit.Support.StringLanguages.",
    "_private.GenLimit.Support.LeastPassingIndex."]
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
  if count == 0 then throwError "No Paper 36 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 36 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 36 theorems; only standard logical axioms."
