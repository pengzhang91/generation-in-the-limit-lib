import GenLimit.Paper35_SpaceEfficientGeneration
import Lean.Util.CollectAxioms

/-!
# Paper 35: logical-dependency audit

Checks that every theorem in the Paper 35 namespace, and in the six support
files written for it, depends only on the standard logical axioms `propext`,
`Classical.choice` and `Quot.sound`. Run it with

    lake env lean GenLimit/Paper35_SpaceEfficientGeneration/Audit.lean
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.SpaceEfficientGeneration.",
    "_private.GenLimit.Paper35_SpaceEfficientGeneration.",
    "GenLimit.Support.FiniteDFAs.", "_private.GenLimit.Support.FiniteDFAs.",
    "GenLimit.Support.StringCounting.", "_private.GenLimit.Support.StringCounting.",
    "GenLimit.Support.DFAAgreement.", "_private.GenLimit.Support.DFAAgreement.",
    "GenLimit.Support.PatternDFA.", "_private.GenLimit.Support.PatternDFA.",
    "GenLimit.Support.ShortStringDFA.", "_private.GenLimit.Support.ShortStringDFA.",
    "GenLimit.Support.StrictOrderChains.", "_private.GenLimit.Support.StrictOrderChains."]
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
  if count == 0 then throwError "No Paper 35 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 35 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 35 theorems; only standard logical axioms."
