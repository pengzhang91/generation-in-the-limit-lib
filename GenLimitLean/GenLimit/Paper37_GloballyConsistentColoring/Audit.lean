import GenLimit.Paper37_GloballyConsistentColoring
import Lean.Util.CollectAxioms

/-!
# Paper 37: logical-dependency audit

Checks every theorem of the Paper 37 development (public, private and nested
namespaces, the bridges to Core, P00A and P26 included) and of the three
general support files it introduced (Cantor-space measurability, almost-disjoint
families, maximal list prefixes): none may be postulated, and each may depend
only on `propext`, `Classical.choice` and `Quot.sound`. All failures are listed
before the check fails.

The Galvin–Prikry theorem is not postulated: it is the proposition
`GalvinPrikry`, an explicit hypothesis of Theorems 3 and 9, Remark 3, Lemma 5.3
and Theorem 8.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.GloballyConsistentColoring.",
    "_private.GenLimit.Paper37_GloballyConsistentColoring.",
    "GenLimit.Support.CantorSpace.",
    "GenLimit.Support.AlmostDisjoint.",
    "GenLimit.Support.ListPrefix.",
    "_private.GenLimit.Support.CantorSpaceMeasurability.",
    "_private.GenLimit.Support.AlmostDisjointFamily.",
    "_private.GenLimit.Support.ListMaximalPrefix."]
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
  if count == 0 then throwError "No Paper 37 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 37 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 37 theorems; only standard logical axioms."
