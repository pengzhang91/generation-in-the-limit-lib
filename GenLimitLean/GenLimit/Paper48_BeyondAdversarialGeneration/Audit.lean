import GenLimit.Paper48_BeyondAdversarialGeneration
import Lean.Util.CollectAxioms

/-!
# Paper 48: logical-dependency audit

Every theorem of the Paper 48 development, and of the five general files it
added under `GenLimit.Support` (`InfiniteRamsey`, `FreeSets`,
`InjectiveChoice`, `Asymptotics.SquarePositionDensity`, `ListHistories`),
uses only the standard logical axioms `propext`, `Classical.choice` and
`Quot.sound`; no declaration in those namespaces is postulated. The cited
Erdős–Rado canonical Ramsey theorem is a definition of a proposition
(`ErdosRado1950`). The frozen `Results.lemma_B_6` and `Results.theorem_B_1`
take it as a hypothesis, and their proofs do not use it
(`Proofs.lemma_B_6_core` has no such hypothesis).

The Support files use the flat namespace `GenLimit.Support`, so their
declarations are listed by name.

Run from `GenLimitLean`:

```
lake env lean GenLimit/Paper48_BeyondAdversarialGeneration/Audit.lean
```
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.BeyondAdversarialGeneration.",
    "_private.GenLimit.Paper48_BeyondAdversarialGeneration.",
    "GenLimit.Support.infiniteRamsey",
    "GenLimit.Support.exists_infinite_freeSet",
    "GenLimit.Support.exists_infinite_closedOff",
    "GenLimit.Support.exists_injective_mem_of_infinite",
    "GenLimit.Support.upperDensity_squarePositions_eq_zero",
    "GenLimit.Support.apply_list_eq_output",
    "_private.GenLimit.Support.InfiniteRamsey.",
    "_private.GenLimit.Support.FreeSets.",
    "_private.GenLimit.Support.InjectiveChoice.",
    "_private.GenLimit.Support.Asymptotics.SquarePositionDensity.",
    "_private.GenLimit.Support.ListHistories."]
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
  if count == 0 then throwError "No Paper 48 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 48 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 48 theorems; only standard logical axioms."
