import GenLimit.Paper41_FiniteWitnessesSeparationWidth
import Lean.Util.CollectAxioms

open Lean Elab Command

/-!
# Paper 41 audit

Run from `GenLimitLean/` with
`lake env lean GenLimit/Paper41_FiniteWitnessesSeparationWidth/Audit.lean`.
This file is not imported by the default build.

The `run_cmd` below checks every public and private theorem of the authors'
`GenLimit.FiniteWitness` development (including the `Simplified`, `Anchored`,
`TwoCore`, `Sorting`, `BeyondEUC`, `ApproachTree` and `Landscape` namespaces) and every
numbered result in `GenLimit.FiniteWitnessesSeparationWidth.Results`. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed, and a declared constant of the
forbidden kind in these namespaces is an error. This covers every declaration listed
by `#check` or `#print axioms` in the authors' audit files `Simplified/Audit.lean`,
`Width/CoreAudit.lean`, `Width/HierarchyAudit.lean`, `Width/SupplementAudit.lean` and
`Width/LandscapeAudit.lean` at revision a8278829, which are not part of this library.
-/

/-- Whether a constant belongs to the Paper 41 development. -/
private def isPaper41Name (name : Name) : Bool :=
  let s := name.toString
  s.startsWith "GenLimit.FiniteWitness." ||
    s.startsWith "GenLimit.FiniteWitnessesSeparationWidth." ||
    s.startsWith "_private.GenLimit.FiniteWitness." ||
    s.startsWith "_private.GenLimit.Paper41_FiniteWitnessesSeparationWidth."

-- Audit every public and private Paper 41 theorem, including nested namespaces.
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if isPaper41Name name then
      match info with
      | .axiomInfo _ => throwError "Forbidden project declaration: {name}"
      | .thmInfo _ =>
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unexpected dependency {ax} in {name}"
        count := count + 1
      | _ => pure ()
  if count == 0 then throwError "No project theorems found"
  logInfo m!"AUDIT PASSED: {count} Paper 41 theorems; only standard logical axioms."

-- The numbered results must all be present.
run_cmd do
  let env ← getEnv
  let ns := `GenLimit.FiniteWitnessesSeparationWidth.Results
  let expected : List Name := [
    `theorem_2_3, `theorem_3_1, `corollary_3_2, `corollary_5_1, `corollary_5_3,
    `proposition_6_2, `theorem_6_3, `definition_6_4, `corollary_6_5, `proposition_6_6,
    `remark_6_7, `theorem_7_1, `lemma_7_2, `proposition_7_3, `proposition_7_4,
    `proposition_7_5, `theorem_8_1, `section_8_finite_level, `proposition_8_2,
    `appendix_A_1, `proposition_B_1, `proposition_C_1, `proposition_D_1]
  for n in expected do
    unless env.contains (ns ++ n) do
      throwError "Missing numbered result {ns ++ n}"
  logInfo m!"All {expected.length} numbered Paper 41 results are present."

/-! The authors' executable smoke checks for the simplified normalization on `ℕ`
(their `Simplified/Audit.lean` printed `1, 1, 2`). -/

private def simpleG : GenLimit.Generic.Generator ℕ :=
  fun _ xs => (List.ofFn xs).toFinset.sup id + 1

#guard GenLimit.FiniteWitness.Simplified.executableNormalization simpleG ∅ = 1
#guard GenLimit.FiniteWitness.Simplified.executableNormalization simpleG {0} = 1
#guard GenLimit.FiniteWitness.Simplified.executableNormalization simpleG {1} = 2
