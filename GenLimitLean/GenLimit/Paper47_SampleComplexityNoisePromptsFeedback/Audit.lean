import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback
import Lean.Util.CollectAxioms

/-!
# Paper 47: logical-dependency audit

Every theorem of the Paper 47 development, and of the four general files it
added under `GenLimit.Support` (`NFARuns`, `PrependedStreams`,
`WordCounting`, `ListSeparators`), uses only the standard logical axioms
`propext`, `Classical.choice` and `Quot.sound`; no declaration in those
namespaces is postulated. No cited result is taken as a hypothesis: the
cited Theorem 1 and Proposition 1 are proved by reuse of P02 and P16, and
Lemma 1 (Arenas et al. Lemma 3.2) is not stated, since P16 proves the
uncomputability result it serves by another reduction.

The Support files use the flat namespace `GenLimit.Support`, so their
declarations are listed by name.

Run from `GenLimitLean`:

```
lake env lean GenLimit/Paper47_SampleComplexityNoisePromptsFeedback/Audit.lean
```
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let prefixes := ["GenLimit.SampleComplexityNPF.",
    "_private.GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.",
    "GenLimit.Support.mem_evalFrom_iff_run",
    "GenLimit.Support.mem_evalFrom_append",
    "GenLimit.Support.prependStream_apply_getElem",
    "GenLimit.Support.prependStream_prefix",
    "GenLimit.Support.sample_prependStream_of_prefix",
    "GenLimit.Support.occurrenceContaminated_prependStream",
    "GenLimit.Support.boundedWords",
    "GenLimit.Support.mem_boundedWords",
    "GenLimit.Support.perm_finRange_iff",
    "GenLimit.Support.ncard_perm_finRange",
    "GenLimit.Support.two_pow_le_factorial",
    "GenLimit.Support.map_some_append_none_inj",
    "GenLimit.Support.append_cons_inj_of_forall_lt",
    "_private.GenLimit.Support.NFARuns.",
    "_private.GenLimit.Support.PrependedStreams.",
    "_private.GenLimit.Support.WordCounting.",
    "_private.GenLimit.Support.ListSeparators."]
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
  if count == 0 then throwError "No Paper 47 theorems found"
  unless failures.isEmpty do
    throwError m!"Paper 47 audit failed for {failures.size} declarations:\n{String.intercalate "\n" (failures.qsort (· < ·)).toList}"
  logInfo m!"AUDIT PASSED: {count} Paper 47 theorems; only standard logical axioms."
