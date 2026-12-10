import GenLimit.Paper48_BeyondAdversarialGeneration.Definitions
import GenLimit.Paper12_NoiseLossAndFeedback.Repetitions

/-!
# Beyond adversarial generation: removing repeated inputs

Bridge to Core's generation in the limit (presentations may repeat strings):
run an adversarial generator on the distinct strings of the history, in order
of first appearance. This is P12's `NoiseLossFeedback.repetitionAdapter`
(Bai, Panigrahi and Zhang, Appendix A), and the proof is P12's
`limit_withoutRepetitions_to_withRepetitions` for classes of infinite
languages. Only the time convention changes: P12's paper time `t` is Core's
time `t + 1` (`NoiseLossFeedback.correctAt_iff_generic_succ`).
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

universe u

variable {α : Type u}

/-- Run `G` on the deduplicated history: P12's repetition adapter. -/
noncomputable def dedupGen (G : Generic.Generator α) : Generic.Generator α :=
  NoiseLossFeedback.repetitionAdapter G

/-- Adversarial generation (with repetition) of a class of infinite languages
gives Core's generation in the limit, via `dedupGen`. -/
theorem dedupGen_isLimitGenerator {C : Generic.LanguageClass α} (hU : Generic.UUS C)
    {G : Generic.Generator α} (hG : AdversariallyGenerates .R G C) :
    Generic.IsLimitGenerator (dedupGen G) C := by
  have hP12 : NoiseLossFeedback.IsLimitGeneratorWithoutRepetitions G C := by
    intro L hL x hx
    obtain ⟨T, hT⟩ := hG L hL x hx
    exact ⟨T, fun t ht =>
      (NoiseLossFeedback.correctAt_iff_generic_succ G L x t).mpr (hT (t + 1) (by omega))⟩
  intro L hL x hx
  obtain ⟨T, hT⟩ :=
    NoiseLossFeedback.limit_withoutRepetitions_to_withRepetitions hU hP12 L hL x hx
  refine ⟨T + 1, fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  exact (NoiseLossFeedback.correctAt_iff_generic_succ _ L x s).mp (hT s (by omega))

end GenLimit.BeyondAdversarialGeneration.Proofs
