import GenLimit.Paper38_HallucinationRates.InterleavedBaseCompletion

/-! # The rate adversary enumerates a target in the full product class -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support InterleavingSchedule
open scoped Classical

theorem rate_completeAt_of_left_cleanup (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (n : ℕ) (a : BoxWord Q)
    (ha : prediction G (stream Q G (rateRule Q G)) n = Sum.inl a)
    (hc : BaseCleanup ((leftHistory (state Q G (rateRule Q G) n).processed).length + 1)) :
    CompleteAt Q G (rateRule Q G) n := by
  have he : evalList G (state Q G (rateRule Q G) n).history = Sum.inl a :=
    (stream_prediction Q G (rateRule Q G) n).symm.trans ha
  apply completeAt_of_append Q G (rateRule Q G) n a.1
  change (next (rateRule Q G) (state Q G (rateRule Q G) n)).history = _
  unfold next
  split
  · rename_i b hb
    have hba : b = a := Sum.inl.inj (hb.symm.trans he)
    subst b
    simp only [rateRule, if_neg hc.2, if_pos hc, State.extendBase_history]
  · rename_i b hb
    have hbad := he.symm.trans hb
    cases hbad

theorem rate_completeAt_infinite (Q : BoxBudget) (G : FreshGenerator (Word Q)) :
    {n | CompleteAt Q G (rateRule Q G) n}.Infinite := by
  rcases output_component_infinite Q G (rateRule Q G) with hL | hR
  · have hE := infinite_occurrence_schedule
      (fun t => (prediction G (stream Q G (rateRule Q G)) t).isLeft)
      BaseCleanup hL baseCleanup_infinite
    apply hE.mono
    intro t ht
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp ht.1
    apply rate_completeAt_of_left_cleanup Q G t a ha
    rw [state_left_count]
    exact ht.2
  · have hS : {n | GenLimit.SparseSquares.IsSquare n}.Infinite :=
      positiveSquares_infinite.mono (fun _ h => h.2)
    have hE := infinite_occurrence_schedule
      (fun t => (prediction G (stream Q G (rateRule Q G)) t).isRight)
      GenLimit.SparseSquares.IsSquare hR hS
    apply hE.mono
    intro t ht
    obtain ⟨a, ha⟩ := Sum.isRight_iff.mp ht.1
    apply completeAt_of_right_square Q G (rateRule Q G) t a ha
    rw [state_right_count]
    exact ht.2

theorem rate_baseTarget_class (Q : BoxBudget) (G : FreshGenerator (Word Q)) :
    baseTarget Q G (rateRule Q G) ∈ boxClass Q :=
  baseTarget_class_of_completion Q G (rateRule Q G) (rate_completeAt_infinite Q G)

theorem rate_target_class (Q : BoxBudget) (G : FreshGenerator (Word Q)) :
    Set.range (stream Q G (rateRule Q G)) ∈ sumLanguageClass (boxClass Q) activeBinnedClass :=
  ⟨baseTarget Q G (rateRule Q G), rate_baseTarget_class Q G,
    binnedTarget Q G (rateRule Q G), rate_binnedTarget_class Q G,
    (stream_range_split Q G (rateRule Q G)).symm⟩

end GenLimit.HallucinationRates.JointAdversary
