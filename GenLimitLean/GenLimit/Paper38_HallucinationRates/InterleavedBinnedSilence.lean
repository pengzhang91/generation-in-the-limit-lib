import GenLimit.Paper38_HallucinationRates.InterleavedInputSteps
import GenLimit.Paper38_HallucinationRates.BinnedAdversary

/-! # Only two mandatory tokens can be correct binned outputs

The first token and all optional tokens avoid every earlier prediction when
they are chosen. Freshness excludes them from every later prediction. This
argument applies to either interleaving schedule and does not require output
nonrepetition.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem activeInput_nonmandatory (D : BinnedData (breadthBudget 1)) (n : ℕ)
    (h1 : (activeInput D n).2.2 ≠ 1) (h2 : (activeInput D n).2.2 ≠ 2) :
    (activePositionOrder.symm n).2.val = 0 ∨ 3 ≤ (activePositionOrder.symm n).2.val := by
  by_cases hs : (activePositionOrder.symm n).2.val < 3
  · have he : (activeInput D n).2.2 = (activePositionOrder.symm n).2.val :=
      activeToken_small D _ hs
    have hk1 : (activePositionOrder.symm n).2.val ≠ 1 := fun h => h1 (he.trans h)
    have hk2 : (activePositionOrder.symm n).2.val ≠ 2 := fun h => h2 (he.trans h)
    exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem binned_input_silent (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (w : BlockWord) (hw : w ∈ binnedTarget Q G R) (h1 : w.2.2 ≠ 1) (h2 : w.2.2 ≠ 2) :
    Sum.inr w ∉ outputSet G (stream Q G R) := by
  obtain ⟨s, hs⟩ := hw
  cases s with
  | zero =>
    rintro ⟨t, ht⟩
    apply prediction_fresh G (stream Q G R) t
    rw [ht]
    exact Generic.mem_sample_iff.mpr ⟨0, Nat.zero_lt_succ t, hs⟩
  | succ n =>
    obtain ⟨hnext, he⟩ := input_right_step Q G R n w hs
    let S := state Q G R n
    change w = activeInput S.binnedStep.data S.localInputs at he
    have hpos := activeInput_nonmandatory S.binnedStep.data S.localInputs
      (by simpa only [← he] using h1) (by simpa only [← he] using h2)
    have hz : w ∉ rightHistory (historyPredictionList G S.history) := by
      rw [he]
      exact S.binnedStep.silent hpos
    have ho : Sum.inr w ∉ listOutputs G S.history := by
      intro hm
      rw [← historyPredictionList_toFinset G S.history] at hm
      exact hz ((mem_rightHistory _ _).mpr (List.mem_toFinset.mp hm))
    apply chain_not_output_of_prefix G (chain Q G R) (n + 1) (S.history ++ [Sum.inr w])
    · change _ <+: (state Q G R (n + 1)).history
      rw [hnext, State.extendBinned_history]
      rw [he]
    · simp
    · exact not_output_append G S.history (Sum.inr w) (Sum.inr w) (by simp) ho

theorem binned_correct_token (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (w : BlockWord) (hw : w ∈ binnedTarget Q G R) (ho : Sum.inr w ∈ outputSet G (stream Q G R)) :
    w.2.2 = 1 ∨ w.2.2 = 2 := by
  by_contra h
  exact binned_input_silent Q G R w hw (not_or.mp h).1 (not_or.mp h).2 ho

theorem binned_zero_silent (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (H : BinnedUnbounded Q G R) (i : ℕ) :
    Sum.inr (activeLayer i, (finalData Q G R H).label (activeLayer i), 0) ∉
      outputSet G (stream Q G R) := by
  apply binned_input_silent Q G R _ _ (by change (0 : ℕ) ≠ 1; decide) (by change (0 : ℕ) ≠ 2; decide)
  rw [binnedTarget_eq Q G R H]
  refine ⟨⟨rfl, (finalData Q G R H).toBlockData.safe_subset _ (Finset.mem_range.mpr ?_)⟩, i, rfl⟩
  rw [active_safeSize]
  change 0 < 3
  omega

end GenLimit.HallucinationRates.JointAdversary
