import GenLimit.Paper38_HallucinationRates.InterleavedFirstVisits
import GenLimit.Paper38_HallucinationRates.InterleavedBaseCompletion

/-! # Both components of the breadth adversary complete

First visits to base boxes alternate between advancing the binned component
and filling the least incomplete base box. Nonrepetition supplies infinitely
many first visits whenever infinitely many predictions lie in the base.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support InterleavingSchedule
open scoped Classical

theorem breadth_next_binned_of_first (Q : BoxBudget) (G : FreshGenerator (Word Q)) (n : ℕ)
    (hf : FirstBaseVisit Q (prediction G (stream Q G (breadthRule Q G))) n)
    (hc : (Nat.count (FirstBaseVisit Q (prediction G (stream Q G (breadthRule Q G)))) n + 1) % 2 = 1) :
    state Q G (breadthRule Q G) (n + 1) = (state Q G (breadthRule Q G) n).extendBinned := by
  obtain ⟨a, ha, hn⟩ := hf
  have he : evalList G (state Q G (breadthRule Q G) n).history = Sum.inl a :=
    (stream_prediction Q G (breadthRule Q G) n).symm.trans ha
  have hv : a.1 ∉ (leftHistory (state Q G (breadthRule Q G) n).processed).toFinset.image Sigma.fst := by
    rwa [state_visited_eq]
  have hp : ((leftHistory (state Q G (breadthRule Q G) n).processed).toFinset.image Sigma.fst).card % 2 = 0 := by
    rw [state_visited_eq, baseVisited_card_eq_count]
    omega
  change next (breadthRule Q G) (state Q G (breadthRule Q G) n) = _
  unfold next
  split
  · rename_i b hb
    have hba : b = a := Sum.inl.inj (hb.symm.trans he)
    subst b
    simp only [breadthRule, if_neg hv, if_pos hp]
  · rename_i b hb
    cases he.symm.trans hb

theorem breadth_completeAt_of_first (Q : BoxBudget) (G : FreshGenerator (Word Q)) (n : ℕ)
    (hf : FirstBaseVisit Q (prediction G (stream Q G (breadthRule Q G))) n)
    (hc : (Nat.count (FirstBaseVisit Q (prediction G (stream Q G (breadthRule Q G)))) n + 1) % 2 = 0) :
    CompleteAt Q G (breadthRule Q G) n := by
  obtain ⟨a, ha, hn⟩ := hf
  have he : evalList G (state Q G (breadthRule Q G) n).history = Sum.inl a :=
    (stream_prediction Q G (breadthRule Q G) n).symm.trans ha
  have hv : a.1 ∉ (leftHistory (state Q G (breadthRule Q G) n).processed).toFinset.image Sigma.fst := by
    rwa [state_visited_eq]
  have hp : ((leftHistory (state Q G (breadthRule Q G) n).processed).toFinset.image Sigma.fst).card % 2 ≠ 0 := by
    rw [state_visited_eq, baseVisited_card_eq_count]
    omega
  apply completeAt_of_append Q G (breadthRule Q G) n a.1
  change (next (breadthRule Q G) (state Q G (breadthRule Q G) n)).history = _
  unfold next
  split
  · rename_i b hb
    have hba : b = a := Sum.inl.inj (hb.symm.trans he)
    subst b
    simp only [breadthRule, if_neg hv, if_neg hp, State.extendBase_history]
  · rename_i b hb
    cases he.symm.trans hb

theorem breadth_next_mirror_of_seen (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (n : ℕ) (a : BoxWord Q)
    (ha : prediction G (stream Q G (breadthRule Q G)) n = Sum.inl a)
    (hn : ¬FirstBaseVisit Q (prediction G (stream Q G (breadthRule Q G))) n) :
    ∃ hp : binnedProgress
      (rightHistory (historyPredictionList G (state Q G (breadthRule Q G) n).history)).length ≤
        (state Q G (breadthRule Q G) n).localInputs,
      state Q G (breadthRule Q G) (n + 1) =
        (state Q G (breadthRule Q G) n).extendBase False a.1 hp := by
  have he : evalList G (state Q G (breadthRule Q G) n).history = Sum.inl a :=
    (stream_prediction Q G (breadthRule Q G) n).symm.trans ha
  have hv : a.1 ∈ (leftHistory (state Q G (breadthRule Q G) n).processed).toFinset.image Sigma.fst := by
    rw [state_visited_eq]
    by_contra hv
    exact hn ⟨a, ha, hv⟩
  refine ⟨(state Q G (breadthRule Q G) n).base_progress_of_left a he, ?_⟩
  change next (breadthRule Q G) (state Q G (breadthRule Q G) n) = _
  unfold next
  split
  · rename_i b hb
    have hba : b = a := Sum.inl.inj (hb.symm.trans he)
    subst b
    simp only [breadthRule, if_pos hv]
  · rename_i b hb
    cases he.symm.trans hb

private theorem parity_infinite (r : ℕ) (hr : r < 2) : {n : ℕ | n % 2 = r}.Infinite := by
  have hi : Function.Injective (fun n : ℕ => 2 * n + r) := by
    intro a b h
    change 2 * a + r = 2 * b + r at h
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  change (2 * n + r) % 2 = r
  omega

theorem binnedUnbounded_breadth (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) : BinnedUnbounded Q G (breadthRule Q G) := by
  let R := breadthRule Q G
  rcases output_component_infinite Q G R with hL | hR
  · have hf := firstBaseVisits_infinite Q (prediction G (stream Q G R))
      (hG _ (stream_injective Q G R)) hL
    have hE := infinite_occurrence_schedule (FirstBaseVisit Q (prediction G (stream Q G R)))
      (fun n => n % 2 = 1) hf (parity_infinite 1 (by omega))
    apply binnedUnbounded_of_infinite_advances Q G R
    apply hE.mono
    intro t ht
    change (state Q G R t).localInputs < (state Q G R (t + 1)).localInputs
    rw [breadth_next_binned_of_first Q G t ht.1 ht.2]
    change (state Q G R t).localInputs < (state Q G R t).localInputs + 1
    omega
  · exact binnedUnbounded_of_right_infinite Q G R hR

theorem breadth_completeAt_infinite (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) : {n | CompleteAt Q G (breadthRule Q G) n}.Infinite := by
  let R := breadthRule Q G
  rcases output_component_infinite Q G R with hL | hR
  · have hf := firstBaseVisits_infinite Q (prediction G (stream Q G R))
      (hG _ (stream_injective Q G R)) hL
    have hE := infinite_occurrence_schedule (FirstBaseVisit Q (prediction G (stream Q G R)))
      (fun n => n % 2 = 0) hf (parity_infinite 0 (by omega))
    exact hE.mono (fun t ht => breadth_completeAt_of_first Q G t ht.1 ht.2)
  · have hS : {n | GenLimit.SparseSquares.IsSquare n}.Infinite :=
      positiveSquares_infinite.mono (fun _ h => h.2)
    have hE := infinite_occurrence_schedule
      (fun t => (prediction G (stream Q G R) t).isRight) GenLimit.SparseSquares.IsSquare hR hS
    apply hE.mono
    intro t ht
    obtain ⟨a, ha⟩ := Sum.isRight_iff.mp ht.1
    apply completeAt_of_right_square Q G R t a ha
    rw [state_right_count]
    exact ht.2

theorem breadth_target_class (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) :
    Set.range (stream Q G (breadthRule Q G)) ∈ sumLanguageClass (boxClass Q) activeBinnedClass :=
  ⟨baseTarget Q G (breadthRule Q G),
    baseTarget_class_of_completion Q G (breadthRule Q G) (breadth_completeAt_infinite Q G hG),
    binnedTarget Q G (breadthRule Q G),
    binnedTarget_class Q G (breadthRule Q G) (binnedUnbounded_breadth Q G hG),
    (stream_range_split Q G (breadthRule Q G)).symm⟩

end GenLimit.HallucinationRates.JointAdversary
