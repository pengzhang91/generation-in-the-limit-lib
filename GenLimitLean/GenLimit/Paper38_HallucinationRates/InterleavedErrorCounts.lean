import GenLimit.Paper38_HallucinationRates.InterleavedBaseCounting
import GenLimit.Paper38_HallucinationRates.InterleavedBinnedCounting

/-! # Combining error counts from the two output components -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support
open scoped Classical

theorem sum_error_counts {α β : Type*} (f : ℕ → α ⊕ β) (K : Set α) (L : Set β) (n : ℕ) :
    Nat.count (fun t => ∃ a, f t = Sum.inl a ∧ a ∉ K) n +
        Nat.count (fun t => (f t).isRight) n =
      Nat.count (fun t => f t ∉ sumLanguage K L) n +
        Nat.count (fun t => ∃ b, f t = Sum.inr b ∧ b ∈ L) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    simp only [sumLanguage, Set.mem_setOf_eq] at ih
    cases f n with
    | inl a =>
      by_cases ha : a ∈ K <;> simp [sumLanguage, ha] <;> omega
    | inr b =>
      by_cases hb : b ∈ L <;> simp [sumLanguage, hb] <;> omega

theorem base_binned_error_count (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    ((basePredictions Q G R n).filter (fun a => a ∉ baseTarget Q G R)).length +
        (rightHistory (historyPredictionList G (state Q G R n).history)).length =
      timeOrder.prefixCount (wrongTimes G (Set.range (stream Q G R)) (stream Q G R)) (n + 1) +
        binnedCorrectCount Q G R (n + 1) := by
  have h := sum_error_counts (prediction G (stream Q G R)) (baseTarget Q G R)
    (binnedTarget Q G R) (n + 1)
  have hw : Nat.count (fun t => prediction G (stream Q G R) t ∉
      sumLanguage (baseTarget Q G R) (binnedTarget Q G R)) (n + 1) =
      timeOrder.prefixCount (wrongTimes G (Set.range (stream Q G R)) (stream Q G R)) (n + 1) := by
    rw [← stream_range_split, Nat.count_eq_card_filter_range]
    simp only [timeOrder, GenLimit.KleinbergWei.OrderedLanguage.prefixCount, wrongTimes,
      correctTimes, Set.mem_compl_iff, Set.mem_setOf_eq, id_eq]
  rw [hw] at h
  rw [basePredictions_stream, leftHistory_ofFn_filter_length,
    ← stream_history, historyPredictionList_stream, rightHistory_ofFn_length]
  exact h

theorem base_binned_output_count (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    (basePredictions Q G R n).length +
      (rightHistory (historyPredictionList G (state Q G R n).history)).length = n + 1 := by
  rw [basePredictions, left_right_history_length, historyPredictionList_length, state_length]

end GenLimit.HallucinationRates.JointAdversary
