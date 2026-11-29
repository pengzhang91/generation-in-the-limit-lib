import GenLimit.Paper38_HallucinationRates.InterleavedBaseInvariant
import GenLimit.Paper38_HallucinationRates.BoxCounting
import GenLimit.Support.SumStreamCounts

/-! # Base-box counts on the full interleaved clock

At state `n`, both lists contain the first `n + 1` inputs or predictions,
projected to the base component. No projected generator is assumed.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support
open scoped Classical BigOperators

def InBaseBox (Q : BoxBudget) (i : ℕ) (w : Word Q) : Prop :=
  ∃ a, w = Sum.inl a ∧ a.1 = i

noncomputable def baseInputs (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) : List (BoxWord Q) :=
  leftHistory (state Q G R n).history

noncomputable def basePredictions (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) : List (BoxWord Q) :=
  leftHistory (historyPredictionList G (state Q G R n).history)

theorem baseInputs_nodup (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) : (baseInputs Q G R n).Nodup :=
  leftHistory_nodup (state Q G R n).nodup

theorem basePredictions_nodup (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (R : BaseRule Q G) (n : ℕ) :
    (basePredictions Q G R n).Nodup := leftHistory_nodup (state_outputs_nodup Q G hG R n)

theorem basePredictions_stream (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    basePredictions Q G R n =
      leftHistory (List.ofFn (fun t : Fin (n + 1) => prediction G (stream Q G R) t)) := by
  rw [basePredictions, ← stream_history, historyPredictionList_stream]

theorem mem_baseInputs (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) (a : BoxWord Q) :
    a ∈ baseInputs Q G R n ↔ ∃ t < n + 1, stream Q G R t = Sum.inl a := by
  rw [baseInputs, mem_leftHistory, ← stream_history, List.mem_ofFn]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, t.isLt, ht⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨⟨t, ht⟩, he⟩

theorem mem_basePredictions (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) (a : BoxWord Q) :
    a ∈ basePredictions Q G R n ↔
      ∃ t < n + 1, prediction G (stream Q G R) t = Sum.inl a := by
  rw [basePredictions_stream, mem_leftHistory, List.mem_ofFn]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, t.isLt, ht⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨⟨t, ht⟩, he⟩

theorem base_input_count_times (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (i n : ℕ) :
    boxListCount Q i (baseInputs Q G R n) =
      ((Finset.range (n + 1)).filter (fun t => InBaseBox Q i (stream Q G R t))).card := by
  rw [baseInputs, ← stream_history, boxListCount, leftHistory_ofFn_filter_length,
    Nat.count_eq_card_filter_range]
  rfl

theorem base_output_count_times (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (i n : ℕ) :
    boxListCount Q i (basePredictions Q G R n) =
      ((Finset.range (n + 1)).filter
        (fun t => InBaseBox Q i (prediction G (stream Q G R) t))).card := by
  rw [basePredictions_stream, boxListCount, leftHistory_ofFn_filter_length,
    Nat.count_eq_card_filter_range]
  rfl

theorem base_input_count_mono (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (i : ℕ) : Monotone (fun n => boxListCount Q i (baseInputs Q G R n)) := by
  intro n m hnm
  exact ((leftHistory_prefix ((chain Q G R).toPrefixChain.prefix_of_le hnm)).filter
    (fun w : BoxWord Q => w.1 = i)).length_le

noncomputable def baseWrongCount (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (i n : ℕ) : ℕ :=
  boxListCount Q i ((basePredictions Q G R n).filter (fun a => a ∉ baseTarget Q G R))

theorem baseWrongCount_ge (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (R : BaseRule Q G) (i n : ℕ) :
    min (Q.errors i) (boxListCount Q i (basePredictions Q G R n)) ≤ baseWrongCount Q G R i n := by
  rw [← BoxProtocol.forbidden_card Q _ (basePredictions_nodup Q G hG R n) i]
  change _ ≤ boxListCount Q i _
  rw [← boxSeen_card_eq Q i _ ((basePredictions_nodup Q G hG R n).filter _)]
  apply Finset.card_le_card
  intro a ha
  apply (mem_boxSeen Q i _ a).mpr
  exact ⟨List.mem_filter.mpr ⟨BoxProtocol.forbidden_mem Q _ i ha,
    decide_eq_true (forbidden_not_target Q G R n i ha)⟩,
    BoxProtocol.forbidden_layer Q _ i ha⟩

theorem baseWrongCount_sum (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (R : BaseRule Q G) (n : ℕ) :
    ∑ i ∈ (basePredictions Q G R n).toFinset.image Sigma.fst, baseWrongCount Q G R i n =
      ((basePredictions Q G R n).filter (fun a => a ∉ baseTarget Q G R)).length :=
  sum_boxListCount_filter Q _ (basePredictions_nodup Q G hG R n) _

end GenLimit.HallucinationRates.JointAdversary
