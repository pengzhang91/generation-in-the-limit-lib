import GenLimit.Paper38_HallucinationRates.InterleavedRateTarget

/-! # Square-root bounds on interruptions in the rate adversary -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support InterleavingSchedule
open scoped Classical

def RateException (Q : BoxBudget) (G : FreshGenerator (Word Q)) (t : ℕ) : Prop :=
  ((prediction G (stream Q G (rateRule Q G)) t).isLeft ∧
    GenLimit.SparseSquares.IsSquare
      (Nat.count (fun s => (prediction G (stream Q G (rateRule Q G)) s).isLeft) t + 1)) ∨
  ((prediction G (stream Q G (rateRule Q G)) t).isRight ∧
    GenLimit.SparseSquares.IsSquare
      (Nat.count (fun s => (prediction G (stream Q G (rateRule Q G)) s).isRight) t + 1))

theorem rateException_of_left_square (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (t : ℕ) (a : BoxWord Q) (ha : prediction G (stream Q G (rateRule Q G)) t = Sum.inl a)
    (hs : GenLimit.SparseSquares.IsSquare
      ((leftHistory (state Q G (rateRule Q G) t).processed).length + 1)) : RateException Q G t := by
  refine Or.inl ⟨by simp only [ha, Sum.isLeft_inl], ?_⟩
  rwa [← state_left_count]

theorem rateException_of_right_square (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (t : ℕ) (a : BlockWord) (ha : prediction G (stream Q G (rateRule Q G)) t = Sum.inr a)
    (hs : GenLimit.SparseSquares.IsSquare
      ((rightHistory (state Q G (rateRule Q G) t).processed).length + 1)) : RateException Q G t := by
  refine Or.inr ⟨by simp only [ha, Sum.isRight_inr], ?_⟩
  rwa [← state_right_count]

theorem rateException_count_bound (Q : BoxBudget) (G : FreshGenerator (Word Q)) (n : ℕ) :
    Nat.count (RateException Q G) n ≤ 2 * Nat.sqrt (n + 1) := by
  let p := fun t => (prediction G (stream Q G (rateRule Q G)) t).isLeft = true
  let q := fun t => (prediction G (stream Q G (rateRule Q G)) t).isRight = true
  let A := fun t => p t ∧ GenLimit.SparseSquares.IsSquare (Nat.count p t + 1)
  let B := fun t => q t ∧ GenLimit.SparseSquares.IsSquare (Nat.count q t + 1)
  have hu : Nat.count (RateException Q G) n ≤ Nat.count A n + Nat.count B n := by
    rw [Nat.count_eq_card_filter_range (p := RateException Q G) n,
      Nat.count_eq_card_filter_range (p := A) n, Nat.count_eq_card_filter_range (p := B) n]
    have he : (Finset.range n).filter (RateException Q G) =
        (Finset.range n).filter A ∪ (Finset.range n).filter B := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_union, RateException, A, B, p, q]
      tauto
    rw [he]
    exact Finset.card_union_le _ _
  have hA := count_occurrence_schedule_le p GenLimit.SparseSquares.IsSquare n
  have hB := count_occurrence_schedule_le q GenLimit.SparseSquares.IsSquare n
  change Nat.count A n ≤ cleanupCount (Nat.count p n) at hA
  change Nat.count B n ≤ cleanupCount (Nat.count q n) at hB
  have hAp := (cleanupCount_bound (Nat.count p n)).trans
    (Nat.sqrt_le_sqrt (Nat.add_le_add_right (Nat.count_le (p := p)) 1))
  have hBp := (cleanupCount_bound (Nat.count q n)).trans
    (Nat.sqrt_le_sqrt (Nat.add_le_add_right (Nat.count_le (p := q)) 1))
  omega

theorem rate_next_mirror_of_nonexception (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (n : ℕ) (a : BoxWord Q)
    (ha : prediction G (stream Q G (rateRule Q G)) n = Sum.inl a) (hn : ¬RateException Q G n) :
    ∃ hp : binnedProgress
      (rightHistory (historyPredictionList G (state Q G (rateRule Q G) n).history)).length ≤
        (state Q G (rateRule Q G) n).localInputs,
      state Q G (rateRule Q G) (n + 1) = (state Q G (rateRule Q G) n).extendBase False a.1 hp := by
  let S := state Q G (rateRule Q G) n
  have he : evalList G S.history = Sum.inl a := (stream_prediction Q G (rateRule Q G) n).symm.trans ha
  have hsq : ¬GenLimit.SparseSquares.IsSquare ((leftHistory S.processed).length + 1) :=
    fun h => hn (rateException_of_left_square Q G n a ha h)
  have hc : ¬BaseCross ((leftHistory S.processed).length + 1) := fun h => hsq (baseCross_square h)
  have hd : ¬BaseCleanup ((leftHistory S.processed).length + 1) := fun h => hsq h.1
  refine ⟨S.base_progress_of_left a he, ?_⟩
  change next (rateRule Q G) S = _
  unfold next
  split
  · rename_i b hb
    have hba : b = a := Sum.inl.inj (hb.symm.trans he)
    subst b
    simp only [rateRule, if_neg hc, if_neg hd]
    rfl
  · rename_i b hb
    have hbad := he.symm.trans hb
    cases hbad

end GenLimit.HallucinationRates.JointAdversary
