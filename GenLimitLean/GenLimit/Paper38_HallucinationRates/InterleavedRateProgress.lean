import GenLimit.Paper38_HallucinationRates.InterleavedCounts
import GenLimit.Support.OrdinalSchedules

/-! # The rate adversary always completes every binned layer -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support InterleavingSchedule
open scoped Classical

theorem rate_next_binned_of_cross (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (n : ℕ) (a : BoxWord Q)
    (ha : prediction G (stream Q G (rateRule Q G)) n = Sum.inl a)
    (hc : BaseCross ((leftHistory (state Q G (rateRule Q G) n).processed).length + 1)) :
    (state Q G (rateRule Q G) (n + 1)).localInputs =
      (state Q G (rateRule Q G) n).localInputs + 1 := by
  have he : evalList G (state Q G (rateRule Q G) n).history = Sum.inl a :=
    (stream_prediction Q G (rateRule Q G) n).symm.trans ha
  change (next (rateRule Q G) (state Q G (rateRule Q G) n)).localInputs = _
  unfold next
  split
  · simp only [rateRule, if_pos hc, State.extendBinned, State.extend]
  · rename_i b hb
    have hbad := he.symm.trans hb
    cases hbad

theorem binnedUnbounded_rate (Q : BoxBudget) (G : FreshGenerator (Word Q)) :
    BinnedUnbounded Q G (rateRule Q G) := by
  rcases output_component_infinite Q G (rateRule Q G) with hL | hR
  · have hE := infinite_occurrence_schedule
      (fun t => (prediction G (stream Q G (rateRule Q G)) t).isLeft) BaseCross hL baseCross_infinite
    apply binnedUnbounded_of_infinite_advances Q G (rateRule Q G)
    apply hE.mono
    intro t ht
    obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp ht.1
    have hc : BaseCross ((leftHistory (state Q G (rateRule Q G) t).processed).length + 1) := by
      rw [state_left_count]
      exact ht.2
    change (state Q G (rateRule Q G) t).localInputs < (state Q G (rateRule Q G) (t + 1)).localInputs
    rw [rate_next_binned_of_cross Q G t a ha hc]
    exact Nat.lt_succ_self _
  · exact binnedUnbounded_of_right_infinite Q G (rateRule Q G) hR

theorem rate_binnedTarget_class (Q : BoxBudget) (G : FreshGenerator (Word Q)) :
    binnedTarget Q G (rateRule Q G) ∈ activeBinnedClass :=
  binnedTarget_class Q G (rateRule Q G) (binnedUnbounded_rate Q G)

end GenLimit.HallucinationRates.JointAdversary
