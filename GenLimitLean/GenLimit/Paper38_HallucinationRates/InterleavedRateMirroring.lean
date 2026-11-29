import GenLimit.Paper38_HallucinationRates.InterleavedRateOverlap
import GenLimit.Paper38_HallucinationRates.BoxRateArithmetic

/-! # Mirroring and the per-box rate inequality in the interleaved run -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem base_later_prediction_available (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (R : BaseRule Q G) (i s u : ℕ) (hsu : s < u)
    (hui : InBaseBox Q i (prediction G (stream Q G R) u)) :
    (boxAvailable Q (baseInputs Q G R s) (basePredictions Q G R s) i).Nonempty := by
  obtain ⟨a, ha, hi⟩ := hui
  refine ⟨a, (mem_boxAvailable Q _ _ i a).mpr ⟨hi, ?_, ?_⟩⟩
  · intro hm
    obtain ⟨t, ht, he⟩ := (mem_baseInputs Q G R s a).mp hm
    apply prediction_fresh G (stream Q G R) u
    rw [ha]
    exact Generic.mem_sample_iff.mpr ⟨t, by omega, he⟩
  · intro hm
    obtain ⟨t, ht, he⟩ := (mem_basePredictions Q G R s a).mp hm
    have htu := hG _ (stream_injective Q G R) (he.trans ha.symm)
    omega

theorem base_mirror_if_later (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (i n s u : ℕ)
    (hnotfull : boxListCount Q i (baseInputs Q G (rateRule Q G) n) < boxQuota Q i)
    (hsu : s < u) (hun : u < n + 1)
    (hsi : InBaseBox Q i (prediction G (stream Q G (rateRule Q G)) s))
    (hui : InBaseBox Q i (prediction G (stream Q G (rateRule Q G)) u))
    (hc : ¬RateException Q G s) : InBaseBox Q i (stream Q G (rateRule Q G) (s + 1)) := by
  obtain ⟨a, ha, hi⟩ := hsi
  let R := rateRule Q G
  let S := state Q G R s
  obtain ⟨hp, hnext⟩ := rate_next_mirror_of_nonexception Q G s a ha hc
  have hroom : boxListCount Q a.1 (baseInputs Q G R s) < boxQuota Q a.1 := by
    rw [hi]
    exact (base_input_count_mono Q G R i (by omega : s ≤ n)).trans_lt hnotfull
  have hav : (boxAvailable Q (baseInputs Q G R s) (basePredictions Q G R s) a.1).Nonempty := by
    rw [hi]
    exact base_later_prediction_available Q G hG R i s u hsu hui
  have hword := (S.baseStep False a.1).mirror (by simp) hroom hav
  refine ⟨(S.baseStep False a.1).word, ?_, hword.trans hi⟩
  apply stream_next_input Q G R s
  rw [hnext, State.extendBase_history]

theorem base_mirror_count (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (i n : ℕ)
    (hnotfull : boxListCount Q i (baseInputs Q G (rateRule Q G) n) < boxQuota Q i) :
    boxListCount Q i (basePredictions Q G (rateRule Q G) n) ≤
      boxListCount Q i (baseInputs Q G (rateRule Q G) n) + baseOutputExceptionCount Q G i n + 1 := by
  let R := rateRule Q G
  let A := (Finset.range (n + 1)).filter (fun t => InBaseBox Q i (prediction G (stream Q G R) t))
  let good := A.filter (fun t => ¬RateException Q G t ∧ ∃ u ∈ A, t < u)
  let exc := A.filter (RateException Q G)
  let last := A.filter (fun t => ¬∃ u ∈ A, t < u)
  let inputs := (Finset.range (n + 1)).filter (fun t => InBaseBox Q i (stream Q G R t))
  have hgood : good.card ≤ inputs.card := by
    apply Finset.card_le_card_of_injOn (fun t => t + 1)
    · intro t ht
      obtain ⟨htA, hc, u, hu, htu⟩ := Finset.mem_filter.mp ht
      have hti := (Finset.mem_filter.mp htA).2
      obtain ⟨hun, hui⟩ := Finset.mem_filter.mp hu
      have hun' := Finset.mem_range.mp hun
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        base_mirror_if_later Q G hG i n t u hnotfull htu hun' hti hui hc⟩
    · intro a _ b _ hab
      dsimp at hab
      omega
  have hlast : last.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haA, haLast⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbLast⟩ := Finset.mem_filter.mp hb
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (haLast ⟨b, hbA, h⟩)
    · exact h
    · exact False.elim (hbLast ⟨a, haA, h⟩)
  have hcover : A ⊆ good ∪ exc ∪ last := by
    intro t ht
    by_cases hc : RateException Q G t
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hc⟩))
    · by_cases hl : ∃ u ∈ A, t < u
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hc, hl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hl⟩)
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcard' := Finset.card_union_le good exc
  have hexc : exc.card = baseOutputExceptionCount Q G i n := by
    simp only [exc, A, baseOutputExceptionCount, Finset.filter_filter, and_comm, R]
  rw [base_output_count_times, base_input_count_times]
  change A.card ≤ inputs.card + baseOutputExceptionCount Q G i n + 1
  omega

theorem base_wrong_rate_lower (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (i n : ℕ) (hbudget : r * (Q.halfSize i + 1) ≤ (Q.errors i : ℝ)) :
    r * boxListCount Q i (basePredictions Q G (rateRule Q G) n) ≤
      baseWrongCount Q G (rateRule Q G) i n + baseInputExceptionCount Q G i n +
        baseOutputExceptionCount Q G i n := by
  exact box_rate_count_lower (Q.halfSize i) (Q.errors i)
    (boxListCount Q i (baseInputs Q G (rateRule Q G) n))
    (boxListCount Q i (basePredictions Q G (rateRule Q G) n))
    (baseWrongCount Q G (rateRule Q G) i n)
    (baseInputExceptionCount Q G i n) (baseOutputExceptionCount Q G i n)
    ((state_baseInvariant Q G (rateRule Q G) n).quota i)
    (baseWrongCount_ge Q G hG (rateRule Q G) i n)
    (base_input_output_bound Q G hG i n) (base_mirror_count Q G hG i n)
    r hr₀ hr₁ hbudget

end GenLimit.HallucinationRates.JointAdversary
