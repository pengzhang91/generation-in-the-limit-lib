import GenLimit.Paper38_HallucinationRates.InterleavedRateMirroring
import GenLimit.Paper38_HallucinationRates.InterleavedErrorCounts

/-! # The quantitative rate lower bound for the concrete interleaved adversary

Exceptional rounds cost at most four square-root terms after summing over
base boxes. Correct binned outputs cost at most two more. All these terms
have vanishing frequency on the original, unprojected prediction clock.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open Filter GenLimit.Support GenLimit.KleinbergWei
open scoped Classical BigOperators Topology

theorem base_prefix_rate_lower (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (N : ℕ)
    (htail : ∀ i, N ≤ i → r * (Q.halfSize i + 1) ≤ (Q.errors i : ℝ)) (n : ℕ) :
    r * (basePredictions Q G (rateRule Q G) n).length ≤
      (((basePredictions Q G (rateRule Q G) n).filter
        (fun a => a ∉ baseTarget Q G (rateRule Q G))).length : ℝ) +
      (∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ)) + 4 * Nat.sqrt (n + 2) := by
  let R := rateRule Q G
  let S := (basePredictions Q G R n).toFinset.image Sigma.fst
  have hfiber : ∀ i, r * boxListCount Q i (basePredictions Q G R n) ≤
      baseWrongCount Q G R i n + baseInputExceptionCount Q G i n + baseOutputExceptionCount Q G i n +
        (if i < N then (2 * Q.halfSize i : ℝ) else 0) := by
    intro i
    by_cases hi : i < N
    · rw [if_pos hi]
      have hg : (boxListCount Q i (basePredictions Q G R n) : ℝ) ≤ 2 * Q.halfSize i := by
        exact_mod_cast boxListCount_le_size Q i _ (basePredictions_nodup Q G hG R n)
      have hm := mul_le_mul_of_nonneg_right hr₁
        (Nat.cast_nonneg (boxListCount Q i (basePredictions Q G R n)) : (0 : ℝ) ≤ _)
      have he : (0 : ℝ) ≤ baseWrongCount Q G R i n + baseInputExceptionCount Q G i n +
          baseOutputExceptionCount Q G i n := by positivity
      linarith
    · rw [if_neg hi, add_zero]
      exact base_wrong_rate_lower Q G hG r hr₀ hr₁ i n (htail i (by omega))
  have hs := Finset.sum_le_sum (s := S) (fun i _ => hfiber i)
  have hfinite : (∑ i ∈ S, if i < N then (2 * Q.halfSize i : ℝ) else 0) ≤
      ∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ _
      positivity
  have hin : (∑ i ∈ S, (baseInputExceptionCount Q G i n : ℝ)) ≤
      Nat.count (RateException Q G) (n + 1) := by
    exact_mod_cast sum_baseInputExceptionCount_le Q G S n
  have hout : (∑ i ∈ S, (baseOutputExceptionCount Q G i n : ℝ)) ≤
      Nat.count (RateException Q G) (n + 1) := by
    exact_mod_cast sum_baseOutputExceptionCount_le Q G S n
  have hexc : (Nat.count (RateException Q G) (n + 1) : ℝ) ≤ 2 * Nat.sqrt (n + 2) := by
    exact_mod_cast rateException_count_bound Q G (n + 1)
  have hsum : (∑ i ∈ S, (boxListCount Q i (basePredictions Q G R n) : ℝ)) =
      (basePredictions Q G R n).length := by
    exact_mod_cast sum_boxListCount Q _ (basePredictions_nodup Q G hG R n)
  have herr : (∑ i ∈ S, (baseWrongCount Q G R i n : ℝ)) =
      ((basePredictions Q G R n).filter (fun a => a ∉ baseTarget Q G R)).length := by
    exact_mod_cast baseWrongCount_sum Q G hG R n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, herr] at hs
  change r * (basePredictions Q G R n).length ≤
    (((basePredictions Q G R n).filter (fun a => a ∉ baseTarget Q G R)).length : ℝ) + _ + _
  linarith

theorem rate_prefix_lower_bound (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (N : ℕ)
    (htail : ∀ i, N ≤ i → r * (Q.halfSize i + 1) ≤ (Q.errors i : ℝ)) (n : ℕ) :
    r * n ≤
      (timeOrder.prefixCount (wrongTimes G (Set.range (stream Q G (rateRule Q G)))
        (stream Q G (rateRule Q G))) n : ℝ) +
      (∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ)) + 6 * (Nat.sqrt n + 1) := by
  cases n with
  | zero => simp only [Nat.cast_zero, mul_zero]; positivity
  | succ n =>
    let R := rateRule Q G
    have hb := base_prefix_rate_lower Q G hG r hr₀ hr₁ N htail n
    have he : (((basePredictions Q G R n).filter (fun a => a ∉ baseTarget Q G R)).length : ℝ) +
        (rightHistory (historyPredictionList G (state Q G R n).history)).length =
        timeOrder.prefixCount (wrongTimes G (Set.range (stream Q G R)) (stream Q G R)) (n + 1) +
          (binnedCorrectCount Q G R (n + 1) : ℝ) := by
      exact_mod_cast base_binned_error_count Q G R n
    have ht : ((basePredictions Q G R n).length : ℝ) +
        (rightHistory (historyPredictionList G (state Q G R n).history)).length = (n + 1 : ℕ) := by
      exact_mod_cast base_binned_output_count Q G R n
    have hr := mul_le_mul_of_nonneg_right hr₁
      (Nat.cast_nonneg (rightHistory (historyPredictionList G (state Q G R n).history)).length :
        (0 : ℝ) ≤ _)
    have hc : (binnedCorrectCount Q G R (n + 1) : ℝ) ≤ 2 * (Nat.sqrt (n + 1) + 1) := by
      exact_mod_cast binnedCorrectCount_bound Q G hG R (binnedUnbounded_rate Q G) (n + 1)
    have hsq : (Nat.sqrt (n + 2) : ℝ) ≤ Nat.sqrt (n + 1) + 1 := by
      exact_mod_cast Nat.sqrt_succ_le_succ_sqrt (n + 1)
    change r * (basePredictions Q G R n).length ≤ _ at hb
    change r * ((n + 1 : ℕ) : ℝ) ≤
      (timeOrder.prefixCount (wrongTimes G (Set.range (stream Q G R)) (stream Q G R)) (n + 1) : ℝ) + _ + _
    nlinarith

/-- Any asymptotic finite-box budget also lower-bounds the whole interleaved rate. -/
theorem rate_lower_of_budget_tail (Q : BoxBudget) (β : ℝ) (hβ₁ : β ≤ 1)
    (htail : ∀ r : ℝ, 0 < r → r < β →
      ∃ N, ∀ i, N ≤ i → r * (Q.halfSize i + 1) ≤ (Q.errors i : ℝ))
    (G : FreshGenerator (Word Q)) (hG : NoOutputRepetitions G) :
    β ≤ hallucinationRate G (Set.range (stream Q G (rateRule Q G))) (stream Q G (rateRule Q G)) := by
  let x := stream Q G (rateRule Q G)
  let W := wrongTimes G (Set.range x) x
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  by_cases hr₀ : 0 < r
  · obtain ⟨N, hN⟩ := htail r hr₀ hr
    let C : ℝ := ∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ)
    have hz : Tendsto (fun n : ℕ => C / n + 6 * ((Nat.sqrt n : ℝ) / n) + 6 / n)
        atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C)).add
        (GenLimit.SparseSquares.natSqrt_div_self_tendsto_zero.const_mul 6)).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (6 : ℝ)))
    have ht : Tendsto (fun n : ℕ => r - (C / n + 6 * ((Nat.sqrt n : ℝ) / n) + 6 / n))
        atTop (nhds r) := by simpa using tendsto_const_nhds.sub hz
    have hbound : ∀ᶠ n : ℕ in atTop,
        r - (C / n + 6 * ((Nat.sqrt n : ℝ) / n) + 6 / n) ≤ timeOrder.prefixRatio W n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hb := rate_prefix_lower_bound Q G hG r hr₀.le (hr.le.trans hβ₁) N hN n
      rw [OrderedLanguage.prefixRatio, if_neg (by omega)]
      apply (le_div_iff₀ (by exact_mod_cast hn)).mpr
      have heq : (r - (C / n + 6 * ((Nat.sqrt n : ℝ) / n) + 6 / n)) * n =
          r * n - C - 6 * (Nat.sqrt n : ℝ) - 6 := by field_simp; ring
      rw [heq]
      change r * (n : ℝ) ≤ (timeOrder.prefixCount W n : ℝ) + C + 6 * (Nat.sqrt n + 1) at hb
      linarith
    have h := limsup_le_limsup hbound ht.isCoboundedUnder_le
      (isBoundedUnder_of ⟨1, timeOrder.prefixRatio_le_one W⟩)
    simpa only [ht.limsup_eq] using h
  · exact (le_of_not_gt hr₀).trans (hallucinationRate_nonneg G _ _)

end GenLimit.HallucinationRates.JointAdversary
