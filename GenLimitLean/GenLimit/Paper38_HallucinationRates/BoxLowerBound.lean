import GenLimit.Paper38_HallucinationRates.BoxMirrorCount
import GenLimit.Paper38_HallucinationRates.BoxUpperBound
import GenLimit.Paper38_HallucinationRates.BoxRateArithmetic
import GenLimit.Paper38_HallucinationRates.BoxBudgetTails

/-! # The matching nonrepeating rate lower bound

The finite-prefix proof charges every possible input/output overlap and
every missed mirror to a cleanup round. The single final prediction in a
box is absorbed in the denominator `q + 1`; this does not change the limit.
-/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.KleinbergWei
open scoped Classical BigOperators Topology

theorem box_wrong_rate_lower (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (i n : ℕ) (hbudget : r * (Q.halfSize i + 1) ≤ (Q.errors i : ℝ)) :
    r * boxListCount Q i (boxPredictions Q G n) ≤
      boxWrongCount Q G i n + boxInputCleanupCount Q G i n + boxOutputCleanupCount Q G i n := by
  exact box_rate_count_lower (Q.halfSize i) (Q.errors i)
    (boxListCount Q i (boxHistory Q G n)) (boxListCount Q i (boxPredictions Q G n))
    (boxWrongCount Q G i n) (boxInputCleanupCount Q G i n) (boxOutputCleanupCount Q G i n)
    (boxHistory_quota Q G n i) (boxWrongCount_ge Q G hG i n)
    (box_input_output_bound Q G hG i n) (box_mirror_count Q G hG i n)
    r hr₀ hr₁ hbudget

theorem sum_boxInputCleanupCount_le (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (S : Finset ℕ) (n : ℕ) :
    ∑ i ∈ S, boxInputCleanupCount Q G i n ≤ Nat.count BoxCleanup n := by
  simp only [boxInputCleanupCount, ← Finset.filter_filter]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simpa only [Nat.count_eq_card_filter_range] using Finset.card_filter_le
    (s := (Finset.range n).filter BoxCleanup) (p := fun t => (boxStream Q G t).1 ∈ S)

theorem sum_boxOutputCleanupCount_le (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (S : Finset ℕ) (n : ℕ) :
    ∑ i ∈ S, boxOutputCleanupCount Q G i n ≤ Nat.count (fun t => BoxCleanup (t + 1)) n := by
  simp only [boxOutputCleanupCount, ← Finset.filter_filter]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simpa only [Nat.count_eq_card_filter_range] using Finset.card_filter_le
    (s := (Finset.range n).filter (fun t => BoxCleanup (t + 1)))
    (p := fun t => (prediction G (boxStream Q G) t).1 ∈ S)

theorem cleanup_count_bound (n : ℕ) :
    Nat.count BoxCleanup n + Nat.count (fun t => BoxCleanup (t + 1)) n ≤ 2 * (Nat.sqrt n + 2) := by
  have hshift : Nat.count (fun t => BoxCleanup (t + 1)) n ≤ Nat.count BoxCleanup (n + 1) := by
    simp only [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card_of_injOn (fun t => t + 1)
    · intro t ht
      obtain ⟨htn, hc⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; have := Finset.mem_range.mp htn; omega), hc⟩
    · intro a _ b _ hab
      dsimp at hab
      omega
  have h₀ := GenLimit.SparseSquares.count_isSquare_le_sqrt_add_one n
  have h₁ := GenLimit.SparseSquares.count_isSquare_le_sqrt_add_one (n + 1)
  have hs := Nat.sqrt_succ_le_succ_sqrt n
  change Nat.sqrt (n + 1) ≤ Nat.sqrt n + 1 at hs
  change Nat.count BoxCleanup n ≤ _ at h₀
  change Nat.count BoxCleanup (n + 1) ≤ _ at h₁
  omega

theorem box_prefix_lower_bound (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (N : ℕ)
    (htail : ∀ i, N ≤ i → r * (Q.halfSize i + 1) ≤ (Q.errors i : ℝ)) (n : ℕ) :
    r * n ≤
      (timeOrder.prefixCount (wrongTimes G (Set.range (boxStream Q G)) (boxStream Q G)) n : ℝ) +
      (∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ)) + 2 * (Nat.sqrt n + 2) := by
  let S := (boxPredictions Q G n).toFinset.image Sigma.fst
  have hfiber : ∀ i, r * boxListCount Q i (boxPredictions Q G n) ≤
      boxWrongCount Q G i n + boxInputCleanupCount Q G i n + boxOutputCleanupCount Q G i n +
        (if i < N then (2 * Q.halfSize i : ℝ) else 0) := by
    intro i
    by_cases hi : i < N
    · rw [if_pos hi]
      have hg : (boxListCount Q i (boxPredictions Q G n) : ℝ) ≤ 2 * Q.halfSize i := by
        exact_mod_cast boxListCount_le_size Q i _ (boxPredictions_nodup Q G hG n)
      have hm := mul_le_mul_of_nonneg_right hr₁ (Nat.cast_nonneg (boxListCount Q i (boxPredictions Q G n)) : (0 : ℝ) ≤ _)
      have he : (0 : ℝ) ≤ boxWrongCount Q G i n + boxInputCleanupCount Q G i n + boxOutputCleanupCount Q G i n := by positivity
      linarith
    · rw [if_neg hi, add_zero]
      exact box_wrong_rate_lower Q G hG r hr₀ hr₁ i n (htail i (by omega))
  have hs := Finset.sum_le_sum (s := S) (fun i _ => hfiber i)
  have hfinite : (∑ i ∈ S, if i < N then (2 * Q.halfSize i : ℝ) else 0) ≤
      ∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ _
      positivity
  have hin : (∑ i ∈ S, (boxInputCleanupCount Q G i n : ℝ)) ≤ Nat.count BoxCleanup n := by
    exact_mod_cast sum_boxInputCleanupCount_le Q G S n
  have hout : (∑ i ∈ S, (boxOutputCleanupCount Q G i n : ℝ)) ≤ Nat.count (fun t => BoxCleanup (t + 1)) n := by
    exact_mod_cast sum_boxOutputCleanupCount_le Q G S n
  have hexc : (Nat.count BoxCleanup n : ℝ) + Nat.count (fun t => BoxCleanup (t + 1)) n ≤ 2 * (Nat.sqrt n + 2) := by
    exact_mod_cast cleanup_count_bound n
  have hsum : (∑ i ∈ S, (boxListCount Q i (boxPredictions Q G n) : ℝ)) = n := by
    exact_mod_cast (sum_boxListCount Q _ (boxPredictions_nodup Q G hG n)).trans (boxPredictions_length Q G n)
  have herr : (∑ i ∈ S, (boxWrongCount Q G i n : ℝ)) =
      timeOrder.prefixCount (wrongTimes G (Set.range (boxStream Q G)) (boxStream Q G)) n := by
    exact_mod_cast boxWrongCount_sum Q G hG n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, herr] at hs
  linarith

theorem slowBox_adversarial_rate (β : ℝ) (hβ₁ : β ≤ 1)
    (G : FreshGenerator (BoxWord (slowBoxBudget β hβ₁))) (hG : NoOutputRepetitions G) :
    β ≤ hallucinationRate G (Set.range (boxStream (slowBoxBudget β hβ₁) G))
      (boxStream (slowBoxBudget β hβ₁) G) := by
  let Q := slowBoxBudget β hβ₁
  let W := wrongTimes G (Set.range (boxStream Q G)) (boxStream Q G)
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  by_cases hr₀ : 0 < r
  · obtain ⟨N, htail⟩ := slowBox_budget_tail β hβ₁ r hr
    let C : ℝ := ∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ)
    have hz : Tendsto (fun n : ℕ => C / n + 2 * ((Nat.sqrt n : ℝ) / n) + 4 / n)
        atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C)).add
        (GenLimit.SparseSquares.natSqrt_div_self_tendsto_zero.const_mul 2)).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (4 : ℝ)))
    have ht : Tendsto (fun n : ℕ => r - (C / n + 2 * ((Nat.sqrt n : ℝ) / n) + 4 / n))
        atTop (nhds r) := by simpa using tendsto_const_nhds.sub hz
    have hbound : ∀ᶠ n : ℕ in atTop,
        r - (C / n + 2 * ((Nat.sqrt n : ℝ) / n) + 4 / n) ≤ timeOrder.prefixRatio W n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hb := box_prefix_lower_bound Q G hG r hr₀.le (hr.le.trans hβ₁) N htail n
      rw [OrderedLanguage.prefixRatio, if_neg (by omega)]
      apply (le_div_iff₀ (by exact_mod_cast hn)).mpr
      have heq : (r - (C / n + 2 * ((Nat.sqrt n : ℝ) / n) + 4 / n)) * n =
          r * n - C - 2 * (Nat.sqrt n : ℝ) - 4 := by field_simp; ring
      rw [heq]
      change r * (n : ℝ) ≤ (timeOrder.prefixCount W n : ℝ) + C + 2 * (Nat.sqrt n + 2) at hb
      linarith
    have h := limsup_le_limsup hbound ht.isCoboundedUnder_le
      (isBoundedUnder_of ⟨1, timeOrder.prefixRatio_le_one W⟩)
    simpa only [ht.limsup_eq] using h
  · exact (le_of_not_gt hr₀).trans (hallucinationRate_nonneg G _ _)

theorem slowBox_not_lower (β : ℝ) (hβ₁ : β ≤ 1)
    (β' : ℝ) (hβ' : β' < β) :
    ¬NonrepeatingRateGeneratable (boxClass (slowBoxBudget β hβ₁)) β' := by
  rintro ⟨G, hG, hRate⟩
  have hu := hRate _ (boxStream_target_class _ G) _ (boxStream_enumeration _ G)
  have hl := slowBox_adversarial_rate β hβ₁ G hG
  exact (not_le_of_gt hβ') (hl.trans hu)

end GenLimit.HallucinationRates
