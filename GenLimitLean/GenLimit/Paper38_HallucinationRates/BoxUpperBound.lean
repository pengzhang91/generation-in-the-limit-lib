import GenLimit.Paper38_HallucinationRates.BoxCounting

/-! # Rate achievability for the nonrepeating finite-box generator -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.KleinbergWei
open scoped Classical BigOperators Topology

theorem box_prefix_bound (Q : BoxBudget) {K : Set (BoxWord Q)} (hK : K ∈ boxClass Q)
    (h z : List (BoxWord Q)) (hz : z.Nodup) (H : BoxRunInvariant Q h z)
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (htail : ∀ i, N ≤ i → (Q.errors i : ℝ) ≤ r * Q.halfSize i)
    (B : ℝ) (hB : 0 ≤ B) (hactive : ∀ i, lastBox Q z = some i → (Q.halfSize i : ℝ) ≤ B) :
    ((z.filter (fun w => w ∉ K)).length : ℝ) ≤
      (∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ)) + r * z.length + B := by
  let S := z.toFinset.image Sigma.fst
  have hfiber : ∀ i, (boxListCount Q i (z.filter (fun w => w ∉ K)) : ℝ) ≤
      (if i < N then (2 * Q.halfSize i : ℝ) else 0) + r * boxListCount Q i z +
        (if lastBox Q z = some i then B else 0) := by
    intro i
    have he := boxListCount_wrong_le Q hK z hz i
    have hnn : 0 ≤ r * boxListCount Q i z := mul_nonneg hr (Nat.cast_nonneg _)
    have hb : 0 ≤ (if lastBox Q z = some i then B else 0) := by split_ifs <;> positivity
    by_cases hi : i < N
    · rw [if_pos hi]
      have hsize : (boxListCount Q i (z.filter (fun w => w ∉ K)) : ℝ) ≤ 2 * Q.halfSize i := by
        exact_mod_cast boxListCount_le_size Q i _ (hz.filter _)
      linarith
    · rw [if_neg hi, zero_add]
      by_cases ha : lastBox Q z = some i
      · rw [if_pos ha]
        have he' : (boxListCount Q i (z.filter (fun w => w ∉ K)) : ℝ) ≤ Q.halfSize i := by
          exact_mod_cast he.trans (Q.errors_le i)
        have hb' := hactive i ha
        linarith
      · rw [if_neg ha, add_zero]
        by_cases hg : 0 < boxListCount Q i z
        · have hcomp : (Q.halfSize i : ℝ) ≤ boxListCount Q i z := by exact_mod_cast H.completed i hg ha
          exact (show (boxListCount Q i (z.filter (fun w => w ∉ K)) : ℝ) ≤ Q.errors i by exact_mod_cast he).trans
            ((htail i (by omega)).trans (mul_le_mul_of_nonneg_left hcomp hr))
        · have hle := boxListCount_filter_le Q i z hz (· ∉ K)
          have hzero : boxListCount Q i z = 0 := by omega
          have herr : boxListCount Q i (z.filter (fun w => w ∉ K)) = 0 := by omega
          simp only [hzero, herr, Nat.cast_zero, mul_zero, le_refl]
  have hs := Finset.sum_le_sum (s := S) (fun i _ => hfiber i)
  have hfinite : (∑ i ∈ S, if i < N then (2 * Q.halfSize i : ℝ) else 0) ≤
      ∑ i ∈ Finset.range N, (2 * Q.halfSize i : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ _
      positivity
  have hone : (∑ i ∈ S, if lastBox Q z = some i then B else 0) ≤ B := by
    cases heq : lastBox Q z with
    | none => simpa using hB
    | some j =>
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq]
      split_ifs <;> simp_all
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hsum : (∑ i ∈ S, (boxListCount Q i z : ℝ)) = z.length := by exact_mod_cast sum_boxListCount Q z hz
  have herr : (∑ i ∈ S, (boxListCount Q i (z.filter (fun w => w ∉ K)) : ℝ)) =
      (z.filter (fun w => w ∉ K)).length := by exact_mod_cast sum_boxListCount_filter Q z hz (· ∉ K)
  rw [hsum, herr] at hs
  linarith

theorem slowBox_prefix_bound (β : ℝ) (hβ₁ : β ≤ 1)
    {K : Set (BoxWord (slowBoxBudget β hβ₁))} (hK : K ∈ boxClass (slowBoxBudget β hβ₁))
    (x : Stream (BoxWord (slowBoxBudget β hβ₁))) (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (htail : ∀ i, N ≤ i → ((slowBoxBudget β hβ₁).errors i : ℝ) ≤ r * slowBoxSize i) (n : ℕ) :
    (timeOrder.prefixCount (wrongTimes (policyGenerator (boxPolicy (slowBoxBudget β hβ₁))) K x) n : ℝ) ≤
      (∑ i ∈ Finset.range N, (2 * slowBoxSize i : ℝ)) + r * n + slowBoxSize (2 * n + 2) := by
  let Q := slowBoxBudget β hβ₁
  let h := List.ofFn (fun i : Fin n => x i)
  let z := policyOutputs (boxPolicy Q) h n
  have hlen : h.length = n := List.length_ofFn
  have zlen : z.length = n := policyOutputs_length _ _ n
  have H : BoxRunInvariant Q h z := by
    have H := boxPolicy_invariant Q h n hlen.ge
    have ht : h.take n = h := by rw [← hlen, List.take_length]
    rwa [ht] at H
  have hb := box_prefix_bound Q hK h z (policyOutputs_nodup _ _ _) H r hr N htail
    (slowBoxSize (2 * n + 2)) (Nat.cast_nonneg _) (by
      intro i hi
      have hidx := H.active_bound i hi
      rw [hlen, zlen] at hidx
      exact_mod_cast slowBoxSize_mono (by omega : i ≤ 2 * n + 2))
  rw [zlen] at hb
  simpa only [z, h, policyOutputs_error_count] using hb

theorem slowBox_rate_generates (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    RateGenerates (policyGenerator (boxPolicy (slowBoxBudget β hβ₁)))
      (boxClass (slowBoxBudget β hβ₁)) β := by
  intro K hK x _
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (slowBoxSize_tendsto.eventually (eventually_ge_atTop M))
  have htail : ∀ i, N ≤ i → ((slowBoxBudget β hβ₁).errors i : ℝ) ≤ (β + ε) * slowBoxSize i := by
    intro i hi
    have hsize : (M : ℝ) ≤ slowBoxSize i := by exact_mod_cast hN i hi
    have hm := (div_lt_iff₀ hε).mp hM
    have he := slowBoxBudget_upper β hβ₀ hβ₁ i
    have hx := mul_le_mul_of_nonneg_left hsize hε.le
    nlinarith
  let C : ℝ := ∑ i ∈ Finset.range N, (2 * slowBoxSize i : ℝ)
  have ht : Tendsto (fun n : ℕ => C / n + (β + ε) + (slowBoxSize (2 * n + 2) : ℝ) / n)
      atTop (nhds (β + ε)) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C)).add_const
      (β + ε)).add slowBoxSize_sublinear
  have hbound : ∀ᶠ n : ℕ in atTop,
      timeOrder.prefixRatio (wrongTimes (policyGenerator (boxPolicy (slowBoxBudget β hβ₁))) K x) n ≤
        C / n + (β + ε) + (slowBoxSize (2 * n + 2) : ℝ) / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [OrderedLanguage.prefixRatio, if_neg (by omega)]
    have hb := slowBox_prefix_bound β hβ₁ hK x (β + ε) (by linarith) N htail n
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hnR).mpr
    have heq : (C / n + (β + ε) + (slowBoxSize (2 * n + 2) : ℝ) / n) * n =
        C + (β + ε) * n + slowBoxSize (2 * n + 2) := by field_simp
    rw [heq]
    exact hb
  exact (limsup_le_limsup hbound (isCoboundedUnder_le_of_le atTop (timeOrder.prefixRatio_nonneg _))
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq

theorem slowBox_nonrepeating_generatable (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    NonrepeatingRateGeneratable (boxClass (slowBoxBudget β hβ₁)) β :=
  ⟨policyGenerator (boxPolicy (slowBoxBudget β hβ₁)), policyGenerator_noRepetitions _,
    slowBox_rate_generates β hβ₀ hβ₁⟩

end GenLimit.HallucinationRates
