import GenLimit.Paper38_HallucinationRates.BlockCounting
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The rate upper bound for arbitrary injective enumerations -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.KleinbergWei
open scoped Classical Topology BigOperators

theorem sum_layerCount (x : Stream BlockWord) (n : ℕ) :
    ∑ i ∈ (Finset.range n).image (fun t => (x t).1), layerCount x i n = n := by
  simp only [layerCount, Nat.count_eq_card_filter_range]
  exact (Finset.card_eq_sum_card_image (fun t => (x t).1) (Finset.range n)).symm.trans
    (Finset.card_range n)

theorem sum_layerErrors (P : BlockBudget) (D : BlockData P) (x : Stream BlockWord) (n : ℕ) :
    ∑ i ∈ (Finset.range n).image (fun t => (x t).1), layerErrors P D x i n =
      timeOrder.prefixCount (wrongTimes (blockGenerator P) D.language x) n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.range n).filter (· ∈ wrongTimes (blockGenerator P) D.language x))
    (t := (Finset.range n).image (fun t => (x t).1)) (f := fun t => (x t).1)
    (fun t ht => Finset.mem_image_of_mem _ (Finset.mem_filter.mp ht).1)
  simpa only [layerErrors, Nat.count_eq_card_filter_range, Finset.filter_filter,
    and_comm, timeOrder, OrderedLanguage.prefixCount, id_eq] using h.symm

theorem block_prefix_count_bound {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language)
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (htail : ∀ i, N ≤ i → (P.errors i : ℝ) ≤ r * (i + 1)) (n : ℕ) :
    (timeOrder.prefixCount (wrongTimes (blockGenerator P) D.language x) n : ℝ) ≤
      (∑ i ∈ Finset.range N, (i + 1 : ℕ)) + r * n := by
  let S := (Finset.range n).image (fun t => (x t).1)
  have hfiber : ∀ i, (layerErrors P D x i n : ℝ) ≤
      (if i < N then (i + 1 : ℝ) else 0) + r * layerCount x i n := by
    intro i
    by_cases hi : i < N
    · rw [if_pos hi]
      have hc : (layerErrors P D x i n : ℝ) ≤ i + 1 := by
        exact_mod_cast layerErrors_le_size D x hx i n
      have hnn : 0 ≤ r * layerCount x i n := mul_nonneg hr (Nat.cast_nonneg _)
      linarith
    · rw [if_neg hi, zero_add]
      have he : (layerErrors P D x i n : ℝ) * (i + 1) ≤
          (P.errors i : ℝ) * layerCount x i n := by
        exact_mod_cast layerErrors_mul_size_le D x hx i n
      have hb := mul_le_mul_of_nonneg_right (htail i (by omega))
        (Nat.cast_nonneg (layerCount x i n) : (0 : ℝ) ≤ _)
      have hpos : (0 : ℝ) < i + 1 := by positivity
      nlinarith
  have hs := Finset.sum_le_sum (s := S) (fun i _ => hfiber i)
  have hfinite : (∑ i ∈ S, if i < N then (i + 1 : ℝ) else 0) ≤
      ∑ i ∈ Finset.range N, (i + 1 : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ _
      positivity
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hcounts : (∑ i ∈ S, (layerCount x i n : ℝ)) = n := by
    exact_mod_cast sum_layerCount x n
  have herrs : (∑ i ∈ S, (layerErrors P D x i n : ℝ)) =
      timeOrder.prefixCount (wrongTimes (blockGenerator P) D.language x) n := by
    exact_mod_cast sum_layerErrors P D x n
  rw [hcounts, herrs] at hs
  push_cast
  linarith

/-- Any eventual upper bound on the per-block fractions bounds the run's
asymptotic rate. Only finitely many strings belong to the exceptional layers. -/
theorem block_rate_le_of_tail_bound {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language)
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ)
    (htail : ∀ i, N ≤ i → (P.errors i : ℝ) ≤ r * (i + 1)) :
    hallucinationRate (blockGenerator P) D.language x ≤ r := by
  let B : ℝ := ∑ i ∈ Finset.range N, (i + 1 : ℝ)
  have ht : Tendsto (fun n : ℕ => B / n + r) atTop (nhds r) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      (a := B)).add_const r
  have hcompare : ∀ᶠ n : ℕ in atTop,
      timeOrder.prefixRatio (wrongTimes (blockGenerator P) D.language x) n ≤ B / n + r := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [OrderedLanguage.prefixRatio, if_neg (by omega)]
    have hbound := block_prefix_count_bound D x hx r hr N htail n
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hnR]
    dsimp [B]
    push_cast at hbound
    have heq : ((∑ i ∈ Finset.range N, (i + 1 : ℝ)) / n + r) * n =
        (∑ i ∈ Finset.range N, (i + 1 : ℝ)) + r * n := by field_simp
    rwa [heq]
  exact (limsup_le_limsup hcompare
    (isCoboundedUnder_le_of_le atTop (timeOrder.prefixRatio_nonneg _))
    ht.isBoundedUnder_le).trans_eq ht.limsup_eq

/-- Achievability for any sequence of budgets approaching `β` from above
or below, provided every larger bound eventually dominates them. -/
theorem block_rateGenerates (P : BlockBudget) (β : ℝ) (hβ : 0 ≤ β)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i, N ≤ i →
      (P.errors i : ℝ) ≤ (β + ε) * (i + 1)) :
    RateGenerates (blockGenerator P) (blockClass P) β := by
  rintro K ⟨D, rfl⟩ x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := htail ε hε
  exact block_rate_le_of_tail_bound D x hx (β + ε) (by linarith) N hN

end GenLimit.HallucinationRates
