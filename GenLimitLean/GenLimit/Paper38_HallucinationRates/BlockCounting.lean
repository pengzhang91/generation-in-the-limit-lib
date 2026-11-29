import GenLimit.Paper38_HallucinationRates.Blocks

/-! # Counting incorrect rounds within a block -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic
open scoped Classical

noncomputable def layerCount (x : Stream BlockWord) (i n : ℕ) : ℕ :=
  Nat.count (fun t => (x t).1 = i) n

noncomputable def layerErrors (P : BlockBudget) (D : BlockData P)
    (x : Stream BlockWord) (i n : ℕ) : ℕ :=
  Nat.count (fun t => (x t).1 = i ∧ t ∈ wrongTimes (blockGenerator P) D.language x) n

theorem enumeration_mem {α : Type*} {K : Set α} {x : Stream α}
    (hx : Enumeration x K) (n : ℕ) : x n ∈ K := by
  rw [← hx.2]
  exact ⟨n, rfl⟩

theorem layerCount_le_size {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (i n : ℕ) :
    layerCount x i n ≤ i + 1 := by
  rw [layerCount, Nat.count_eq_card_filter_range, ← D.card_tokens i]
  apply Finset.card_le_card_of_injOn (fun t => (x t).2.2)
  · intro t ht
    change t ∈ (Finset.range n).filter (fun t => (x t).1 = i) at ht
    have hm := enumeration_mem hx t
    simpa only [(Finset.mem_filter.mp ht).2] using hm.2
  · intro a ha b hb hab
    change a ∈ (Finset.range n).filter (fun t => (x t).1 = i) at ha
    change b ∈ (Finset.range n).filter (fun t => (x t).1 = i) at hb
    have hai := (Finset.mem_filter.mp ha).2
    have hbi := (Finset.mem_filter.mp hb).2
    apply hx.1
    apply Prod.ext (hai.trans hbi.symm)
    apply Prod.ext _ hab
    exact (enumeration_mem hx a).1.trans
      ((congrArg D.label (hai.trans hbi.symm)).trans (enumeration_mem hx b).1.symm)

theorem wrong_layerCount_ge_safe {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (t : ℕ)
    (ht : t ∈ wrongTimes (blockGenerator P) D.language x) :
    P.safeSize (x t).1 ≤ layerCount x (x t).1 (t + 1) := by
  let S := (Finset.range (t + 1)).filter (fun s => (x s).1 = (x t).1)
  have hsub : safeBlock P (x t).1 (x t).2.1 ⊆ S.image x := by
    intro w hw
    have hs := blockGenerator_wrong_implies_safe_seen D x hx t ht hw
    obtain ⟨s, hs, hsw⟩ := Generic.mem_sample_iff.mp hs
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, ?_⟩, hsw⟩
    rw [hsw]
    exact ((mem_safeBlock P _ _ _).mp hw).1
  have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  simpa only [card_safeBlock, layerCount, Nat.count_eq_card_filter_range, S] using hc

/-- Within one layer, incorrect rounds are confined to the last `errors i`
positions among its at most `i + 1` distinct observations. -/
theorem layerErrors_le_sub_safe {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (i n : ℕ) :
    layerErrors P D x i n ≤ layerCount x i n - (P.safeSize i - 1) := by
  rw [layerErrors, Nat.count_eq_card_filter_range, ← Nat.card_Ico]
  apply Finset.card_le_card_of_injOn (fun t => layerCount x i t)
  · intro t ht
    change t ∈ (Finset.range n).filter
      (fun t => (x t).1 = i ∧ t ∈ wrongTimes (blockGenerator P) D.language x) at ht
    obtain ⟨htn, hti, htw⟩ := Finset.mem_filter.mp ht
    change layerCount x i t ∈ Finset.Ico (P.safeSize i - 1) (layerCount x i n)
    rw [Finset.mem_Ico]
    have hb := wrong_layerCount_ge_safe D x hx t htw
    rw [hti, layerCount, Nat.count_succ, if_pos hti] at hb
    exact ⟨by change P.safeSize i - 1 ≤ Nat.count _ t; omega,
      Nat.count_strict_mono hti (Finset.mem_range.mp htn)⟩
  · intro a ha b hb hab
    change a ∈ (Finset.range n).filter
      (fun t => (x t).1 = i ∧ t ∈ wrongTimes (blockGenerator P) D.language x) at ha
    change b ∈ (Finset.range n).filter
      (fun t => (x t).1 = i ∧ t ∈ wrongTimes (blockGenerator P) D.language x) at hb
    exact Nat.count_injective (Finset.mem_filter.mp ha).2.1
      (Finset.mem_filter.mp hb).2.1 hab

/-- The finite-prefix fraction within a layer is at most its block budget.
This holds even when that block has only partially been presented. -/
theorem layerErrors_mul_size_le {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (i n : ℕ) :
    layerErrors P D x i n * (i + 1) ≤ P.errors i * layerCount x i n := by
  have hb := layerErrors_le_sub_safe D x hx i n
  have hc := layerCount_le_size D x hx i n
  have hp := P.positive i
  have hpq := P.le_size i
  have hs := P.safeSize_add_errors i
  have hspos := P.safeSize_pos i
  by_cases hz : layerErrors P D x i n = 0
  · simp [hz]
  have hsum : layerErrors P D x i n + (i + 1 - P.errors i) ≤ layerCount x i n := by
    omega
  have hnonneg := Nat.mul_le_mul_right (i + 1 - P.errors i) hc
  have hcancel : i + 1 - P.errors i + P.errors i = i + 1 := by omega
  nlinarith

theorem layerErrors_le_size {P : BlockBudget} (D : BlockData P)
    (x : Stream BlockWord) (hx : Enumeration x D.language) (i n : ℕ) :
    layerErrors P D x i n ≤ i + 1 :=
  (layerErrors_le_sub_safe D x hx i n).trans
    ((Nat.sub_le _ _).trans (layerCount_le_size D x hx i n))

end GenLimit.HallucinationRates
