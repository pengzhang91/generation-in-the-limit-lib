import GenLimit.Support.Asymptotics.RelativeDensity
import GenLimit.Support.Asymptotics.PairDensity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Transferring ambient density bounds to a target of known positive density -/

namespace GenLimit.Support.RelativeDensity

open Filter GenLimit.KleinbergWei PrescribedDensity
open scoped Classical Topology

private theorem count_classical (p : ℕ → Prop) (d : DecidablePred p) (n : ℕ) :
    @Nat.count p d n = @Nat.count p (Classical.decPred p) n :=
  congrArg (fun h : DecidablePred p => @Nat.count p h n) (Subsingleton.elim _ _)

theorem count_ratio_eq_ratio_mul_inv (A K : Set ℕ) (n : ℕ) :
    (Nat.count (· ∈ A) n : ℝ) / Nat.count (· ∈ K) n = ratio A n * (ratio K n)⁻¹ := by
  simp only [ratio, count_classical]
  by_cases hn : n = 0
  · simp [hn]
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    by_cases hk : @Nat.count (· ∈ K) (Classical.decPred (· ∈ K)) n = 0
    · simp [hk]
    · have hkR : (@Nat.count (· ∈ K) (Classical.decPred (· ∈ K)) n : ℝ) ≠ 0 := by exact_mod_cast hk
      field_simp

theorem lowerDensity_ge_of_ambient (K : Set ℕ) (hK : K.Infinite) (A : Set ℕ)
    (d c : ℝ) (hd : 0 < d) (hden : Tendsto (ratio K) atTop (nhds d))
    (hc : c ≤ liminf (ratio (A ∩ K)) atTop) :
    c / d ≤ (OrderedLanguage.increasing K hK).lowerDensity A := by
  have hi : Tendsto (fun n => (ratio K n)⁻¹) atTop (nhds d⁻¹) := hden.inv₀ hd.ne'
  have h := le_liminf_mul
    (Eventually.of_forall (PairDensity.ratio_nonneg (A ∩ K)))
    (isBoundedUnder_of ⟨1, PairDensity.ratio_le_one (A ∩ K)⟩)
    (Eventually.of_forall (fun n => inv_nonneg.mpr (PairDensity.ratio_nonneg K n)))
    hi.isCoboundedUnder_ge
  rw [hi.liminf_eq] at h
  have hc' := (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hd.le)).trans h
  rw [OrderedLanguage.increasing_lowerDensity_eq_liminf]
  simp only [count_classical] at hc' ⊢
  have he : (fun n : ℕ => (Nat.count (· ∈ A ∩ K) n : ℝ) / Nat.count (· ∈ K) n) =
      (fun n => ratio (A ∩ K) n * (ratio K n)⁻¹) := by
    funext n
    simpa only [count_classical] using count_ratio_eq_ratio_mul_inv (A ∩ K) K n
  simp only [count_classical] at he
  rw [he, div_eq_mul_inv]
  exact hc'

theorem upperDensity_le_of_ambient (K : Set ℕ) (hK : K.Infinite) (A : Set ℕ)
    (d c : ℝ) (hd : 0 < d) (hden : Tendsto (ratio K) atTop (nhds d))
    (hc : limsup (ratio (A ∩ K)) atTop ≤ c) :
    (OrderedLanguage.increasing K hK).upperDensity A ≤ c / d := by
  have hi : Tendsto (fun n => (ratio K n)⁻¹) atTop (nhds d⁻¹) := hden.inv₀ hd.ne'
  have h := limsup_mul_le
    (Eventually.frequently (Eventually.of_forall (PairDensity.ratio_nonneg (A ∩ K))))
    (isBoundedUnder_of ⟨1, PairDensity.ratio_le_one (A ∩ K)⟩)
    (Eventually.of_forall (fun n => inv_nonneg.mpr (PairDensity.ratio_nonneg K n)))
    hi.isBoundedUnder_le
  rw [hi.limsup_eq] at h
  have hc' := h.trans (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hd.le))
  rw [increasing_upperDensity_eq_limsup]
  simp only [count_classical] at hc' ⊢
  have he : (fun n : ℕ => (Nat.count (· ∈ A ∩ K) n : ℝ) / Nat.count (· ∈ K) n) =
      (fun n => ratio (A ∩ K) n * (ratio K n)⁻¹) := by
    funext n
    simpa only [count_classical] using count_ratio_eq_ratio_mul_inv (A ∩ K) K n
  simp only [count_classical] at he
  rw [he, div_eq_mul_inv]
  exact hc'

end GenLimit.Support.RelativeDensity
