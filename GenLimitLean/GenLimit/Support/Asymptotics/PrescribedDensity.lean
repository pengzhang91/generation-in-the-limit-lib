import GenLimit.Support.Asymptotics.SparseSquares
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A partition with prescribed natural densities

For every `0 ≤ θ ≤ 1`, the naturals split into three infinite sets: one of
density `θ`, one of density zero, and the remainder of density `1 - θ`.
Floor increments give the prescribed frequency. Three disjoint square
subsequences ensure infinitude even at the endpoints without changing it.
-/

namespace GenLimit.Support.PrescribedDensity

open Filter
open scoped Classical Topology

noncomputable def ratio (A : Set ℕ) (n : ℕ) : ℝ := (Nat.count (· ∈ A) n : ℝ) / n

def ramp (θ : ℝ) : Set ℕ := {n | ⌊θ * n⌋₊ < ⌊θ * (n + 1)⌋₊}

theorem count_ramp (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (n : ℕ) :
    Nat.count (· ∈ ramp θ) n = ⌊θ * n⌋₊ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih]
    have hm : ⌊θ * n⌋₊ ≤ ⌊θ * (n + 1)⌋₊ := Nat.floor_mono (by nlinarith)
    have hs : ⌊θ * (n + 1)⌋₊ ≤ ⌊θ * n⌋₊ + 1 := by
      rw [← Nat.floor_add_one (mul_nonneg hθ₀ (Nat.cast_nonneg n))]
      exact Nat.floor_mono (by nlinarith)
    by_cases h : n ∈ ramp θ
    · rw [if_pos h]
      change ⌊θ * n⌋₊ < ⌊θ * (n + 1)⌋₊ at h
      push_cast
      omega
    · rw [if_neg h]
      change ¬⌊θ * n⌋₊ < ⌊θ * (n + 1)⌋₊ at h
      push_cast
      omega

theorem ramp_ratio_tendsto (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (ratio (ramp θ)) atTop (nhds θ) := by
  have hlo : Tendsto (fun n : ℕ => θ - 1 / (n : ℝ)) atTop (nhds θ) := by
    simpa using tendsto_const_nhds.sub tendsto_inverse_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio, count_ramp θ hθ₀ hθ₁]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hnR]
    have hfloor := (Nat.sub_one_lt_floor (θ * n)).le
    field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio, count_ramp θ hθ₀ hθ₁]
    exact (div_le_iff₀ (by exact_mod_cast hn)).mpr
      (Nat.floor_le (mul_nonneg hθ₀ (Nat.cast_nonneg n)))

theorem count_le_add_of_diff_subset (A B E : Set ℕ) (h : A \ B ⊆ E) (n : ℕ) :
    Nat.count (· ∈ A) n ≤ Nat.count (· ∈ B) n + Nat.count (· ∈ E) n := by
  simp only [Nat.count_eq_card_filter_range]
  apply (Finset.card_le_card (t :=
    ((Finset.range n).filter (· ∈ B)) ∪ ((Finset.range n).filter (· ∈ E))) ?_).trans
      (Finset.card_union_le _ _)
  intro k hk
  obtain ⟨hkn, hkA⟩ := Finset.mem_filter.mp hk
  by_cases hkB : k ∈ B
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkn, hkB⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkn, h ⟨hkA, hkB⟩⟩)

/-- Changing a set on a density-zero set preserves its natural density. -/
theorem ratio_tendsto_of_agree_off (A B E : Set ℕ) (θ : ℝ)
    (hagree : ∀ n, n ∉ E → (n ∈ A ↔ n ∈ B))
    (hB : Tendsto (ratio B) atTop (nhds θ))
    (hE : Tendsto (ratio E) atTop (nhds 0)) :
    Tendsto (ratio A) atTop (nhds θ) := by
  have hAB : A \ B ⊆ E := by
    intro n hn
    by_contra he
    exact hn.2 ((hagree n he).mp hn.1)
  have hBA : B \ A ⊆ E := by
    intro n hn
    by_contra he
    exact hn.2 ((hagree n he).mpr hn.1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hB.sub hE) (by simpa using hB.add hE)
  · intro n
    have hc : (Nat.count (· ∈ B) n : ℝ) ≤ Nat.count (· ∈ A) n + Nat.count (· ∈ E) n := by
      exact_mod_cast count_le_add_of_diff_subset B A E hBA n
    have hd := div_le_div_of_nonneg_right hc (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simp only [add_div] at hd
    exact sub_le_iff_le_add.mpr hd
  · intro n
    have hc : (Nat.count (· ∈ A) n : ℝ) ≤ Nat.count (· ∈ B) n + Nat.count (· ∈ E) n := by
      exact_mod_cast count_le_add_of_diff_subset A B E hAB n
    simpa only [ratio, add_div] using
      div_le_div_of_nonneg_right hc (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

def squares : Set ℕ := {n | SparseSquares.IsSquare n}

theorem squares_ratio_tendsto : Tendsto (ratio squares) atTop (nhds 0) := by
  apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n => ?_) SparseSquares.natSqrt_add_one_div_self_tendsto_zero
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast SparseSquares.count_isSquare_le_sqrt_add_one n

def squareResidue (r : ℕ) : Set ℕ := Set.range (fun k : ℕ => (3 * k + r) * (3 * k + r))

theorem squareResidue_infinite (r : ℕ) : (squareResidue r).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  nlinarith

theorem squareResidue_subset (r : ℕ) : squareResidue r ⊆ squares := by
  rintro _ ⟨k, rfl⟩
  exact ⟨3 * k + r, rfl⟩

theorem squareResidue_disjoint {r s : ℕ} (hr : r < 3) (hs : s < 3) (hrs : r ≠ s) :
    Disjoint (squareResidue r) (squareResidue s) := by
  rw [Set.disjoint_left]
  rintro n ⟨a, ha⟩ ⟨b, hb⟩
  have heq : 3 * a + r = 3 * b + s := by nlinarith
  omega

def densePart (θ : ℝ) : Set ℕ := (ramp θ \ squares) ∪ squareResidue 1
def sparsePart : Set ℕ := squareResidue 0
def otherPart (θ : ℝ) : Set ℕ := (densePart θ ∪ sparsePart)ᶜ

theorem densePart_infinite (θ : ℝ) : (densePart θ).Infinite :=
  (squareResidue_infinite 1).mono (Set.subset_union_right)

theorem sparsePart_infinite : sparsePart.Infinite := squareResidue_infinite 0

theorem dense_sparse_disjoint (θ : ℝ) : Disjoint (densePart θ) sparsePart := by
  rw [Set.disjoint_left]
  intro n hn hs
  rcases hn with hn | hn
  · exact hn.2 (squareResidue_subset 0 hs)
  · exact Set.disjoint_left.mp (squareResidue_disjoint (by omega) (by omega) (by omega : 1 ≠ 0)) hn hs

theorem otherPart_infinite (θ : ℝ) : (otherPart θ).Infinite := by
  apply (squareResidue_infinite 2).mono
  intro n hn hbad
  rcases hbad with (hd | hd) | hs
  · exact hd.2 (squareResidue_subset 2 hn)
  · exact Set.disjoint_left.mp (squareResidue_disjoint (by omega) (by omega) (by omega : 2 ≠ 1)) hn hd
  · exact Set.disjoint_left.mp (squareResidue_disjoint (by omega) (by omega) (by omega : 2 ≠ 0)) hn hs

theorem densePart_ratio_tendsto (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (ratio (densePart θ)) atTop (nhds θ) := by
  apply ratio_tendsto_of_agree_off _ (ramp θ) squares θ _
    (ramp_ratio_tendsto θ hθ₀ hθ₁) squares_ratio_tendsto
  intro n hn
  have hnr : n ∉ squareResidue 1 := fun h => hn (squareResidue_subset 1 h)
  simp [densePart, hn, hnr]

theorem sparsePart_ratio_tendsto : Tendsto (ratio sparsePart) atTop (nhds 0) := by
  apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n => ?_) squares_ratio_tendsto
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.count_mono_left (squareResidue_subset 0) :
      (Nat.count (· ∈ sparsePart) n : ℝ) ≤ Nat.count (· ∈ squares) n)
    (Nat.cast_nonneg n)

theorem count_partition (θ : ℝ) (n : ℕ) :
    Nat.count (· ∈ densePart θ) n + Nat.count (· ∈ sparsePart) n +
      Nat.count (· ∈ otherPart θ) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ]
    by_cases hd : n ∈ densePart θ
    · have hs : n ∉ sparsePart := fun h => Set.disjoint_left.mp (dense_sparse_disjoint θ) hd h
      have ho : n ∉ otherPart θ := fun h => h (Or.inl hd)
      rw [if_pos hd, if_neg hs, if_neg ho]
      omega
    · by_cases hs : n ∈ sparsePart
      · have ho : n ∉ otherPart θ := fun h => h (Or.inr hs)
        rw [if_neg hd, if_pos hs, if_neg ho]
        omega
      · have ho : n ∈ otherPart θ := by
          rintro (h | h)
          · exact hd h
          · exact hs h
        rw [if_neg hd, if_neg hs, if_pos ho]
        omega

theorem otherPart_ratio_tendsto (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    Tendsto (ratio (otherPart θ)) atTop (nhds (1 - θ)) := by
  have h : Tendsto (fun n => 1 - ratio (densePart θ) n - ratio sparsePart n)
      atTop (nhds (1 - θ)) := by
    simpa using (tendsto_const_nhds.sub (densePart_ratio_tendsto θ hθ₀ hθ₁)).sub
      sparsePart_ratio_tendsto
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc : (Nat.count (· ∈ densePart θ) n : ℝ) + Nat.count (· ∈ sparsePart) n +
      Nat.count (· ∈ otherPart θ) n = n := by exact_mod_cast count_partition θ n
  unfold ratio
  field_simp
  linarith

end GenLimit.Support.PrescribedDensity
