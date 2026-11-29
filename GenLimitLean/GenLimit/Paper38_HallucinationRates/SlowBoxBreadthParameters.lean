import GenLimit.Paper38_HallucinationRates.BoxLanguages

/-! # The slow boxes satisfy the zero-breadth ordering hypotheses -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Support
open scoped Topology

theorem slowBox_errors_small (β : ℝ) (hβ : β ≤ 1) (i : ℕ) :
    (slowBoxBudget β hβ).errors i ≤ i + 1 := by
  apply ((slowBoxBudget β hβ).errors_le i).trans
  exact Nat.add_le_add_right (Nat.sqrt_le_self i) 1

theorem slowBox_errors_tendsto (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    Tendsto (slowBoxBudget β hβ₁).errors atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hq : Tendsto (fun i => (slowBoxSize i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp slowBoxSize_tendsto
  filter_upwards [hq.eventually (eventually_ge_atTop (((M : ℝ) + 1) / β))] with i hi
  have hb := (div_le_iff₀ hβ₀).mp hi
  have hp := slowBoxBudget_lower β hβ₁ i
  have hMR : (M : ℝ) ≤ (slowBoxBudget β hβ₁).errors i := by nlinarith
  exact_mod_cast hMR

theorem slowBox_low_unbounded (β : ℝ) (hβ : β < 1) :
    ∀ n, ∃ i, n < FiniteBlocks.offset
      (fun j => 2 * ((slowBoxBudget β hβ.le).halfSize j - (slowBoxBudget β hβ.le).errors j)) (i + 1) := by
  apply FiniteBlocks.unbounded_of_eventually_pos _ 1
  intro i hi
  have hq : 2 ≤ slowBoxSize i := by
    have hs := Nat.sqrt_pos.mpr hi
    dsimp [slowBoxSize]
    omega
  have hf : ⌊β * slowBoxSize i⌋₊ < slowBoxSize i := by
    apply (Nat.floor_lt' (by omega)).mpr
    have hqR : (0 : ℝ) < slowBoxSize i := by exact_mod_cast (by omega : 0 < slowBoxSize i)
    nlinarith
  change 0 < 2 * (slowBoxSize i - max 1 ⌊β * slowBoxSize i⌋₊)
  omega

end GenLimit.HallucinationRates
