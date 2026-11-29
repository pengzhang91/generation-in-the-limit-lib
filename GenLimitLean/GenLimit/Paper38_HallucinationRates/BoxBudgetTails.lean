import GenLimit.Paper38_HallucinationRates.BoxLanguages

/-! # Eventual lower-rate inequalities for the square-root box budgets -/

namespace GenLimit.HallucinationRates

open Filter

theorem slowBox_budget_tail (β : ℝ) (hβ₁ : β ≤ 1) (r : ℝ) (hr : r < β) :
    ∃ N, ∀ i, N ≤ i → r * ((slowBoxBudget β hβ₁).halfSize i + 1) ≤
      ((slowBoxBudget β hβ₁).errors i : ℝ) := by
  have hδ : 0 < β - r := sub_pos.mpr hr
  obtain ⟨M, hM⟩ := exists_nat_gt ((r + 1) / (β - r))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (slowBoxSize_tendsto.eventually (eventually_ge_atTop M))
  refine ⟨N, ?_⟩
  intro i hi
  have hsize : (M : ℝ) ≤ slowBoxSize i := by exact_mod_cast hN i hi
  have hm := (div_lt_iff₀ hδ).mp hM
  have hs := mul_le_mul_of_nonneg_left hsize hδ.le
  have hp := slowBoxBudget_lower β hβ₁ i
  change r * (slowBoxSize i + 1 : ℝ) ≤ _
  nlinarith

end GenLimit.HallucinationRates
