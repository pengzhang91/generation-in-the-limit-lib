import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! # The finite-box rate inequality with explicit exception counts

This is the arithmetic shared by the single-component and interleaved
adversaries. Input/output overlap and missed mirrors are kept separate.
-/

namespace GenLimit.HallucinationRates

theorem box_rate_count_lower (q p inputs outputs errors overlap missed : ℕ)
    (hquota : inputs ≤ 2 * q - p)
    (herrors : min p outputs ≤ errors)
    (hunion : inputs + outputs ≤ 2 * q + overlap)
    (hmirror : inputs < 2 * q - p → outputs ≤ inputs + missed + 1)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hbudget : r * (q + 1) ≤ (p : ℝ)) :
    r * outputs ≤ (errors : ℝ) + overlap + missed := by
  have hO : (0 : ℝ) ≤ overlap := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ missed := Nat.cast_nonneg _
  have hgR := mul_le_mul_of_nonneg_right hr₁ (Nat.cast_nonneg outputs : (0 : ℝ) ≤ outputs)
  by_cases hg : outputs ≤ p
  · rw [Nat.min_eq_right hg] at herrors
    have he : (outputs : ℝ) ≤ errors := by exact_mod_cast herrors
    linarith
  · rw [Nat.min_eq_left (by omega : p ≤ outputs)] at herrors
    have he : (p : ℝ) ≤ errors := by exact_mod_cast herrors
    by_cases hfull : inputs = 2 * q - p
    · have hb : outputs ≤ p + overlap := by omega
      have hb' : (outputs : ℝ) ≤ p + overlap := by exact_mod_cast hb
      linarith
    · have hm := hmirror (lt_of_le_of_ne hquota hfull)
      have hb : outputs ≤ q + 1 + overlap + missed := by omega
      have hb' : (outputs : ℝ) ≤ q + 1 + overlap + missed := by exact_mod_cast hb
      have hscale := mul_le_mul_of_nonneg_left hb' hr₀
      have hexc := mul_le_mul_of_nonneg_left (show (0 : ℝ) ≤ overlap + missed by positivity)
        (sub_nonneg.mpr hr₁)
      nlinarith

end GenLimit.HallucinationRates
