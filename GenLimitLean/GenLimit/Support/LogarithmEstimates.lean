import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Elementary logarithm estimates

`ln 2 ≤ 1`, `ln x ≤ log₂ x` for `x ≥ 1`, and, for fixed reals `a, b`,
`a + b log₂(2n²) ≤ n` for all large natural `n`.

Paper-independent; first used for P45 (Di Wang and Peng Ye).
-/

namespace GenLimit.Support.LogarithmEstimates

open Filter Topology

/-- `ln 2 ≤ 1`. -/
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- `ln x ≤ log₂ x` for `x ≥ 1`. -/
theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb, le_div_iff₀ hl2]
  nlinarith [log_two_le_one]

/-- For fixed `a, b`, `a + b log₂(2n²) ≤ n` for all large `n`. -/
theorem eventually_add_mul_logb_le (a b : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a + b * Real.logb 2 (2 * (n : ℝ) ^ 2) ≤ n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 2 * |b| / Real.log 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : 0 < K + 1 := by linarith
  have h1 : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (1 / (2 * (K + 1))) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  have h2 : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ (1 / (2 * (K + 1))) * ‖(n : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually h1
  have h3 : ∀ᶠ n : ℕ in atTop, 2 * (|a| + |b| + 1) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.and h3)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlog, hbig⟩ := hN n hn
  have hnpos : (0 : ℝ) < n := by linarith [abs_nonneg a, abs_nonneg b]
  have hlogb : Real.logb 2 (2 * (n : ℝ) ^ 2) = 1 + 2 * Real.log n / Real.log 2 := by
    rw [Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    field_simp
    push_cast
    ring
  rw [hlogb]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnpos] at hlog
  have e1 : b * (1 + 2 * Real.log n / Real.log 2) ≤ |b| + K * |Real.log n| := by
    have : b * (2 * Real.log n / Real.log 2) ≤ K * |Real.log n| := by
      calc b * (2 * Real.log n / Real.log 2) ≤ |b * (2 * Real.log n / Real.log 2)| :=
            le_abs_self _
        _ = K * |Real.log n| := by
          rw [hK, abs_mul, abs_div, abs_mul, abs_of_pos hl2, abs_two]
          ring
    nlinarith [le_abs_self b]
  have e2 : K * |Real.log n| ≤ n / 2 := by
    calc K * |Real.log n| ≤ K * (1 / (2 * (K + 1)) * n) := mul_le_mul_of_nonneg_left hlog hK0
      _ = n / 2 * (K / (K + 1)) := by field_simp
      _ ≤ n / 2 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hK1).2 (by linarith)) (by positivity)
      _ = n / 2 := mul_one _
  linarith [le_abs_self a]

end GenLimit.Support.LogarithmEstimates
