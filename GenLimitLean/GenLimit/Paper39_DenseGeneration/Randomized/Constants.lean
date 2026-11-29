import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Finite matching and fixed-block constants

Theorem 2.3 uses `f(m) = 1 - (1 - 1/(m+1))^m`. The weaker randomized
generation theorem uses `(1 - 1/(m+1)) * f(m+1)`. This module proves their
bounds and limiting value. It does not assume or assert the online matching
competitive-ratio theorem or the randomized generator construction.
-/

namespace GenLimit.DenseGeneration.Randomized

open Filter
open scoped Topology

noncomputable def optimalRatio : ℝ := 1 - 1 / Real.exp 1

noncomputable def rankingRatio (m : ℕ) : ℝ := 1 - (1 - 1 / ((m : ℝ) + 1)) ^ m

noncomputable def fixedBlockRatio (m : ℕ) : ℝ :=
  (1 - 1 / ((m : ℝ) + 1)) * rankingRatio (m + 1)

theorem base_mem_Icc (m : ℕ) : 1 - 1 / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  constructor
  · have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 :=
      (div_le_one hden).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  · have := div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hden.le
    linarith

theorem rankingRatio_nonneg (m : ℕ) : 0 ≤ rankingRatio m := by
  exact sub_nonneg.mpr (pow_le_one₀ (base_mem_Icc m).1 (base_mem_Icc m).2)

theorem rankingRatio_le_one (m : ℕ) : rankingRatio m ≤ 1 :=
  sub_le_self _ (pow_nonneg (base_mem_Icc m).1 _)

theorem fixedBlockRatio_nonneg (m : ℕ) : 0 ≤ fixedBlockRatio m :=
  mul_nonneg (base_mem_Icc m).1 (rankingRatio_nonneg _)

theorem fixedBlockRatio_le_one (m : ℕ) : fixedBlockRatio m ≤ 1 := by
  exact (mul_le_mul (base_mem_Icc m).2 (rankingRatio_le_one _)
    (rankingRatio_nonneg _) (by norm_num)).trans_eq (one_mul 1)

/-- The limiting constant in Theorem 2.3. -/
theorem tendsto_rankingRatio : Tendsto rankingRatio atTop (𝓝 optimalRatio) := by
  unfold rankingRatio optimalRatio
  have hinput : Tendsto (fun n : ℕ => (n : ℝ) * (-1 / ((n : ℝ) + 1)))
      atTop (𝓝 (-1 : ℝ)) := by
    convert (tendsto_natCast_div_add_atTop (1 : ℝ)).neg using 1
    funext n
    ring
  have hp := Real.tendsto_one_add_pow_exp_of_tendsto hinput
  have hf := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  simpa only [rankingRatio, optimalRatio, neg_div, ← sub_eq_add_neg,
    Real.exp_neg, one_div] using hf

/-- The fixed-block guarantee in Theorem 4.3 approaches the sharp constant. -/
theorem tendsto_fixedBlockRatio : Tendsto fixedBlockRatio atTop (𝓝 optimalRatio) := by
  have hbase : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio := tendsto_rankingRatio.comp (tendsto_add_atTop_nat 1)
  simpa only [fixedBlockRatio, one_mul] using hbase.mul hratio

end GenLimit.DenseGeneration.Randomized
