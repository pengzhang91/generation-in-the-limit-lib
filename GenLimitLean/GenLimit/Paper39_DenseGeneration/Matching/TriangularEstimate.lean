import GenLimit.Paper39_DenseGeneration.Randomized.Constants
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The finite upper bound on strict triangular instances

The potential accounts for expected fresh columns among the remaining ones.
Deleting a column with at least the mean fresh mass pays for the next row.
Taking the integer cutoff nearest to the right of m/e gives the sharp limit.
-/

namespace GenLimit.DenseGeneration.Matching.Triangular

open Filter
open scoped Topology

/-- Remaining expected credits after a prefix of a triangular instance. -/
noncomputable def potential (k r : ℕ) (mass : ℝ) : ℝ :=
  if r ≤ k then mass else (k : ℝ)*mass/r + (r-k : ℝ) - k*Real.log ((r : ℝ)/k)

theorem potential_zero (k : ℕ) : potential k 0 0 = 0 := by simp [potential]

theorem large_formula {k r : ℕ} (hk : 0 < k) (hr : k ≤ r) (mass : ℝ) :
    potential k r mass = (k : ℝ)*mass/r + (r-k : ℝ) - k*Real.log ((r : ℝ)/k) := by
  by_cases h : r ≤ k
  · have he : r = k := le_antisymm h hr
    subst r
    have hne : (k : ℝ) ≠ 0 := by positivity
    simp [potential, hne, mul_div_cancel_left₀]
  · simp [potential,h]

/-- Choose a still-present column with at least the mean surviving mass.
Each round can create at most one matching credit. -/
theorem potential_step {k r : ℕ} (hk : 0 < k) {before after w : ℝ}
    (hb : 0 ≤ before) (hw : w ≤ 1)
    (hdel : after+w ≤ (r : ℝ) / ((r : ℝ)+1) * before) :
    w + potential k r after ≤ potential k (r+1) before := by
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hr1 : (0 : ℝ) < (r : ℝ)+1 := by positivity
  by_cases hr : r < k
  · simp only [potential, if_pos hr.le, if_pos (Nat.succ_le_iff.mpr hr)]
    have hfrac : (r : ℝ)/((r : ℝ)+1) ≤ 1 := (div_le_one hr1).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_right hfrac hb]
  · have hkr := Nat.le_of_not_gt hr
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hrR : (0 : ℝ) < r := by exact_mod_cast lt_of_lt_of_le hk hkr
    have hkRr : (k : ℝ) ≤ r := by exact_mod_cast hkr
    rw [large_formula hk hkr,large_formula hk (Nat.le_succ_of_le hkr)]
    push_cast
    have hw' := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ((div_le_one hrR).2 hkRr))
    have hdel' := mul_le_mul_of_nonneg_left hdel (div_nonneg hkR.le hrR.le)
    have hrw : (k : ℝ) / r * ((r : ℝ)/((r : ℝ)+1)*before) = k*before/((r : ℝ)+1) := by field_simp
    rw [hrw] at hdel'
    have hlog := Real.log_le_sub_one_of_pos (div_pos hr1 hrR)
    have hquot : ((r : ℝ)+1)/r - 1 = 1/r := by field_simp; ring
    rw [hquot, Real.log_div hr1.ne' hrR.ne'] at hlog
    rw [Real.log_div hrR.ne' hkR.ne',Real.log_div hr1.ne' hkR.ne']
    have hlog' := mul_le_mul_of_nonneg_left hlog hkR.le
    have hka : (k : ℝ) * after / r = (k/r) * after := by ring
    rw [hka]
    linear_combination hdel' + hw' + hlog'

/-- Integer cutoff used for a block of `m` columns. -/
noncomputable def cutoff (m : ℕ) := ⌈(m : ℝ) / Real.exp 1⌉₊

theorem cutoff_pos {m : ℕ} (hm : 0 < m) : 0 < cutoff m :=
  Nat.ceil_pos.mpr (by positivity)

theorem cutoff_le (m : ℕ) : cutoff m ≤ m := by
  apply Nat.ceil_le.mpr
  apply div_le_self (by positivity)
  exact Real.one_le_exp (by norm_num)

noncomputable def cap (m : ℕ) : ℝ := potential (cutoff m) m m

theorem tendsto_cutoff_ratio :
    Tendsto (fun m : ℕ => (cutoff m : ℝ)/m) atTop (𝓝 (1 / Real.exp 1)) := by
  have hpos := Real.exp_pos 1
  have h := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hpos)
  convert h.div_const (Real.exp 1) using 1
  funext m
  dsimp only [Function.comp_apply,cutoff]
  rw [div_div, div_mul_cancel₀ _ hpos.ne']

/-- The hard block bounds have a common asymptotic ratio for every policy. -/
theorem tendsto_cap_ratio :
    Tendsto (fun m : ℕ => cap m / m) atTop (𝓝 Randomized.optimalRatio) := by
  let c : ℝ := 1 / Real.exp 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp tendsto_cutoff_ratio
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_cutoff_ratio.mul hlog)
  have hend : 1 + c * Real.log c = Randomized.optimalRatio := by
    simp [c,Randomized.optimalRatio]
    ring
  rw [← hend]
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < cutoff m := by exact_mod_cast cutoff_pos hm
  simp only [Function.comp_apply,cap,large_formula (cutoff_pos hm) (cutoff_le m),
    Real.log_div hmR.ne' hkR.ne', Real.log_div hkR.ne' hmR.ne']
  field_simp
  ring

end GenLimit.DenseGeneration.Matching.Triangular
