import GenLimit.Paper39_DenseGeneration.MultiOrder.FixedDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Vanishing normalized loss for square-root widths -/

namespace GenLimit.DenseGeneration.MultiOrder

open Filter
open scoped Topology

theorem tendsto_log2_div_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => ((Nat.log2 n : ℝ)+1) / (n:ℝ)^p) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^p) atTop (𝓝 0) := by
    simpa only [Function.comp_apply] using
      (isLittleO_log_rpow_atTop hp).natCast_atTop.tendsto_div_nhds_zero
  have hlogb : Tendsto (fun n : ℕ => Real.logb 2 n / (n:ℝ)^p) atTop (𝓝 0) := by
    simpa only [Real.logb,div_right_comm (Real.log _) (Real.log 2),zero_div] using hlog.div_const (Real.log 2)
  have hn : Tendsto (fun n : ℕ => (Nat.log2 n : ℝ) / (n:ℝ)^p) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => div_le_div_of_nonneg_right (Real.log2_le_logb n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hlogb
  have hone : Tendsto (fun n : ℕ => 1 / (n:ℝ)^p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  simpa only [add_div,zero_add] using hn.add hone

theorem tendsto_log2_div_sqrt :
    Tendsto (fun n : ℕ => ((Nat.log2 n : ℝ)+1) / Real.sqrt n) atTop (𝓝 0) := by
  simpa only [Real.sqrt_eq_rpow] using tendsto_log2_div_rpow (p := 1/2) (by norm_num)

/-- The early prefix, bounded-width exceptions and the incomplete heads all
have vanishing normalized mass. -/
theorem variable_error_limit (E C K : ℕ) :
    Tendsto (fun n : ℕ => ((E + C*(2*Nat.log2 n+1)+(Nat.log2 n+1)*(K*variableWidth n+2) : ℕ) : ℝ) / n)
      atTop (𝓝 0) := by
  let M : ℝ := E+2*C+2*K+2
  have hlim : Tendsto (fun n : ℕ => M*(((Nat.log2 n : ℝ)+1)/Real.sqrt n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_log2_div_sqrt.const_mul M
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  let s := Real.sqrt (n:ℝ)
  let l : ℝ := Nat.log2 n
  have hs : 1 ≤ s := by
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
    simpa [s] using this
  have hsq : s*s = n := Real.mul_self_sqrt (by positivity)
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hw : (variableWidth n : ℝ) ≤ 2*s := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ))
    change (variableWidth n : ℝ) < s+1 at h
    linarith
  have hbase : ((E + C*(2*Nat.log2 n+1)+(Nat.log2 n+1)*(K*variableWidth n+2) : ℕ) : ℝ) ≤ M*(l+1)*s := by
    push_cast
    change (E:ℝ) + C*(2*l+1)+(l+1)*(K*(variableWidth n:ℝ)+2) ≤ _
    have ha : (E:ℝ) ≤ E*(l+1)*s := by
      calc
        _ = (E:ℝ)*1*1 := by ring
        _ ≤ _ := by gcongr; linarith
    have hb : (C:ℝ)*(2*l+1) ≤ (2*C)*(l+1)*s := by
      calc
        _ ≤ (C:ℝ)*(2*(l+1)) := by gcongr; linarith
        _ = (2*C)*(l+1)*1 := by ring
        _ ≤ _ := by gcongr
    have hc : (l+1)*(K*(variableWidth n:ℝ)+2) ≤ (2*K+2)*(l+1)*s := by
      calc
        _ ≤ (l+1)*(K*(2*s)+2*s) := by gcongr; linarith
        _ = _ := by ring
    dsimp only [M]
    linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_div_of_nonneg_right hbase hn'.le).trans_eq
  change M*(l+1)*s/n = M*((l+1)/s)
  rw [← hsq]
  field_simp [show s ≠ 0 by linarith]

end GenLimit.DenseGeneration.MultiOrder
