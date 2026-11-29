import GenLimit.Paper39_DenseGeneration.MultiOrder.VariableError
import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupedFactor

/-! # The normalized grouped prefix loss vanishes -/

namespace GenLimit.DenseGeneration.MultiOrder

open Filter
open scoped Topology

theorem grouped_error_limit (E C K : ℕ) :
    Tendsto (fun n : ℕ => ((E+C*(2*Nat.log2 n+1)+(Nat.log2 n+1)*
        (K*(groupedSizes n).1+(groupedSizes n).2+1) : ℕ) : ℝ)/n) atTop (𝓝 0) := by
  let M : ℝ := E+2*C+2*K+3
  have hz := tendsto_log2_div_rpow (p := 1/3) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => M*(((Nat.log2 n:ℝ)+1)/(n:ℝ)^(1/3:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul M
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let s := (n:ℝ)^(2/3:ℝ)
  let g := (n:ℝ)^(1/3:ℝ)
  let l : ℝ := Nat.log2 n
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hs : 1 ≤ s := Real.one_le_rpow hn' (by norm_num)
  have hg : 0 < g := Real.rpow_pos_of_pos hp _
  have hprod : s*g = n := by dsimp [s,g]; rw [← Real.rpow_add hp]; norm_num
  have hsmall : g ≤ s := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have hb : ((groupedSizes n).1:ℝ) ≤ 2*s := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (2/3:ℝ))
    change ((groupedSizes n).1:ℝ) < s+1 at h
    linarith
  have hgr : ((groupedSizes n).2:ℝ) ≤ 2*s := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (1/3:ℝ))
    change ((groupedSizes n).2:ℝ) < g+1 at h
    linarith
  apply (div_le_iff₀ hp).mpr
  change _ ≤ (M*((l+1)/g))*n
  rw [← hprod]
  have he : (M*((l+1)/g))*(s*g) = M*(l+1)*s := by field_simp
  rw [he]
  push_cast
  change (E:ℝ)+C*(2*l+1)+(l+1)*(K*((groupedSizes n).1:ℝ)+((groupedSizes n).2:ℝ)+1) ≤ _
  have ha : (E:ℝ) ≤ E*(l+1)*s := by
    calc
      _ = (E:ℝ)*1*1 := by ring
      _ ≤ _ := by gcongr; linarith
  have hc : (C:ℝ)*(2*l+1) ≤ (2*C)*(l+1)*s := by
    calc
      _ ≤ (C:ℝ)*(2*(l+1)) := by gcongr; linarith
      _ = (2*C)*(l+1)*1 := by ring
      _ ≤ _ := by gcongr
  have hd : (l+1)*(K*((groupedSizes n).1:ℝ)+((groupedSizes n).2:ℝ)+1) ≤
      (2*K+3)*(l+1)*s := by
    calc
      _ ≤ (l+1)*(K*(2*s)+2*s+s) := by gcongr
      _ = _ := by ring
  dsimp only [M]
  linarith

end GenLimit.DenseGeneration.MultiOrder
