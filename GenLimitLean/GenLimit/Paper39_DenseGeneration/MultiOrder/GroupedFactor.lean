import GenLimit.Paper39_DenseGeneration.MultiOrder.SmallBlocks
import GenLimit.Paper39_DenseGeneration.Randomized.Constants
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The grouped loss factor and its limit in Appendix E -/

namespace GenLimit.DenseGeneration.MultiOrder

open Filter Randomized
open scoped Topology

noncomputable def groupRatio (g : ℕ) := (1 - 1/(g:ℝ))*rankingRatio g

theorem groupRatio_nonneg (g : ℕ) (hg : 0 < g) : 0 ≤ groupRatio g := by
  apply mul_nonneg _ (rankingRatio_nonneg _)
  have h : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  exact sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity))

noncomputable def groupCross (k b g : ℕ) : ℝ :=
  4 * (((k:ℝ)*b+g)/g)^(1-1/(k:ℝ))

noncomputable def groupedFactor (k m : ℕ) : ℝ :=
  let b := (groupedSizes m).1
  let g := (groupedSizes m).2
  groupRatio g * (1-groupCross k b g*g/b)

private theorem grouped_ratio_tendsto :
    Tendsto (fun n : ℕ => ((groupedSizes n).2 : ℝ)/(groupedSizes n).1) atTop (𝓝 0) := by
  have hz := (tendsto_rpow_neg_atTop (y := (1:ℝ)/3) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 2*(n:ℝ)^(-(1/3:ℝ))) atTop (𝓝 0) := by simpa using hz.const_mul 2
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hg := Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (1/3:ℝ))
  have hb := Nat.le_ceil ((n:ℝ)^(2/3:ℝ))
  have hg1 := Real.one_le_rpow h (by norm_num : 0 ≤ (1/3:ℝ))
  have hpair : (n:ℝ)^(-(1/3:ℝ)) * (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  apply (div_le_iff₀ (show (0:ℝ) < (groupedSizes n).1 by exact_mod_cast (groupedSizes_pos n hn).1)).mpr
  calc
    _ ≤ 2*(n:ℝ)^(1/3:ℝ) := by change (⌈(n:ℝ)^(1/3:ℝ)⌉₊ : ℝ) ≤ _; linarith
    _ = (2*(n:ℝ)^(-(1/3:ℝ)))*(n:ℝ)^(2/3:ℝ) := by rw [mul_assoc,hpair]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

private theorem cross_identity {k b g : ℕ} (hb : 0 < b) (hg : 0 < g) :
    groupCross k b g*g/b =
      4*((k:ℝ)+(g:ℝ)/b)^(1-1/(k:ℝ))*((g:ℝ)/b)^(1/(k:ℝ)) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  let R : ℝ := (g:ℝ)/b
  have hR : 0 < R := div_pos hg' hb'
  let e : ℝ := 1-1/(k:ℝ)
  have he : 1-e = 1/(k:ℝ) := by dsimp [e]; ring
  have hratio : ((k:ℝ)*b+g)/g = ((k:ℝ)+R)/R := by dsimp [R]; field_simp
  change 4*(((k:ℝ)*b+g)/g)^e*g/b = _
  rw [hratio,Real.div_rpow (by positivity) hR.le]
  have hrem : R/R^e = R^(1/(k:ℝ)) := by
    calc
      _ = R^(1:ℝ)/R^e := by rw [Real.rpow_one]
      _ = R^(1-e) := (Real.rpow_sub hR ..).symm
      _ = _ := congrArg (fun u : ℝ => R^u) he
  calc
    _ = 4 * ((k:ℝ)+R)^e * (R/R^e) := by dsimp only [R]; ring
    _ = _ := by rw [hrem]

theorem tendsto_groupedFactor {k : ℕ} (hk : 0 < k) :
    Tendsto (groupedFactor k) atTop (𝓝 optimalRatio) := by
  let g (n : ℕ) := (groupedSizes n).2
  let b (n : ℕ) := (groupedSizes n).1
  let R (n : ℕ) : ℝ := (g n : ℝ)/b n
  have hR : Tendsto R atTop (𝓝 0) := grouped_ratio_tendsto
  have hg : Tendsto g atTop atTop := by
    apply tendsto_atTop.2
    intro j
    have hl := (tendsto_rpow_atTop (y := (1:ℝ)/3) (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hl.eventually_ge_atTop (j:ℝ)] with n hn
    exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
  have hg' := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hg
  have hbase : Tendsto (fun n : ℕ => 1-1/(g n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hg' : Tendsto (fun n => 1/(g n : ℝ)) atTop (𝓝 0))
  have hratio : Tendsto (fun n => groupRatio (g n)) atTop (𝓝 optimalRatio) := by
    simpa only [groupRatio,one_mul] using hbase.mul (tendsto_rankingRatio.comp hg)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hh : 0 < 1/(k:ℝ) := by positivity
  have hpow : Tendsto (fun n => (R n)^(1/(k:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.zero_rpow hh.ne'] using (Real.continuous_rpow_const hh.le).continuousAt.tendsto.comp hR
  have hK : Tendsto (fun n => (k:ℝ)+R n) atTop (𝓝 (k:ℝ)) := by simpa using tendsto_const_nhds.add hR
  have hpowK := (Real.continuousAt_rpow_const (k:ℝ) (1-1/(k:ℝ)) (Or.inl hk'.ne')).tendsto.comp hK
  have hzero : Tendsto (fun n => groupCross k (b n) (g n)*g n/b n) atTop (𝓝 0) := by
    have hlim := (hpowK.const_mul 4).mul hpow
    simp only [mul_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (cross_identity (k := k) (groupedSizes_pos n hn).1 (groupedSizes_pos n hn).2).symm
  simpa only [sub_zero,mul_one] using hratio.mul (tendsto_const_nhds.sub hzero : Tendsto (fun n => 1-groupCross k (b n) (g n)*g n/b n) atTop (𝓝 (1-0)))

end GenLimit.DenseGeneration.MultiOrder
