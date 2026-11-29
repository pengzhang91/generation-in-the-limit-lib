import GenLimit.Paper39_DenseGeneration.Matching.TriangularEstimate
import GenLimit.Paper39_DenseGeneration.Matching.BatchPrices

/-! # The triangular upper bound with capacity `q` -/

namespace GenLimit.DenseGeneration.Matching.Batch
open Filter Triangular
open scoped Topology

noncomputable def potential (q k r : ℕ) (mass : ℝ) : ℝ :=
  q * Triangular.potential k r (mass/q)

@[simp] theorem potential_zero (q k : ℕ) : potential q k 0 0 = 0 := by
  simp [potential,Triangular.potential_zero]

theorem potential_step {q k r : ℕ} (hq : 0 < q) (hk : 0 < k) {before after w : ℝ}
    (hb : 0 ≤ before) (hw : w ≤ q) (hdel : after+w ≤ (r : ℝ)/((r : ℝ)+1)*before) :
    w + potential q k r after ≤ potential q k (r+1) before := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h := Triangular.potential_step hk (before := before/q) (after := after/q) (w := w/q)
    (div_nonneg hb hqR.le) ((div_le_one hqR).2 hw)
    (by rw [← add_div,← mul_div_assoc]; exact div_le_div_of_nonneg_right hdel hqR.le)
  simpa [potential,mul_add,mul_div_cancel₀ _ hqR.ne',mul_div_cancel_left₀ _ hqR.ne'] using
    mul_le_mul_of_nonneg_left h hqR.le

noncomputable def cutoff (q m : ℕ) := ⌈(m : ℝ)/Real.exp (1/(q : ℝ))⌉₊
noncomputable def cap (q m : ℕ) : ℝ := potential q (cutoff q m) m m

theorem cutoff_pos (q : ℕ) {m : ℕ} (hm : 0 < m) : 0 < cutoff q m := Nat.ceil_pos.mpr (by positivity)
theorem cutoff_le (q m : ℕ) : cutoff q m ≤ m := by
  apply Nat.ceil_le.mpr
  exact div_le_self (by positivity) (Real.one_le_exp (by positivity))

theorem cutoff_limit (q : ℕ) :
    Tendsto (fun m : ℕ => (cutoff q m : ℝ)/m) atTop (𝓝 (1 / Real.exp (1/(q : ℝ)))) := by
  have hpos := Real.exp_pos (1/(q : ℝ))
  have h := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp
    (tendsto_natCast_atTop_atTop.atTop_div_const hpos)
  convert h.div_const (Real.exp (1/(q : ℝ))) using 1
  funext m
  dsimp only [Function.comp_apply,cutoff]
  rw [div_div, div_mul_cancel₀ _ hpos.ne']

theorem cap_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun m : ℕ => cap q m / m) atTop (𝓝 (ratio q)) := by
  let c : ℝ := 1/Real.exp (1/(q : ℝ))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : 0 < c := by unfold c; positivity
  have h := cutoff_limit q
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp h
  have hlim := h.add (tendsto_const_nhds (x := (q : ℝ)) |>.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h |>.add (h.mul hlog)))
  have hend : c + q*(1-c + c*Real.log c) = ratio q := by
    simp only [c,ratio,one_div,Real.log_inv,Real.log_exp,Real.exp_neg]
    field_simp
    ring
  rw [← hend]
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (0 : ℝ) < cutoff q m := by exact_mod_cast cutoff_pos q hm
  simp only [Function.comp_apply,cap,potential,Triangular.large_formula (cutoff_pos q hm) (cutoff_le q m),
    Real.log_div hmR.ne' hkR.ne', Real.log_div hkR.ne' hmR.ne']
  field_simp
  ring

end GenLimit.DenseGeneration.Matching.Batch
