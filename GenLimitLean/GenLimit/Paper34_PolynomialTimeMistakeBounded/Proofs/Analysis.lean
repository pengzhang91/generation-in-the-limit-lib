import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Paper 34 proofs: the estimates behind Proposition 23 and Corollary 24 b

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, pp. 15–16.

* `1/(p+1) + ⋯ + 1/Q ≥ ln((Q+1)/(p+1)) ≥ ln(Q/p)/2` for `1 ≤ p ≤ Q`
  (the second step is `p (Q+1)² ≥ Q (p+1)²`, i.e. `(Q-p)(Qp-1) ≥ 0`);
* `C(n, ⌊n/2⌋) ≥ 2ⁿ/(n+1)` (the middle binomial coefficient is the largest);
* a polynomial times `e^{n/4}` is eventually below `2ⁿ` (Corollary 24 b uses
  this with `ln 2 - 1/4 > 0`).
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

/-- AN1. `ln((Q+1)/(p+1)) ≤ 1/(p+1) + ⋯ + 1/Q`, term by term from
`ln(1 + 1/j) ≤ 1/j`. -/
theorem log_succ_ratio_le_harmonic_tail {p Q : ℕ} (hpQ : p ≤ Q) :
    Real.log (((Q : ℝ) + 1) / ((p : ℝ) + 1)) ≤ ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j := by
  induction Q, hpQ using Nat.le_induction with
  | base => simp
  | succ Q hpQ ih =>
    rw [Finset.sum_Ioc_succ_top hpQ]
    have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have hQ2 : (0 : ℝ) < (Q : ℝ) + 1 + 1 := by positivity
    have h1 : Real.log ((((Q + 1 : ℕ) : ℝ) + 1) / ((p : ℝ) + 1)) =
        Real.log (((Q : ℝ) + 1) / ((p : ℝ) + 1)) + Real.log (((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    have h2 : Real.log (((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1)) ≤ 1 / ((Q + 1 : ℕ) : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) by positivity)
      have h3 : ((Q : ℝ) + 1 + 1) / ((Q : ℝ) + 1) - 1 = 1 / ((Q + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    rw [h1]
    linarith

/-- AN2. `ln(Q/p)/2 ≤ ln((Q+1)/(p+1))` for `1 ≤ p ≤ Q`. -/
theorem half_log_le_log_succ_ratio {p Q : ℕ} (hp : 1 ≤ p) (hpQ : p ≤ Q) :
    Real.log ((Q : ℝ) / p) / 2 ≤ Real.log (((Q : ℝ) + 1) / ((p : ℝ) + 1)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hQ' : (p : ℝ) ≤ Q := by exact_mod_cast hpQ
  have hp0 : (0 : ℝ) < p := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have key : (Q : ℝ) / p ≤ (((Q : ℝ) + 1) / ((p : ℝ) + 1)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hp0 (by positivity)]
    have h1 : 0 ≤ (Q : ℝ) - p := by linarith
    have h2 : 0 ≤ (p : ℝ) * Q - 1 := by nlinarith
    nlinarith [mul_nonneg h1 h2]
  have := Real.log_le_log (by positivity) key
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- AN3. `2ⁿ ≤ (n + 1) C(n, ⌊n/2⌋)`: the `n + 1` binomial coefficients sum to `2ⁿ`
and each is at most the middle one (`Nat.choose_le_middle`). -/
theorem two_pow_le_succ_mul_choose_half (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose]
  calc ∑ m ∈ Finset.range (n + 1), n.choose m ≤ ∑ m ∈ Finset.range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum fun m _ => Nat.choose_le_middle m n
    _ = (n + 1) * n.choose (n / 2) := by simp

/-- AN4. For fixed `C, k`, eventually `C (n+1)^(k+1) e^{n/4} ≤ 2ⁿ`. -/
theorem eventually_poly_mul_exp_le_two_pow (C k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (C : ℝ) * ((n : ℝ) + 1) ^ (k + 1) * Real.exp ((n : ℝ) / 4) ≤ 2 ^ n := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.log 2 - 1 / 4 := ⟨_, rfl⟩
  have hc : 0 < c := by have := Real.log_two_gt_d9; rw [hcdef]; linarith
  have hlo := isLittleO_pow_exp_pos_mul_atTop (k + 1) hc
  have hεpos : 0 < 1 / ((C : ℝ) * Real.exp c + 1) := by positivity
  have hev := hlo.def hεpos
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually hev)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hx : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have h2 : Real.exp (c * ((n : ℝ) + 1)) * Real.exp ((n : ℝ) / 4) = Real.exp c * 2 ^ n := by
    rw [← Real.exp_add]
    have : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this, ← Real.exp_add]
    congr 1
    rw [hcdef]; ring
  have hC : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
  have he : 0 < Real.exp ((n : ℝ) / 4) := Real.exp_pos _
  calc (C : ℝ) * ((n : ℝ) + 1) ^ (k + 1) * Real.exp ((n : ℝ) / 4)
      ≤ (C : ℝ) * (1 / ((C : ℝ) * Real.exp c + 1) * Real.exp (c * ((n : ℝ) + 1))) *
        Real.exp ((n : ℝ) / 4) := by gcongr
    _ = ((C : ℝ) * Real.exp c / ((C : ℝ) * Real.exp c + 1)) * 2 ^ n := by
        rw [show (C : ℝ) * (1 / ((C : ℝ) * Real.exp c + 1) * Real.exp (c * ((n : ℝ) + 1))) *
          Real.exp ((n : ℝ) / 4) = (C : ℝ) * (1 / ((C : ℝ) * Real.exp c + 1)) *
          (Real.exp (c * ((n : ℝ) + 1)) * Real.exp ((n : ℝ) / 4)) by ring, h2]
        field_simp
    _ ≤ 1 * 2 ^ n := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = 2 ^ n := one_mul _

end GenLimit.PolynomialTimeMistakeBounded.Proofs
