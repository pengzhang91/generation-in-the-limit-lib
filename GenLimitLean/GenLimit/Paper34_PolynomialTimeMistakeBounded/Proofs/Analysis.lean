import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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
  sorry

/-- AN2. `ln(Q/p)/2 ≤ ln((Q+1)/(p+1))` for `1 ≤ p ≤ Q`. -/
theorem half_log_le_log_succ_ratio {p Q : ℕ} (hp : 1 ≤ p) (hpQ : p ≤ Q) :
    Real.log ((Q : ℝ) / p) / 2 ≤ Real.log (((Q : ℝ) + 1) / ((p : ℝ) + 1)) := by
  sorry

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
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
