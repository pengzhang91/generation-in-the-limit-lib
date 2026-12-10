import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Probability.Distributions.Uniform
import GenLimit.Support.DiscreteIID

/-!
# Pascal's rule for the binomial law

Mathlib's `PMF.binomial w hw n` lives on `Fin (n + 1)`. `binN w hw n` is the
same law on `ℕ` (`binN_apply`: `P[k] = wᵏ (1 − w)ⁿ⁻ᵏ C(n, k)`, zero for
`k > n`), and `binN_succ` is Pascal's rule as an identity of laws:
`Bin(n + 1, w)` is a Bernoulli coin `c` plus an independent `Bin(n, w)`.
Mathlib has no such decomposition. Also: a law on `ℕ` shifted by `m`
(`map_add_apply`) and the expectation of a function of a Bernoulli coin
(`tsum_bernoulli_mul`).

Paper-independent; first used for Lemma 6.18 of P46 (Alkis Kalavasis, Shuchen
Li and Manolis Zampetakis), where the binomial counts of Algorithm 3 are
split one draw at a time.
-/

namespace GenLimit.Support.BinomialPascal

open scoped ENNReal NNReal

noncomputable section

/-- `Bin(n, w)` as a law on `ℕ`. -/
def binN (w : ℝ≥0) (hw : w ≤ 1) (n : ℕ) : PMF ℕ := (PMF.binomial w hw n).map Fin.val

theorem binN_apply (w : ℝ≥0) (hw : w ≤ 1) (n k : ℕ) :
    binN w hw n k = (w : ℝ≥0∞) ^ k * (1 - (w : ℝ≥0∞)) ^ (n - k) * (n.choose k : ℝ≥0∞) := by
  unfold binN
  rw [PMF.map_apply]
  by_cases hk : k ≤ n
  · rw [tsum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · rw [if_pos rfl, PMF.binomial_apply]
      simp
    · intro i hi
      rw [if_neg]
      intro h
      exact hi (Fin.ext h.symm)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, mul_zero]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    rw [if_neg]
    intro h
    have := i.isLt
    omega

theorem le_of_mem_support_binN (w : ℝ≥0) (hw : w ≤ 1) (n a : ℕ) (ha : a ∈ (binN w hw n).support) :
    a ≤ n := by
  by_contra h
  rw [PMF.mem_support_iff, binN_apply, Nat.choose_eq_zero_of_lt (by omega)] at ha
  simp at ha

/-- A law on `ℕ` shifted by `m`. -/
theorem map_add_apply (q : PMF ℕ) (m k : ℕ) :
    (q.map fun j => j + m) k = if m ≤ k then q (k - m) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (k - m)]
    · rw [if_pos (by omega)]
    · intro j hj
      rw [if_neg (by omega)]
  · exact ENNReal.tsum_eq_zero.mpr fun j => if_neg (by omega)

/-- Pascal's rule for the binomial law: `Bin(n + 1, w)` is a Bernoulli coin
plus an independent `Bin(n, w)`. -/
theorem binN_succ (w : ℝ≥0) (hw : w ≤ 1) (n : ℕ) :
    binN w hw (n + 1) =
      (PMF.bernoulli w hw).bind fun c => (binN w hw n).map fun j => j + cond c 1 0 := by
  ext k
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [cond_true, cond_false, map_add_apply, PMF.bernoulli_apply, zero_le, if_true,
    Nat.sub_zero, binN_apply, ENNReal.coe_sub, ENNReal.coe_one]
  rcases k with _ | j
  · simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, Nat.cast_one, mul_one, one_mul,
      Nat.le_zero, one_ne_zero, if_false]
    ring
  · rw [if_pos (by omega), Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.succ_sub_succ]
    by_cases hj : j < n
    · obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
      rw [show j + 1 + m - j = m + 1 by omega, show j + 1 + m - (j + 1) = m by omega]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega)]
      push_cast
      ring

/-- The expectation of a real function of a Bernoulli coin. -/
theorem tsum_bernoulli_mul (w : ℝ≥0) (hw : w ≤ 1) (c : Bool → ℝ) :
    ∑' b, ((PMF.bernoulli w hw) b).toReal * c b = w * c true + (1 - w) * c false := by
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [PMF.bernoulli_apply, cond_true, cond_false, ENNReal.coe_toReal]
  rw [NNReal.coe_sub hw, NNReal.coe_one]

end

end GenLimit.Support.BinomialPascal
