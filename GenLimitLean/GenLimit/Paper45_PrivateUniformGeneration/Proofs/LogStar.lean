import GenLimit.Paper45_PrivateUniformGeneration.Definitions

/-!
# Arithmetic of the iterated logarithm

Facts about `logStar` used in Lemma 6.10 and Theorem 6.1 of Wang and Ye
(arXiv:2611.00797v1), pp. 25–26: the unfolding equation, monotonicity,
`log*(2^a) ≤ log* a + 1`, `log* d ≤ log* ⌊(d-1)/4⌋ + 2`, and unboundedness.
-/

namespace GenLimit.PrivateUniformGeneration

/-- LS1. The unfolding equation of `log*`. -/
theorem logStar_eq (n : ℕ) :
    logStar n = if n ≤ 1 then 0 else 1 + logStar (Nat.clog 2 n) := by
  sorry

/-- LS2. `log*` is monotone. -/
theorem logStar_mono {a b : ℕ} (h : a ≤ b) : logStar a ≤ logStar b := by
  sorry

/-- LS3. `log*(2^a) ≤ log* a + 1`. -/
theorem logStar_two_pow_le (a : ℕ) : logStar (2 ^ a) ≤ logStar a + 1 := by
  sorry

/-- LS4. For `d ≥ 9`, `log* d ≤ log* ⌊(d - 1)/4⌋ + 2` (used with `s = ⌊(d-1)/4⌋`
in Lemma 6.10). -/
theorem logStar_le_quarter {d : ℕ} (hd : 9 ≤ d) : logStar d ≤ logStar ((d - 1) / 4) + 2 := by
  sorry

/-- LS5. Small arguments. -/
theorem logStar_le_three {d : ℕ} (hd : d ≤ 8) : logStar d ≤ 3 := by
  sorry

/-- LS6. `log*` is unbounded. -/
theorem exists_lt_logStar (B : ℕ) : ∃ d, B < logStar d := by
  sorry

end GenLimit.PrivateUniformGeneration
