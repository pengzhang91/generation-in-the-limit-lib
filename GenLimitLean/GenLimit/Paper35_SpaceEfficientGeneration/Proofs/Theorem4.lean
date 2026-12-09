import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# P35 proofs: the arithmetic of Theorem 4

Blueprint id `F1`. From the integer form of Lemma 12 (any `n, p, ℓ` with
`n ≤ k^{p-1}`, `2p + ℓ + 5 ≤ s`, `2^m < kⁿ` force `k^ℓ ≤ Δ`) and
`Δ ≤ k^{(1-ε)s}`, deduce `m ≥ k^{εs/4}` once `εs ≥ 20`. Take `n = m + 1`,
`p = ⌈εs/4⌉ + 1`, `ℓ = ⌊(1-ε)s⌋ + 1`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

/-- F1. -/
theorem theorem4_of_index_bound {k s m Δ : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hs : 20 / ε ≤ s)
    (hbound : ∀ n p ℓ : ℕ, 1 ≤ p → n ≤ k ^ (p - 1) → 2 * p + ℓ + 5 ≤ s → 2 ^ m < k ^ n →
      k ^ ℓ ≤ Δ)
    (hΔ : (Δ : ℝ) ≤ (k : ℝ) ^ ((1 - ε) * s)) :
    (k : ℝ) ^ ((1 / 4 : ℝ) * ε * s) ≤ m := by
  by_contra hlt
  push_neg at hlt
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hεs : 20 ≤ ε * s := by
    rw [div_le_iff₀ hε] at hs
    linarith
  have hs0 : (0 : ℝ) ≤ s := by positivity
  set a := ⌈ε * s / 4⌉₊ with ha
  have ha_ge : ε * s / 4 ≤ (a : ℝ) := Nat.le_ceil _
  have ha_lt : (a : ℝ) < ε * s / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hpow : (k : ℝ) ^ ((1 / 4 : ℝ) * ε * s) ≤ (k : ℝ) ^ (a : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith)
  have hma : m < k ^ a := by
    have h1 : (m : ℝ) < (k : ℝ) ^ (a : ℝ) := lt_of_lt_of_le hlt hpow
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hnn : (0 : ℝ) ≤ (1 - ε) * s := mul_nonneg (by linarith) hs0
  set ℓ := ⌊(1 - ε) * s⌋₊ + 1 with hℓ
  have hfl : (⌊(1 - ε) * s⌋₊ : ℝ) ≤ (1 - ε) * s := Nat.floor_le hnn
  have hsum : 2 * (a + 1) + ℓ + 5 ≤ s := by
    have h1 : ((2 * (a + 1) + ℓ + 5 : ℕ) : ℝ) < s := by
      rw [hℓ]
      push_cast
      nlinarith
    exact_mod_cast h1.le
  have h2m : 2 ^ m < k ^ (m + 1) :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))
      (Nat.pow_le_pow_left hk _)
  have hkℓ := hbound (m + 1) (a + 1) ℓ (by omega) (by rw [Nat.add_sub_cancel]; exact hma) hsum h2m
  have hlt2 : (k : ℝ) ^ ((1 - ε) * s) < (k : ℝ) ^ (ℓ : ℝ) := by
    rw [Real.rpow_lt_rpow_left_iff hk1, hℓ]
    push_cast
    exact Nat.lt_floor_add_one _
  rw [Real.rpow_natCast] at hlt2
  have h3 : ((k ^ ℓ : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hkℓ
  push_cast at h3
  linarith

end GenLimit.SpaceEfficientGeneration.Proofs
