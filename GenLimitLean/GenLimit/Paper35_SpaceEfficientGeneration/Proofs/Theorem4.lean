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
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
