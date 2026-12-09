import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting

/-!
# Paper 34 proofs: Corollary 24 a–d from Proposition 23

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, pp. 15–16.

With `p = ⌊Q/2⌋`, Proposition 23 in harmonic form and
`1/(p+1) + ⋯ + 1/Q ≥ (Q - p)/Q` give at least `p (Q - p)/Q ≥ (Q - 1)/4`
mistakes (LB1). Parts a, c, d apply this to the richness claims. Part b uses
the explicit form `(q/2) ln(C(n, ⌊n/2⌋)/q)` with `q = p(n) ≤ C (n+1)^k`,
`C(n, ⌊n/2⌋) ≥ 2ⁿ/(n+1)` and `C (n+1)^(k+1) e^{n/4} ≤ 2ⁿ` for large `n`, so
that `ln(C(n, ⌊n/2⌋)/q) ≥ n/4`; the constant is `c = 1/8`.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded GenLimit.PolynomialTimeMistakeBounded.Results

universe u

variable {α : Type u}

/-- LB1. A `(⌊Q/2⌋, Q)`-rich family forces at least `(Q - 1)/4` mistakes. -/
theorem exists_play_le_four_mul_mistakes [Fintype α] (F : Generic.LanguageClass α) {Q : ℕ}
    (hF : IsRich F (Q / 2) Q) (G : Generic.Generator α) :
    ∃ L ∈ F, ∃ x m, ListsExactly x L m ∧ Q ≤ 4 * mistakes G L x m + 1 := by
  sorry

/-- LB2. Corollary 24 b with the constant `c = 1/8` (from
`corollary_24_b_explicit`, `two_pow_le_succ_mul_choose_half` and
`eventually_poly_mul_exp_le_two_pow`; the case `p n = 0` uses the language
`univ`, which has no maxterm). -/
theorem corollary_24_b_proof (p : ℕ → ℕ) (hp : ∃ C k : ℕ, ∀ n, p n ≤ C * (n + 1) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ G : Generic.Generator (Word n),
      ∃ L ∈ monotoneFamily n (p n), ∃ x m, ListsExactly x L m ∧
        c * n * p n ≤ mistakes G L x m := by
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
