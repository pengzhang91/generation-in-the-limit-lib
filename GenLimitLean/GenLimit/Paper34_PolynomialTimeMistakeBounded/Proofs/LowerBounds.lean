import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting
import GenLimit.Support.CountingEstimates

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
  obtain ⟨L, hL, x, m, hx, hb⟩ := proposition_23_harmonic F (Nat.div_le_self Q 2) hF G
  refine ⟨L, hL, x, m, hx, ?_⟩
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  have h1 := harmonic_tail_ge_ratio (Nat.div_le_self Q 2)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set p := Q / 2 with hp
  have hpn : (p : ℝ) * (((Q : ℝ) - p) / Q) ≤ mistakes G L x m :=
    le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p)) hb
  have hpQ : (4 : ℝ) * p * ((Q : ℝ) - p) ≥ (Q : ℝ) * ((Q : ℝ) - 1) := by
    have h2 : Q = 2 * p ∨ Q = 2 * p + 1 := by omega
    rcases h2 with h2 | h2
    · have : (Q : ℝ) = 2 * p := by exact_mod_cast h2
      rw [this]; nlinarith
    · have : (Q : ℝ) = 2 * p + 1 := by exact_mod_cast h2
      rw [this]; nlinarith
  have h3 : (p : ℝ) * ((Q - p) / Q) = (p * (Q - p)) / Q := by ring
  rw [h3, div_le_iff₀ hQ'] at hpn
  have h4 : (Q : ℝ) ≤ 4 * mistakes G L x m + 1 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos hQ' (show (0 : ℝ) < Q - 1 - 4 * mistakes G L x m by linarith)]
  exact_mod_cast h4

/-- LB2. Corollary 24 b with the constant `c = 1/8` (from
`corollary_24_b_explicit` and Support's
`CountingEstimates.two_pow_le_succ_mul_choose_half` and
`CountingEstimates.eventually_poly_mul_exp_le_two_pow`; the case `p n = 0` uses the language
`univ`, which has no maxterm). -/
theorem corollary_24_b_proof (p : ℕ → ℕ) (hp : ∃ C k : ℕ, ∀ n, p n ≤ C * (n + 1) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ G : Generic.Generator (Word n),
      ∃ L ∈ monotoneFamily n (p n), ∃ x m, ListsExactly x L m ∧
        c * n * p n ≤ mistakes G L x m := by
  obtain ⟨C, k, hCk⟩ := hp
  obtain ⟨N, hN⟩ := Support.CountingEstimates.eventually_poly_mul_exp_le_two_pow C k
  refine ⟨1 / 8, by norm_num, N, fun n hn G => ?_⟩
  rcases Nat.eq_zero_or_pos (p n) with h0 | hq
  · rw [h0]
    haveI : Nonempty (Word n) := ⟨fun _ => false⟩
    obtain ⟨x, hx⟩ := exists_listsExactly (L := (Set.univ : Set (Word n))) (Set.toFinite _)
    refine ⟨Set.univ, ⟨isUpperSet_univ, ?_⟩, x, _, hx, by simp⟩
    have : maxterms (Set.univ : Set (Word n)) = ∅ := by
      ext z; simp [maxterms]
    rw [this]; simp
  · set q := p n with hqdef
    have hn4 : 0 ≤ (n : ℝ) / 4 := by positivity
    have h4 := hN n hn
    have h3 : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℕ) := by
      exact_mod_cast Support.CountingEstimates.two_pow_le_succ_mul_choose_half n
    have hq1 : (q : ℝ) ≤ C * ((n : ℝ) + 1) ^ k := by exact_mod_cast hCk n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexp : 0 < Real.exp ((n : ℝ) / 4) := Real.exp_pos _
    have h5 : (q : ℝ) * Real.exp ((n : ℝ) / 4) ≤ (n.choose (n / 2) : ℕ) := by
      have h6 : (q : ℝ) * ((n : ℝ) + 1) * Real.exp ((n : ℝ) / 4) ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℕ) := by
        calc (q : ℝ) * ((n : ℝ) + 1) * Real.exp ((n : ℝ) / 4)
            ≤ C * ((n : ℝ) + 1) ^ k * ((n : ℝ) + 1) * Real.exp ((n : ℝ) / 4) := by gcongr
          _ = C * ((n : ℝ) + 1) ^ (k + 1) * Real.exp ((n : ℝ) / 4) := by ring
          _ ≤ 2 ^ n := h4
          _ ≤ _ := h3
      by_contra hcon
      push_neg at hcon
      nlinarith
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hqQ : q ≤ n.choose (n / 2) := by
      have : (q : ℝ) ≤ (n.choose (n / 2) : ℕ) := by
        have h7 := Real.one_le_exp hn4
        nlinarith
      exact_mod_cast this
    obtain ⟨L, hL, x, m, hx, hb⟩ := corollary_24_b_explicit n q hq hqQ G
    refine ⟨L, hL, x, m, hx, le_trans ?_ hb⟩
    have hlog : (n : ℝ) / 4 ≤ Real.log (((n.choose (n / 2) : ℕ) : ℝ) / q) := by
      have hdiv : Real.exp ((n : ℝ) / 4) ≤ ((n.choose (n / 2) : ℕ) : ℝ) / q :=
        (le_div_iff₀ hqpos).2 (by rw [mul_comm]; exact h5)
      have := Real.log_le_log hexp hdiv
      rwa [Real.log_exp] at this
    calc 1 / 8 * (n : ℝ) * q = (q : ℝ) / 2 * ((n : ℝ) / 4) := by ring
      _ ≤ (q : ℝ) / 2 * Real.log (((n.choose (n / 2) : ℕ) : ℝ) / q) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)

end GenLimit.PolynomialTimeMistakeBounded.Proofs
