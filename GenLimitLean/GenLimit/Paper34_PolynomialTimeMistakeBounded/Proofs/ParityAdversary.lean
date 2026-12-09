import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting

/-!
# Paper 34 proofs: the random-parity adversary of Corollary 24 e

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, p. 16.

For `r ≠ 0` the target is `L_r = {x : ⟨x, r⟩ = 1}`, the parity
`xorOn (ones r) · ≠ false`. The adversary lists `S_1(r) ⊆ ⋯ ⊆ S_n(r) = L_r`,
where `S_k(r)` are the words of `L_r` that vanish from bit `k` on (0-based),
stage by stage in a fixed order. The output at round 0 and at the end of
stage `k` depends only on `r_0, …, r_{k-1}`.

Counting over all `r ∈ {0,1}ⁿ` (the paper's expectation, with the round-0
recount of the statement table):
* round 0 is a mistake for at least `2^(n-1) - 1` nonzero `r` (PE2);
* for `1 ≤ k < n`, stage `k` is a genuine round when `r_{<k} ≠ 0`, and it is a
  mistake for at least half of those `r` (PE1): if the output has a 1 at some
  bit `j ≥ k`, flipping `r_j` pairs the `r` with `⟨output, r⟩ = 0` and `= 1`;
  otherwise the output is either seen or outside `L_r`.
The total is at least `(n - 1) 2^(n-1)`, so some `r ≠ 0` gives at least
`(n - 1)/2` mistakes.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded GenLimit.PolynomialTimeMistakeBounded.Results

variable {n : ℕ}

/-- PE0. For `r ≠ 0` the language `{x : ⟨x, r⟩ = 1}` is a parity of the family. -/
theorem parityTarget_mem {r : Word n} (hr : r ≠ fun _ => false) :
    {y : Word n | xorOn (ones r) y = true} ∈ parityFamily n := by
  refine ⟨ones r, false, ?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hr
    funext j
    by_contra hj
    have hmem : j ∈ ones r := by simpa [ones] using hj
    rw [h] at hmem
    simp at hmem
  · ext y
    simp [parityLanguage]

/-- PE1. Stage `k` (`1 ≤ k < n`): for an output `o r` that depends only on
`r_0, …, r_{k-1}`, at least half of the `r` with `r_{<k} ≠ 0` make it a mistake
(it is not an unseen word of `L_r`, i.e. not in `L_r` with a 1 at some bit
`≥ k`). -/
theorem card_stage_mistake_ge {k : ℕ} (hk : k < n) (o : Word n → Word n)
    (hdep : ∀ r r' : Word n, (∀ j : Fin n, (j : ℕ) < k → r j = r' j) → o r = o r') :
    2 ^ n ≤ 2 * (Finset.univ.filter fun r : Word n =>
        (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
          ¬ (xorOn (ones r) (o r) = true ∧ ∃ j : Fin n, k ≤ (j : ℕ) ∧ o r j = true)).card +
      2 ^ (n - k) := by
  sorry

/-- PE2. Round 0: a fixed word `w` is outside `L_r` for at least `2^(n-1) - 1`
nonzero `r`. -/
theorem card_round_zero_mistake_ge (w : Word n) :
    2 ^ n ≤ 2 * (Finset.univ.filter fun r : Word n =>
        r ≠ (fun _ => false) ∧ xorOn (ones r) w ≠ true).card + 2 := by
  sorry

/-- PE3. The staged play for one `r ≠ 0`. Against a fixed generator, with `w₀`
the output at round 0 and `o k r` the output at the end of stage `k` (a function
of `r_{<k}`), the staged listing of `L_r` has at least as many mistakes as
round 0 plus the stages `1 ≤ k < n` with `r_{<k} ≠ 0` whose output is not an
unseen word of `L_r`. -/
theorem parity_staged_play (G : Generic.Generator (Word n)) :
    ∃ (w₀ : Word n) (o : ℕ → Word n → Word n),
      (∀ k (r r' : Word n), (∀ j : Fin n, (j : ℕ) < k → r j = r' j) → o k r = o k r') ∧
      ∀ r : Word n, r ≠ (fun _ => false) →
        ∃ x m, ListsExactly x {y : Word n | xorOn (ones r) y = true} m ∧
          (if xorOn (ones r) w₀ = true then 0 else 1) +
              ((Finset.Ioo 0 n).filter fun k =>
                (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
                  ¬ (xorOn (ones r) (o k r) = true ∧
                    ∃ j : Fin n, k ≤ (j : ℕ) ∧ o k r j = true)).card ≤
            mistakes G {y : Word n | xorOn (ones r) y = true} x m := by
  sorry

/-- PE4. Corollary 24 e: summing PE3 over `r ≠ 0` and using PE1, PE2 gives a
total of at least `(n - 1) 2^(n-1)` mistakes over the `2ⁿ - 1` nonzero `r`, so
some `r` has at least `(n - 1)/2`. -/
theorem corollary_24_e_proof (hn : 1 ≤ n) (G : Generic.Generator (Word n)) :
    ∃ L ∈ parityFamily n, ∃ x m, ListsExactly x L m ∧ n ≤ 2 * mistakes G L x m + 1 := by
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
