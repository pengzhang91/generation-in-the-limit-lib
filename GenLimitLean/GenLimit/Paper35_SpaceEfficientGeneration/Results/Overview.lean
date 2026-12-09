import GenLimit.Paper35_SpaceEfficientGeneration.Results.Supporting

/-!
# Space-efficient generation: main results

Nicolas Flammarion, Chirag Pabbaraju, Hristo Papazov, Miltiadis Stouras and
Ola Svensson, *Space-Efficient Language Generation in the Limit*,
arXiv:2606.25777v1 (24 Jun 2026).

* Theorem 3 (p. 4): `poly(s, k)` bits suffice for generation from `C_{s,k}`
  with gap `O(k^{2s-2})`.
* Theorem 10 (pp. 10, 23): the explicit learner; it is eventually
  hallucination-free and omits only strings of length at most `2s - 2`.
* Exponential-space identification (abstract, pp. 10, 24).
* Lemma 12 (p. 11): the `INDEX_n` reduction, in the integer form its proof
  gives (the printed real-exponent form is refuted in `Results.Supporting`).
* Theorem 4 (p. 4, Appendix D): gap `≤ k^{(1-ε)s}` forces `k^{Ω(εs)}` bits,
  for the hallucination-free and for the relaxed objective.

Memory is counted as persistent memory between symbols: `UsesAtMostBits m`
means at most `2^m` memory states. This is a lower bound on the paper's
working memory, so the lower bounds here imply the paper's; the upper bounds
here do not account for the scratch space of one transition (Proposition 6 is
formalized in a cost model, see `Results.Supporting`).
-/

namespace GenLimit.SpaceEfficientGeneration.Results

open GenLimit.SpaceEfficientGeneration

universe u v

/-! ## Upper bounds (Section 3) -/

/-- Theorem 3 (p. 4). There is a polynomial `c (s (k+1))^c` and a constant `C`
such that for every finite alphabet of size `k ≥ 1` and every `s ≥ 1` some
streaming learner with that many bits generates in the limit from `C_{s,k}`
with generation gap at most `C k^{2s-2}`. -/
theorem theorem_3 :
    ∃ c C : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          A.GeneratesWithGap (dfaClass σ s) (C * Fintype.card σ ^ (2 * s - 2)) :=
  Proofs.theorem_3

/-- Theorem 10 (p. 10, proof pp. 23–24), with the remark after it. The learner
runs the traversal on a `≺₂`-sorted list of all automata with `s` states and
outputs the product `A′` of the current automaton with the length threshold
`|w| ≥ 2s - 1`, which has at most `2s²` states. Eventually `L(A′) ⊆ K` and
every omitted string of `K` has length at most `2s - 2`; hence the gap is at
most `1 + k + ⋯ + k^{2s-2}`. -/
theorem theorem_10 :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          (∀ m, (A.hypothesis m).size ≤ 2 * s ^ 2) ∧
          A.GeneratesOmittingOnlyShort (dfaClass σ s) (2 * s - 2) ∧
          A.GeneratesWithGap (dfaClass σ s)
            (∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) :=
  Proofs.theorem_10

/-- Exponential-space identification (abstract; pp. 10, 24): storing the
inputs of length at most `2s - 2` on top of the traversal identifies `C_{s,k}`
in the limit with `exp(s, k)` bits, namely `(k + 1)^{c s}` (about
`1 + k + ⋯ + k^{2s-2}` bits for the stored short strings, plus `O(s log (k+1))`
for the current string, plus `O(k s log s)` for the traversal). -/
theorem exponential_space_identification :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits ((Fintype.card σ + 1) ^ (c * s)) ∧
          A.IdentifiesInLimit (dfaClass σ s) :=
  Proofs.exponential_space_identification

/-! ## Lower bounds (Section 4, Appendix D) -/

/-- Lemma 12 (p. 11), in the integer form its proof gives. Let `k ≥ 2`. Encode
the `kn` pairs `(i, q)` with `p` digits (`n ≤ k^{p-1}`), use `ℓ` free symbols,
and let `s ≥ 2p + ℓ + 5`. A learner with `m` bits, `2^m < kⁿ` (i.e.
`m < n log₂ k`), that generates in the limit from `C_{s,k}` with gap `Δ` has
`Δ ≥ k^ℓ`. -/
theorem lemma_12 (σ : Type u) [Fintype σ] [DecidableEq σ] (hk : 2 ≤ Fintype.card σ)
    {n p ℓ s m : ℕ} (hp : 1 ≤ p) (hnp : n ≤ Fintype.card σ ^ (p - 1))
    (hs : 2 * p + ℓ + 5 ≤ s) (hm : 2 ^ m < Fintype.card σ ^ n)
    {Mem : Type v} [Fintype Mem] (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m)
    {Δ : ℕ} (hgen : A.GeneratesWithGap (dfaClass σ s) Δ) :
    Fintype.card σ ^ ℓ ≤ Δ :=
  Proofs.lemma_12 σ hk hp hnp hs hm A hA hgen

/-- Theorem 4, first part (p. 4). There is an absolute `c > 0` such that for
every `ε ∈ (0, 1]` and all large `s`, a learner over an alphabet of size
`k ≥ 2` that generates in the limit from `C_{s,k}` with gap
`Δ ≤ k^{(1-ε)s}` uses at least `k^{cεs}` bits. -/
theorem theorem_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s₀ : ℕ,
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
        ∀ s : ℕ, s₀ ≤ s → ∀ (Mem : Type v) [Fintype Mem] (A : StreamingLearner σ Mem)
          (m Δ : ℕ), A.UsesAtMostBits m → A.GeneratesWithGap (dfaClass σ s) Δ →
            (Δ : ℝ) ≤ (Fintype.card σ : ℝ) ^ ((1 - ε) * s) →
              (Fintype.card σ : ℝ) ^ (c * ε * s) ≤ m :=
  Proofs.theorem_4

/-- Theorem 4, second part (p. 4, Appendix D): the same bound for the relaxed
objective `|L(A(t)) △ K| ≤ Δ`. -/
theorem theorem_4_symmDiff :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s₀ : ℕ,
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
        ∀ s : ℕ, s₀ ≤ s → ∀ (Mem : Type v) [Fintype Mem] (A : StreamingLearner σ Mem)
          (m Δ : ℕ), A.UsesAtMostBits m → A.GeneratesWithSymmDiff (dfaClass σ s) Δ →
            (Δ : ℝ) ≤ (Fintype.card σ : ℝ) ^ ((1 - ε) * s) →
              (Fintype.card σ : ℝ) ^ (c * ε * s) ≤ m :=
  Proofs.theorem_4_symmDiff

end GenLimit.SpaceEfficientGeneration.Results
