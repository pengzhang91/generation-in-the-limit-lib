import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.IndexReduction
import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Theorem4

/-!
# P35 proofs: Theorem 4

Blueprint ids `M6`–`M7`: `c = 1/4`, `s₀ = ⌈20/ε⌉`, from Lemma 12 (resp. its
Appendix D form) and `theorem4_of_index_bound`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration

universe u v

/-- M6. Theorem 4, first part. -/
theorem theorem_4 :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s₀ : ℕ,
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
        ∀ s : ℕ, s₀ ≤ s → ∀ (Mem : Type v) [Fintype Mem] (A : StreamingLearner σ Mem)
          (m Δ : ℕ), A.UsesAtMostBits m → A.GeneratesWithGap (dfaClass σ s) Δ →
            (Δ : ℝ) ≤ (Fintype.card σ : ℝ) ^ ((1 - ε) * s) →
              (Fintype.card σ : ℝ) ^ (c * ε * s) ≤ m := by
  refine ⟨1 / 4, by norm_num, fun ε hε hε1 => ⟨⌈20 / ε⌉₊, ?_⟩⟩
  intro σ _ _ hk s hs Mem _ A m Δ hA hgen hΔ
  have hs' : 20 / ε ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hs)
  exact theorem4_of_index_bound hk hε hε1 hs'
    (fun n p ℓ hp hnp hsl hm => lemma_12 σ hk hp hnp hsl hm A hA hgen) hΔ

/-- M7. Theorem 4, second part (Appendix D). -/
theorem theorem_4_symmDiff :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s₀ : ℕ,
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
        ∀ s : ℕ, s₀ ≤ s → ∀ (Mem : Type v) [Fintype Mem] (A : StreamingLearner σ Mem)
          (m Δ : ℕ), A.UsesAtMostBits m → A.GeneratesWithSymmDiff (dfaClass σ s) Δ →
            (Δ : ℝ) ≤ (Fintype.card σ : ℝ) ^ ((1 - ε) * s) →
              (Fintype.card σ : ℝ) ^ (c * ε * s) ≤ m := by
  refine ⟨1 / 4, by norm_num, fun ε hε hε1 => ⟨⌈20 / ε⌉₊, ?_⟩⟩
  intro σ _ _ hk s hs Mem _ A m Δ hA hgen hΔ
  have hs' : 20 / ε ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hs)
  exact theorem4_of_index_bound hk hε hε1 hs'
    (fun n p ℓ hp hnp hsl hm => lemma_12_symmDiff σ hk hp hnp hsl hm A hA hgen) hΔ

end GenLimit.SpaceEfficientGeneration.Proofs
