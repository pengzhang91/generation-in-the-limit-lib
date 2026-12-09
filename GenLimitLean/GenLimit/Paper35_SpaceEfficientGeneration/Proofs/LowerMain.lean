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
  sorry

/-- M7. Theorem 4, second part (Appendix D). -/
theorem theorem_4_symmDiff :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s₀ : ℕ,
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
        ∀ s : ℕ, s₀ ≤ s → ∀ (Mem : Type v) [Fintype Mem] (A : StreamingLearner σ Mem)
          (m Δ : ℕ), A.UsesAtMostBits m → A.GeneratesWithSymmDiff (dfaClass σ s) Δ →
            (Δ : ℝ) ≤ (Fintype.card σ : ℝ) ^ ((1 - ε) * s) →
              (Fintype.card σ : ℝ) ^ (c * ε * s) ≤ m := by
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
