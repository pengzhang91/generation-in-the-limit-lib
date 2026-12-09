import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Upper

/-!
# P35 proofs: the upper-bound statements

Blueprint ids `M1`–`M5`: the exact statements of `Results.theorem_3`,
`Results.theorem_10`, `Results.exponential_space_identification`,
`Results.unary_identification` and `Results.full_breadth_variant`, assembled
from `Upper`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration

universe u

/-- M2. Theorem 10. -/
theorem theorem_10 :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          (∀ m, (A.hypothesis m).size ≤ 2 * s ^ 2) ∧
          A.GeneratesOmittingOnlyShort (dfaClass σ s) (2 * s - 2) ∧
          A.GeneratesWithGap (dfaClass σ s)
            (∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) := by
  sorry

/-- M4. The unary identifier (p. 24). -/
theorem unary_identification :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], Fintype.card σ = 1 →
      ∀ s : ℕ, 1 ≤ s →
        ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
          A.UsesAtMostBits (c * s ^ c) ∧ A.IdentifiesInLimit (dfaClass σ s) := by
  sorry

/-- M1. Theorem 3. -/
theorem theorem_3 :
    ∃ c C : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          A.GeneratesWithGap (dfaClass σ s) (C * Fintype.card σ ^ (2 * s - 2)) := by
  sorry

/-- M3. Exponential-space identification. -/
theorem exponential_space_identification :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits ((Fintype.card σ + 1) ^ (c * s)) ∧
          A.IdentifiesInLimit (dfaClass σ s) := by
  sorry

/-- M5. The full-breadth variant (p. 10). -/
theorem full_breadth_variant :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          A.CoversWithShortHallucinations (dfaClass σ s) (2 * s - 2) := by
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
