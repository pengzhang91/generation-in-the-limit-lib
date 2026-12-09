import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting

/-!
# Beyond adversarial generation: Theorem 3.6 and Corollary 3.7 (countable unions)

The combined generator runs the generator `G i` that minimises `i + m_i(t)`,
where `m_i(t)` counts the outputs of `G i` refuted by time `t`: an output is
refuted when it was already an example, or when the ordered enumeration has
passed its rank without presenting it (and, without repetition, also when it
repeats an earlier output of `G i`). On the target's ordered enumeration a
generator with finitely many mistakes has bounded `m_i`, one with infinitely
many has `m_i → ∞`, so the selected index eventually ranges over generators
with finitely many mistakes and stabilises.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-- NU1: Theorem 3.6 (statement of `Results.theorem_3_6`). -/
theorem theorem_3_6_proof (ord : GlobalOrder α) (C : ℕ → Generic.LanguageClass α)
    (h : ∀ i, NeutrallyGeneratable .R ord (C i)) :
    NeutrallyGeneratable .R ord (⋃ i, C i) := by
  sorry

/-- NU2: Corollary 3.7 (statement of `Results.corollary_3_7`). -/
theorem corollary_3_7_proof (ord : GlobalOrder α) (C : ℕ → Generic.LanguageClass α)
    (h : ∀ i, NeutrallyGeneratable .NR ord (C i)) :
    NeutrallyGeneratable .NR ord (⋃ i, C i) := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
