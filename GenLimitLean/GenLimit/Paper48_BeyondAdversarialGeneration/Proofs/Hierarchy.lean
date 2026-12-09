import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.NeutralUnion
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.AdversarialNR
import GenLimit.Paper10_UnionClosednessOfLanguageGeneration.Results.Overview
import GenLimit.Bridges.Paper01ToPaper02

/-!
# Beyond adversarial generation: Theorem 3.8

P10's union of a non-uniformly generatable and a uniformly generatable class
on `ℤ` is not adversarially generatable even with repetition, while each part
is adversarially, hence (Theorem 3.9) adversarially without repetition, hence
neutrally without repetition generatable for every ordering; Corollary 3.7
closes the union. Renaming `ℤ ≃ ℕ` moves the witness to `ℕ`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

/-- HI1: Theorem 3.8 (statement of `Results.theorem_3_8`). -/
theorem theorem_3_8_proof :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
      (∀ ord : GlobalOrder ℕ, NeutrallyGeneratable .NR ord C) ∧
      ¬ AdversariallyGeneratable .R C := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
