import GenLimit.Paper44_StableCertifiableGeneration.Proofs.PatternStable
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Certifiable

/-!
# Paper 44: the self-contained parts of Theorems 3.7 and 3.8

`Results.theorem_3_7` and `Results.theorem_3_8` end with a non-identifiability
conjunct that the paper cites from Reidenbach (2006, 2008); the library takes
those cited results as explicit hypotheses (`Reidenbach2006`,
`Reidenbach2008` in `Proofs.Reidenbach`). This file packages the remaining
conjuncts, which the paper proves itself, as two theorems with no dependence
on the cited results.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

/-- Theorem 3.7 (p. 8) without its cited last conjunct: over a finite
alphabet with at least two letters, the erasing terminal-free pattern
languages are certifiably generatable, 2-uniformly generatable and not
1-uniformly generatable. -/
theorem eTFPClass_certifiable_uniform_two_not_one (Γ : Type u) [Fintype Γ]
    (hΓ : 2 ≤ Fintype.card Γ) :
    CertifiablyGeneratable (eTFPClass Γ) ∧
      UniformlyGeneratableAt (eTFPClass Γ) 2 ∧
      ¬ UniformlyGeneratableAt (eTFPClass Γ) 1 := by
  haveI : Nonempty Γ := Fintype.card_pos_iff.mp (by omega)
  exact ⟨⟨_, _, certifiable_of_witnesses eTFPClass_hasCertifyingWitnesses⟩,
    eTFPClass_uniformAt_two, eTFPClass_not_uniformAt_one⟩

/-- Theorem 3.8 (p. 8) without its cited last conjunct: over a finite
alphabet with at least two letters, the erasing pattern languages are stably
generatable and not uniformly generatable. -/
theorem ePClass_stable_not_uniform (Γ : Type u) [Fintype Γ]
    (hΓ : 2 ≤ Fintype.card Γ) :
    StablyGeneratable (ePClass Γ) ∧ ¬ UniformlyGeneratable (ePClass Γ) := by
  haveI : Nonempty Γ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Γ)
  exact ⟨ePClass_stablyGeneratable, ePClass_not_uniform hab⟩

end GenLimit.StableCertifiableGeneration
