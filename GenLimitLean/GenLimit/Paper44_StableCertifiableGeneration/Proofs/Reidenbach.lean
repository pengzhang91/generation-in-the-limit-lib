import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Patterns

/-!
# Non-identifiability of erasing pattern languages (Reidenbach)

The last conjuncts of Theorems 3.7 and 3.8 are cited results:

* Reidenbach (2006): over a binary alphabet, the terminal-free erasing
  pattern languages are not identifiable in the limit (some language has no
  finite tell-tale within the class);
* Reidenbach (2008): over alphabets of size 3 or 4, the erasing pattern
  languages are not identifiable in the limit.

The binary case of the second statement follows from the first, since
`eTFP_Σ ⊆ eP_Σ`.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

/-- Reidenbach (2006). -/
theorem eTFPClass_not_identifiable_binary (Γ : Type u) [Fintype Γ]
    (hΓ : Fintype.card Γ = 2) : ¬ IdentifiableInLimit (eTFPClass Γ) := by
  sorry

/-- Reidenbach (2008), for alphabets of size 3 or 4. -/
theorem ePClass_not_identifiable_three_four (Γ : Type u) [Fintype Γ]
    (hΓ : Fintype.card Γ = 3 ∨ Fintype.card Γ = 4) : ¬ IdentifiableInLimit (ePClass Γ) := by
  sorry

theorem ePClass_not_identifiable (Γ : Type u) [Fintype Γ]
    (hΓ : Fintype.card Γ = 2 ∨ Fintype.card Γ = 3 ∨ Fintype.card Γ = 4) :
    ¬ IdentifiableInLimit (ePClass Γ) := by
  rcases hΓ with h | h
  · exact fun hid => eTFPClass_not_identifiable_binary Γ h
      (identifiableInLimit_mono eTFPClass_subset_ePClass hid)
  · exact ePClass_not_identifiable_three_four Γ h

end GenLimit.StableCertifiableGeneration
