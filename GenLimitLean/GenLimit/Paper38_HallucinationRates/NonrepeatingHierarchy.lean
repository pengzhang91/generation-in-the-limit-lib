import GenLimit.Paper38_HallucinationRates.BoxLowerBound
import GenLimit.Paper38_HallucinationRates.NonrepeatingRenaming

/-! # Theorem 1.6: strict rate thresholds without output repetitions

The concrete finite-box class uses `qᵢ = ⌊√i⌋ + 1` and
`pᵢ = max 1 ⌊β qᵢ⌋`. Its policy and adaptive exact enumeration are proved
in the imported modules. The class is transported to any countably
infinite universe using the shared renaming API.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

theorem theorem_1_6_boxes (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C : LanguageClass (BoxWord (slowBoxBudget β hβ₁)),
      (∀ K ∈ C, K.Infinite) ∧ NonrepeatingRateGeneratable C β ∧
      ∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β' := by
  exact ⟨boxClass (slowBoxBudget β hβ₁), fun _ hK => boxClass_infinite _ hK,
    slowBox_nonrepeating_generatable β hβ₀.le hβ₁, slowBox_not_lower β hβ₁⟩

/-- Theorem 1.6 in the paper's arbitrary countably infinite universe. -/
theorem theorem_1_6 {α : Type*} [Countable α] [Infinite α]
    (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateGeneratable C β ∧
      ∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β' := by
  obtain ⟨eα⟩ := (inferInstance : Nonempty (ℕ ≃ α))
  let e := (boxWordEquivNat (slowBoxBudget β hβ₁)).trans eα
  obtain ⟨C, hInf, hRate, hLower⟩ := theorem_1_6_boxes β hβ₀ hβ₁
  refine ⟨renameLanguageClass e C, ?_, nonrepeatingRateGeneratable_rename e hRate, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (hInf L hL).image e.injective.injOn
  · intro β' hβ' h
    exact hLower β' hβ' ((nonrepeatingRateGeneratable_rename_iff e C β').mp h)

end GenLimit.HallucinationRates
