import GenLimit.Paper38_HallucinationRates.BinnedBreadth

/-! # Theorem 1.5: the joint hierarchy of rate and breadth

The finite-bin witness has independently optimal rate and breadth. Its
breadth obstruction holds for every generator, without a rate assumption.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

theorem theorem_1_5_nat (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : LanguageClass ℕ, (∀ K ∈ C, K.Infinite) ∧
      RateWithLowerBreadthGeneratable C β a ∧
      (∀ β' : ℝ, β' < β → ¬RateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, UpperBreadthGenerates G C a' := by
  let P := breadthBudget β
  let e := binnedSlotOrder β (2 * a) hβ₀ hβ₁
  let order := binnedAmbientOrder P (breadthBudget_pairSize β) e
  let C := renameLanguageClass order (binnedClass P)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (binnedClass_infinite P hL).image order.injective.injOn
  · refine ⟨renameFreshGenerator order (blockGenerator P), ?_, ?_⟩
    · rintro K ⟨L, hL, rfl⟩ x hx
      have hx' : Enumeration (renameStream order.symm x) L := by
        simpa using enumeration_rename order.symm hx
      have h := binnedClass_rate_generates β hβ₀.le L hL (renameStream order.symm x) hx'
      change hallucinationRate (blockGenerator P) L (renameStream order.symm x) ≤ β at h
      rw [← hallucinationRate_rename order (blockGenerator P) L (renameStream order.symm x)] at h
      simpa only [renameStream_apply_symm] using h
    · rintro K ⟨L, ⟨D, rfl⟩, rfl⟩ hK x hx
      have hx' : Enumeration (renameStream order.symm x) D.toBlockData.language := by
        simpa using enumeration_rename order.symm hx
      have h := binned_lower_breadth β a hβ₀ hβ₁ ha₀ ha₁ D (renameStream order.symm x) hx'
      change a ≤ lowerBreadth (renameFreshGenerator order (blockGenerator P))
        (renameLanguage order D.toBlockData.language) _ (renameStream order (renameStream order.symm x)) at h
      simpa only [renameStream_apply_symm] using h
  · intro β' hβ' hC
    exact binnedClass_not_lower β hβ₁ β' hβ'
      ((rateGeneratable_rename_iff order (binnedClass P) β').mp hC)
  · intro a' ha'
    rintro ⟨G, hG⟩
    let G' := renameFreshGenerator order.symm G
    let D := adversarialBinnedData P G'
    let x := blockStream P G' (binnedStageRule P G')
    have hx : Enumeration x D.toBlockData.language := by
      rw [adversarialBinnedData_language]
      exact blockStream_enumeration P G' (binnedStageRule P G')
    have hK : renameLanguage order D.toBlockData.language ∈ C :=
      ⟨D.toBlockData.language, ⟨D, rfl⟩, rfl⟩
    have hlo := hG _ hK (D.toBlockData.language_infinite.image order.injective.injOn)
      (renameStream order x) (enumeration_rename order hx)
    have hhi := binned_upper_breadth β a hβ₀ hβ₁ ha₀ ha₁ G'
    change upperBreadth (renameFreshGenerator order (renameFreshGenerator order.symm G))
      (renameLanguage order D.toBlockData.language) _ (renameStream order x) ≤ a at hhi
    rw [renameFreshGenerator_apply_symm] at hhi
    exact (not_le_of_gt ha') (hlo.trans hhi)

/-- Theorem 1.5, with the source's arbitrary fixed ambient ordering.
The last clause is stronger than requiring a particular rate `γ ≤ 1`:
no generator can achieve any larger upper breadth. -/
theorem theorem_1_5 {α : Type*} (order : α ≃ ℕ)
    (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      RateWithLowerBreadthGeneratableInOrder order C β a ∧
      (∀ β' : ℝ, β' < β → ¬RateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, UpperBreadthGeneratesInOrder order G C a' := by
  obtain ⟨C, hInf, ⟨G, hRate, hBreadth⟩, hStrict, hUpper⟩ :=
    theorem_1_5_nat β a hβ₀ hβ₁ ha₀ ha₁
  refine ⟨renameLanguageClass order.symm C, ?_, ?_, ?_, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (hInf L hL).image order.symm.injective.injOn
  · refine ⟨renameFreshGenerator order.symm G, ?_, ?_⟩
    · rintro K ⟨L, hL, rfl⟩ x hx
      have hx' : Enumeration (renameStream order x) L := by
        simpa using enumeration_rename order hx
      have h := hRate L hL (renameStream order x) hx'
      simpa only [← hallucinationRate_rename order.symm G L (renameStream order x),
        renameStream_symm] using h
    · rintro K ⟨L, hL, rfl⟩ _ x hx
      have hx' : Enumeration (renameStream order x) L := by
        simpa using enumeration_rename order hx
      have h := hBreadth L hL (hInf L hL) (renameStream order x) hx'
      simpa only [lowerBreadthInOrder, renameFreshGenerator_apply_symm,
        renameLanguage_apply_symm] using h
  · intro β' hβ' hC
    exact hStrict β' hβ' ((rateGeneratable_rename_iff order.symm C β').mp hC)
  · intro a' ha'
    rintro ⟨G', hG'⟩
    apply hUpper a' ha'
    refine ⟨renameFreshGenerator order G', ?_⟩
    intro K hK hKInf x hx
    have h := hG' (renameLanguage order.symm K) ⟨K, hK, rfl⟩
      (hKInf.image order.symm.injective.injOn) (renameStream order.symm x)
      (enumeration_rename order.symm hx)
    simpa only [upperBreadthInOrder, renameLanguage_apply_symm, renameStream_apply_symm] using h

end GenLimit.HallucinationRates
