import GenLimit.Paper38_HallucinationRates.NonrepeatingBlocks
import GenLimit.Paper38_HallucinationRates.NonrepeatingRenaming
import GenLimit.Paper38_HallucinationRates.BinnedBreadth

/-! # The rate-one endpoint of the nonrepeating joint hierarchy

The finite-bin witness and its two obstructions from Theorem 1.5 are
reused. The new policy supplies output nonrepetition and pair coverage.
This is only the `β = 1` endpoint of Theorem 1.7.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

theorem nonrepeating_binned_lower_breadth (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (D : BinnedData (breadthBudget β))
    (x : Stream BlockWord) (hx : Enumeration x D.toBlockData.language) :
    a ≤ lowerBreadthInOrder
      (binnedAmbientOrder (breadthBudget β) (breadthBudget_pairSize β)
        (binnedSlotOrder β (2 * a) hβ₀ hβ₁))
      (nonrepeatingBlockGenerator (breadthBudget β)) D.toBlockData.language
      D.toBlockData.language_infinite x := by
  apply binned_lower_breadth_of_pairs β a hβ₀ hβ₁ ha₀ ha₁ D
  intro i
  exact nonrepeatingBlockGenerator_covers_pair D.toBlockData x hx (i + 1)
    (breadthBudget_safe_pair β (by omega))

theorem theorem_1_7_rate_one_nat (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : LanguageClass ℕ, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratable C 1 a ∧
      (∀ β' : ℝ, β' < 1 → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, NoOutputRepetitions G ∧ UpperBreadthGenerates G C a' := by
  let P := breadthBudget 1
  let e := binnedSlotOrder 1 (2 * a) (by norm_num) le_rfl
  let order := binnedAmbientOrder P (breadthBudget_pairSize 1) e
  let C := renameLanguageClass order (binnedClass P)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (binnedClass_infinite P hL).image order.injective.injOn
  · refine ⟨renameFreshGenerator order (nonrepeatingBlockGenerator P),
      noOutputRepetitions_rename order (nonrepeatingBlockGenerator_noRepetitions P), ?_, ?_⟩
    · intro K _ x _
      exact hallucinationRate_le_one _ K x
    · rintro K ⟨L, ⟨D, rfl⟩, rfl⟩ hK x hx
      have hx' : Enumeration (renameStream order.symm x) D.toBlockData.language := by
        simpa using enumeration_rename order.symm hx
      have h := nonrepeating_binned_lower_breadth 1 a (by norm_num) le_rfl ha₀ ha₁ D
        (renameStream order.symm x) hx'
      change a ≤ lowerBreadth (renameFreshGenerator order (nonrepeatingBlockGenerator P))
        (renameLanguage order D.toBlockData.language) _ (renameStream order (renameStream order.symm x)) at h
      simpa only [renameStream_apply_symm] using h
  · intro β' hβ' hC
    obtain ⟨G, _, hRate⟩ := (nonrepeatingRateGeneratable_rename_iff order (binnedClass P) β').mp hC
    exact binnedClass_not_lower 1 le_rfl β' hβ' ⟨G, hRate⟩
  · intro a' ha'
    rintro ⟨G, _, hG⟩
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
    have hhi := binned_upper_breadth 1 a (by norm_num) le_rfl ha₀ ha₁ G'
    change upperBreadth (renameFreshGenerator order (renameFreshGenerator order.symm G))
      (renameLanguage order D.toBlockData.language) _ (renameStream order x) ≤ a at hhi
    rw [renameFreshGenerator_apply_symm] at hhi
    exact (not_le_of_gt ha') (hlo.trans hhi)

theorem theorem_1_7_rate_one {α : Type*} (order : α ≃ ℕ)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratableInOrder order C 1 a ∧
      (∀ β' : ℝ, β' < 1 → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, NoOutputRepetitions G ∧
        UpperBreadthGeneratesInOrder order G C a' :=
  nonrepeating_joint_hierarchy_transport order 1 a (theorem_1_7_rate_one_nat a ha₀ ha₁)

end GenLimit.HallucinationRates
