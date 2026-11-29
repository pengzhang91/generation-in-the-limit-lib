import GenLimit.Paper38_HallucinationRates.HighBoxDensity
import GenLimit.Paper38_HallucinationRates.SlowBoxBreadthParameters
import GenLimit.Paper38_HallucinationRates.NonrepeatingHierarchy
import GenLimit.Paper38_HallucinationRates.NonrepeatingRateOneBreadth

/-! # Lemma 4.3 and the zero-breadth endpoint of Theorem 1.7

The class and rate bounds are reused from Theorem 1.6. Only its ambient
ordering and the adversary for the breadth obstruction are new.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support GenLimit.KleinbergWei

theorem nonrepeating_zero_breadth_nat (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : LanguageClass ℕ, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratable C β 0 ∧
      (∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, 0 < a' → ¬∃ G, NoOutputRepetitions G ∧ UpperBreadthGenerates G C a' := by
  let Q := slowBoxBudget β hβ₁.le
  let hL := slowBox_low_unbounded β hβ₁
  let order := highBoxOrder Q hL
  let C := renameLanguageClass order (boxClass Q)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (boxClass_infinite Q hL).image order.injective.injOn
  · obtain ⟨G, hG, hRate⟩ := nonrepeatingRateGeneratable_rename order
      (slowBox_nonrepeating_generatable β hβ₀.le hβ₁.le)
    refine ⟨G, hG, hRate, ?_⟩
    intro K _ hK x _
    exact (OrderedLanguage.increasing K hK).lowerDensity_nonneg (outputSet G x)
  · intro β' hβ' hC
    exact slowBox_not_lower β hβ₁.le β' hβ'
      ((nonrepeatingRateGeneratable_rename_iff order (boxClass Q) β').mp hC)
  · intro a' ha'
    rintro ⟨G, hNR, hBreadth⟩
    let G' := renameFreshGenerator order.symm G
    have hNR' : NoOutputRepetitions G' := noOutputRepetitions_rename order.symm hNR
    let K := Set.range (highStream Q G')
    have hK : K ∈ boxClass Q := highStream_target_class Q G' hNR'
    have hKInf := boxClass_infinite Q hK
    have hlo := hBreadth (renameLanguage order K) ⟨K, hK, rfl⟩
      (hKInf.image order.injective.injOn) (renameStream order (highStream Q G'))
      (enumeration_rename order (highStream_enumeration Q G'))
    have hzero := highStream_upperBreadth_zero Q hL (slowBox_errors_small β hβ₁.le)
      (slowBox_errors_tendsto β hβ₀ hβ₁.le) G' hNR'
    change upperBreadth (renameFreshGenerator order (renameFreshGenerator order.symm G))
      (renameLanguage order K) _ (renameStream order (highStream Q G')) = 0 at hzero
    rw [renameFreshGenerator_apply_symm] at hzero
    exact (not_le_of_gt ha') (hzero ▸ hlo)

/-- Lemma 4.3, including rate one and every fixed ambient ordering. -/
theorem theorem_1_7_zero_breadth {α : Type*} (order : α ≃ ℕ)
    (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratableInOrder order C β 0 ∧
      (∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, 0 < a' → ¬∃ G, NoOutputRepetitions G ∧ UpperBreadthGeneratesInOrder order G C a' := by
  rcases lt_or_eq_of_le hβ₁ with hlt | rfl
  · exact nonrepeating_joint_hierarchy_transport order β 0 (nonrepeating_zero_breadth_nat β hβ₀ hlt)
  · exact theorem_1_7_rate_one order 0 le_rfl (by norm_num)

end GenLimit.HallucinationRates
