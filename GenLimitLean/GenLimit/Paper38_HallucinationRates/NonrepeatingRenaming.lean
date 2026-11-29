import GenLimit.Paper38_HallucinationRates.NonrepeatingGenerator

/-! # Nonrepetition is preserved by changing the universe -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

theorem noOutputRepetitions_rename (e : α ≃ β) {G : FreshGenerator α}
    (hG : NoOutputRepetitions G) : NoOutputRepetitions (renameFreshGenerator e G) := by
  intro x hx a b hab
  have hx' := renameStream_injective e.symm hx
  have ha := prediction_rename e G (renameStream e.symm x) a
  have hb := prediction_rename e G (renameStream e.symm x) b
  simp only [renameStream_apply_symm] at ha hb
  rw [ha, hb] at hab
  exact hG _ hx' (e.injective hab)

theorem nonrepeatingRateGeneratable_rename (e : α ≃ β) {C : LanguageClass α} {r : ℝ}
    (hC : NonrepeatingRateGeneratable C r) :
    NonrepeatingRateGeneratable (renameLanguageClass e C) r := by
  obtain ⟨G, hG, hRate⟩ := hC
  refine ⟨renameFreshGenerator e G, noOutputRepetitions_rename e hG, ?_⟩
  rintro K ⟨L, hL, rfl⟩ x hx
  have hx' : Enumeration (renameStream e.symm x) L := by
    simpa using enumeration_rename e.symm hx
  have h := hRate L hL (renameStream e.symm x) hx'
  simpa only [← hallucinationRate_rename e G L (renameStream e.symm x),
    renameStream_apply_symm] using h

theorem nonrepeatingRateGeneratable_rename_iff (e : α ≃ β) (C : LanguageClass α) (r : ℝ) :
    NonrepeatingRateGeneratable (renameLanguageClass e C) r ↔
      NonrepeatingRateGeneratable C r := by
  constructor
  · intro h
    simpa using nonrepeatingRateGeneratable_rename e.symm h
  · exact nonrepeatingRateGeneratable_rename e

/-- Transport a joint hierarchy from natural ranks to the supplied order. -/
theorem nonrepeating_joint_hierarchy_transport {α : Type*} (order : α ≃ ℕ) (β a : ℝ)
    (h : ∃ C : LanguageClass ℕ, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratable C β a ∧
      (∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, NoOutputRepetitions G ∧ UpperBreadthGenerates G C a') :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratableInOrder order C β a ∧
      (∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, NoOutputRepetitions G ∧
        UpperBreadthGeneratesInOrder order G C a' := by
  obtain ⟨C, hInf, ⟨G, hG, hRate, hBreadth⟩, hStrict, hUpper⟩ := h
  refine ⟨renameLanguageClass order.symm C, ?_, ?_, ?_, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (hInf L hL).image order.symm.injective.injOn
  · refine ⟨renameFreshGenerator order.symm G, noOutputRepetitions_rename order.symm hG, ?_, ?_⟩
    · rintro K ⟨L, hL, rfl⟩ x hx
      have hx' : Enumeration (renameStream order x) L := by
        simpa using enumeration_rename order hx
      have hb := hRate L hL (renameStream order x) hx'
      simpa only [← hallucinationRate_rename order.symm G L (renameStream order x),
        renameStream_symm] using hb
    · rintro K ⟨L, hL, rfl⟩ _ x hx
      have hx' : Enumeration (renameStream order x) L := by
        simpa using enumeration_rename order hx
      have hb := hBreadth L hL (hInf L hL) (renameStream order x) hx'
      simpa only [lowerBreadthInOrder, renameFreshGenerator_apply_symm,
        renameLanguage_apply_symm] using hb
  · intro β' hβ' hC
    exact hStrict β' hβ' ((nonrepeatingRateGeneratable_rename_iff order.symm C β').mp hC)
  · intro a' ha'
    rintro ⟨G', hNR, hG'⟩
    apply hUpper a' ha'
    refine ⟨renameFreshGenerator order G', noOutputRepetitions_rename order hNR, ?_⟩
    intro K hK hKInf x hx
    have hb := hG' (renameLanguage order.symm K) ⟨K, hK, rfl⟩
      (hKInf.image order.symm.injective.injOn) (renameStream order.symm x)
      (enumeration_rename order.symm hx)
    simpa only [upperBreadthInOrder, renameLanguage_apply_symm, renameStream_apply_symm] using hb

end GenLimit.HallucinationRates
