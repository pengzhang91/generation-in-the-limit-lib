import GenLimit.Paper38_HallucinationRates.ActiveJointBreadthAdversary
import GenLimit.Paper38_HallucinationRates.JointBreadthUpper

/-! # Theorem 1.7: independent sharp rate and breadth without repetitions

The same concrete three-component class supports the positive generator
and both adaptive obstructions. A fixed finite-fiber order allocates density
`θ` to pair-token slots and density `1 - θ` to half-subset box slots.
Choosing `θ = a / (1 - a)` realizes breadth `a`, including both endpoints.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

theorem activeJoint_not_higher_breadth (Q : BoxBudget) (θ : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (a' : ℝ) (ha' : θ / (1 + θ) < a') :
    ¬∃ G, NoOutputRepetitions G ∧
      UpperBreadthGeneratesInOrder (jointAmbientOrder Q halfBoxBudget θ) G
        (activeJointClass Q halfBoxBudget) a' := by
  rintro ⟨G, hG, hBreadth⟩
  obtain ⟨K, hK, L, hL, D, x, hx, hzero, hbox⟩ := activeJoint_breadth_adversary Q G hG
  have hC : sumLanguage K (sumLanguage L (activeBinnedLanguage D)) ∈
      activeJointClass Q halfBoxBudget := ⟨K, hK, _, ⟨L, hL, _, ⟨D, rfl⟩, rfl⟩, rfl⟩
  have hInf := activeJointClass_infinite Q halfBoxBudget hC
  have hlo := hBreadth _ hC hInf x hx
  have hhi := joint_upper_breadth_of_silent_pairs Q θ hθ₀ hθ₁ K L hL D hInf G x hzero hbox
  exact (not_le_of_gt ha') (hlo.trans hhi)

theorem theorem_1_7_nat (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : LanguageClass ℕ, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratable C β a ∧
      (∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, NoOutputRepetitions G ∧ UpperBreadthGenerates G C a' := by
  let Q := slowBoxBudget β hβ₁
  let θ := a / (1 - a)
  have hd : 0 < 1 - a := by linarith
  have hθ₀ : 0 ≤ θ := div_nonneg ha₀ hd.le
  have hθ₁ : θ ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hθa : θ / (1 + θ) = a := by
    apply (div_eq_iff (show 1 + θ ≠ 0 by linarith)).mpr
    dsimp [θ]
    field_simp
    ring
  let order := jointAmbientOrder Q halfBoxBudget θ
  let C := renameLanguageClass order (activeJointClass Q halfBoxBudget)
  let G := jointGenerator Q halfBoxBudget (breadthBudget 1)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (activeJointClass_infinite Q halfBoxBudget hL).image order.injective.injOn
  · refine ⟨renameFreshGenerator order G,
      noOutputRepetitions_rename order (jointGenerator_noRepetitions Q halfBoxBudget _), ?_, ?_⟩
    · rintro K ⟨L, hL, rfl⟩ x hx
      have hx' : Enumeration (renameStream order.symm x) L := by
        simpa using enumeration_rename order.symm hx
      have h := activeJointGenerator_rate β hβ₀.le hβ₁ halfBoxBudget L hL _ hx'
      change hallucinationRate G L (renameStream order.symm x) ≤ β at h
      simpa only [← hallucinationRate_rename order G L (renameStream order.symm x),
        renameStream_apply_symm] using h
    · rintro A ⟨B, ⟨K, hK, B', ⟨L, hL, B'', ⟨D, rfl⟩, rfl⟩, rfl⟩, rfl⟩ hA x hx
      have hC : sumLanguage K (sumLanguage L (activeBinnedLanguage D)) ∈
          activeJointClass Q halfBoxBudget := ⟨K, hK, _, ⟨L, hL, _, ⟨D, rfl⟩, rfl⟩, rfl⟩
      have hx' : Enumeration (renameStream order.symm x)
          (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) := by
        simpa using enumeration_rename order.symm hx
      have h := joint_lower_breadth_of_pairs Q θ hθ₀ hθ₁ K L hL D
        (activeJointClass_infinite Q halfBoxBudget hC) G (renameStream order.symm x)
        (activeJointGenerator_covers_pair Q halfBoxBudget D K L _ hx')
      rw [hθa] at h
      change a ≤ lowerBreadth (renameFreshGenerator order G)
        (renameLanguage order (sumLanguage K (sumLanguage L (activeBinnedLanguage D)))) _
        (renameStream order (renameStream order.symm x)) at h
      simpa only [renameStream_apply_symm] using h
  · intro β' hβ' hC
    exact activeJoint_not_lower_rate β hβ₁ β' hβ'
      ((nonrepeatingRateGeneratable_rename_iff order (activeJointClass Q halfBoxBudget) β').mp hC)
  · intro a' ha'
    rintro ⟨G', hNR, hBreadth⟩
    apply activeJoint_not_higher_breadth Q θ hθ₀ hθ₁ a' (by rwa [hθa])
    refine ⟨renameFreshGenerator order.symm G', noOutputRepetitions_rename order.symm hNR, ?_⟩
    intro K hK hKInf x hx
    have h := hBreadth (renameLanguage order K) ⟨K, hK, rfl⟩
      (hKInf.image order.injective.injOn) (renameStream order x) (enumeration_rename order hx)
    simpa only [upperBreadthInOrder, order, renameFreshGenerator_apply_symm] using h

/-- Theorem 1.7, with every endpoint and the source's arbitrary fixed ambient order.
The breadth obstruction is independent of the hallucination-rate bound. -/
theorem theorem_1_7 {α : Type*} (order : α ≃ ℕ)
    (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      NonrepeatingRateWithLowerBreadthGeneratableInOrder order C β a ∧
      (∀ β' : ℝ, β' < β → ¬NonrepeatingRateGeneratable C β') ∧
      ∀ a' : ℝ, a < a' → ¬∃ G, NoOutputRepetitions G ∧
        UpperBreadthGeneratesInOrder order G C a' :=
  nonrepeating_joint_hierarchy_transport order β a (theorem_1_7_nat β a hβ₀ hβ₁ ha₀ ha₁)

end GenLimit.HallucinationRates
