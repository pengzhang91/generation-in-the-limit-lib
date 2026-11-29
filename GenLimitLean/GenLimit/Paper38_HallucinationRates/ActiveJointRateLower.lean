import GenLimit.Paper38_HallucinationRates.InterleavedRateLowerBound
import GenLimit.Paper38_HallucinationRates.MixedBoxClasses
import GenLimit.Paper38_HallucinationRates.ActiveJointGenerator
import GenLimit.Paper38_HallucinationRates.BoxBudgetTails
import GenLimit.Paper38_HallucinationRates.NonrepeatingRenaming

/-! # The rate obstruction for the same class as the positive joint generator

The two finite-box families are merged by an equivalence. The concrete
interleaved adversary then supplies an exact target and the rate lower
bound for every nonrepeating generator on the full three-part universe.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

def activeJointMixedEquiv (Q F : BoxBudget) :
    JointWord Q F ≃ JointAdversary.Word (mixedBoxBudget Q F) :=
  (Equiv.sumAssoc (BoxWord Q) (BoxWord F) BlockWord).symm.trans
    (Equiv.sumCongr (mixedBoxWordEquiv Q F) (Equiv.refl BlockWord))

theorem activeJointMixed_language (Q F : BoxBudget) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : Set BlockWord) :
    renameLanguage (activeJointMixedEquiv Q F) (sumLanguage K (sumLanguage L D)) =
      sumLanguage (renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L)) D := by
  ext w
  obtain ⟨w, rfl⟩ := (activeJointMixedEquiv Q F).surjective w
  rw [mem_renameLanguage_iff]
  cases w with
  | inl a =>
    change a ∈ K ↔ mixedBoxWordEquiv Q F (Sum.inl a) ∈
      renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L)
    rw [mem_renameLanguage_iff]
    rfl
  | inr b =>
    cases b with
    | inl b =>
      change b ∈ L ↔ mixedBoxWordEquiv Q F (Sum.inr b) ∈
        renameLanguage (mixedBoxWordEquiv Q F) (sumLanguage K L)
      rw [mem_renameLanguage_iff]
      rfl
    | inr c => rfl

theorem activeJointMixed_class (Q F : BoxBudget) :
    renameLanguageClass (activeJointMixedEquiv Q F) (activeJointClass Q F) =
      sumLanguageClass (boxClass (mixedBoxBudget Q F)) activeBinnedClass := by
  ext A
  constructor
  · rintro ⟨B, ⟨K, hK, B', ⟨L, hL, D, hD, rfl⟩, rfl⟩, rfl⟩
    rw [activeJointMixed_language]
    exact ⟨_, (mixedBox_class_iff Q F K L).mpr ⟨hK, hL⟩, D, hD, rfl⟩
  · rintro ⟨M, hM, D, hD, rfl⟩
    rw [← mixedBox_class_eq Q F] at hM
    obtain ⟨B, ⟨K, hK, L, hL, rfl⟩, rfl⟩ := hM
    exact ⟨sumLanguage K (sumLanguage L D),
      ⟨K, hK, _, ⟨L, hL, D, hD, rfl⟩, rfl⟩, activeJointMixed_language Q F K L D⟩

theorem activeJoint_mixed_budget_tail (β : ℝ) (hβ₁ : β ≤ 1) (r : ℝ) (hr : r < β) :
    ∃ N, ∀ i, N ≤ i →
      r * ((mixedBoxBudget (slowBoxBudget β hβ₁) halfBoxBudget).halfSize i + 1) ≤
        ((mixedBoxBudget (slowBoxBudget β hβ₁) halfBoxBudget).errors i : ℝ) := by
  obtain ⟨N, hN⟩ := slowBox_budget_tail β hβ₁ r hr
  obtain ⟨M, hM⟩ := halfBox_budget_tail r (hr.trans_le hβ₁)
  exact ⟨2 * max N M, mixedBox_budget_tail _ _ r N M hN hM⟩

theorem activeJoint_mixed_adversarial_rate (β : ℝ) (hβ₁ : β ≤ 1)
    (G : FreshGenerator (JointAdversary.Word (mixedBoxBudget (slowBoxBudget β hβ₁) halfBoxBudget)))
    (hG : NoOutputRepetitions G) :
    β ≤ hallucinationRate G
      (Set.range (JointAdversary.stream _ G (JointAdversary.rateRule _ G)))
      (JointAdversary.stream _ G (JointAdversary.rateRule _ G)) :=
  JointAdversary.rate_lower_of_budget_tail _ β hβ₁
    (fun r _ hr => activeJoint_mixed_budget_tail β hβ₁ r hr) G hG

theorem activeJoint_not_lower_rate (β : ℝ) (hβ₁ : β ≤ 1) (β' : ℝ) (hβ' : β' < β) :
    ¬NonrepeatingRateGeneratable (activeJointClass (slowBoxBudget β hβ₁) halfBoxBudget) β' := by
  intro h
  have hm := nonrepeatingRateGeneratable_rename
    (activeJointMixedEquiv (slowBoxBudget β hβ₁) halfBoxBudget) h
  rw [activeJointMixed_class] at hm
  obtain ⟨G, hG, hRate⟩ := hm
  have hu := hRate _ (JointAdversary.rate_target_class _ G) _
    (JointAdversary.stream_enumeration _ G (JointAdversary.rateRule _ G))
  have hl := activeJoint_mixed_adversarial_rate β hβ₁ G hG
  exact (not_le_of_gt hβ') (hl.trans hu)

end GenLimit.HallucinationRates
