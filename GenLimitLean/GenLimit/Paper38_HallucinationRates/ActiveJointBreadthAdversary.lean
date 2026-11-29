import GenLimit.Paper38_HallucinationRates.ActiveJointRateLower
import GenLimit.Paper38_HallucinationRates.InterleavedBreadthCounting
import GenLimit.Paper38_HallucinationRates.InterleavedBinnedSilence
import GenLimit.Paper38_HallucinationRates.OrderedBreadth

/-! # The concrete breadth adversary on the three-component joint universe -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem activeJoint_breadth_adversary (Q : BoxBudget)
    (G : FreshGenerator (JointWord Q halfBoxBudget)) (hG : NoOutputRepetitions G) :
    ∃ K ∈ boxClass Q, ∃ L ∈ boxClass halfBoxBudget,
      ∃ D : BinnedData (breadthBudget 1), ∃ x : Stream (JointWord Q halfBoxBudget),
        Enumeration x (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) ∧
        (∀ i, Sum.inr (Sum.inr (activeLayer i, D.label (activeLayer i), 0)) ∉ outputSet G x) ∧
        ∀ i, ((box halfBoxBudget i).filter
          (fun w => w ∈ L ∧ Sum.inr (Sum.inl w) ∈ outputSet G x)).card ≤ 1 := by
  let M := mixedBoxBudget Q halfBoxBudget
  let E := activeJointMixedEquiv Q halfBoxBudget
  let Gm := renameFreshGenerator E G
  have hGm : NoOutputRepetitions Gm := noOutputRepetitions_rename E hG
  let R := JointAdversary.breadthRule M Gm
  let xm := JointAdversary.stream M Gm R
  have H := JointAdversary.binnedUnbounded_breadth M Gm hGm
  let D := JointAdversary.finalData M Gm R H
  have hbase := JointAdversary.baseTarget_class_of_completion M Gm R
    (JointAdversary.breadth_completeAt_infinite M Gm hGm)
  rw [← mixedBox_class_eq Q halfBoxBudget] at hbase
  obtain ⟨B, ⟨K, hK, L, hL, rfl⟩, hKL⟩ := hbase
  let x := renameStream E.symm xm
  have hxm : Enumeration xm
      (renameLanguage E (sumLanguage K (sumLanguage L (activeBinnedLanguage D)))) := by
    rw [activeJointMixed_language, hKL, ← JointAdversary.binnedTarget_eq M Gm R H,
      ← JointAdversary.stream_range_split]
    exact JointAdversary.stream_enumeration M Gm R
  have hx : Enumeration x (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) := by
    simpa only [renameLanguage_symm] using enumeration_rename E.symm hxm
  have ho (w : JointWord Q halfBoxBudget) : E w ∈ outputSet Gm xm ↔ w ∈ outputSet G x := by
    have h := outputSet_rename_mem E.symm Gm xm (E w)
    simpa only [Gm, Equiv.symm_apply_apply, renameFreshGenerator_symm] using h.symm
  refine ⟨K, hK, L, hL, D, x, hx, ?_, ?_⟩
  · intro i hi
    exact JointAdversary.binned_zero_silent M Gm R H i ((ho _).mpr hi)
  · intro i
    have hm := JointAdversary.breadth_base_correct_card_le_one M Gm hGm (2 * i + 1) (by
      simp only [M, mixedBox_errors_right, mixedBox_halfSize_right]
      rfl)
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Sum.inr_injective
    apply (mixedBoxWordEquiv Q halfBoxBudget).injective
    apply Finset.card_le_one.mp hm
    · obtain ⟨hai, haL, haG⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [mem_box, mixedBoxWordEquiv_right_layer, (mem_box halfBoxBudget i a).mp hai]
      · rw [← hKL, mem_renameLanguage_iff]
        exact haL
      · exact (ho (Sum.inr (Sum.inl a))).mpr haG
    · obtain ⟨hbi, hbL, hbG⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [mem_box, mixedBoxWordEquiv_right_layer, (mem_box halfBoxBudget i b).mp hbi]
      · rw [← hKL, mem_renameLanguage_iff]
        exact hbL
      · exact (ho (Sum.inr (Sum.inl b))).mpr hbG

end GenLimit.HallucinationRates
