import GenLimit.Paper38_HallucinationRates.ActiveBinnedLanguages
import GenLimit.Paper38_HallucinationRates.JointGenerator

/-! # The positive joint construction on spaced binned layers -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support

def activeJointClass (Q F : BoxBudget) : LanguageClass (JointWord Q F) :=
  sumLanguageClass (boxClass Q) (sumLanguageClass (boxClass F) activeBinnedClass)

theorem activeJointClass_infinite (Q F : BoxBudget)
    {A : Set (JointWord Q F)} (hA : A ∈ activeJointClass Q F) : A.Infinite := by
  obtain ⟨K, hK, L, _, rfl⟩ := hA
  apply ((boxClass_infinite Q hK).image Sum.inl_injective.injOn).mono
  rintro _ ⟨w, hw, rfl⟩
  exact hw

theorem activeJointGenerator_rate (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (F : BoxBudget) :
    RateGenerates (jointGenerator (slowBoxBudget β hβ₁) F (breadthBudget 1))
      (activeJointClass (slowBoxBudget β hβ₁) F) β := by
  apply boxFallback_rate_generates β hβ₀ hβ₁
  exact rightSuggestion_correct _ _ _ activeBinned_suggestion_correct

theorem activeJointGenerator_covers_pair (Q F : BoxBudget) (D : BinnedData (breadthBudget 1))
    (K : Set (BoxWord Q)) (L : Set (BoxWord F)) (x : Stream (JointWord Q F))
    (hx : Enumeration x (sumLanguage K (sumLanguage L (activeBinnedLanguage D)))) (i : ℕ) :
    Sum.inr (Sum.inr (activeLayer i, D.label (activeLayer i), 0)) ∈
        outputSet (jointGenerator Q F (breadthBudget 1)) x ∨
      Sum.inr (Sum.inr (activeLayer i, D.label (activeLayer i), 1)) ∈
        outputSet (jointGenerator Q F (breadthBudget 1)) x := by
  apply jointGenerator_covers_pair_of_present Q F (breadthBudget 1) x hx.1
    (activeLayer i) (D.label (activeLayer i)) (by rw [active_safeSize]; omega)
  · rw [hx.2]
    refine ⟨⟨rfl, D.toBlockData.safe_subset _ (Finset.mem_range.mpr ?_)⟩, i, rfl⟩
    rw [active_safeSize]
    change 0 < 3
    omega
  · rw [hx.2]
    refine ⟨⟨rfl, D.toBlockData.safe_subset _ (Finset.mem_range.mpr ?_)⟩, i, rfl⟩
    rw [active_safeSize]
    change 1 < 3
    omega

end GenLimit.HallucinationRates
