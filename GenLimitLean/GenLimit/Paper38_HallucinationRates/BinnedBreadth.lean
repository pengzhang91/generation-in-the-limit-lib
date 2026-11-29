import GenLimit.Paper38_HallucinationRates.BinnedOrder
import GenLimit.Paper38_HallucinationRates.BinnedAdversary
import GenLimit.Paper38_HallucinationRates.PairCoverage
import GenLimit.Paper38_HallucinationRates.OrderedBreadth
import GenLimit.Support.Asymptotics.PairDensity

/-! # The matching lower and upper breadth bounds for finite bins -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Support GenLimit.Generic GenLimit.KleinbergWei
open scoped Classical

def BinnedData.generatedRanks {P : BlockBudget} (D : BinnedData P) (e : BinnedSlot P ≃ ℕ)
    (G : FreshGenerator BlockWord) (x : Stream BlockWord) : Set ℕ :=
  {n | D.select e n ∈ outputSet G x}

theorem BinnedData.prefixRatio_eq {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (e : BinnedSlot P ≃ ℕ)
    (G : FreshGenerator BlockWord) (x : Stream BlockWord) (n : ℕ) :
    (OrderedLanguage.increasing (renameLanguage (binnedAmbientOrder P hp e) D.toBlockData.language)
      (D.toBlockData.language_infinite.image (binnedAmbientOrder P hp e).injective.injOn)).prefixRatio
      (outputSet (renameFreshGenerator (binnedAmbientOrder P hp e) G)
        (renameStream (binnedAmbientOrder P hp e) x)) n =
      PrescribedDensity.ratio (D.generatedRanks e G x) n := by
  by_cases hn : n = 0
  · simp [hn, OrderedLanguage.prefixRatio, PrescribedDensity.ratio]
  · rw [OrderedLanguage.prefixRatio, if_neg hn, PrescribedDensity.ratio,
      Nat.count_eq_card_filter_range]
    simp only [OrderedLanguage.prefixCount, D.increasing_rename, outputSet_rename_mem,
      generatedRanks, Set.mem_setOf_eq]

theorem BinnedData.lowerBreadth_eq {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (e : BinnedSlot P ≃ ℕ)
    (G : FreshGenerator BlockWord) (x : Stream BlockWord) :
    lowerBreadthInOrder (binnedAmbientOrder P hp e) G D.toBlockData.language
      D.toBlockData.language_infinite x =
      liminf (PrescribedDensity.ratio (D.generatedRanks e G x)) atTop := by
  unfold lowerBreadthInOrder lowerBreadth OrderedLanguage.lowerDensity
  congr 1
  funext n
  exact D.prefixRatio_eq hp e G x n

theorem BinnedData.upperBreadth_eq {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (e : BinnedSlot P ≃ ℕ)
    (G : FreshGenerator BlockWord) (x : Stream BlockWord) :
    upperBreadthInOrder (binnedAmbientOrder P hp e) G D.toBlockData.language
      D.toBlockData.language_infinite x =
      limsup (PrescribedDensity.ratio (D.generatedRanks e G x)) atTop := by
  unfold upperBreadthInOrder upperBreadth OrderedLanguage.upperDensity
  congr 1
  funext n
  exact D.prefixRatio_eq hp e G x n

theorem BinnedData.select_pair (β θ : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (D : BinnedData (breadthBudget β)) (i k : ℕ) (hk : k < 2) :
    D.select (binnedSlotOrder β θ hβ₀ hβ₁) (Nat.nth (· ∈ PrescribedDensity.densePart θ) (2 * i + k)) =
      (i + 1, D.label (i + 1), k) := by
  let s : BinnedSlot (breadthBudget β) := .inl ⟨i + 1, ⟨k, by simpa [pairSize] using hk⟩⟩
  have hs : binnedSlotOrder β θ hβ₀ hβ₁ s =
      Nat.nth (· ∈ PrescribedDensity.densePart θ) (2 * i + k) := by
    simp [s]
  rw [select, ← hs, Equiv.symm_apply_apply]
  rfl

theorem binned_lower_breadth_of_pairs (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (D : BinnedData (breadthBudget β))
    (G : FreshGenerator BlockWord) (x : Stream BlockWord)
    (hpair : ∀ i, (i + 1, D.label (i + 1), 0) ∈ outputSet G x ∨
      (i + 1, D.label (i + 1), 1) ∈ outputSet G x) :
    a ≤ lowerBreadthInOrder
      (binnedAmbientOrder (breadthBudget β) (breadthBudget_pairSize β) (binnedSlotOrder β (2 * a) hβ₀ hβ₁))
      G D.toBlockData.language D.toBlockData.language_infinite x := by
  rw [D.lowerBreadth_eq]
  have hp : ∀ i,
      Nat.nth (· ∈ PrescribedDensity.densePart (2 * a)) (2 * i) ∈
        D.generatedRanks (binnedSlotOrder β (2 * a) hβ₀ hβ₁) G x ∨
      Nat.nth (· ∈ PrescribedDensity.densePart (2 * a)) (2 * i + 1) ∈
        D.generatedRanks (binnedSlotOrder β (2 * a) hβ₀ hβ₁) G x := by
    intro i
    change _ ∈ outputSet _ _ ∨ _ ∈ outputSet _ _
    have hz := D.select_pair β (2 * a) hβ₀ hβ₁ i 0 (by omega)
    simp only [Nat.add_zero] at hz
    rw [hz, D.select_pair β (2 * a) hβ₀ hβ₁ i 1 (by omega)]
    exact hpair i
  have h := PairDensity.lower_of_pairs _ _ (PrescribedDensity.densePart_infinite (2 * a))
    (2 * a) (PrescribedDensity.densePart_ratio_tendsto _ (by linarith) (by linarith)) hp
  simpa using h

theorem binned_lower_breadth (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (D : BinnedData (breadthBudget β))
    (x : Stream BlockWord) (hx : Enumeration x D.toBlockData.language) :
    a ≤ lowerBreadthInOrder
      (binnedAmbientOrder (breadthBudget β) (breadthBudget_pairSize β) (binnedSlotOrder β (2 * a) hβ₀ hβ₁))
      (blockGenerator (breadthBudget β)) D.toBlockData.language D.toBlockData.language_infinite x := by
  apply binned_lower_breadth_of_pairs β a hβ₀ hβ₁ ha₀ ha₁ D
  intro i
  exact blockGenerator_covers_pair D.toBlockData x hx (i + 1)
    (breadthBudget_safe_pair β (by omega))

theorem binned_upper_breadth (β a : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) (G : FreshGenerator BlockWord) :
    upperBreadthInOrder
      (binnedAmbientOrder (breadthBudget β) (breadthBudget_pairSize β) (binnedSlotOrder β (2 * a) hβ₀ hβ₁))
      G (adversarialBinnedData (breadthBudget β) G).toBlockData.language
      (adversarialBinnedData (breadthBudget β) G).toBlockData.language_infinite
      (blockStream (breadthBudget β) G (binnedStageRule (breadthBudget β) G)) ≤ a := by
  let P := breadthBudget β
  let D := adversarialBinnedData P G
  let e := binnedSlotOrder β (2 * a) hβ₀ hβ₁
  let x := blockStream P G (binnedStageRule P G)
  rw [BinnedData.upperBreadth_eq]
  have hp : ∀ i, Nat.nth (· ∈ PrescribedDensity.densePart (2 * a)) (2 * i) ∉
      D.generatedRanks e G x := by
    intro i
    change D.select e _ ∉ outputSet G x
    have hz := D.select_pair β (2 * a) hβ₀ hβ₁ i 0 (by omega)
    simp only [Nat.add_zero] at hz
    rw [hz]
    exact binned_zero_not_output P G (i + 1)
  have hsub : D.generatedRanks e G x ⊆
      PrescribedDensity.densePart (2 * a) ∪ PrescribedDensity.sparsePart := by
    intro n hn
    have hs : e (e.symm n) = n := e.apply_symm_apply n
    rcases heq : e.symm n with s | s
    · left
      rw [heq, binnedSlotOrder_pair] at hs
      exact hs ▸ Nat.nth_mem_of_infinite (PrescribedDensity.densePart_infinite (2 * a)) _
    · rcases s with s | s
      · right
        rw [heq, binnedSlotOrder_reservoir] at hs
        exact hs ▸ Nat.nth_mem_of_infinite PrescribedDensity.sparsePart_infinite _
      · exfalso
        change D.slotWord (e.symm n) ∈ outputSet G x at hn
        rw [heq] at hn
        exact binned_optional_not_output P G s.1 s.2 s.2.isLt hn
  have h := PairDensity.upper_of_pairs _ _ _ (PrescribedDensity.densePart_infinite (2 * a))
    (2 * a) (PrescribedDensity.densePart_ratio_tendsto _ (by linarith) (by linarith))
    PrescribedDensity.sparsePart_ratio_tendsto hsub hp
  simpa using h

end GenLimit.HallucinationRates
