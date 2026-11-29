import GenLimit.Paper38_HallucinationRates.BinnedSlots
import GenLimit.Paper38_HallucinationRates.Hierarchy
import GenLimit.Support.FiniteFiberOrder

/-! # A fixed ambient order realizing the prescribed target positions

Multiple words may have the same target-position rank. Its finite fibers
are refined once and for all; every target still has exactly one word at
each rank. Invalid words are included through the raw natural-number code.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Support GenLimit.KleinbergWei
open scoped Classical

noncomputable def binnedRank (P : BlockBudget) (hp : ∀ i, pairSize i ≤ P.safeSize i)
    (e : BinnedSlot P ≃ ℕ) (w : BlockWord) : ℕ :=
  if hw : ValidBinnedWord P w then e (binnedWordSlot P hp w hw) else blockWordEquivNat w

theorem binnedRank_slotWord (P : BlockBudget) (hp : ∀ i, pairSize i ≤ P.safeSize i)
    (e : BinnedSlot P ≃ ℕ) (D : BinnedData P) (s : BinnedSlot P) :
    binnedRank P hp e (D.slotWord s) = e s := by
  rw [binnedRank, dif_pos (D.slotWord_valid hp s), D.wordSlot_slotWord]

def defaultBinnedData (P : BlockBudget) : BinnedData P where
  label := fun _ => 0
  label_lt := labelLimit_pos
  choice := fun _ _ => 0
  choice_lt := fun i _ _ => binSize_pos i

theorem binnedRank_surjective (P : BlockBudget) (hp : ∀ i, pairSize i ≤ P.safeSize i)
    (e : BinnedSlot P ≃ ℕ) : Function.Surjective (binnedRank P hp e) := by
  intro n
  exact ⟨(defaultBinnedData P).slotWord (e.symm n), by simp [binnedRank_slotWord]⟩

theorem validBinnedLayer_finite (P : BlockBudget) (i : ℕ) :
    {w : BlockWord | w.1 = i ∧ ValidBinnedWord P w}.Finite := by
  apply ((Set.finite_singleton i).prod
    ((Set.finite_Iio (labelLimit i)).prod (Set.finite_Iio (tokenLimit P i)))).subset
  intro w hw
  exact ⟨hw.1, by simpa only [ValidBinnedWord, hw.1] using hw.2⟩

theorem binnedRank_finite (P : BlockBudget) (hp : ∀ i, pairSize i ≤ P.safeSize i)
    (e : BinnedSlot P ≃ ℕ) (n : ℕ) : {w | binnedRank P hp e w = n}.Finite := by
  apply ((validBinnedLayer_finite P (e.symm n).layer).union
    (Set.finite_singleton (blockWordEquivNat.symm n))).subset
  intro w hw
  change binnedRank P hp e w = n at hw
  by_cases hv : ValidBinnedWord P w
  · left
    rw [binnedRank, dif_pos hv] at hw
    have hs : binnedWordSlot P hp w hv = e.symm n :=
      e.injective (hw.trans (e.apply_symm_apply n).symm)
    have hl := congrArg BinnedSlot.layer hs
    rw [binnedWordSlot_layer] at hl
    exact ⟨hl, hv⟩
  · right
    rw [binnedRank, dif_neg hv] at hw
    exact blockWordEquivNat.injective (hw.trans (blockWordEquivNat.apply_symm_apply n).symm)

noncomputable def binnedAmbientOrder (P : BlockBudget) (hp : ∀ i, pairSize i ≤ P.safeSize i)
    (e : BinnedSlot P ≃ ℕ) : BlockWord ≃ ℕ :=
  FiniteFiberOrder.order (binnedRank P hp e) (binnedRank_finite P hp e) (binnedRank_surjective P hp e)

def BinnedData.select {P : BlockBudget} (D : BinnedData P) (e : BinnedSlot P ≃ ℕ) (n : ℕ) :
    BlockWord := D.slotWord (e.symm n)

theorem BinnedData.rank_select {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (e : BinnedSlot P ≃ ℕ) (n : ℕ) :
    binnedRank P hp e (D.select e n) = n := by simp [select, binnedRank_slotWord]

theorem BinnedData.range_select {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (e : BinnedSlot P ≃ ℕ) :
    Set.range (D.select e) = D.toBlockData.language := by
  ext w
  constructor
  · rintro ⟨n, rfl⟩
    exact D.slotWord_mem hp _
  · intro hw
    refine ⟨e (binnedWordSlot P hp w (D.language_valid hw)), ?_⟩
    simp only [select, e.symm_apply_apply]
    exact D.slotWord_wordSlot hp w hw

theorem BinnedData.ordered_select_strictMono {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (e : BinnedSlot P ≃ ℕ) :
    StrictMono (fun n => binnedAmbientOrder P hp e (D.select e n)) :=
  FiniteFiberOrder.selected_strictMono _ _ _ _ (D.rank_select hp e)

theorem BinnedData.increasing_rename {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (e : BinnedSlot P ≃ ℕ) (n : ℕ) :
    (OrderedLanguage.increasing (renameLanguage (binnedAmbientOrder P hp e) D.toBlockData.language)
      (D.toBlockData.language_infinite.image (binnedAmbientOrder P hp e).injective.injOn)).enumeration n =
      binnedAmbientOrder P hp e (D.select e n) := by
  have hr : renameLanguage (binnedAmbientOrder P hp e) D.toBlockData.language =
      Set.range (fun k => binnedAmbientOrder P hp e (D.select e k)) := by
    rw [← D.range_select hp e]
    exact Set.range_comp _ _ |>.symm
  change Nat.nth (· ∈ renameLanguage (binnedAmbientOrder P hp e) D.toBlockData.language) n = _
  rw [hr]
  exact FiniteFiberOrder.nth_range_eq (D.ordered_select_strictMono hp e) n

end GenLimit.HallucinationRates
