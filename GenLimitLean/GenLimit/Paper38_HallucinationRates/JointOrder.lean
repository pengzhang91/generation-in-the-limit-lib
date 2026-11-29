import GenLimit.Paper38_HallucinationRates.JointSlots
import GenLimit.Support.Asymptotics.IncreasingImage

/-! # A fixed ambient ordering for the joint class

The rank fibers contain all possible adaptive representatives of a slot.
They are finite. Refining these fibers yields an ambient order independent
of both the target and the competing generator. Each target is an ordered
subset of one selected representative per rank.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Support GenLimit.Generic GenLimit.KleinbergWei
open scoped Classical

def HasJointSlot (Q F : BoxBudget) (w : JointWord Q F) : Prop :=
  ∃ s, ∃ D, jointSlotWord Q F D s = w

noncomputable def jointWordSlot (Q F : BoxBudget) (w : JointWord Q F) (h : HasJointSlot Q F w) :
    JointSlot Q F := Classical.choose h

theorem jointWordSlot_word (Q F : BoxBudget) (D : BinnedData (breadthBudget 1)) (s : JointSlot Q F)
    (h : HasJointSlot Q F (jointSlotWord Q F D s)) :
    jointWordSlot Q F (jointSlotWord Q F D s) h = s := by
  obtain ⟨E, he⟩ := Classical.choose_spec h
  exact jointSlotWord_slot_eq Q F E D _ s he

noncomputable def jointWordEquivNat (Q F : BoxBudget) : JointWord Q F ≃ ℕ :=
  (Equiv.sumCongr (boxWordEquivNat Q)
    ((Equiv.sumCongr (boxWordEquivNat F) blockWordEquivNat).trans Equiv.natSumNatEquivNat)).trans
      Equiv.natSumNatEquivNat

noncomputable def jointRank (Q F : BoxBudget) (θ : ℝ) (w : JointWord Q F) : ℕ :=
  if h : HasJointSlot Q F w then jointSlotOrder Q F θ (jointWordSlot Q F w h)
  else jointWordEquivNat Q F w

theorem jointRank_word (Q F : BoxBudget) (θ : ℝ) (D : BinnedData (breadthBudget 1))
    (s : JointSlot Q F) : jointRank Q F θ (jointSlotWord Q F D s) = jointSlotOrder Q F θ s := by
  rw [jointRank, dif_pos (show HasJointSlot Q F (jointSlotWord Q F D s) from ⟨s, D, rfl⟩),
    jointWordSlot_word]

theorem jointRank_surjective (Q F : BoxBudget) (θ : ℝ) : Function.Surjective (jointRank Q F θ) := by
  intro n
  exact ⟨jointSlotWord Q F (defaultBinnedData (breadthBudget 1)) ((jointSlotOrder Q F θ).symm n),
    by rw [jointRank_word, Equiv.apply_symm_apply]⟩

theorem jointRank_finite (Q F : BoxBudget) (θ : ℝ) (n : ℕ) :
    {w | jointRank Q F θ w = n}.Finite := by
  apply ((jointSlotWord_possible_finite Q F ((jointSlotOrder Q F θ).symm n)).union
    (Set.finite_singleton ((jointWordEquivNat Q F).symm n))).subset
  intro w hw
  change jointRank Q F θ w = n at hw
  by_cases hv : HasJointSlot Q F w
  · left
    rw [jointRank, dif_pos hv] at hw
    have hs : jointWordSlot Q F w hv = (jointSlotOrder Q F θ).symm n :=
      (jointSlotOrder Q F θ).injective (hw.trans ((jointSlotOrder Q F θ).apply_symm_apply n).symm)
    obtain ⟨D, hD⟩ := Classical.choose_spec hv
    refine ⟨D, ?_⟩
    change jointSlotWord Q F D (jointWordSlot Q F w hv) = w at hD
    rwa [hs] at hD
  · right
    rw [jointRank, dif_neg hv] at hw
    exact (jointWordEquivNat Q F).injective (hw.trans ((jointWordEquivNat Q F).apply_symm_apply n).symm)

noncomputable def jointAmbientOrder (Q F : BoxBudget) (θ : ℝ) : JointWord Q F ≃ ℕ :=
  FiniteFiberOrder.order (jointRank Q F θ) (jointRank_finite Q F θ) (jointRank_surjective Q F θ)

noncomputable def jointSelect (Q F : BoxBudget) (θ : ℝ) (D : BinnedData (breadthBudget 1))
    (n : ℕ) : JointWord Q F := jointSlotWord Q F D ((jointSlotOrder Q F θ).symm n)

theorem jointRank_select (Q F : BoxBudget) (θ : ℝ) (D : BinnedData (breadthBudget 1)) (n : ℕ) :
    jointRank Q F θ (jointSelect Q F θ D n) = n := by
  rw [jointSelect, jointRank_word, Equiv.apply_symm_apply]

theorem joint_ordered_select_strictMono (Q F : BoxBudget) (θ : ℝ) (D : BinnedData (breadthBudget 1)) :
    StrictMono (fun n => jointAmbientOrder Q F θ (jointSelect Q F θ D n)) :=
  FiniteFiberOrder.selected_strictMono _ _ _ _ (jointRank_select Q F θ D)

theorem joint_target_subset_select (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) :
    sumLanguage K (sumLanguage L (activeBinnedLanguage D)) ⊆ Set.range (jointSelect Q F θ D) := by
  intro w hw
  rcases w with a | a | w
  · exact ⟨jointSlotOrder Q F θ (.inl a), by simp only [jointSelect, Equiv.symm_apply_apply]; rfl⟩
  · exact ⟨jointSlotOrder Q F θ (.inr (.inl a)), by simp only [jointSelect, Equiv.symm_apply_apply]; rfl⟩
  · change w ∈ activeBinnedLanguage D at hw
    rw [← activeWord_range D] at hw
    obtain ⟨v, rfl⟩ := hw
    exact ⟨jointSlotOrder Q F θ (.inr (.inr v)), by simp only [jointSelect, Equiv.symm_apply_apply]; rfl⟩

def jointTargetRanks (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) : Set ℕ :=
  {n | jointSelect Q F θ D n ∈ sumLanguage K (sumLanguage L (activeBinnedLanguage D))}

theorem jointTarget_image_select (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) :
    jointSelect Q F θ D '' jointTargetRanks Q F θ K L D =
      sumLanguage K (sumLanguage L (activeBinnedLanguage D)) := by
  ext w
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro hw
    obtain ⟨n, rfl⟩ := joint_target_subset_select Q F θ K L D hw
    exact ⟨n, hw, rfl⟩

theorem jointTargetRanks_infinite (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) :
    (jointTargetRanks Q F θ K L D).Infinite := by
  have hi : (sumLanguage K (sumLanguage L (activeBinnedLanguage D))).Infinite :=
    ((activeBinnedLanguage_infinite D).image (Sum.inr_injective.comp Sum.inr_injective).injOn).mono
      (by rintro _ ⟨w, hw, rfl⟩; exact hw)
  intro hf
  have hh := hf.image (jointSelect Q F θ D)
  rw [jointTarget_image_select] at hh
  exact hi hh

theorem joint_ordered_target_image (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) :
    renameLanguage (jointAmbientOrder Q F θ) (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) =
      (fun n => jointAmbientOrder Q F θ (jointSelect Q F θ D n)) '' jointTargetRanks Q F θ K L D := by
  rw [← jointTarget_image_select Q F θ K L D]
  exact Set.image_image _ _ _

theorem jointSelect_pair (Q F : BoxBudget) (θ : ℝ) (D : BinnedData (breadthBudget 1))
    (s : ActivePairPosition) :
    jointSelect Q F θ D (Nat.nth (· ∈ PrescribedDensity.densePart θ) (2 * s.1 + s.2.val)) =
      Sum.inr (Sum.inr (activeLayer s.1, D.label (activeLayer s.1), s.2.val)) := by
  rw [← jointSlotOrder_pair Q F θ s, jointSelect, Equiv.symm_apply_apply]
  exact congrArg (fun w : BlockWord => (Sum.inr (Sum.inr w) : JointWord Q F)) (activeWord_pair D s)

theorem jointSelect_high (Q F : BoxBudget) (θ : ℝ) (D : BinnedData (breadthBudget 1)) (n : ℕ) :
    jointSelect Q F θ D (Nat.nth (· ∈ PrescribedDensity.otherPart θ) n) =
      Sum.inr (Sum.inl ((boxWordEquivNat F).symm n)) := by
  have h := jointSlotOrder_high Q F θ ((boxWordEquivNat F).symm n)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, jointSelect, Equiv.symm_apply_apply]
  rfl

end GenLimit.HallucinationRates
