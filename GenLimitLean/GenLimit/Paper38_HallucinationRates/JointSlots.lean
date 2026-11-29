import GenLimit.Paper38_HallucinationRates.ActivePositionRecovery
import GenLimit.Paper38_HallucinationRates.ActiveJointGenerator
import GenLimit.Paper38_HallucinationRates.BinnedOrder
import Mathlib.Logic.Equiv.Nat

/-! # Target-independent slots for the joint construction

Slots retain individual box words and identify each binned word by its
active position. Adaptive choices change the selected word of a binned
slot, but cannot change which slot a word represents.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Support
open scoped Classical

abbrev JointSlot (Q F : BoxBudget) := BoxWord Q ⊕ (BoxWord F ⊕ ActivePosition)

noncomputable def jointSlotWord (Q F : BoxBudget) (D : BinnedData (breadthBudget 1)) :
    JointSlot Q F → JointWord Q F
  | .inl a => .inl a
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr v) => .inr (.inr (activeWord D v))

theorem jointSlotWord_slot_eq (Q F : BoxBudget) (D E : BinnedData (breadthBudget 1))
    (s t : JointSlot Q F) (h : jointSlotWord Q F D s = jointSlotWord Q F E t) : s = t := by
  rcases s with a | a | v <;> rcases t with b | b | w <;>
    simp only [jointSlotWord, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at h ⊢
  all_goals try first | exact h | exact False.elim h
  exact activeWord_position_eq D E _ _ h

theorem jointSlotWord_injective (Q F : BoxBudget) (D : BinnedData (breadthBudget 1)) :
    Function.Injective (jointSlotWord Q F D) := fun s t h => jointSlotWord_slot_eq Q F D D s t h

theorem jointSlotWord_possible_finite (Q F : BoxBudget) (s : JointSlot Q F) :
    {w | ∃ D, jointSlotWord Q F D s = w}.Finite := by
  rcases s with a | a | v
  · apply (Set.finite_singleton (Sum.inl a : JointWord Q F)).subset
    rintro w ⟨D, rfl⟩
    rfl
  · apply (Set.finite_singleton (Sum.inr (Sum.inl a) : JointWord Q F)).subset
    rintro w ⟨D, rfl⟩
    rfl
  · apply ((validBinnedLayer_finite (breadthBudget 1) (activeLayer v.1)).image
      (fun w : BlockWord => (Sum.inr (Sum.inr w) : JointWord Q F))).subset
    rintro w ⟨D, rfl⟩
    exact ⟨activeWord D v, ⟨rfl, D.language_valid (activeWord_mem D v).1⟩, rfl⟩

abbrev JointColoredSlot (Q F : BoxBudget) :=
  ActivePairPosition ⊕ ((BoxWord Q ⊕ ActiveRestPosition) ⊕ BoxWord F)

def jointSlotSplit (Q F : BoxBudget) : JointSlot Q F ≃ JointColoredSlot Q F where
  toFun := fun s => match s with
    | .inl a => .inr (.inl (.inl a))
    | .inr (.inl a) => .inr (.inr a)
    | .inr (.inr v) => match activePositionSplit v with
      | .inl p => .inl p
      | .inr r => .inr (.inl (.inr r))
  invFun := fun s => match s with
    | .inl p => .inr (.inr (activePositionSplit.symm (.inl p)))
    | .inr (.inl (.inl a)) => .inl a
    | .inr (.inl (.inr r)) => .inr (.inr (activePositionSplit.symm (.inr r)))
    | .inr (.inr a) => .inr (.inl a)
  left_inv := by
    rintro (a | a | v)
    · rfl
    · rfl
    · cases he : activePositionSplit v <;> simp only [he] <;> rw [← he, Equiv.symm_apply_apply]
  right_inv := by
    rintro (p | (a | r) | a)
    · simp only [Equiv.apply_symm_apply]
    · rfl
    · simp only [Equiv.apply_symm_apply]
    · rfl

noncomputable def activePairOrder : ActivePairPosition ≃ ℕ :=
  FiniteBlocks.equivNat (fun _ => 2) (fun _ => by change 0 < (2 : ℕ); omega)

@[simp] theorem activePairOrder_apply (s : ActivePairPosition) :
    activePairOrder s = 2 * s.1 + s.2.val := by
  change FiniteBlocks.offset (fun _ => 2) s.1 + s.2.val = _
  simp [FiniteBlocks.offset, Nat.mul_comm]

noncomputable def activeRestOrder : ActiveRestPosition ≃ ℕ :=
  FiniteBlocks.equivNat (fun i => activeLayer i - 1) (fun i => by dsimp [activeLayer]; omega)

noncomputable def jointSlotOrder (Q F : BoxBudget) (θ : ℝ) : JointSlot Q F ≃ ℕ :=
  (jointSlotSplit Q F).trans ((Equiv.sumCongr activePairOrder
    (Equiv.sumCongr ((Equiv.sumCongr (boxWordEquivNat Q) activeRestOrder).trans
      Equiv.natSumNatEquivNat) (boxWordEquivNat F))).trans (ThreeWayEnumeration.prescribed θ))

@[simp] theorem jointSlotOrder_pair (Q F : BoxBudget) (θ : ℝ) (s : ActivePairPosition) :
    jointSlotOrder Q F θ (.inr (.inr (activePositionSplit.symm (.inl s)))) =
      Nat.nth (· ∈ PrescribedDensity.densePart θ) (2 * s.1 + s.2.val) := by
  simp [jointSlotOrder, jointSlotSplit]

@[simp] theorem jointSlotOrder_high (Q F : BoxBudget) (θ : ℝ) (a : BoxWord F) :
    jointSlotOrder Q F θ (.inr (.inl a)) =
      Nat.nth (· ∈ PrescribedDensity.otherPart θ) (boxWordEquivNat F a) := rfl

@[simp] theorem jointSlotOrder_low (Q F : BoxBudget) (θ : ℝ) (a : BoxWord Q) :
    jointSlotOrder Q F θ (.inl a) =
      Nat.nth (· ∈ PrescribedDensity.sparsePart) (2 * boxWordEquivNat Q a) := rfl

@[simp] theorem jointSlotOrder_rest (Q F : BoxBudget) (θ : ℝ) (s : ActiveRestPosition) :
    jointSlotOrder Q F θ (.inr (.inr (activePositionSplit.symm (.inr s)))) =
      Nat.nth (· ∈ PrescribedDensity.sparsePart) (2 * activeRestOrder s + 1) := by
  simp [jointSlotOrder, jointSlotSplit]

end GenLimit.HallucinationRates
