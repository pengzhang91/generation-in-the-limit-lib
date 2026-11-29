import GenLimit.Paper38_HallucinationRates.ActiveBinnedEnumeration
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Recovering an active position independently of the chosen labels and bins -/

namespace GenLimit.HallucinationRates

def activePositionNumber (w : BlockWord) : ℕ :=
  if w.2.2 < 3 then w.2.2 else 3 + (w.2.2 - 3) / binSize w.1

theorem activePositionNumber_word (D : BinnedData (breadthBudget 1)) (v : ActivePosition) :
    activePositionNumber (activeWord D v) = v.2.val := by
  change (if activeToken D v < 3 then activeToken D v
    else 3 + (activeToken D v - 3) / binSize (activeLayer v.1)) = v.2.val
  by_cases hv : v.2.val < 3
  · rw [activeToken_small D v hv, if_pos hv]
  · have hl := activeToken_large D v (by omega)
    rw [if_neg (by omega), activeToken_bin D v (by omega)]
    omega

/-- Changing adaptive data cannot change the position represented by a word. -/
theorem activeWord_position_eq (D E : BinnedData (breadthBudget 1))
    (v w : ActivePosition) (h : activeWord D v = activeWord E w) : v = w := by
  rcases v with ⟨i, v⟩
  rcases w with ⟨j, w⟩
  have hi : i = j := activeLayer_injective (congrArg Prod.fst h)
  subst j
  have hk := congrArg activePositionNumber h
  rw [activePositionNumber_word, activePositionNumber_word] at hk
  exact congrArg (Sigma.mk i) (Fin.ext hk)

abbrev ActivePairPosition := Σ _ : ℕ, Fin 2
abbrev ActiveRestPosition := Σ i, Fin (activeLayer i - 1)

def activePositionSplit : ActivePosition ≃ ActivePairPosition ⊕ ActiveRestPosition :=
  (Equiv.sigmaCongrRight (fun i =>
    (finCongr (show activeLayer i + 1 = 2 + (activeLayer i - 1) by
      dsimp [activeLayer]
      omega)).trans finSumFinEquiv.symm)).trans (Equiv.sigmaSumDistrib _ _)

@[simp] theorem activePositionSplit_pair_layer (s : ActivePairPosition) :
    (activePositionSplit.symm (Sum.inl s)).1 = s.1 := rfl

@[simp] theorem activePositionSplit_pair_number (s : ActivePairPosition) :
    (activePositionSplit.symm (Sum.inl s)).2.val = s.2.val := rfl

@[simp] theorem activePositionSplit_rest_layer (s : ActiveRestPosition) :
    (activePositionSplit.symm (Sum.inr s)).1 = s.1 := rfl

@[simp] theorem activePositionSplit_rest_number (s : ActiveRestPosition) :
    (activePositionSplit.symm (Sum.inr s)).2.val = 2 + s.2.val := rfl

theorem activeWord_pair (D : BinnedData (breadthBudget 1)) (s : ActivePairPosition) :
    activeWord D (activePositionSplit.symm (Sum.inl s)) =
      (activeLayer s.1, D.label (activeLayer s.1), s.2.val) := by
  unfold activeWord
  rw [activeToken_small D _ (by
    rw [activePositionSplit_pair_number]
    exact s.2.isLt.trans (by omega))]
  rfl

end GenLimit.HallucinationRates
