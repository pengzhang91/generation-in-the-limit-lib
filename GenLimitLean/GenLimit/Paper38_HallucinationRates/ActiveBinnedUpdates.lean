import GenLimit.Paper38_HallucinationRates.ActiveBinnedEnumeration

/-! # Updating choices before their input positions are reached -/

namespace GenLimit.HallucinationRates

open GenLimit.Support
open scoped Classical

def BinnedData.withLabel {P : BlockBudget} (D : BinnedData P) (i l : ℕ)
    (hl : l < labelLimit i) : BinnedData P where
  label := Function.update D.label i l
  label_lt := by
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hl
    · simpa only [Function.update_of_ne h] using D.label_lt j
  choice := D.choice
  choice_lt := D.choice_lt

def BinnedData.withChoice {P : BlockBudget} (D : BinnedData P) (i j c : ℕ)
    (hc : c < binSize i) : BinnedData P where
  label := D.label
  label_lt := D.label_lt
  choice := Function.update D.choice i (Function.update (D.choice i) j c)
  choice_lt := by
    intro k l hkl
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      by_cases hl : l = j
      · subst l
        simpa only [Function.update_self] using hc
      · simpa only [Function.update_of_ne hl] using D.choice_lt i l hkl
    · simpa only [Function.update_of_ne hk] using D.choice_lt k l hkl

theorem activeWord_withLabel_of_ne (D : BinnedData (breadthBudget 1)) (i l : ℕ)
    (hl : l < labelLimit (activeLayer i)) (v : ActivePosition) (hvi : v.1 ≠ i) :
    activeWord (D.withLabel (activeLayer i) l hl) v = activeWord D v := by
  unfold activeWord
  apply congrArg (Prod.mk (activeLayer v.1))
  refine Prod.ext ?_ ?_
  · exact Function.update_of_ne (fun h => hvi (activeLayer_injective h)) _ _
  · rfl

theorem activeWord_withChoice (D : BinnedData (breadthBudget 1)) (i j c : ℕ)
    (hc : c < binSize (activeLayer i)) (v : ActivePosition)
    (hv : v.1 ≠ i ∨ v.2.val < 3 ∨ v.2.val ≠ 3 + j) :
    activeWord (D.withChoice (activeLayer i) j c hc) v = activeWord D v := by
  unfold activeWord
  apply congrArg (Prod.mk (activeLayer v.1))
  apply congrArg (Prod.mk (D.label (activeLayer v.1)))
  change activeToken (D.withChoice (activeLayer i) j c hc) v = activeToken D v
  by_cases hs : v.2.val < 3
  · simp only [activeToken, if_pos hs]
  · simp only [activeToken, if_neg hs, BinnedData.optionalToken, BinnedData.withChoice]
    rcases hv with hi | hk | hk
    · rw [Function.update_of_ne (fun h => hi (activeLayer_injective h))]
    · exact False.elim (hs hk)
    · by_cases hi : v.1 = i
      · have hl : activeLayer v.1 = activeLayer i := congrArg activeLayer hi
        simp only [hl, Function.update_self, Function.update_of_ne (by omega : v.2.val - 3 ≠ j)]
      · rw [Function.update_of_ne (fun h => hi (activeLayer_injective h))]

theorem activePositionOrder_lt_iff (v w : ActivePosition) :
    activePositionOrder v < activePositionOrder w ↔
      v.1 < w.1 ∨ (v.1 = w.1 ∧ v.2.val < w.2.val) := by
  constructor
  · intro h
    rcases lt_trichotomy v.1 w.1 with hi | hi | hi
    · exact Or.inl hi
    · right
      refine ⟨hi, ?_⟩
      simp only [activePositionOrder_apply, hi] at h
      omega
    · have hh := FiniteBlocks.encode_lt_of_index_lt (fun i => activeLayer i + 1) w v hi
      exact False.elim ((not_lt_of_gt hh) h)
  · rintro (hi | ⟨hi, hk⟩)
    · exact FiniteBlocks.encode_lt_of_index_lt (fun i => activeLayer i + 1) v w hi
    · simp only [activePositionOrder_apply, hi]
      omega

theorem activeInput_withLabel_before (D : BinnedData (breadthBudget 1)) (i l : ℕ)
    (hl : l < labelLimit (activeLayer i)) (n : ℕ) (hn : n < activeBoundary i) :
    activeInput (D.withLabel (activeLayer i) l hl) n = activeInput D n := by
  apply activeWord_withLabel_of_ne
  let w : ActivePosition := ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩
  have hw : activePositionOrder w = activeBoundary i := by simp [w]
  have hlt : activePositionOrder (activePositionOrder.symm n) < activePositionOrder w := by
    simpa only [Equiv.apply_symm_apply, hw] using hn
  rcases (activePositionOrder_lt_iff _ _).mp hlt with hi | ⟨hi, hk⟩
  · exact ne_of_lt hi
  · change (activePositionOrder.symm n).2.val < 0 at hk
    omega

theorem activeInput_withChoice_before (D : BinnedData (breadthBudget 1)) (i j c : ℕ)
    (hc : c < binSize (activeLayer i)) (hj : 3 + j < activeLayer i + 1)
    (n : ℕ) (hn : n < activeBoundary i + (3 + j)) :
    activeInput (D.withChoice (activeLayer i) j c hc) n = activeInput D n := by
  apply activeWord_withChoice
  let w : ActivePosition := ⟨i, ⟨3 + j, hj⟩⟩
  have hw : activePositionOrder w = activeBoundary i + (3 + j) := rfl
  have hlt : activePositionOrder (activePositionOrder.symm n) < activePositionOrder w := by
    simpa only [Equiv.apply_symm_apply, hw] using hn
  rcases (activePositionOrder_lt_iff _ _).mp hlt with hi | ⟨hi, hk⟩
  · exact Or.inl (ne_of_lt hi)
  · exact Or.inr (Or.inr (ne_of_lt hk))

theorem activeInputHistory_congr (D E : BinnedData (breadthBudget 1)) (n : ℕ)
    (h : ∀ t, t < n → activeInput D t = activeInput E t) :
    activeInputHistory D n = activeInputHistory E n := by
  apply congrArg List.ofFn
  funext t
  exact h t t.isLt

end GenLimit.HallucinationRates
