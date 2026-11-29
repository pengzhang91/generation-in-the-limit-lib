import GenLimit.Paper38_HallucinationRates.BinnedLanguages
import GenLimit.Support.ThreeWayEnumeration

/-! # Three kinds of target positions in the finite-bin class -/

namespace GenLimit.HallucinationRates

open GenLimit.Support
open scoped Classical

def pairSize (i : ℕ) : ℕ := if i = 0 then 0 else 2
def reservoirSize (P : BlockBudget) (i : ℕ) : ℕ := P.safeSize i - pairSize i
def optionalSize (P : BlockBudget) (i : ℕ) : ℕ := P.errors i - 1

abbrev BinnedSlot (P : BlockBudget) :=
  (Σ i, Fin (pairSize i)) ⊕ ((Σ i, Fin (reservoirSize P i)) ⊕ (Σ i, Fin (optionalSize P i)))

def BinnedSlot.layer {P : BlockBudget} : BinnedSlot P → ℕ
  | .inl s => s.1
  | .inr (.inl s) => s.1
  | .inr (.inr s) => s.1

def binnedWordSlot (P : BlockBudget) (hp : ∀ i, pairSize i ≤ P.safeSize i)
    (w : BlockWord) (hw : ValidBinnedWord P w) : BinnedSlot P :=
  if ht : w.2.2 < P.safeSize w.1 then
    if hh : w.2.2 < pairSize w.1 then .inl ⟨w.1, ⟨w.2.2, hh⟩⟩
    else .inr (.inl ⟨w.1, ⟨w.2.2 - pairSize w.1, by
      dsimp [reservoirSize]
      have := hp w.1
      omega⟩⟩)
  else .inr (.inr ⟨w.1, ⟨(w.2.2 - P.safeSize w.1) / binSize w.1, by
    dsimp [optionalSize]
    apply (Nat.div_lt_iff_lt_mul (binSize_pos w.1)).mpr
    have h := hw.2
    dsimp [tokenLimit] at h
    omega⟩⟩)

theorem binnedWordSlot_layer (P : BlockBudget) (hp : ∀ i, pairSize i ≤ P.safeSize i)
    (w : BlockWord) (hw : ValidBinnedWord P w) : (binnedWordSlot P hp w hw).layer = w.1 := by
  unfold binnedWordSlot
  split_ifs <;> rfl

def BinnedData.slotWord {P : BlockBudget} (D : BinnedData P) : BinnedSlot P → BlockWord
  | .inl s => (s.1, D.label s.1, s.2.val)
  | .inr (.inl s) => (s.1, D.label s.1, pairSize s.1 + s.2.val)
  | .inr (.inr s) => (s.1, D.label s.1, D.optionalToken s.1 s.2.val)

theorem BinnedData.slotWord_mem {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (s : BinnedSlot P) :
    D.slotWord s ∈ D.toBlockData.language := by
  rcases s with ⟨i, k⟩ | s
  · exact ⟨rfl, D.toBlockData.safe_subset i (Finset.mem_range.mpr (k.isLt.trans_le (hp i)))⟩
  · rcases s with ⟨i, k⟩ | ⟨i, k⟩
    · refine ⟨rfl, D.toBlockData.safe_subset i (Finset.mem_range.mpr ?_)⟩
      change pairSize i + k.val < P.safeSize i
      have := k.isLt
      have := hp i
      dsimp [reservoirSize] at *
      omega
    · exact ⟨rfl, (D.mem_tokens i _).mpr (Or.inr ⟨k, k.isLt, rfl⟩)⟩

theorem BinnedData.slotWord_valid {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (s : BinnedSlot P) :
    ValidBinnedWord P (D.slotWord s) := D.language_valid (D.slotWord_mem hp s)

theorem BinnedData.wordSlot_slotWord {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (s : BinnedSlot P) :
    binnedWordSlot P hp (D.slotWord s) (D.slotWord_valid hp s) = s := by
  rcases s with ⟨i, k⟩ | s
  · simp only [slotWord, binnedWordSlot, dif_pos (k.isLt.trans_le (hp i)), dif_pos k.isLt]
  · rcases s with ⟨i, k⟩ | ⟨i, k⟩
    · have hk : pairSize i + k.val < P.safeSize i := by
        have := k.isLt
        have := hp i
        dsimp [reservoirSize] at *
        omega
      simp only [slotWord, binnedWordSlot, dif_pos hk, dif_neg (show ¬pairSize i + k.val < pairSize i by omega),
        Nat.add_sub_cancel_left]
    · have hk : ¬D.optionalToken i k < P.safeSize i := Nat.not_lt.mpr (D.optionalToken_ge i k)
      simp only [slotWord, binnedWordSlot, dif_neg hk]
      congr 3
      exact Fin.ext (D.optionalToken_bin i k k.isLt)

theorem BinnedData.slotWord_wordSlot {P : BlockBudget} (D : BinnedData P)
    (hp : ∀ i, pairSize i ≤ P.safeSize i) (w : BlockWord) (hw : w ∈ D.toBlockData.language) :
    D.slotWord (binnedWordSlot P hp w (D.language_valid hw)) = w := by
  have hl : w.2.1 = D.label w.1 := hw.1
  unfold binnedWordSlot
  split_ifs with ht hh
  · exact Prod.ext rfl (Prod.ext hl.symm rfl)
  · refine Prod.ext (by rfl) (Prod.ext hl.symm ?_)
    change pairSize w.1 + (w.2.2 - pairSize w.1) = w.2.2
    omega
  · obtain ⟨j, hj, heq⟩ := ((D.mem_tokens w.1 w.2.2).mp hw.2).resolve_left ht
    refine Prod.ext (by rfl) (Prod.ext hl.symm ?_)
    change D.optionalToken w.1 ((w.2.2 - P.safeSize w.1) / binSize w.1) = w.2.2
    rw [← heq, D.optionalToken_bin _ _ hj]

theorem breadthBudget_pairSize (β : ℝ) (i : ℕ) : pairSize i ≤ (breadthBudget β).safeSize i := by
  by_cases hi : i = 0
  · simp [pairSize, hi]
  · simpa only [pairSize, if_neg hi] using breadthBudget_safe_pair β (by omega : 1 ≤ i)

theorem pairSize_offset (i : ℕ) : FiniteBlocks.offset pairSize i = 2 * (i - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [FiniteBlocks.offset_succ, ih]
    by_cases hi : i = 0
    · simp [hi, pairSize]
    · simp only [pairSize, if_neg hi]
      omega

noncomputable def binnedSlotOrder (β θ : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    BinnedSlot (breadthBudget β) ≃ ℕ := by
  let eh := FiniteBlocks.equivNatOfUnbounded pairSize
    (FiniteBlocks.unbounded_of_eventually_pos pairSize 1 (by
      intro i hi
      simp [pairSize, show i ≠ 0 by omega]))
  let er := FiniteBlocks.equivNatOfUnbounded (reservoirSize (breadthBudget β))
    (FiniteBlocks.unbounded_of_eventually_pos _ 2 (by
      intro i hi
      have := breadthBudget_safe_three β hi
      simp only [reservoirSize, pairSize, if_neg (show i ≠ 0 by omega)]
      omega))
  let N := Classical.choose (breadthBudget_eventually_two β hβ₀ hβ₁)
  have hN := Classical.choose_spec (breadthBudget_eventually_two β hβ₀ hβ₁)
  let ey := FiniteBlocks.equivNatOfUnbounded (optionalSize (breadthBudget β))
    (FiniteBlocks.unbounded_of_eventually_pos _ N (by
      intro i hi
      have := hN i hi
      dsimp [optionalSize]
      omega))
  exact (Equiv.sumCongr eh (Equiv.sumCongr er ey)).trans (ThreeWayEnumeration.prescribed θ)

@[simp] theorem binnedSlotOrder_pair (β θ : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (i : ℕ) (k : Fin (pairSize i)) :
    binnedSlotOrder β θ hβ₀ hβ₁ (.inl ⟨i, k⟩) =
      Nat.nth (· ∈ PrescribedDensity.densePart θ) (2 * (i - 1) + k.val) := by
  change Nat.nth (· ∈ PrescribedDensity.densePart θ)
    (FiniteBlocks.offset pairSize i + k.val) = _
  rw [pairSize_offset]

@[simp] theorem binnedSlotOrder_reservoir (β θ : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (s : Σ i, Fin (reservoirSize (breadthBudget β) i)) :
    binnedSlotOrder β θ hβ₀ hβ₁ (.inr (.inl s)) =
      Nat.nth (· ∈ PrescribedDensity.sparsePart) (FiniteBlocks.encode _ s) := rfl

@[simp] theorem binnedSlotOrder_optional (β θ : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (s : Σ i, Fin (optionalSize (breadthBudget β) i)) :
    binnedSlotOrder β θ hβ₀ hβ₁ (.inr (.inr s)) =
      Nat.nth (· ∈ PrescribedDensity.otherPart θ) (FiniteBlocks.encode _ s) := rfl

end GenLimit.HallucinationRates
