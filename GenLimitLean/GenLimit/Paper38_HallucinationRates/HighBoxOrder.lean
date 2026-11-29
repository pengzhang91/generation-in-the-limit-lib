import GenLimit.Paper38_HallucinationRates.HighCorrectCount
import GenLimit.Support.TwoWayEnumeration
import GenLimit.Support.Asymptotics.FiniteBlockDensity
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A fixed order with high words outside the square positions

The order enumerates high words by box and token and puts low words at
square positions. It is independent of the generator and chosen target.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

abbrev HighIndex (Q : BoxBudget) := Σ i, Fin (2 * Q.errors i)
abbrev LowIndex (Q : BoxBudget) := Σ i, Fin (2 * (Q.halfSize i - Q.errors i))

def boxHighLowSplit (Q : BoxBudget) : BoxWord Q ≃ HighIndex Q ⊕ LowIndex Q :=
  (Equiv.sigmaCongrRight (fun i =>
    (finCongr (show 2 * Q.halfSize i = 2 * Q.errors i + 2 * (Q.halfSize i - Q.errors i) by
      have := Q.errors_le i
      omega)).trans finSumFinEquiv.symm)).trans (Equiv.sigmaSumDistrib _ _)

def highWord (Q : BoxBudget) (s : HighIndex Q) : BoxWord Q := (boxHighLowSplit Q).symm (.inl s)
def lowWord (Q : BoxBudget) (s : LowIndex Q) : BoxWord Q := (boxHighLowSplit Q).symm (.inr s)

@[simp] theorem highWord_layer (Q : BoxBudget) (s : HighIndex Q) : (highWord Q s).1 = s.1 := rfl
@[simp] theorem highWord_token (Q : BoxBudget) (s : HighIndex Q) : (highWord Q s).2.val = s.2.val := rfl
@[simp] theorem lowWord_layer (Q : BoxBudget) (s : LowIndex Q) : (lowWord Q s).1 = s.1 := rfl
@[simp] theorem lowWord_token (Q : BoxBudget) (s : LowIndex Q) :
    (lowWord Q s).2.val = 2 * Q.errors s.1 + s.2.val := rfl

theorem highWord_mem (Q : BoxBudget) (s : HighIndex Q) : highWord Q s ∈ highBox Q s.1 :=
  (mem_highBox Q _ _).mpr ⟨rfl, s.2.isLt⟩

theorem lowWord_mem (Q : BoxBudget) (s : LowIndex Q) : lowWord Q s ∈ lowBox Q s.1 := by
  apply (mem_lowBox Q _ _).mpr
  refine ⟨rfl, ?_⟩
  change ¬2 * Q.errors s.1 + s.2.val < 2 * Q.errors s.1
  omega

theorem highWord_injective (Q : BoxBudget) : Function.Injective (highWord Q) := by
  intro s t h
  exact Sum.inl.inj ((boxHighLowSplit Q).symm.injective h)

theorem lowWord_injective (Q : BoxBudget) : Function.Injective (lowWord Q) := by
  intro s t h
  exact Sum.inr.inj ((boxHighLowSplit Q).symm.injective h)

theorem highWord_surj (Q : BoxBudget) (i : ℕ) {w : BoxWord Q} (hw : w ∈ highBox Q i) :
    ∃ k : Fin (2 * Q.errors i), highWord Q ⟨i, k⟩ = w := by
  obtain ⟨hi, hh⟩ := (mem_highBox Q i w).mp hw
  rcases w with ⟨j, k⟩
  dsimp at hi
  subst j
  refine ⟨⟨k.val, hh⟩, ?_⟩
  apply Sigma.ext rfl
  apply heq_of_eq
  exact Fin.ext rfl

noncomputable def highIndexOrder (Q : BoxBudget) : HighIndex Q ≃ ℕ :=
  FiniteBlocks.equivNat (fun i => 2 * Q.errors i) (fun i => by
    change 0 < 2 * Q.errors i
    have := Q.errors_pos i
    omega)

noncomputable def lowIndexOrder (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1)) :
    LowIndex Q ≃ ℕ := FiniteBlocks.equivNatOfUnbounded _ hL

noncomputable def highBoxOrder (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1)) :
    BoxWord Q ≃ ℕ :=
  (boxHighLowSplit Q).trans ((Equiv.sumCongr (highIndexOrder Q) (lowIndexOrder Q hL)).trans
    TwoWayEnumeration.squareSparse)

@[simp] theorem highBoxOrder_highWord (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (s : HighIndex Q) : highBoxOrder Q hL (highWord Q s) =
      Nat.nth GenLimit.SparseSquares.IsNonSquare (highIndexOrder Q s) := by
  simp [highBoxOrder, highWord]

@[simp] theorem highBoxOrder_lowWord (Q : BoxBudget)
    (hL : ∀ n, ∃ i, n < FiniteBlocks.offset (fun j => 2 * (Q.halfSize j - Q.errors j)) (i + 1))
    (s : LowIndex Q) : highBoxOrder Q hL (lowWord Q s) =
      Nat.nth GenLimit.SparseSquares.IsSquare (lowIndexOrder Q hL s) := by
  simp [highBoxOrder, lowWord]

def highRanks (Q : BoxBudget) (K : Set (BoxWord Q)) : Set ℕ :=
  {r | highWord Q ((highIndexOrder Q).symm r) ∈ K}

theorem highRanks_blockCount (Q : BoxBudget) (K : Set (BoxWord Q)) (i : ℕ) :
    FiniteBlockDensity.blockCount (fun j => 2 * Q.errors j) (highRanks Q K) i =
      ((highBox Q i).filter (· ∈ K)).card := by
  rw [FiniteBlockDensity.blockCount, Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun k hk => highWord Q ⟨i, ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩⟩)
  · intro k hk
    obtain ⟨hkn, hkK⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨highWord_mem Q _, ?_⟩
    change highWord Q ((highIndexOrder Q).symm _) ∈ K at hkK
    have heq : FiniteBlocks.offset (fun j => 2 * Q.errors j) i + k =
        highIndexOrder Q ⟨i, ⟨k, Finset.mem_range.mp hkn⟩⟩ := rfl
    rwa [heq, Equiv.symm_apply_apply] at hkK
  · intro k hk l hl hkl
    have heq := highWord_injective Q hkl
    exact congrArg (fun s : HighIndex Q => s.2.val) heq
  · intro w hw
    obtain ⟨hwH, hwK⟩ := Finset.mem_filter.mp hw
    obtain ⟨k, rfl⟩ := highWord_surj Q i hwH
    refine ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, ?_⟩, rfl⟩
    change highWord Q ((highIndexOrder Q).symm (highIndexOrder Q ⟨i, k⟩)) ∈ K
    simpa only [Equiv.symm_apply_apply] using hwK

end GenLimit.HallucinationRates
