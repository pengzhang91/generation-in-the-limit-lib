import GenLimit.Paper38_HallucinationRates.BoxFallbackRate
import Mathlib.Logic.Equiv.Nat

/-! # Interleaving two families of finite boxes

Even boxes come from the first budget and odd boxes from the second. This
lets the adversary use one finite-box protocol while the positive generator
keeps its original component interface.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic Filter
open scoped Classical Topology

def mixedBoxBudget (Q F : BoxBudget) : BoxBudget where
  halfSize := fun i => Sum.elim Q.halfSize F.halfSize (Equiv.natSumNatEquivNat.symm i)
  positive := fun i => by
    cases Equiv.natSumNatEquivNat.symm i with
    | inl j => exact Q.positive j
    | inr j => exact F.positive j
  errors := fun i => Sum.elim Q.errors F.errors (Equiv.natSumNatEquivNat.symm i)
  errors_pos := fun i => by
    cases Equiv.natSumNatEquivNat.symm i with
    | inl j => exact Q.errors_pos j
    | inr j => exact F.errors_pos j
  errors_le := fun i => by
    cases Equiv.natSumNatEquivNat.symm i with
    | inl j => exact Q.errors_le j
    | inr j => exact F.errors_le j

@[simp] theorem mixedBox_halfSize_left (Q F : BoxBudget) (i : ℕ) :
    (mixedBoxBudget Q F).halfSize (2 * i) = Q.halfSize i := by
  change Sum.elim Q.halfSize F.halfSize
    (Equiv.natSumNatEquivNat.symm (Equiv.natSumNatEquivNat (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem mixedBox_halfSize_right (Q F : BoxBudget) (i : ℕ) :
    (mixedBoxBudget Q F).halfSize (2 * i + 1) = F.halfSize i := by
  change Sum.elim Q.halfSize F.halfSize
    (Equiv.natSumNatEquivNat.symm (Equiv.natSumNatEquivNat (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem mixedBox_errors_left (Q F : BoxBudget) (i : ℕ) :
    (mixedBoxBudget Q F).errors (2 * i) = Q.errors i := by
  change Sum.elim Q.errors F.errors
    (Equiv.natSumNatEquivNat.symm (Equiv.natSumNatEquivNat (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem mixedBox_errors_right (Q F : BoxBudget) (i : ℕ) :
    (mixedBoxBudget Q F).errors (2 * i + 1) = F.errors i := by
  change Sum.elim Q.errors F.errors
    (Equiv.natSumNatEquivNat.symm (Equiv.natSumNatEquivNat (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def mixedBoxWordEquiv (Q F : BoxBudget) :
    BoxWord Q ⊕ BoxWord F ≃ BoxWord (mixedBoxBudget Q F) :=
  (Equiv.sumSigmaDistrib (fun i => Fin (2 * Sum.elim Q.halfSize F.halfSize i))).symm.trans
    (Equiv.sigmaCongrLeft' Equiv.natSumNatEquivNat)

@[simp] theorem mixedBoxWordEquiv_left_layer (Q F : BoxBudget) (w : BoxWord Q) :
    (mixedBoxWordEquiv Q F (Sum.inl w)).1 = 2 * w.1 := rfl

@[simp] theorem mixedBoxWordEquiv_right_layer (Q F : BoxBudget) (w : BoxWord F) :
    (mixedBoxWordEquiv Q F (Sum.inr w)).1 = 2 * w.1 + 1 := rfl

/-- Eventual budget inequalities survive the interleaving. -/
theorem mixedBox_budget_tail (Q F : BoxBudget) (r : ℝ) (N M : ℕ)
    (hQ : ∀ i, N ≤ i → r * (Q.halfSize i + 1) ≤ (Q.errors i : ℝ))
    (hF : ∀ i, M ≤ i → r * (F.halfSize i + 1) ≤ (F.errors i : ℝ)) :
    ∀ i, 2 * max N M ≤ i →
      r * ((mixedBoxBudget Q F).halfSize i + 1) ≤ ((mixedBoxBudget Q F).errors i : ℝ) := by
  intro i hi
  obtain ⟨j, rfl⟩ := Equiv.natSumNatEquivNat.surjective i
  cases j with
  | inl j =>
    change 2 * max N M ≤ 2 * j at hi
    change r * ((mixedBoxBudget Q F).halfSize (2 * j) + 1) ≤
      ((mixedBoxBudget Q F).errors (2 * j) : ℝ)
    simpa only [mixedBox_halfSize_left, mixedBox_errors_left] using hQ j (by omega)
  | inr j =>
    change 2 * max N M ≤ 2 * j + 1 at hi
    change r * ((mixedBoxBudget Q F).halfSize (2 * j + 1) + 1) ≤
      ((mixedBoxBudget Q F).errors (2 * j + 1) : ℝ)
    simpa only [mixedBox_halfSize_right, mixedBox_errors_right] using hF j (by omega)

/-- A whole half-subset box: every target includes exactly half its words. -/
def halfBoxBudget : BoxBudget where
  halfSize := slowBoxSize
  positive := fun _ => by simp [slowBoxSize]
  errors := slowBoxSize
  errors_pos := fun _ => by simp [slowBoxSize]
  errors_le := fun _ => le_rfl

theorem halfBox_budget_tail (r : ℝ) (hr : r < 1) :
    ∃ N, ∀ i, N ≤ i → r * (halfBoxBudget.halfSize i + 1) ≤ (halfBoxBudget.errors i : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (r / (1 - r))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (slowBoxSize_tendsto.eventually (eventually_ge_atTop M))
  refine ⟨N, ?_⟩
  intro i hi
  have hs : (M : ℝ) ≤ slowBoxSize i := by exact_mod_cast hN i hi
  have hd : 0 < 1 - r := sub_pos.mpr hr
  have hm := (div_lt_iff₀ hd).mp hM
  have hb := mul_le_mul_of_nonneg_left hs hd.le
  change r * (slowBoxSize i + 1 : ℝ) ≤ slowBoxSize i
  nlinarith

end GenLimit.HallucinationRates
