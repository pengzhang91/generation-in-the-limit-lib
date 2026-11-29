import GenLimit.Paper38_HallucinationRates.BoxUpperBound
import GenLimit.Support.SumHistories

/-! # Combining safe suggestions with a nonrepeating box generator

Every input in the box component triggers a box prediction. An input in the
other component may produce a fresh safe suggestion; otherwise it triggers
an extra box prediction. The generator still uses only its input history.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Support GenLimit.Generic

structure FreshSuggestion (α : Type*) where
  choose : α → List α → List α → Option α
  fresh : ∀ a h z w, choose a h z = some w → w ∉ h ∧ w ∉ z

def SuggestionCorrect {α : Type*} (R : FreshSuggestion α) (C : LanguageClass α) : Prop :=
  ∀ K ∈ C, ∀ a ∈ K, ∀ h z w, R.choose a h z = some w → w ∈ K

noncomputable def boxFallbackOutput (Q : BoxBudget) (R : FreshSuggestion α)
    (h z : List (BoxWord Q ⊕ α)) : BoxWord Q ⊕ α :=
  match h.getLast? with
  | some (.inr a) =>
    match R.choose a (rightHistory h) (rightHistory z) with
    | some w => .inr w
    | none => .inl ((boxPolicy Q).choose (leftHistory h) (leftHistory z))
  | _ => .inl ((boxPolicy Q).choose (leftHistory h) (leftHistory z))

noncomputable def boxFallbackPolicy (Q : BoxBudget) (R : FreshSuggestion α) :
    NonrepeatingPolicy (BoxWord Q ⊕ α) where
  choose := boxFallbackOutput Q R
  fresh := by
    intro h z
    have hf : Sum.inl ((boxPolicy Q).choose (leftHistory h) (leftHistory z)) ∉ h ∧
        Sum.inl ((boxPolicy Q).choose (leftHistory h) (leftHistory z)) ∉ z := by
      simpa only [mem_leftHistory] using (boxPolicy Q).fresh (leftHistory h) (leftHistory z)
    cases heq : h.getLast? with
    | none => simpa only [boxFallbackOutput, heq] using hf
    | some a =>
      cases a with
      | inl a => simpa only [boxFallbackOutput, heq] using hf
      | inr a =>
        cases hs : R.choose a (rightHistory h) (rightHistory z) with
        | none => simpa only [boxFallbackOutput, heq, hs] using hf
        | some w =>
          have hw := R.fresh a (rightHistory h) (rightHistory z) w hs
          simpa only [boxFallbackOutput, heq, hs, mem_rightHistory] using hw

@[simp] theorem boxFallbackPolicy_append_inl (Q : BoxBudget) (R : FreshSuggestion α)
    (h z : List (BoxWord Q ⊕ α)) (a : BoxWord Q) :
    (boxFallbackPolicy Q R).choose (h ++ [.inl a]) z =
      .inl ((boxPolicy Q).choose (leftHistory h ++ [a]) (leftHistory z)) := by
  simp [boxFallbackPolicy, boxFallbackOutput]

@[simp] theorem boxFallbackPolicy_append_inr (Q : BoxBudget) (R : FreshSuggestion α)
    (h z : List (BoxWord Q ⊕ α)) (a : α) :
    (boxFallbackPolicy Q R).choose (h ++ [.inr a]) z =
      match R.choose a (rightHistory h ++ [a]) (rightHistory z) with
      | some w => .inr w
      | none => .inl ((boxPolicy Q).choose (leftHistory h) (leftHistory z)) := by
  simp [boxFallbackPolicy, boxFallbackOutput]

theorem boxFallbackPolicy_invariant (Q : BoxBudget) (R : FreshSuggestion α)
    (h : List (BoxWord Q ⊕ α)) (n : ℕ) (hn : n ≤ h.length) :
    BoxRunInvariant Q (leftHistory (h.take n)) (leftHistory (policyOutputs (boxFallbackPolicy Q R) h n)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [policyOutputs, lastBox, boxListCount]
  | succ n ih =>
    have H := ih (by omega)
    have hn' : n < h.length := by omega
    rw [policyOutputs, List.take_succ_eq_append_getElem hn']
    cases ha : h[n] with
    | inl a =>
      simpa only [boxFallbackPolicy_append_inl, leftHistory_append, leftHistory_singleton_inl] using
        H.step Q _ _ a
    | inr a =>
      rw [boxFallbackPolicy_append_inr]
      cases hs : R.choose a (rightHistory (h.take n) ++ [a])
          (rightHistory (policyOutputs (boxFallbackPolicy Q R) h n)) with
      | none =>
        simpa only [leftHistory_append, leftHistory_singleton_inr, leftHistory_singleton_inl,
          List.append_nil] using H.idle Q _ _
      | some w =>
        simpa only [leftHistory_append, leftHistory_singleton_inr, List.append_nil] using H

end GenLimit.HallucinationRates
