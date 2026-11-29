import GenLimit.Support.SumHistories
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Count

/-! # Local component counts along a stream in a disjoint union -/

namespace GenLimit.Support

open scoped Classical

/-- Count a property of left-component values without changing the stream's clock. -/
theorem leftHistory_ofFn_filter_length (f : ℕ → α ⊕ β) (p : α → Prop)
    [DecidablePred p] (n : ℕ) :
    ((leftHistory (List.ofFn (fun i : Fin n => f i))).filter (fun a => p a)).length =
      Nat.count (fun t => ∃ a, f t = Sum.inl a ∧ p a) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, leftHistory_append, List.filter_append,
      List.length_append, Nat.count_succ]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    cases f n with
    | inl a => by_cases ha : p a <;> simp [ha]
    | inr b => simp

theorem left_right_history_length (h : List (α ⊕ β)) :
    (leftHistory h).length + (rightHistory h).length = h.length := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    cases a <;> simpa [leftHistory, rightHistory, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg Nat.succ ih

theorem leftHistory_ofFn_length (f : ℕ → α ⊕ β) (n : ℕ) :
    (leftHistory (List.ofFn (fun i : Fin n => f i))).length = Nat.count (fun t => (f t).isLeft) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, leftHistory_append, List.length_append, Nat.count_succ]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    cases f n <;> simp

theorem rightHistory_ofFn_length (f : ℕ → α ⊕ β) (n : ℕ) :
    (rightHistory (List.ofFn (fun i : Fin n => f i))).length = Nat.count (fun t => (f t).isRight) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, rightHistory_append, List.length_append, Nat.count_succ]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    cases f n <;> simp

end GenLimit.Support
