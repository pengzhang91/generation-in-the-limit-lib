import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.DFA
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short strings and an automaton for a set of them

* `Short σ n` is the type of strings of length at most `n`; it is finite over
  a finite alphabet.
* `extendShort` appends one symbol to the current string and gives up
  (`none`) once the string is longer than `n`; `foldl_extendShort` computes
  its fold.
* `shortSetDFA n S` accepts exactly the strings of the set `S` of short
  strings (`eval_shortSetDFA_mem_accept_iff`); its states are the
  `Option (Short σ n)` of `extendShort`.
-/

namespace GenLimit.Support.ShortStringDFA

universe u

variable {σ : Type u}

/-- Strings of length at most `n`, as a type. -/
abbrev Short (σ : Type u) (n : ℕ) := {x : List σ // x.length ≤ n}

instance instFiniteShort [Finite σ] (n : ℕ) : Finite (Short σ n) :=
  (List.finite_length_le σ n).to_subtype

/-- Extend the current string by one symbol, or give up once it is longer
than `n`. -/
def extendShort {n : ℕ} : Option (Short σ n) → σ → Option (Short σ n)
  | some x, a => if h : x.1.length + 1 ≤ n then some ⟨x.1 ++ [a], by simpa using h⟩ else none
  | none, _ => none

/-- The fold of `extendShort` keeps the string while it is short. -/
theorem foldl_extendShort {n : ℕ} (x : Short σ n) (w : List σ) :
    w.foldl extendShort (some x) =
      if h : x.1.length + w.length ≤ n then some ⟨x.1 ++ w, by simpa using h⟩ else none := by
  have hnone : ∀ w : List σ, w.foldl (extendShort (n := n)) none = none := by
    intro w
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction w generalizing x with
  | nil =>
    have hx := x.2
    rw [dif_pos (by simpa using hx)]
    simp
  | cons a w ih =>
    show w.foldl extendShort (extendShort (some x) a) = _
    by_cases h : x.1.length + 1 ≤ n
    · have he : extendShort (some x) a = some ⟨x.1 ++ [a], by simpa using h⟩ := by
        simp [extendShort, h]
      rw [he, ih]
      by_cases hc : x.1.length + (w.length + 1) ≤ n
      · rw [dif_pos (by simp; omega), dif_pos (by simp; omega)]
        simp
      · rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]
    · have he : extendShort (some x) a = none := by simp [extendShort, h]
      rw [he, hnone, dif_neg (by simp; omega)]

/-- The empty string as a short string. -/
def shortNil (n : ℕ) : Short σ n := ⟨[], Nat.zero_le _⟩

/-- The automaton for a set of short strings. -/
def shortSetDFA (n : ℕ) (S : Set (Short σ n)) : DFA σ (Option (Short σ n)) where
  step := extendShort
  start := some (shortNil n)
  accept := {q | ∃ x ∈ S, q = some x}

/-- `shortSetDFA n S` accepts exactly the strings of `S`. -/
theorem eval_shortSetDFA_mem_accept_iff (n : ℕ) (S : Set (Short σ n)) (w : List σ) :
    (shortSetDFA n S).eval w ∈ (shortSetDFA n S).accept ↔ w ∈ Subtype.val '' S := by
  change w.foldl extendShort (some (shortNil n)) ∈ {q | ∃ x ∈ S, q = some x} ↔ _
  rw [foldl_extendShort]
  simp only [shortNil, List.nil_append, List.length_nil, zero_add, Set.mem_setOf_eq,
    Set.mem_image]
  by_cases h : w.length ≤ n
  · rw [dif_pos h]
    constructor
    · rintro ⟨x, hx, hxe⟩
      refine ⟨x, hx, ?_⟩
      have := Option.some.inj hxe
      rw [← this]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  · rw [dif_neg h]
    constructor
    · rintro ⟨x, -, hxe⟩
      exact absurd hxe (by simp)
    · rintro ⟨x, -, rfl⟩
      exact absurd x.2 h

end GenLimit.Support.ShortStringDFA
