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
# Automata for patterns with wildcards

A pattern is a list `P : List (Option α)`: position `i` matches every symbol
if `P[i] = none` and only `a` if `P[i] = some a`. `patternDFA P` accepts
exactly the strings of length `|P|` that match `P` position by position, with
`|P| + 2` states (the counts `0, …, |P|` of matched positions and a dead
state). `forall₂_pattern_code` reads the pattern `c ++ ?^ℓ` (a fixed word
followed by `ℓ` wildcards).
-/

namespace GenLimit.Support.PatternDFA

universe u

variable {α : Type u} [DecidableEq α]

/-- One pattern position: `none` matches every symbol, `some a` matches `a`. -/
def PatOK (o : Option α) (a : α) : Prop := o = none ∨ o = some a

/-- A DFA for the strings that follow the pattern `P` position by position:
states `0, …, |P|` count the matched positions and `|P| + 1` is dead. -/
def patternDFA (P : List (Option α)) : DFA α (Fin (P.length + 2)) where
  step q a :=
    if P[q.val]? = some none ∨ P[q.val]? = some (some a) then
      ⟨min (q.val + 1) (P.length + 1), by omega⟩
    else ⟨P.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {q | q.val = P.length}

theorem patternDFA_dead (P : List (Option α)) (w : List α) :
    (patternDFA P).evalFrom ⟨P.length + 1, by omega⟩ w = ⟨P.length + 1, by omega⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (patternDFA P).evalFrom ((patternDFA P).step _ a) w = _
    have : (patternDFA P).step ⟨P.length + 1, by omega⟩ a = ⟨P.length + 1, by omega⟩ := by
      dsimp only [patternDFA]
      split_ifs
      · exact Fin.ext (by show min (P.length + 1 + 1) (P.length + 1) = P.length + 1; omega)
      · rfl
    rw [this, ih]

theorem patternDFA_evalFrom (P : List (Option α)) (w : List α) (i : ℕ) (hi : i < P.length + 2) :
    (patternDFA P).evalFrom ⟨i, hi⟩ w ∈ (patternDFA P).accept ↔
      i ≤ P.length ∧ List.Forall₂ PatOK (P.drop i) w := by
  induction w generalizing i with
  | nil =>
    show i = P.length ↔ _
    rw [List.forall₂_nil_right_iff, List.drop_eq_nil_iff]
    omega
  | cons a w ih =>
    change (patternDFA P).evalFrom ((patternDFA P).step ⟨i, hi⟩ a) w ∈ _ ↔ _
    by_cases hlt : i < P.length
    · rw [List.drop_eq_getElem_cons hlt, List.forall₂_cons]
      have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hlt
      by_cases hok : PatOK P[i] a
      · have hstep : (patternDFA P).step ⟨i, hi⟩ a = ⟨i + 1, by omega⟩ := by
          dsimp only [patternDFA]
          rw [if_pos]
          · exact Fin.ext (by show min (i + 1) (P.length + 1) = i + 1; omega)
          · rw [hget]
            rcases hok with h | h
            · left; rw [h]
            · right; rw [h]
        rw [hstep, ih]
        constructor
        · rintro ⟨-, h⟩
          exact ⟨by omega, hok, h⟩
        · rintro ⟨-, -, h⟩
          exact ⟨by omega, h⟩
      · have hstep : (patternDFA P).step ⟨i, hi⟩ a = ⟨P.length + 1, by omega⟩ := by
          dsimp only [patternDFA]
          rw [if_neg]
          rw [hget]
          intro h
          apply hok
          rcases h with h | h
          · exact Or.inl (Option.some.inj h)
          · exact Or.inr (Option.some.inj h)
        rw [hstep, patternDFA_dead]
        constructor
        · intro h
          have h' : P.length + 1 = P.length := h
          omega
        · rintro ⟨-, h, -⟩
          exact absurd h hok
    · have hstep : (patternDFA P).step ⟨i, hi⟩ a = ⟨P.length + 1, by omega⟩ := by
        dsimp only [patternDFA]
        have hnone : P[i]? = none := List.getElem?_eq_none (by omega)
        rw [if_neg (by rw [hnone]; simp)]
      rw [hstep, patternDFA_dead, List.drop_eq_nil_of_le (by omega)]
      constructor
      · intro h
        have h' : P.length + 1 = P.length := h
        omega
      · rintro ⟨-, h⟩
        cases h

omit [DecidableEq α] in
/-- `ℓ` wildcards match exactly the strings of length `ℓ`. -/
theorem forall₂_pattern_replicate (ℓ : ℕ) (x : List α) :
    List.Forall₂ PatOK (List.replicate ℓ (none : Option α)) x ↔ x.length = ℓ := by
  induction ℓ generalizing x with
  | zero =>
    rw [List.replicate_zero, List.forall₂_nil_left_iff, List.length_eq_zero_iff]
  | succ ℓ ih =>
    cases x with
    | nil => simp
    | cons b x =>
      rw [List.replicate_succ, List.forall₂_cons, ih]
      simp [PatOK]

omit [DecidableEq α] in
/-- The pattern `c` followed by `ℓ` wildcards matches exactly the strings
`c ++ u` with `|u| = ℓ`. -/
theorem forall₂_pattern_code (c : List α) (ℓ : ℕ) (x : List α) :
    List.Forall₂ PatOK (c.map some ++ List.replicate ℓ none) x ↔
      ∃ u : List α, u.length = ℓ ∧ x = c ++ u := by
  induction c generalizing x with
  | nil =>
    rw [List.map_nil, List.nil_append, forall₂_pattern_replicate]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  | cons a c ih =>
    cases x with
    | nil =>
      simp
    | cons b x =>
      rw [List.map_cons, List.cons_append, List.forall₂_cons, ih]
      constructor
      · rintro ⟨h | h, u, hu, rfl⟩
        · cases h
        · refine ⟨u, hu, ?_⟩
          rw [← Option.some.inj h]
          rfl
      · rintro ⟨u, hu, h⟩
        rw [List.cons_append, List.cons.injEq] at h
        exact ⟨Or.inr (by rw [h.1]), u, hu, h.2⟩

end GenLimit.Support.PatternDFA
