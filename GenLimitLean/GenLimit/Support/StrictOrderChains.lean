import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.DFA
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chains and topological listings for strict orders

Paper-independent facts about a strict order `r` on a type `β`:

* a chain `l ++ [a]` of `r` whose entries `l` lie in a finset `S` has
  `|l| ≤ |S|` (`chain_length_le`);
* every finite family `raw : Fin (N + 1) → β` can be relisted in a
  topological order of `r`: some permutation `e` has `i < j` whenever
  `r (raw (e i)) (raw (e j))` (`exists_perm_topologicallySorted`). The
  permutation sorts the indices by the number of predecessors.
-/

namespace GenLimit.Support.StrictOrderChains

universe u

variable {β : Type u}

/-- A chain `l ++ [a]` through `S` for a strict order has `|l| ≤ |S|`. -/
theorem chain_length_le (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) (a : β)
    {l : List β} (hS : ∀ x ∈ l, x ∈ S) (hc : List.IsChain r (l ++ [a])) :
    l.length ≤ S.card := by
  classical
  have hp : List.Pairwise r l := (List.pairwise_append.mp (List.isChain_iff_pairwise.mp hc)).1
  have hnd : l.Nodup := by
    refine hp.imp ?_
    intro x y h e
    subst e
    exact irrefl x h
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun x hx => hS x (List.mem_toFinset.mp hx)

/-- Every finite family can be relisted in a topological order of a strict
order. -/
theorem exists_perm_topologicallySorted {N : ℕ} (r : β → β → Prop) [IsStrictOrder β r]
    (raw : Fin (N + 1) → β) :
    ∃ e : Equiv.Perm (Fin (N + 1)), ∀ i j, r ((raw ∘ e) i) ((raw ∘ e) j) → i < j := by
  classical
  let h : Fin (N + 1) → ℕ := fun i => (Finset.univ.filter fun j => r (raw j) (raw i)).card
  have hmono : ∀ i j, r (raw i) (raw j) → h i < h j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hij], by simp [irrefl (r := r) (raw i)]⟩
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact _root_.trans hl hij
  refine ⟨Tuple.sort h, fun a b hab => ?_⟩
  have h1 := hmono _ _ hab
  by_contra hba
  push_neg at hba
  have h2 := Tuple.monotone_sort h hba
  simp only [Function.comp] at h2
  omega

end GenLimit.Support.StrictOrderChains
