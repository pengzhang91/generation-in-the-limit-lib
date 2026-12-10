import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Counting words

* `boundedWords a b`: the binary words with at most `a` letters `true` and
  at most `b` letters `false`; there are `C(a + b + 2, a + 1) - 1` of them
  (`boundedWords_card`).
* The permutations of `[0, …, n-1]` are the words over `Fin n` using every
  symbol once (`perm_finRange_iff`), and there are `n!` of them
  (`ncard_perm_finRange`).
* `2^m ≤ m!` for `m ≥ 4` (`two_pow_le_factorial`; P16 has a private copy).

Paper-independent; first used for P47 (Alexandra Butoi and Ryan Cotterell),
in Theorems 7, 10 (the count `C(2s, s) - 1`) and Theorems 6, 9 (permutations
of the alphabet).
-/

namespace GenLimit.Support

/-- The binary words with at most `a` letters `true` and at most `b` letters
`false`, built by the first letter. -/
def boundedWords (a b : ℕ) : Finset (List Bool) :=
  insert [] ((if 0 < a then (boundedWords (a - 1) b).map ⟨List.cons true, List.cons_injective⟩
      else ∅) ∪
    (if 0 < b then (boundedWords a (b - 1)).map ⟨List.cons false, List.cons_injective⟩
      else ∅))
termination_by a + b

/-- Membership in `boundedWords a b`. -/
theorem mem_boundedWords (w : List Bool) : ∀ a b,
    w ∈ boundedWords a b ↔ w.count true ≤ a ∧ w.count false ≤ b := by
  induction w with
  | nil => intro a b; rw [boundedWords]; simp
  | cons c w ih =>
    intro a b
    rw [boundedWords]
    cases c with
    | true =>
      by_cases ha : 0 < a
      · simp only [ha, if_true, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, false_or]
        constructor
        · rintro (⟨v, hv, he⟩ | h)
          · obtain rfl := List.cons_injective he
            rw [ih] at hv
            simp only [List.count_cons_self]
            refine ⟨by omega, ?_⟩
            simpa using hv.2
          · split_ifs at h
            · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
              simp at he
            · simp at h
        · intro h
          left
          refine ⟨w, (ih _ _).mpr ⟨?_, ?_⟩, rfl⟩
          · simp only [List.count_cons_self] at h; omega
          · simpa using h.2
      · simp only [ha, if_false, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
          reduceCtorEq, false_or]
        constructor
        · intro h
          split_ifs at h
          · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
            simp at he
          · simp at h
        · intro h
          simp only [List.count_cons_self] at h
          omega
    | false =>
      by_cases hb : 0 < b
      · simp only [hb, if_true, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, false_or]
        constructor
        · rintro (h | ⟨v, hv, he⟩)
          · split_ifs at h
            · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
              simp at he
            · simp at h
          · obtain rfl := List.cons_injective he
            rw [ih] at hv
            simp only [List.count_cons_self]
            refine ⟨?_, by omega⟩
            simpa using hv.1
        · intro h
          right
          refine ⟨w, (ih _ _).mpr ⟨?_, ?_⟩, rfl⟩
          · simpa using h.1
          · simp only [List.count_cons_self] at h; omega
      · simp only [hb, if_false, Finset.mem_insert, Finset.mem_union, Finset.notMem_empty,
          reduceCtorEq, false_or, or_false]
        constructor
        · intro h
          split_ifs at h
          · obtain ⟨v, -, he⟩ := Finset.mem_map.mp h
            simp at he
          · simp at h
        · intro h
          simp only [List.count_cons_self] at h
          omega

/-- There are `C(a + b + 2, a + 1) - 1` such words. -/
theorem boundedWords_card : ∀ n a b, a + b = n →
    (boundedWords a b).card + 1 = Nat.choose (a + b + 2) (a + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    rw [boundedWords]
    have hnot : ([] : List Bool) ∉
        ((if 0 < a then (boundedWords (a - 1) b).map ⟨List.cons true, List.cons_injective⟩
            else ∅) ∪
          (if 0 < b then (boundedWords a (b - 1)).map ⟨List.cons false, List.cons_injective⟩
            else ∅)) := by
      intro h
      rw [Finset.mem_union] at h
      rcases h with h | h <;> split_ifs at h <;> simp at h
    have hdisj : Disjoint
        (if 0 < a then (boundedWords (a - 1) b).map ⟨List.cons true, List.cons_injective⟩
          else ∅)
        (if 0 < b then (boundedWords a (b - 1)).map ⟨List.cons false, List.cons_injective⟩
          else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      split_ifs at hx hy <;> simp at hx hy
      obtain ⟨v, -, rfl⟩ := hx
      obtain ⟨u, -, hu⟩ := hy
      simp at hu
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj]
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · simp only [lt_irrefl, if_false, hb, if_true, Finset.card_empty, Finset.card_map, zero_add]
      have := ih (0 + (b - 1)) (by omega) 0 (b - 1) rfl
      have e : 0 + (b - 1) + 2 = b + 1 := by omega
      rw [e] at this
      simp only [Nat.choose_one_right, zero_add] at this ⊢
      omega
    · simp only [lt_irrefl, if_false, ha, if_true, Finset.card_empty, Finset.card_map]
      have := ih (a - 1 + 0) (by omega) (a - 1) 0 rfl
      have e : a - 1 + 0 + 2 = a + 1 := by omega
      have e' : a - 1 + 1 = a := by omega
      rw [e, e', Nat.choose_succ_self_right] at this
      have g : Nat.choose (a + 0 + 2) (a + 1) = a + 2 := by
        rw [show a + 0 + 2 = (a + 1) + 1 by omega, Nat.choose_succ_self_right]
      rw [g]
      omega
    · simp only [ha, hb, if_true, Finset.card_map]
      have h1 := ih (a - 1 + b) (by omega) (a - 1) b rfl
      have h2 := ih (a + (b - 1)) (by omega) a (b - 1) rfl
      have e1 : a - 1 + b + 2 = a + b + 1 := by omega
      have e2 : a - 1 + 1 = a := by omega
      have e3 : a + (b - 1) + 2 = a + b + 1 := by omega
      rw [e1, e2] at h1
      rw [e3] at h2
      have hp : Nat.choose (a + b + 2) (a + 1) =
          Nat.choose (a + b + 1) a + Nat.choose (a + b + 1) (a + 1) := by
        rw [show a + b + 2 = (a + b + 1) + 1 by omega, Nat.choose_succ_succ]
      omega

section Permutations

variable {n : ℕ}

/-- The permutations of `[0, …, n-1]` are the words over `Fin n` using every
symbol exactly once. -/
theorem perm_finRange_iff (w : List (Fin n)) :
    w.Perm (List.finRange n) ↔ ∀ j, w.count j = 1 := by
  rw [List.perm_iff_count]
  refine forall_congr' fun j => ?_
  rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j)]

/-- There are `n!` permutations of `[0, …, n-1]`. -/
theorem ncard_perm_finRange (n : ℕ) :
    {w : List (Fin n) | w.Perm (List.finRange n)}.ncard = n.factorial := by
  have : {w : List (Fin n) | w.Perm (List.finRange n)} =
      ↑((List.finRange n).permutations.toFinset) := by
    ext w
    simp [List.mem_permutations]
  rw [this, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)),
    List.length_permutations, List.length_finRange]

end Permutations

/-- `2^m ≤ m!` for `m ≥ 4`. -/
theorem two_pow_le_factorial {m : ℕ} (hm : 4 ≤ m) : 2 ^ m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm (m + 1)]
    exact Nat.mul_le_mul ih (by omega)

end GenLimit.Support
