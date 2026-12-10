import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic

/-!
# Distinct representatives of a sequence of infinite sets

A sequence `F 0, F 1, …` of infinite sets has an injective choice function
`s` with `s i ∈ F i` (`exists_injective_mem_of_infinite`). The point `s n` is
chosen in `F n` outside the finite set of the earlier choices.

Paper-independent; first used for P48 (Debmalya Panigrahi, Fan Wei and Ian
Zhang), where `s i` is the signal string of the `i`-th language in
Theorem C.2.
-/

namespace GenLimit.Support

universe u

variable {α : Type u}

/-- A sequence of infinite sets has an injective choice function. -/
theorem exists_injective_mem_of_infinite (F : ℕ → Set α) (hF : ∀ i, (F i).Infinite) :
    ∃ s : ℕ → α, Function.Injective s ∧ ∀ i, s i ∈ F i := by
  classical
  let pick : ℕ → Finset α → α := fun n S => ((hF n).diff S.finite_toSet).nonempty.some
  have hpick : ∀ n S, pick n S ∈ F n ∧ pick n S ∉ S := fun n S =>
    ((hF n).diff S.finite_toSet).nonempty.some_mem
  let S : ℕ → Finset α := fun n =>
    Nat.rec (motive := fun _ => Finset α) ∅ (fun n S => insert (pick n S) S) n
  have hS : ∀ m n, m < n → pick m (S m) ∈ S n := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      show pick m (S m) ∈ insert (pick n (S n)) (S n)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
      · exact Finset.mem_insert_of_mem (ih h)
      · exact Finset.mem_insert_self _ _
  refine ⟨fun n => pick n (S n), fun a b hab => ?_, fun n => (hpick n (S n)).1⟩
  have hab' : pick a (S a) = pick b (S b) := hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hpick b (S b)).2 (hab' ▸ hS a b h)
  · exact (hpick a (S a)).2 (hab'.symm ▸ hS b a h)

end GenLimit.Support
