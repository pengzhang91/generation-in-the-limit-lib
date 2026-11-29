import GenLimit.Support.Asymptotics.SparseSquares
import Mathlib.Logic.Equiv.Sum

/-! # Enumerating an infinite set and its infinite complement -/

namespace GenLimit.Support.TwoWayEnumeration

open scoped Classical

noncomputable def enumerate (A : Set ℕ) : ℕ ⊕ ℕ → ℕ :=
  Sum.elim (Nat.nth (· ∈ A)) (Nat.nth (· ∈ Aᶜ))

theorem enumerate_bijective (A : Set ℕ) (hA : A.Infinite) (hc : Aᶜ.Infinite) :
    Function.Bijective (enumerate A) := by
  constructor
  · intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Nat.nth_injective hA hxy)
    · have hx := Nat.nth_mem_of_infinite hA x
      have hy := Nat.nth_mem_of_infinite hc y
      change Nat.nth (· ∈ A) x = Nat.nth (· ∈ Aᶜ) y at hxy
      exact False.elim (hy (hxy ▸ hx))
    · have hx := Nat.nth_mem_of_infinite hc x
      have hy := Nat.nth_mem_of_infinite hA y
      change Nat.nth (· ∈ Aᶜ) x = Nat.nth (· ∈ A) y at hxy
      exact False.elim (hx (hxy.symm ▸ hy))
    · exact congrArg Sum.inr (Nat.nth_injective hc hxy)
  · intro n
    by_cases hn : n ∈ A
    · exact ⟨Sum.inl (Nat.count (· ∈ A) n), Nat.nth_count hn⟩
    · exact ⟨Sum.inr (Nat.count (· ∈ Aᶜ) n), Nat.nth_count hn⟩

noncomputable def equiv (A : Set ℕ) (hA : A.Infinite) (hc : Aᶜ.Infinite) : ℕ ⊕ ℕ ≃ ℕ :=
  Equiv.ofBijective (enumerate A) (enumerate_bijective A hA hc)

@[simp] theorem equiv_inl (A : Set ℕ) (hA : A.Infinite) (hc : Aᶜ.Infinite) (n : ℕ) :
    equiv A hA hc (.inl n) = Nat.nth (· ∈ A) n := rfl

@[simp] theorem equiv_inr (A : Set ℕ) (hA : A.Infinite) (hc : Aᶜ.Infinite) (n : ℕ) :
    equiv A hA hc (.inr n) = Nat.nth (· ∈ Aᶜ) n := rfl

theorem squares_infinite : {n | GenLimit.SparseSquares.IsSquare n}.Infinite := by
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => n * n) (by
    intro a b hab
    nlinarith)).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨n, rfl⟩

noncomputable def squareSparse : ℕ ⊕ ℕ ≃ ℕ :=
  equiv {n | GenLimit.SparseSquares.IsNonSquare n} GenLimit.SparseSquares.isNonSquare_infinite
    (by simpa only [Set.compl_setOf, GenLimit.SparseSquares.IsNonSquare, not_not] using squares_infinite)

@[simp] theorem squareSparse_inl (n : ℕ) :
    squareSparse (.inl n) = Nat.nth GenLimit.SparseSquares.IsNonSquare n := rfl

@[simp] theorem squareSparse_inr (n : ℕ) :
    squareSparse (.inr n) = Nat.nth GenLimit.SparseSquares.IsSquare n := by
  change Nat.nth (fun k => ¬GenLimit.SparseSquares.IsNonSquare k) n = _
  simp only [GenLimit.SparseSquares.IsNonSquare, not_not]

end GenLimit.Support.TwoWayEnumeration
