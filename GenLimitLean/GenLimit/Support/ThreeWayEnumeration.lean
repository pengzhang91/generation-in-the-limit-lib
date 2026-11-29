import GenLimit.Support.Asymptotics.PrescribedDensity
import Mathlib.Logic.Equiv.Sum

/-! # Enumerating three disjoint infinite subsets of the naturals -/

namespace GenLimit.Support.ThreeWayEnumeration

open scoped Classical

abbrev Index := ℕ ⊕ (ℕ ⊕ ℕ)

noncomputable def enumerate (A B C : Set ℕ) : Index → ℕ
  | .inl n => Nat.nth (· ∈ A) n
  | .inr (.inl n) => Nat.nth (· ∈ B) n
  | .inr (.inr n) => Nat.nth (· ∈ C) n

theorem enumerate_injective (A B C : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hC : C.Infinite) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Function.Injective (enumerate A B C) := by
  have hAA := Nat.nth_injective hA
  have hBB := Nat.nth_injective hB
  have hCC := Nat.nth_injective hC
  have hmA := Nat.nth_mem_of_infinite hA
  have hmB := Nat.nth_mem_of_infinite hB
  have hmC := Nat.nth_mem_of_infinite hC
  have hnAB : ∀ a b, Nat.nth (· ∈ A) a ≠ Nat.nth (· ∈ B) b := by
    intro a b heq
    exact Set.disjoint_left.mp hAB (hmA a) (heq.symm ▸ hmB b)
  have hnAC : ∀ a b, Nat.nth (· ∈ A) a ≠ Nat.nth (· ∈ C) b := by
    intro a b heq
    exact Set.disjoint_left.mp hAC (hmA a) (heq.symm ▸ hmC b)
  have hnBC : ∀ a b, Nat.nth (· ∈ B) a ≠ Nat.nth (· ∈ C) b := by
    intro a b heq
    exact Set.disjoint_left.mp hBC (hmB a) (heq.symm ▸ hmC b)
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (hAA hab)
  · rcases b with b | b
    · exact False.elim (hnAB a b hab)
    · exact False.elim (hnAC a b hab)
  · rcases a with a | a
    · exact False.elim (hnAB b a hab.symm)
    · exact False.elim (hnAC b a hab.symm)
  · rcases a with a | a <;> rcases b with b | b
    · exact congrArg (Sum.inr ∘ Sum.inl) (hBB hab)
    · exact False.elim (hnBC a b hab)
    · exact False.elim (hnBC b a hab.symm)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hCC hab)

theorem enumerate_surjective (A B C : Set ℕ) (hcover : A ∪ B ∪ C = Set.univ) :
    Function.Surjective (enumerate A B C) := by
  intro n
  have hn : n ∈ A ∪ B ∪ C := hcover.symm ▸ Set.mem_univ n
  rcases hn with (ha | hb) | hc
  · exact ⟨.inl (Nat.count (· ∈ A) n), Nat.nth_count ha⟩
  · exact ⟨.inr (.inl (Nat.count (· ∈ B) n)), Nat.nth_count hb⟩
  · exact ⟨.inr (.inr (Nat.count (· ∈ C) n)), Nat.nth_count hc⟩

noncomputable def equiv (A B C : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (hC : C.Infinite) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcover : A ∪ B ∪ C = Set.univ) : Index ≃ ℕ :=
  Equiv.ofBijective (enumerate A B C)
    ⟨enumerate_injective A B C hA hB hC hAB hAC hBC, enumerate_surjective A B C hcover⟩

noncomputable def prescribed (θ : ℝ) : Index ≃ ℕ :=
  equiv (PrescribedDensity.densePart θ) PrescribedDensity.sparsePart
    (PrescribedDensity.otherPart θ) (PrescribedDensity.densePart_infinite θ)
    PrescribedDensity.sparsePart_infinite (PrescribedDensity.otherPart_infinite θ)
    (PrescribedDensity.dense_sparse_disjoint θ)
    (by rw [Set.disjoint_left]; intro n ha hc; exact hc (Or.inl ha))
    (by rw [Set.disjoint_left]; intro n hb hc; exact hc (Or.inr hb))
    (by exact Set.union_compl_self _)

@[simp] theorem prescribed_inl (θ : ℝ) (n : ℕ) :
    prescribed θ (.inl n) = Nat.nth (· ∈ PrescribedDensity.densePart θ) n := rfl

@[simp] theorem prescribed_inr_inl (θ : ℝ) (n : ℕ) :
    prescribed θ (.inr (.inl n)) = Nat.nth (· ∈ PrescribedDensity.sparsePart) n := rfl

@[simp] theorem prescribed_inr_inr (θ : ℝ) (n : ℕ) :
    prescribed θ (.inr (.inr n)) = Nat.nth (· ∈ PrescribedDensity.otherPart θ) n := rfl

end GenLimit.Support.ThreeWayEnumeration
