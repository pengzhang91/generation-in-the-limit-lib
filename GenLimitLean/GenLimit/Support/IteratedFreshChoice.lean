import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Finite.Basic

/-!
# Iterating a fresh-element choice

A set-driven element generator `g : Finset X → X` that, beyond a finite
lock `T`, always returns a fresh element of a language `L` produces an
infinite subset of `L` by iteration: `S₀ = S`, `S_{k+1} = S_k ∪ {g S_k}`.
This turns locking element generators (finite-witness characterization) and
threshold generators into set-valued generators.
-/

namespace GenLimit.Support

universe u

variable {X : Type u}

/-- The orbit `S₀ = supp σ`, `S_{k+1} = S_k ∪ {g S_k}` of a set-driven
element generator. -/
noncomputable def iterateSets [DecidableEq X] (g : Finset X → X) (S : Finset X) : ℕ → Finset X
  | 0 => S
  | k + 1 => insert (g (iterateSets g S k)) (iterateSets g S k)

/-- If `g` produces a fresh element of `L` on every finite set between a lock
`T` and `L`, the iterated outputs form an infinite subset of `L`. -/
theorem iterate_subset_infinite [DecidableEq X] {g : Finset X → X} {L : Set X}
    {T S : Finset X} (hg : ∀ S' : Finset X, T ⊆ S' → (↑S' : Set X) ⊆ L → g S' ∈ L ∧ g S' ∉ S')
    (hTS : T ⊆ S) (hSL : (↑S : Set X) ⊆ L) :
    {x | ∃ k, x = g (iterateSets g S k)} ⊆ L ∧
      {x | ∃ k, x = g (iterateSets g S k)}.Infinite := by
  have hinv : ∀ k, T ⊆ iterateSets g S k ∧ (↑(iterateSets g S k) : Set X) ⊆ L := by
    intro k
    induction k with
    | zero => exact ⟨hTS, hSL⟩
    | succ k ih =>
        obtain ⟨h1, h2⟩ := ih
        have hg := hg _ h1 h2
        refine ⟨h1.trans (Finset.subset_insert _ _), ?_⟩
        intro x hx
        have : x ∈ insert (g (iterateSets g S k)) (iterateSets g S k) := hx
        rcases Finset.mem_insert.mp this with rfl | h
        · exact hg.1
        · exact h2 h
  have hfresh : ∀ k, g (iterateSets g S k) ∈ L ∧ g (iterateSets g S k) ∉ iterateSets g S k :=
    fun k => hg _ (hinv k).1 (hinv k).2
  have hmono : ∀ k m, k ≤ m → iterateSets g S k ⊆ iterateSets g S m := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m _ ih => exact ih.trans (Finset.subset_insert _ _)
  have hrange : {x | ∃ k, x = g (iterateSets g S k)} = Set.range (fun k => g (iterateSets g S k)) := by
    ext x
    simp [eq_comm]
  rw [hrange]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (hfresh k).1
  · apply Set.infinite_range_of_injective
    have key : ∀ k m, k < m → g (iterateSets g S k) ≠ g (iterateSets g S m) := by
      intro k m hkm heq
      apply (hfresh m).2
      rw [← heq]
      exact hmono (k + 1) m hkm (Finset.mem_insert_self _ _)
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h hab
    · exact key b a h hab.symm

end GenLimit.Support
