import Mathlib.Data.List.Dedup

/-!
# Left deduplication of lists

`dedupLeft σ` keeps the first occurrence of every element of `σ`, in order.
On the prefixes of a presentation with repetitions it produces the prefixes
of the presentation's first-occurrence enumeration, which is how
repetition-free notions are transferred to presentations with repetitions.
-/

namespace GenLimit.Support

universe u

variable {X : Type u}

/-- Remove all but the first occurrence of every element. -/
noncomputable def dedupLeft (σ : List X) : List X := by
  classical
  exact σ.reverse.dedup.reverse

theorem dedupLeft_nodup (σ : List X) : (dedupLeft σ).Nodup := by
  classical
  unfold dedupLeft
  exact List.nodup_reverse.mpr (List.nodup_dedup _)

/-- Deduplication keeps exactly the elements of the list. -/
theorem mem_dedupLeft (σ : List X) (x : X) : x ∈ dedupLeft σ ↔ x ∈ σ := by
  classical
  unfold dedupLeft
  simp

theorem dedupLeft_eq_self {σ : List X} (hσ : σ.Nodup) : dedupLeft σ = σ := by
  classical
  unfold dedupLeft
  rw [List.dedup_eq_self.mpr (List.nodup_reverse.mpr hσ)]
  simp

end GenLimit.Support
