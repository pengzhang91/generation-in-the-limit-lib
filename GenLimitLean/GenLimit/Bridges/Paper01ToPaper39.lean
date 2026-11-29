import GenLimit.Paper01_LanguageGeneration.Critical
import GenLimit.Paper39_DenseGeneration.Critical
import Mathlib.Data.Set.Finite.Basic

/-!
# #01 to #39: criticality comparison

This comparison imports both paper-specific notions.  Neither paper's core
development depends on the bridge.
-/

namespace GenLimit

/-- The stronger #01 notion of criticality implies #39 recursive criticality. -/
theorem critical_recursiveCritical
    {C : LanguageFamily} {stream : ℕ → ℕ} {t n : ℕ}
    (h : Critical C stream t n) : RecursiveCritical C stream t n := by
  cases n with
  | zero => simpa [RecursiveCritical] using h.1
  | succ n =>
      rw [RecursiveCritical]
      refine ⟨h.1, ?_⟩
      intro j hj hjcrit
      exact h.2 j (Nat.le_trans hj (Nat.le_succ n))
        (recursiveCritical_consistent hjcrit)

namespace CriticalityContrast

/-- Three cofinite languages witnessing the distinction in P39 Remark 3.7.
Indices above two repeat the third language. -/
def family (i : ℕ) : Language :=
  if i = 0 then {x | x ≠ 0}
  else if i = 1 then {x | x ≠ 1}
  else {x | x ≠ 0 ∧ x ≠ 2}

def stream : ℕ → ℕ := fun _ => 1

theorem family_infinite (i : ℕ) : (family i).Infinite := by
  apply (Set.infinite_range_of_injective
    (show Function.Injective (fun n : ℕ => n + 3) by
      intro a b h; exact Nat.add_right_cancel h)).mono
  rintro x ⟨n, rfl⟩
  simp only [family]
  split_ifs <;> simp

theorem consistent_zero (t : ℕ) : Consistent family stream t 0 := by
  intro x hx
  obtain ⟨s, _, rfl⟩ := mem_sample_iff.mp hx
  simp [family, stream]

theorem consistent_two (t : ℕ) : Consistent family stream t 2 := by
  intro x hx
  obtain ⟨s, _, rfl⟩ := mem_sample_iff.mp hx
  simp [family, stream]

theorem not_consistent_one : ¬ Consistent family stream 1 1 := by
  intro hc
  have := hc (value_mem_sample (stream := stream) (s := 0) (by omega : 0 < 1))
  simp [family, stream] at this

theorem not_critical_one (t : ℕ) : ¬ Critical family stream t 1 := by
  intro hc
  have := hc.2 0 (by omega) (consistent_zero t)
    (show 0 ∈ family 1 by simp [family])
  simp [family] at this

theorem not_critical_two_initial : ¬ Critical family stream 0 2 := by
  intro hc
  have hcon : Consistent family stream 0 1 := by simp [Consistent, sample]
  have := hc.2 1 (by omega) hcon (show 1 ∈ family 2 by simp [family])
  simp [family] at this

theorem critical_two_after : Critical family stream 1 2 := by
  refine ⟨consistent_two 1, fun j hj hc x hx => ?_⟩
  have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjcases with rfl | rfl | rfl
  · simpa [family] using hx.1
  · exact False.elim (not_consistent_one hc)
  · exact hx

/-- Remark 3.7's KM contrast: with scope three, the KM focus moves from
index zero to index two when the consistent noncritical index one is
falsified. The previous focus remains consistent. -/
theorem remark_3_7 :
    (∀ i, (family i).Infinite) ∧
    Critical family stream 0 0 ∧
    (∀ j, j < 3 → Critical family stream 0 j → j ≤ 0) ∧
    Consistent family stream 0 1 ∧ ¬ Critical family stream 0 1 ∧
    ¬ Consistent family stream 1 1 ∧ Consistent family stream 1 0 ∧
    Critical family stream 1 2 ∧
    (∀ j, j < 3 → Critical family stream 1 j → j ≤ 2) := by
  refine ⟨family_infinite, ⟨consistent_zero 0, ?_⟩, ?_, ?_,
    not_critical_one 0, not_consistent_one, consistent_zero 1,
    critical_two_after, by omega⟩
  · intro j hj _
    have : j = 0 := by omega
    subst j
    exact Set.Subset.rfl
  · intro j hj hc
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl
    · omega
    · exact False.elim (not_critical_one 0 hc)
    · exact False.elim (not_critical_two_initial hc)
  · simp [Consistent, sample]

end CriticalityContrast

end GenLimit
