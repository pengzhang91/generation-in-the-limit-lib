import GenLimit.Support.Stabilization
import Mathlib.Data.Nat.Find

/-!
# The least index passing a test

`LeastPassing.leastPassing C h` is the least index `i` with `C h i`, or `0` if
no index passes. Along a sequence of histories, if an index `z` eventually
always passes and every smaller index eventually always fails, then the least
passing index is eventually `z` (`LeastPassing.eventually_leastPassing_eq`).
This is the convergence step of least-index learners such as Angluin's
tell-tale learner.
-/

namespace GenLimit.Support.LeastPassing

/-- The least index passing the test `C h`, or `0` if none passes. -/
noncomputable def leastPassing {H : Type} (C : H → ℕ → Prop) (h : H) : ℕ := by
  classical
  exact if hh : ∃ i, C h i then Nat.find hh else 0

/-- If the index `z` eventually always passes and every smaller index eventually
always fails, the least passing index is eventually `z`. -/
theorem eventually_leastPassing_eq {H : Type} {C : H → ℕ → Prop} (hist : ℕ → H) {z : ℕ}
    (hz : ∃ T, ∀ t, T ≤ t → C (hist t) z)
    (hlt : ∀ j, j < z → ∃ T, ∀ t, T ≤ t → ¬ C (hist t) j) :
    ∃ T, ∀ t, T ≤ t → leastPassing C (hist t) = z := by
  classical
  obtain ⟨T₁, h₁⟩ := hz
  obtain ⟨T₂, h₂⟩ := GenLimit.Support.eventually_forall_lt hlt
  refine ⟨max T₁ T₂, fun t ht => ?_⟩
  have hz' : C (hist t) z := h₁ t (le_of_max_le_left ht)
  have hex : ∃ i, C (hist t) i := ⟨z, hz'⟩
  unfold leastPassing
  rw [dif_pos hex]
  apply le_antisymm (Nat.find_min' hex hz')
  by_contra hcon
  push_neg at hcon
  exact h₂ t (le_of_max_le_right ht) _ hcon (Nat.find_spec hex)

end GenLimit.Support.LeastPassing
