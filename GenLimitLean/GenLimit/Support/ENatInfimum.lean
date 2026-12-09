import Mathlib.Data.ENat.Lattice

/-!
# Attained infima in `ℕ∞`

`ℕ∞` is well-ordered, so an indexed infimum is at most a natural number `m`
exactly when one of the values is. This is the form in which bounds on
teaching dimensions (infima over generators or witness assignments) are
unfolded into explicit witnesses.
-/

namespace GenLimit.Support

/-- An indexed infimum in `ℕ∞` is at most `m` iff some value is. -/
theorem iInf_le_coe_iff {ι : Sort*} (f : ι → ℕ∞) (m : ℕ) :
    (⨅ i, f i) ≤ m ↔ ∃ i, f i ≤ m := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have h1 : ((m : ℕ∞) + 1) ≤ ⨅ i, f i :=
      le_iInf fun i => (ENat.add_one_le_iff (ENat.coe_ne_top m)).mpr (hne i)
    have h2 : (m : ℕ∞) < (m : ℕ∞) + 1 :=
      (ENat.lt_add_one_iff (ENat.coe_ne_top m)).mpr le_rfl
    exact absurd (h1.trans h) (not_le.mpr h2)
  · rintro ⟨i, hi⟩
    exact (iInf_le f i).trans hi

/-- A value of `ℕ∞` is `⊤` iff it is above every natural number. -/
theorem enat_eq_top_iff_forall_not_le (x : ℕ∞) : x = ⊤ ↔ ∀ m : ℕ, ¬ x ≤ m := by
  constructor
  · rintro rfl m h
    exact absurd h (by simp)
  · intro h
    by_contra hx
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hx
    exact h m le_rfl

end GenLimit.Support
