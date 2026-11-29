import GenLimit.Paper39_DenseGeneration.Patient.Machine
import GenLimit.Support.TurnTaking.Announcements

/-!
# The recursive-criticality KM recap in Section 3.1

The scope in round `t` has size `t + 1` (rounds and language indices are
zero-based). Unlike P01's original KM interface, this recap uses P39's
recursive critical chain and excludes both parties' earlier announcements.
When the current scope has no critical language, the totalized machine uses
language zero. This choice affects only finitely many on-model rounds.
-/

namespace GenLimit.DenseGeneration.Recap

open PatientMachine

/-- The recap's highest critical index for a prescribed scope schedule. -/
noncomputable def scheduledFocus (scope : ℕ → ℕ) (C : LanguageFamily)
    (stream : ℕ → ℕ) (t : ℕ) : ℕ :=
  highestCritical C stream (t + 1) (scope t) 0

noncomputable def scheduledUsed (scope : ℕ → ℕ) (O : OracleFamily) (stream : ℕ → ℕ) :
    ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 => insert
      (leastAvailable O.language O.infinite' stream (t + 1) (scheduledUsed scope O stream t)
        (scheduledFocus scope O.language stream t)) (scheduledUsed scope O stream t)

/-- Least fresh element of the current scheduled focus, after the input arrives. -/
noncomputable def scheduledOutput (scope : ℕ → ℕ) (O : OracleFamily)
    (stream : ℕ → ℕ) (t : ℕ) : ℕ :=
  leastAvailable O.language O.infinite' stream (t + 1) (scheduledUsed scope O stream t)
    (scheduledFocus scope O.language stream t)

/-- Focus for the original linear schedule of Section 3.1. -/
noncomputable def focus := scheduledFocus (fun t => t + 1)

noncomputable def used := scheduledUsed (fun t => t + 1)

noncomputable def output := scheduledOutput (fun t => t + 1)

theorem used_eq_image (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    used O stream t = (Finset.range t).image (output O stream) := by
  classical
  induction t with
  | zero => simp [used, scheduledUsed]
  | succ t ih =>
    change insert (output O stream t) (used O stream t) = _
    rw [ih]
    simp [Finset.range_add_one, Finset.image_insert]

theorem output_available (O : OracleFamily) (stream : ℕ → ℕ) (t : ℕ) :
    Available O.language stream (t + 1) (used O stream t)
      (focus O.language stream t) (output O stream t) :=
  leastAvailable_spec O.language O.infinite' stream (t + 1) (used O stream t) _

theorem output_minimal (O : OracleFamily) (stream : ℕ → ℕ) (t x : ℕ)
    (hx : Available O.language stream (t + 1) (used O stream t)
      (focus O.language stream t) x) : output O stream t ≤ x :=
  leastAvailable_minimal O.language O.infinite' stream (t + 1) (used O stream t) _ x hx

theorem output_ne_adversary (O : OracleFamily) (stream : ℕ → ℕ)
    {t s : ℕ} (hst : s ≤ t) : stream s ≠ output O stream t := by
  intro heq
  exact (output_available O stream t).2.1
    (heq ▸ value_mem_sample (Nat.lt_succ_of_le hst))

theorem output_ne_prior (O : OracleFamily) (stream : ℕ → ℕ)
    {t s : ℕ} (hst : s < t) : output O stream s ≠ output O stream t := by
  intro heq
  apply (output_available O stream t).2.2
  rw [used_eq_image]
  exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hst, heq⟩

theorem focus_isFocus {C : LanguageFamily} {stream : ℕ → ℕ} {t z : ℕ}
    (hzt : z ≤ t) (hz : RecursiveCritical C stream (t + 1) z) :
    IsFocus C stream (t + 1) (t + 1) (focus C stream t) :=
  highestCritical_isFocus
    ⟨z, mem_criticalIndices.mpr ⟨Nat.lt_succ_of_le hzt, hz⟩⟩

/-- Fact 3.8 for the exact recap algorithm in P39, including both novelty
requirements in Definition 2.1. -/
theorem fact_3_8 (O : OracleFamily) {stream : ℕ → ℕ} {z : ℕ}
    (hP : Presents stream (O.language z)) :
    ∃ T, ∀ t, T ≤ t →
      output O stream t ∈ O.language z ∧
      (∀ s, s ≤ t → stream s ≠ output O stream t) ∧
      (∀ s, s < t → output O stream s ≠ output O stream t) := by
  obtain ⟨Tc, hcrit⟩ := target_eventually_recursiveCritical hP
  refine ⟨max Tc z, fun t ht => ⟨?_, fun s hs => output_ne_adversary O stream hs,
    fun s hs => output_ne_prior O stream hs⟩⟩
  have hz := hcrit (t + 1) (by omega)
  exact focus_subset_target (focus_isFocus (by omega) hz) (by omega) hz
    (output_available O stream t).1

/-- Definition 3.10 specialized to the recap run. -/
def SwitchRound (C : LanguageFamily) (stream : ℕ → ℕ) (t : ℕ) : Prop :=
  stream t ∉ C (focus C stream (t - 1))

/-- Fact 3.11. At a first occurrence, the source's weak comparison is strict.
The hypothesis on earlier outputs directly expresses adversary ownership. -/
theorem fact_3_11 (O : OracleFamily) (stream : ℕ → ℕ) {t : ℕ}
    (ht : 0 < t) (hfresh : stream t ∉ sample stream t)
    (hfirst : ∀ s, s < t → output O stream s ≠ stream t)
    (hnotSwitch : ¬ SwitchRound O.language stream t) :
    stream t ∈ O.language (focus O.language stream (t - 1)) ∧
      output O stream (t - 1) < stream t := by
  classical
  have hmem : stream t ∈ O.language (focus O.language stream (t - 1)) := by
    simpa only [SwitchRound, not_not] using hnotSwitch
  have hused : stream t ∉ used O stream (t - 1) := by
    rw [used_eq_image]
    rintro hx
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hx
    exact hfirst s (by have := Finset.mem_range.mp hs; omega) heq
  have hav : Available O.language stream ((t - 1) + 1) (used O stream (t - 1))
      (focus O.language stream (t - 1)) (stream t) := by
    have heq : t - 1 + 1 = t := by omega
    rw [heq]
    exact ⟨hmem, hfresh, hused⟩
  exact ⟨hmem, lt_of_le_of_ne (output_minimal O stream _ _ hav)
    (hfirst (t - 1) (by omega))⟩

end GenLimit.DenseGeneration.Recap
