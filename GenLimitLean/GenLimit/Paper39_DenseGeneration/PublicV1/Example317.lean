import GenLimit.Paper39_DenseGeneration.PublicV1.Machine
import GenLimit.Paper39_DenseGeneration.Partial.ExampleB1

/-!
# Public v1, Example 3.17, for the public-v1 machine

Example 3.17 of public v1 is the same family and presentation as v2
Example B.1 (`PartialEnumeration.Counterexample`, zero-based): language zero
holds the positive odd numbers and the positive multiples of four, language
`i + 1` is the even tail `{2 * j | i + 1 ≤ j}`, the true language is index one
(positive evens), and the adversary enumerates the positive multiples of four
in increasing order.

Public v1 uses KM criticality and its own machine, so the v2 results do not
apply directly.  Here: language zero is the only KM-critical language at every
time (for any announcement order inside language zero), the public-v1 machine
outputs exactly `1, 3, 5, ...` on the increasing presentation, it does not
generate the true language in the limit, and its lower density in the true
language is zero.
-/

namespace GenLimit.DenseGeneration.PublicV1
namespace Example317

open GenLimit GenLimit.PartialEnumeration

/-- Lower density of the public-v1 machine in the target `O.language z`:
the generator-first values inside the target, measured in prefixes of the
target (the source's `μ_n(D ∩ K) / μ_n(K)`). -/
noncomputable def lowerDensity (O : OracleFamily) (stream : ℕ → ℕ) (z : ℕ) : ℝ :=
  PatientScope.relativeLowerDensity
    (GeneratorFirst stream (output O stream) ∩ O.language z)
    (O.language z) (O.infinite' z)

/-- For any announcement order inside language zero, language zero is the
only KM-critical language at every time. -/
theorem critical_iff_eq_zero_of_values
    {adversary : ℕ → ℕ} (hvalues : ∀ t, adversary t ∈ Counterexample.family 0)
    (t i : ℕ) : Critical Counterexample.family adversary t i ↔ i = 0 := by
  constructor
  · intro hcrit
    rcases i with _ | k
    · rfl
    · exact absurd
        (hcrit.2 0 (Nat.zero_le _) (Counterexample.consistent_zero_of_values hvalues t))
        (Counterexample.tail_not_subset_first (i := k + 1) (Nat.succ_pos k))
  · rintro rfl
    refine ⟨Counterexample.consistent_zero_of_values hvalues t, fun i hi _ => ?_⟩
    obtain rfl := Nat.le_zero.mp hi
    exact fun _ hx => hx

/-- The public-v1 focus is language zero at every time. -/
@[simp] theorem run_focus_eq_zero (t : ℕ) :
    (run Counterexample.oracle Counterexample.stream t).focus = 0 :=
  (critical_iff_eq_zero_of_values Counterexample.stream_mem_firstLanguage t _).1
    (run_isFocus Counterexample.oracle Counterexample.onModel t).2.1

/-- On the increasing enumeration of the multiples of four, the public-v1
machine outputs the positive odd numbers in order. -/
theorem output_eq_odd :
    ∀ t : ℕ, output Counterexample.oracle Counterexample.stream t = 2 * t + 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      let candidate := 2 * t + 1
      have hcandidateLanguage : candidate ∈ Counterexample.family 0 := by
        left
        simp only [candidate]
        omega
      have hcandidateSample : candidate ∉ sample Counterexample.stream (t + 1) := by
        rw [mem_sample_iff]
        rintro ⟨s, -, hs⟩
        simp only [candidate, Counterexample.stream] at hs
        omega
      have hcandidateUsed :
          candidate ∉ (run Counterexample.oracle Counterexample.stream t).used := by
        intro hused
        rw [run_used_eq, Finset.mem_image] at hused
        obtain ⟨s, hs, heq⟩ := hused
        rw [ih s (Finset.mem_range.mp hs)] at heq
        simp only [candidate] at heq
        have := Finset.mem_range.mp hs
        omega
      have hcandidate : PatientMachine.Available Counterexample.family Counterexample.stream
          (t + 1) (run Counterexample.oracle Counterexample.stream t).used
          (run Counterexample.oracle Counterexample.stream (t + 1)).focus candidate := by
        rw [run_focus_eq_zero]
        exact ⟨hcandidateLanguage, hcandidateSample, hcandidateUsed⟩
      have houtLe : output Counterexample.oracle Counterexample.stream t ≤ candidate :=
        output_minimal Counterexample.oracle Counterexample.stream t candidate hcandidate
      have houtAvailable := output_available Counterexample.oracle Counterexample.stream t
      rw [run_focus_eq_zero] at houtAvailable
      have hcandLe : candidate ≤ output Counterexample.oracle Counterexample.stream t := by
        by_contra hnot
        have houtLt : output Counterexample.oracle Counterexample.stream t < candidate := by
          omega
        rcases houtAvailable.1 with hodd | hmultiple
        · let s := output Counterexample.oracle Counterexample.stream t / 2
          have hs : s < t := by
            simp only [s, candidate] at *
            omega
          have hform : output Counterexample.oracle Counterexample.stream t = 2 * s + 1 := by
            simp only [s]
            omega
          have hprior := output_mem_run_used Counterexample.oracle Counterexample.stream hs
          rw [ih s hs, ← hform] at hprior
          exact houtAvailable.2.2 hprior
        · have hsample : output Counterexample.oracle Counterexample.stream t ∈
              sample Counterexample.stream (t + 1) := by
            rw [mem_sample_iff]
            let s := output Counterexample.oracle Counterexample.stream t / 4 - 1
            refine ⟨s, ?_, ?_⟩
            · simp only [s, candidate] at *
              omega
            · simp only [s, Counterexample.stream]
              omega
          exact houtAvailable.2.1 hsample
      simp only [candidate] at houtLe hcandLe ⊢
      omega

theorem output_not_mem_trueLanguage (t : ℕ) :
    output Counterexample.oracle Counterexample.stream t ∉ Counterexample.trueLanguage := by
  rw [output_eq_odd]
  rintro ⟨j, -, hj⟩
  omega

theorem lowerDensity_eq_zero :
    lowerDensity Counterexample.oracle Counterexample.stream 1 = 0 := by
  have hempty : GeneratorFirst Counterexample.stream
      (output Counterexample.oracle Counterexample.stream) ∩
        Counterexample.trueLanguage = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨t, rfl, _⟩, hx⟩
    exact output_not_mem_trueLanguage t hx
  change PatientScope.relativeLowerDensity
    (GeneratorFirst Counterexample.stream (output Counterexample.oracle Counterexample.stream) ∩
      Counterexample.trueLanguage) Counterexample.trueLanguage
      (Counterexample.oracle.infinite' 1) = 0
  rw [hempty, PatientScope.relativeLowerDensity_eq_liminf _ Counterexample.trueLanguage
    (Counterexample.oracle.infinite' 1) (Set.empty_subset _)]
  simp [PatientScope.prefixCount, PatientScope.prefixFinset]

/-- Public v1, Example 3.17: language zero is the only KM-critical language at
every time, the public-v1 machine outputs exactly the positive odd numbers on
the increasing enumeration of the multiples of four, it does not generate the
true language in the limit, and its lower density in the true language is
zero. -/
theorem example_3_17 :
    Presents Counterexample.stream Counterexample.enumeratedLanguage ∧
    Counterexample.enumeratedLanguage.Infinite ∧
    Counterexample.enumeratedLanguage ⊆ Counterexample.trueLanguage ∧
    (∀ t i, Critical Counterexample.family Counterexample.stream t i ↔ i = 0) ∧
    (∀ t, output Counterexample.oracle Counterexample.stream t = 2 * t + 1) ∧
    (¬ ∃ T, ∀ t, T ≤ t →
      output Counterexample.oracle Counterexample.stream t ∈ Counterexample.trueLanguage) ∧
    lowerDensity Counterexample.oracle Counterexample.stream 1 = 0 := by
  refine ⟨Counterexample.presents_enumeratedLanguage,
    Counterexample.enumeratedLanguage_infinite,
    Counterexample.enumeratedLanguage_subset_trueLanguage,
    critical_iff_eq_zero_of_values Counterexample.stream_mem_firstLanguage,
    output_eq_odd, ?_, lowerDensity_eq_zero⟩
  rintro ⟨T, hT⟩
  exact output_not_mem_trueLanguage T (hT T le_rfl)

end Example317
end GenLimit.DenseGeneration.PublicV1
