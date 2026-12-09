import GenLimit.Paper45_PrivateUniformGeneration.Definitions
import GenLimit.Core.ClassGeneration

/-!
# The intersection closure, measurable output events, and Lemmas 6.2–6.3

Wang and Ye (arXiv:2611.00797v1), Sections 2, 4 and 6 (pp. 4, 9, 21).

Basic facts about `C∞∩`, the measurability of the output events used
throughout (for countable `X`), the almost-sure containment of a uniform
generator's output in the closure (Lemma 6.2), the closure-dimension lower
bound (Lemma 6.3) and the matching deterministic generator (the claim after
Theorem 1.3). The `Results.Supporting` statements of the same content are
one-line wrappers around these.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory GenLimit.Generic

universe u

variable {X : Type u}

/-! ## Samples and the intersection closure -/

/-- CL1. The distinct entries of a dataset, as a set. -/
theorem coe_sequenceSample {n : ℕ} (S : Fin n → X) :
    (↑(sequenceSample S) : Set X) = Set.range S := by
  sorry

/-- CL2. Members of `C∞∩` are infinite. -/
theorem infinite_of_mem_infClosure {C : Set (Set X)} {K : Set X} (hK : K ∈ infClosure C) :
    K.Infinite := by
  sorry

/-- CL3 (Section 6, p. 21). A member of `C∞∩` is the intersection of the
languages of `C` that contain it, and there is at least one. -/
theorem infClosure_eq_sInter_supersets {C : Set (Set X)} {K : Set X}
    (hK : K ∈ infClosure C) :
    {L | L ∈ C ∧ K ⊆ L}.Nonempty ∧ ⋂₀ {L | L ∈ C ∧ K ⊆ L} = K := by
  sorry

/-- CL4 (`subset_infClosure`). Infinite languages are in `C∞∩`. -/
theorem subset_infClosure' {C : LanguageClass X} (hU : UUS C) :
    C ⊆ infClosure C := by
  sorry

/-- CL5 (`commonCore_mem_infClosure`). Infinite closures are in `C∞∩`. -/
theorem commonCore_mem_infClosure' {C : Set (Set X)} {T : Finset X}
    (hT : (versionSpace C T).Nonempty) (hinf : (commonCore C T).Infinite) :
    commonCore C T ∈ infClosure C := by
  sorry

/-- CL6 (`commonCore_subset_of_mem_infClosure`). -/
theorem commonCore_subset_of_mem_infClosure' {C : Set (Set X)} {K : Set X}
    (hK : K ∈ infClosure C) {T : Finset X} (hTK : (↑T : Set X) ⊆ K) :
    commonCore C T ⊆ K := by
  sorry

/-- CL7 (`sInter_mem_infClosure`). -/
theorem sInter_mem_infClosure' {C : Set (Set X)} {F : Set (Set X)}
    (hF : F ⊆ infClosure C) (hne : F.Nonempty) (hinf : (⋂₀ F).Infinite) :
    ⋂₀ F ∈ infClosure C := by
  sorry

/-- CL8. `C∞∩` is closed: `(C∞∩)∞∩ = C∞∩`. -/
theorem infClosure_infClosure (C : Set (Set X)) : infClosure (infClosure C) = infClosure C := by
  sorry

/-! ## Measurable output events (countable `X`) -/

/-- CL9. `{Z | Z ⊆ L}` is measurable. -/
theorem measurableSet_setOf_subset [Countable X] (L : Set X) :
    MeasurableSet {Z : Set X | Z ⊆ L} := by
  sorry

/-- CL10. If no point outside `L` is output with positive probability, the
output is almost surely contained in `L`. -/
theorem measure_setOf_subset_eq_one [Countable X] (μ : Measure (Set X)) [IsProbabilityMeasure μ]
    {L : Set X} (h : ∀ x ∉ L, μ {Z | x ∈ Z} = 0) : μ {Z | Z ⊆ L} = 1 := by
  sorry

/-! ## Lemmas 6.2 and 6.3, and the matching generator -/

/-- CL11 (Lemma 6.2). -/
theorem uniformGenerator_ae_commonCore [Countable X] {C : LanguageClass X} {n : ℕ}
    {A : SetMechanism X n} (hA : IsUniformGenerator C n A) {L : Set X} (hL : L ∈ C)
    {S : Fin n → X} (hinj : Function.Injective S) (hSL : Set.range S ⊆ L) :
    A.law S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} = 1 := by
  sorry

/-- CL12 (Lemma 6.3). -/
theorem cdimLT_of_uniformGenerator [Countable X] {C : LanguageClass X} {n : ℕ}
    {A : SetMechanism X n} (hA : IsUniformGenerator C n A) : CDimLT C n := by
  sorry

/-- CL13 (claim after Theorem 1.3, direction ⇐). If `CDim(C) < n`, releasing
`⟨Ŝ⟩_C ∖ Ŝ` deterministically is a uniform generator with sample size `n`. -/
theorem uniformGenerator_of_cdimLT [Countable X] {C : LanguageClass X} {n : ℕ}
    (h : CDimLT C n) : ∃ A : SetMechanism X n, IsUniformGenerator C n A := by
  sorry

/-- CL14. Core's finite closure dimension is `CDim(C) < n` for some `n`
(the same statement as the bridge `hasFiniteClosureDimension_iff_exists_cdimLT`,
needed here before `Bridges`). -/
theorem hasFiniteClosureDimension_iff_exists_cdimLT' {C : LanguageClass X} :
    HasFiniteClosureDimension C ↔ ∃ n, CDimLT C n := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d + 1, fun T hT hV => hd.1 T (by omega) hV⟩
  · rintro ⟨n, h⟩
    apply finite_closure_dimension_iff_not_infinite.mpr
    intro hinf
    obtain ⟨S, hS, hW⟩ := hinf n
    exact (h S hS hW.1) hW.2

end GenLimit.PrivateUniformGeneration
