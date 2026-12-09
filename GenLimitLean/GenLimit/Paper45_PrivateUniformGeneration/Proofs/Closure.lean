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
  ext x
  simp [mem_sequenceSample_iff]

/-- CL2. Members of `C∞∩` are infinite. -/
theorem infinite_of_mem_infClosure {C : Set (Set X)} {K : Set X} (hK : K ∈ infClosure C) :
    K.Infinite := by
  obtain ⟨_, _, _, _, h⟩ := hK
  exact h

/-- CL3 (Section 6, p. 21). A member of `C∞∩` is the intersection of the
languages of `C` that contain it, and there is at least one. -/
theorem infClosure_eq_sInter_supersets {C : Set (Set X)} {K : Set X}
    (hK : K ∈ infClosure C) :
    {L | L ∈ C ∧ K ⊆ L}.Nonempty ∧ ⋂₀ {L | L ∈ C ∧ K ⊆ L} = K := by
  obtain ⟨F, hFC, ⟨L, hL⟩, hFK, -⟩ := hK
  have hsub : ∀ L ∈ F, K ⊆ L := fun L hL => hFK ▸ Set.sInter_subset_of_mem hL
  refine ⟨⟨L, hFC hL, hsub L hL⟩, ?_⟩
  apply le_antisymm
  · calc ⋂₀ {L | L ∈ C ∧ K ⊆ L} ⊆ ⋂₀ F :=
          Set.sInter_subset_sInter fun L hL => ⟨hFC hL, hsub L hL⟩
      _ = K := hFK
  · exact Set.subset_sInter fun L hL => hL.2

/-- CL4 (`subset_infClosure`). Infinite languages are in `C∞∩`. -/
theorem subset_infClosure' {C : LanguageClass X} (hU : UUS C) :
    C ⊆ infClosure C := fun L hL =>
  ⟨{L}, Set.singleton_subset_iff.mpr hL, Set.singleton_nonempty L, by simp, hU L hL⟩

/-- CL5 (`commonCore_mem_infClosure`). Infinite closures are in `C∞∩`. -/
theorem commonCore_mem_infClosure' {C : Set (Set X)} {T : Finset X}
    (hT : (versionSpace C T).Nonempty) (hinf : (commonCore C T).Infinite) :
    commonCore C T ∈ infClosure C := by
  refine ⟨versionSpace C T, fun L hL => hL.1, hT, ?_, hinf⟩
  ext x
  simp [commonCore, Set.mem_sInter]

/-- CL6 (`commonCore_subset_of_mem_infClosure`). -/
theorem commonCore_subset_of_mem_infClosure' {C : Set (Set X)} {K : Set X}
    (hK : K ∈ infClosure C) {T : Finset X} (hTK : (↑T : Set X) ⊆ K) :
    commonCore C T ⊆ K := by
  obtain ⟨F, hFC, -, hFK, -⟩ := hK
  rw [← hFK]
  refine Set.subset_sInter fun L hL => commonCore_subset_of_mem_versionSpace ⟨hFC hL, ?_⟩
  exact hTK.trans (hFK ▸ Set.sInter_subset_of_mem hL)

/-- CL7 (`sInter_mem_infClosure`). -/
theorem sInter_mem_infClosure' {C : Set (Set X)} {F : Set (Set X)}
    (hF : F ⊆ infClosure C) (hne : F.Nonempty) (hinf : (⋂₀ F).Infinite) :
    ⋂₀ F ∈ infClosure C := by
  refine ⟨{L | L ∈ C ∧ ∃ K ∈ F, K ⊆ L}, fun L hL => hL.1, ?_, ?_, hinf⟩
  · obtain ⟨K, hK⟩ := hne
    obtain ⟨⟨L, hLC, hKL⟩, -⟩ := infClosure_eq_sInter_supersets (hF hK)
    exact ⟨L, hLC, K, hK, hKL⟩
  · apply le_antisymm
    · refine Set.subset_sInter fun K hK => ?_
      rw [← (infClosure_eq_sInter_supersets (hF hK)).2]
      exact Set.sInter_subset_sInter fun L hL => ⟨hL.1, K, hK, hL.2⟩
    · refine Set.subset_sInter fun L hL => ?_
      obtain ⟨-, K, hK, hKL⟩ := hL
      exact (Set.sInter_subset_of_mem hK).trans hKL

/-- CL8. `C∞∩` is closed: `(C∞∩)∞∩ = C∞∩`. -/
theorem infClosure_infClosure (C : Set (Set X)) : infClosure (infClosure C) = infClosure C := by
  apply le_antisymm
  · rintro K ⟨F, hF, hne, rfl, hinf⟩
    exact sInter_mem_infClosure' hF hne hinf
  · intro K hK
    exact ⟨{K}, Set.singleton_subset_iff.mpr hK, Set.singleton_nonempty K, by simp,
      infinite_of_mem_infClosure hK⟩

/-! ## Measurable output events (countable `X`) -/

/-- CL9. `{Z | Z ⊆ L}` is measurable. -/
theorem measurableSet_setOf_subset [Countable X] (L : Set X) :
    MeasurableSet {Z : Set X | Z ⊆ L} := by
  have : {Z : Set X | Z ⊆ L} = ⋂ x ∈ Lᶜ, {Z : Set X | x ∉ Z} := by
    ext Z
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h x hx hxZ => hx (h hxZ), fun h x hxZ => by_contra fun hx => h x hx hxZ⟩
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun x _ => measurableSet_notMem x

/-- CL10. If no point outside `L` is output with positive probability, the
output is almost surely contained in `L`. -/
theorem measure_setOf_subset_eq_one [Countable X] (μ : Measure (Set X)) [IsProbabilityMeasure μ]
    {L : Set X} (h : ∀ x ∉ L, μ {Z | x ∈ Z} = 0) : μ {Z | Z ⊆ L} = 1 := by
  have hc : {Z : Set X | Z ⊆ L}ᶜ = ⋃ x ∈ Lᶜ, {Z : Set X | x ∈ Z} := by
    ext Z
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, Set.not_subset,
      exists_prop]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩
  have h0 : μ {Z : Set X | Z ⊆ L}ᶜ = 0 := by
    rw [hc]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun x hx => h x hx
  rwa [prob_compl_eq_zero_iff (measurableSet_setOf_subset L)] at h0

/-- Two almost-sure measurable events hold together almost surely. -/
theorem measure_inter_eq_one_of_eq_one {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] {s t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h1 : μ s = 1) (h2 : μ t = 1) : μ (s ∩ t) = 1 := by
  rw [← prob_compl_eq_zero_iff (hs.inter ht), Set.compl_inter]
  exact measure_union_null ((prob_compl_eq_zero_iff hs).2 h1) ((prob_compl_eq_zero_iff ht).2 h2)

/-- The event "infinite and contained in `L`" is measurable. -/
theorem measurableSet_infinite_subset [Countable X] (L : Set X) :
    MeasurableSet {Z : Set X | Z.Infinite ∧ Z ⊆ L} :=
  MeasurableSet.setOf_infinite.inter (measurableSet_setOf_subset L)

/-! ## Lemmas 6.2 and 6.3, and the matching generator -/

/-- CL11 (Lemma 6.2). -/
theorem uniformGenerator_ae_commonCore [Countable X] {C : LanguageClass X} {n : ℕ}
    {A : SetMechanism X n} (hA : IsUniformGenerator C n A) {L : Set X} (hL : L ∈ C)
    {S : Fin n → X} (hinj : Function.Injective S) (hSL : Set.range S ⊆ L) :
    A.law S {Z | Z.Infinite ∧ Z ⊆ commonCore C (sequenceSample S)} = 1 := by
  haveI := A.prob S
  have h1 := hA L hL S hinj hSL
  have hinf : A.law S {Z | Z.Infinite} = 1 := by
    apply le_antisymm prob_le_one
    rw [← h1]
    exact measure_mono fun Z hZ => hZ.1
  have hsub : A.law S {Z | Z ⊆ commonCore C (sequenceSample S)} = 1 := by
    apply measure_setOf_subset_eq_one
    intro x hx
    simp only [commonCore, Set.mem_setOf_eq, not_forall] at hx
    obtain ⟨L', hL', hxL'⟩ := hx
    have hSL' : Set.range S ⊆ L' := by rw [← coe_sequenceSample]; exact hL'.2
    have h2 := hA L' hL'.1 S hinj hSL'
    apply le_antisymm _ (zero_le _)
    calc A.law S {Z | x ∈ Z}
        ≤ A.law S {Z | Z.Infinite ∧ Z ⊆ L' \ Set.range S}ᶜ :=
          measure_mono fun Z hxZ hZ => hxL' (hZ.2 hxZ).1
      _ = 0 := (prob_compl_eq_zero_iff (measurableSet_infinite_subset _)).2 h2
  exact measure_inter_eq_one_of_eq_one _ MeasurableSet.setOf_infinite
    (measurableSet_setOf_subset _) hinf hsub

/-- CL12 (Lemma 6.3). -/
theorem cdimLT_of_uniformGenerator [Countable X] {C : LanguageClass X} {n : ℕ}
    {A : SetMechanism X n} (hA : IsUniformGenerator C n A) : CDimLT C n := by
  classical
  intro T hT ⟨L, hLC, hTL⟩
  obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq hT
  let S : Fin n → X := fun i => (T'.equivFin.symm (Fin.cast hT'card.symm i) : X)
  have hinj : Function.Injective S := by
    intro i j hij
    have := Subtype.ext hij
    simpa using this
  have hrange : Set.range S ⊆ (↑T : Set X) := by
    rintro _ ⟨i, rfl⟩
    exact hT'T (T'.equivFin.symm (Fin.cast hT'card.symm i)).2
  haveI := A.prob S
  have h := uniformGenerator_ae_commonCore hA hLC hinj (hrange.trans hTL)
  obtain ⟨Z, hZinf, hZsub⟩ := nonempty_of_measure_ne_zero (h.symm ▸ one_ne_zero)
  refine hZinf.mono (hZsub.trans fun x hx L' hL' => hx L' ⟨hL'.1, ?_⟩)
  rw [coe_sequenceSample]
  exact hrange.trans hL'.2

/-- CL13 (claim after Theorem 1.3, direction ⇐). If `CDim(C) < n`, releasing
`⟨Ŝ⟩_C ∖ Ŝ` deterministically is a uniform generator with sample size `n`. -/
theorem uniformGenerator_of_cdimLT [Countable X] {C : LanguageClass X} {n : ℕ}
    (h : CDimLT C n) : ∃ A : SetMechanism X n, IsUniformGenerator C n A := by
  refine ⟨⟨fun S => Measure.dirac (commonCore C (sequenceSample S) \ Set.range S),
    fun S => inferInstance⟩, ?_⟩
  intro L hL S hinj hSL
  apply Measure.dirac_apply_of_mem
  have hLV : L ∈ versionSpace C (sequenceSample S) :=
    ⟨hL, by rw [coe_sequenceSample]; exact hSL⟩
  have hinf := h _ (sequenceSample_card_of_injective S hinj).ge ⟨L, hLV⟩
  exact ⟨hinf.diff (Set.finite_range S), fun x hx => ⟨hx.1 L hLV, hx.2⟩⟩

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
