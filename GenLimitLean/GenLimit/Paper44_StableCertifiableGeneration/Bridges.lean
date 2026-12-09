import GenLimit.Paper44_StableCertifiableGeneration.QueryFeedback
import GenLimit.Paper44_StableCertifiableGeneration.PatternLanguages
import GenLimit.Core.SetGeneration
import GenLimit.Bridges.AngluinToPaper02
import GenLimit.Paper05_HallucinationsBreadthAndStability.IncreasingCoverage
import GenLimit.Paper16_ComplexityBarriers.PatternBlocks
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.FeedbackExample
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges

/-!
# Bridges from the paper-local notions to library notions

The paper's generators are set-valued, never required to be fresh, and run on
repetition-free enumerations. The library's notions differ in one or more of
these points:

* `Generic.SetGeneratableInLimit` and `Generic.GeneratableInLimit` require
  fresh outputs and success on presentations with repetitions;
* `ComplexityBarriers.MGeneratable` is element-valued, fresh and reads only
  the set of observed examples;
* `Angluin.ExtensionallyIdentifiable` runs on presentations with repetitions;
* P05's `IsStableGenerator` and `SampleAllowingInfiniteCoverage` run on
  presentations with repetitions of an indexed family;
* P27's `SourceSetQueryGeneratable` requires fresh outputs.

For collections of infinite languages over a countably infinite domain the
notions agree; the bridges below record this.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## Generation in the limit -/

/-- Definition 2.1 agrees with the library's set-valued generation in the limit
(fresh outputs, presentations with repetitions) on collections of infinite
languages. -/
theorem limitGeneratable_iff_setGeneratableInLimit [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratable H ↔ Generic.SetGeneratableInLimit H :=
  limitGeneratable_iff_setGeneratableInLimit_proof hH

/-- Definition 2.1 agrees with the library's element-valued generation in the
limit (via P27 Theorem 3.9). -/
theorem limitGeneratable_iff_generatableInLimit [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratable H ↔ Generic.GeneratableInLimit H :=
  limitGeneratable_iff_generatableInLimit_proof hH

/-! ## Uniform generation -/

/-- Definition 2.2 at threshold `i` agrees with P16's element-valued, fresh,
set-driven `MGeneratable H i`. Both say: every finite set of at least `i`
elements consistent with some member of `H` has an infinite common core. -/
theorem uniformlyGeneratableAt_iff_mGeneratable [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) (i : ℕ) :
    UniformlyGeneratableAt H i ↔ ComplexityBarriers.MGeneratable H i :=
  uniformlyGeneratableAt_iff_mGeneratable_proof hH i

/-- Definition 2.2 (existence of a threshold) agrees with the library's
element-valued uniform generation. -/
theorem uniformlyGeneratable_iff_generic [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    UniformlyGeneratable H ↔ Generic.UniformlyGeneratable H :=
  uniformlyGeneratable_iff_generic_proof hH

/-! ## Identification -/

/-- Definition 2.3 (repetition-free enumerations) agrees with the library's
extensional identification (presentations with repetitions) for collections of
infinite languages. -/
theorem identifiableInLimit_iff_extensionallyIdentifiable [Countable X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    IdentifiableInLimit H ↔ Angluin.ExtensionallyIdentifiable H :=
  identifiableInLimit_iff_extensionallyIdentifiable_proof hH

/-! ## Stable generation -/

/-- Definition 3.1 for an indexed family of infinite languages agrees with
P05's stable generators (support eventually constant on every presentation)
that also eventually output an infinite subset of the target (P05's
footnote-17 coverage condition, which allows observed examples). -/
theorem stablyGeneratable_range_iff_p05 [Infinite X]
    {F : Generic.LanguageFamily X} (hF : ∀ i, (F i).Infinite) :
    StablyGeneratable (Set.range F) ↔
      ∃ G : BreadthCharacterizations.SupportAlgorithm X,
        BreadthCharacterizations.IsStableGenerator G F ∧
          BreadthCharacterizations.SampleAllowingInfiniteCoverage G F :=
  stablyGeneratable_range_iff_p05_proof hF

/-! ## Query feedback -/

/-- Definition 4.1 agrees with P27's source-timed set-valued query generation
(fresh outputs, presentations with repetitions). -/
theorem limitGeneratableWithQueries_iff_sourceSetQueryGeneratable
    [Countable X] [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratableWithQueries H ↔ FeedbackQueries.SourceSetQueryGeneratable H :=
  limitGeneratableWithQueries_iff_sourceSetQueryGeneratable_proof hH

/-- The signed version space is P04's feedback version space with an empty
sample. -/
theorem signedVersionSpace_eq_feedbackVersionSpace (H : Set (Set X))
    (P N : Finset X) :
    signedVersionSpace H ↑P ↑N = CharikarPabbaraju.feedbackVersionSpace H ∅ P N := by
  ext L
  simp only [signedVersionSpace, CharikarPabbaraju.feedbackVersionSpace,
    Set.mem_setOf_eq, Finset.coe_empty, Set.empty_subset, true_and,
    Set.disjoint_right, Finset.mem_coe]

/-! ## Patterns -/

/-- Over the binary alphabet, an erasing substitution is P16's pattern
evaluation (P16 restricts to non-erasing substitutions in its language, not in
`eval`). -/
theorem eraseSubst_eq_patterns_eval (h : ℕ → List Bool) (p : Pattern Bool) :
    eraseSubst h p = ComplexityBarriers.Patterns.eval h p :=
  rfl

end GenLimit.StableCertifiableGeneration
