import GenLimit.Paper44_StableCertifiableGeneration.Proofs.QueryFeedback
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Identification
import GenLimit.Core.SetGeneration
import GenLimit.Bridges.AngluinToPaper02
import GenLimit.FiniteWitness.Characterization
import GenLimit.Paper05_HallucinationsBreadthAndStability.IncreasingCoverage
import GenLimit.Paper12_NoiseLossAndFeedback.Repetitions
import GenLimit.Paper16_ComplexityBarriers.Threshold
import GenLimit.Paper27_FeedbackQueriesAndMistakes.Results.Overview

/-!
# Proofs of the bridges to library notions

The library's notions run on presentations with repetitions and (for
generation) require fresh outputs. The paper's notions run on repetition-free
enumerations and allow observed examples in the output.

* **Deduplication.** On a presentation `p` of an infinite language, the
  left-deduplicated prefix of `p` is a prefix of P12's first-occurrence
  stream, which is a repetition-free enumeration, and the deduplicated
  length grows without bound. Running a paper-style generator on
  deduplicated prefixes therefore transfers success to presentations.
* **Iteration.** A set-driven element generator `g` that is eventually fresh
  and correct yields an infinite output `{g S₀, g S₁, …}` with
  `S_{k+1} = S_k ∪ {g S_k}`; this turns the library's locking generators
  (FiniteWitness) and P16's `MGeneratable` witnesses into set-valued
  generators.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## Deduplication -/

/-- Remove all but the first occurrence of every element. -/
noncomputable def dedupLeft (σ : List X) : List X := by
  classical
  exact σ.reverse.dedup.reverse

theorem dedupLeft_nodup (σ : List X) : (dedupLeft σ).Nodup := by
  sorry

theorem supp_dedupLeft (σ : List X) : supp (dedupLeft σ) = supp σ := by
  sorry

theorem dedupLeft_eq_self {σ : List X} (hσ : σ.Nodup) : dedupLeft σ = σ := by
  sorry

/-- On a presentation of an infinite language, the deduplicated prefixes are
prefixes of one repetition-free enumeration, and their lengths are
unbounded and monotone. -/
theorem exists_dedup_enumeration {p : ℕ → X} {K : Set X} (hK : K.Infinite)
    (hp : Generic.Presents p K) :
    ∃ (e : ℕ → X) (c : ℕ → ℕ), IsEnumeration e K ∧ Monotone c ∧
      (∀ m, ∃ n, m ≤ c n) ∧ ∀ n, dedupLeft (textPrefix p n) = textPrefix e (c n) := by
  sorry

/-! ## Iterated set-driven generators -/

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
  sorry

/-! ## Generation in the limit -/

theorem limitGeneratable_imp_setGeneratableInLimit [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) (h : LimitGeneratable H) :
    Generic.SetGeneratableInLimit H := by
  sorry

/-- From the library's locking generators to a paper generator with finite
generation teaching sets. -/
theorem teachingSets_of_generatableInLimit [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) (h : Generic.GeneratableInLimit H) :
    ∃ G : Generator X, ∀ K ∈ H, ∃ T : Finset X, IsGenerationTeachingSet G K T := by
  sorry

theorem limitGeneratable_iff_generatableInLimit_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratable H ↔ Generic.GeneratableInLimit H := by
  sorry

theorem limitGeneratable_iff_setGeneratableInLimit_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratable H ↔ Generic.SetGeneratableInLimit H := by
  sorry

/-! ## Uniform generation -/

theorem uniformlyGeneratableAt_iff_mGeneratable_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) (i : ℕ) :
    UniformlyGeneratableAt H i ↔ ComplexityBarriers.MGeneratable H i := by
  sorry

theorem uniformlyGeneratable_iff_generic_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    UniformlyGeneratable H ↔ Generic.UniformlyGeneratable H := by
  sorry

/-! ## Identification -/

theorem identifiableInLimit_iff_extensionallyIdentifiable_proof [Countable X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    IdentifiableInLimit H ↔ Angluin.ExtensionallyIdentifiable H := by
  sorry

/-! ## Stable generation -/

theorem stablyGeneratable_range_iff_p05_proof [Infinite X]
    {F : Generic.LanguageFamily X} (hF : ∀ i, (F i).Infinite) :
    StablyGeneratable (Set.range F) ↔
      ∃ G : BreadthCharacterizations.SupportAlgorithm X,
        BreadthCharacterizations.IsStableGenerator G F ∧
          BreadthCharacterizations.SampleAllowingInfiniteCoverage G F := by
  sorry

/-! ## Query feedback -/

theorem limitGeneratableWithQueries_iff_sourceSetQueryGeneratable_proof
    [Countable X] [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratableWithQueries H ↔ FeedbackQueries.SourceSetQueryGeneratable H :=
  (stableQ_iff_limitQ_iff_innerCover hH).2.trans
    (FeedbackQueries.Results.theorem_3_4 H hH).symm

end GenLimit.StableCertifiableGeneration
