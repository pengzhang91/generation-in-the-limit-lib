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
  classical
  unfold dedupLeft
  exact List.nodup_reverse.mpr (List.nodup_dedup _)

theorem supp_dedupLeft (σ : List X) : supp (dedupLeft σ) = supp σ := by
  classical
  ext x
  unfold dedupLeft
  simp [supp]

theorem dedupLeft_eq_self {σ : List X} (hσ : σ.Nodup) : dedupLeft σ = σ := by
  classical
  unfold dedupLeft
  rw [List.dedup_eq_self.mpr (List.nodup_reverse.mpr hσ)]
  simp

/-- On a presentation of an infinite language, the deduplicated prefixes are
prefixes of one repetition-free enumeration, and their lengths are
unbounded and monotone. -/
theorem exists_dedup_enumeration {p : ℕ → X} {K : Set X} (hK : K.Infinite)
    (hp : Generic.Presents p K) :
    ∃ (e : ℕ → X) (c : ℕ → ℕ), IsEnumeration e K ∧ Monotone c ∧
      (∀ m, ∃ n, m ≤ c n) ∧ ∀ n, dedupLeft (textPrefix p n) = textPrefix e (c n) := by
  classical
  have hex := NoiseLossFeedback.firstOccurrenceStream_exactEnumeration hK hp
  refine ⟨NoiseLossFeedback.firstOccurrenceStream p,
    NoiseLossFeedback.firstOccurrenceCount p, hex, ?_, ?_, ?_⟩
  · intro a b hab
    unfold NoiseLossFeedback.firstOccurrenceCount
    exact Nat.count_monotone _ hab
  · intro m
    obtain ⟨t, ht⟩ := Generic.exists_sample_card_ge_of_presents_infinite hp hK m
    exact ⟨t, by rw [NoiseLossFeedback.firstOccurrenceCount_eq_sample_card]; exact ht⟩
  · intro n
    rw [textPrefix_eq_ofFn, textPrefix_eq_ofFn]
    exact NoiseLossFeedback.firstOccurrences_eq_firstOccurrenceStream_prefix n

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
  have hinv : ∀ k, T ⊆ iterateSets g S k ∧ (↑(iterateSets g S k) : Set X) ⊆ L := by
    intro k
    induction k with
    | zero => exact ⟨hTS, hSL⟩
    | succ k ih =>
        obtain ⟨h1, h2⟩ := ih
        have hg := hg _ h1 h2
        refine ⟨h1.trans (Finset.subset_insert _ _), ?_⟩
        intro x hx
        have : x ∈ insert (g (iterateSets g S k)) (iterateSets g S k) := hx
        rcases Finset.mem_insert.mp this with rfl | h
        · exact hg.1
        · exact h2 h
  have hfresh : ∀ k, g (iterateSets g S k) ∈ L ∧ g (iterateSets g S k) ∉ iterateSets g S k :=
    fun k => hg _ (hinv k).1 (hinv k).2
  have hmono : ∀ k m, k ≤ m → iterateSets g S k ⊆ iterateSets g S m := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m _ ih => exact ih.trans (Finset.subset_insert _ _)
  have hrange : {x | ∃ k, x = g (iterateSets g S k)} = Set.range (fun k => g (iterateSets g S k)) := by
    ext x
    simp [eq_comm]
  rw [hrange]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (hfresh k).1
  · apply Set.infinite_range_of_injective
    have key : ∀ k m, k < m → g (iterateSets g S k) ≠ g (iterateSets g S m) := by
      intro k m hkm heq
      apply (hfresh m).2
      rw [← heq]
      exact hmono (k + 1) m hkm (Finset.mem_insert_self _ _)
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h hab
    · exact key b a h hab.symm

/-! ## Generation in the limit -/

theorem limitGeneratable_imp_setGeneratableInLimit [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) (h : LimitGeneratable H) :
    Generic.SetGeneratableInLimit H := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun t samples => G (dedupLeft (List.ofFn samples)) \ supp (List.ofFn samples), ?_, ?_⟩
  · intro t samples
    exact (G.infinite_toFun _).diff (supp_finite _)
  · intro L hL p hp
    obtain ⟨e, c, he, hmono, hunb, hdd⟩ := exists_dedup_enumeration (hH L hL) hp
    obtain ⟨n₀, hn₀⟩ := hG L hL e he
    obtain ⟨m, hm⟩ := hunb n₀
    refine ⟨m, fun t ht => ?_⟩
    have hct : n₀ ≤ c t := hm.trans (hmono ht)
    have hsub : G (dedupLeft (textPrefix p t)) ⊆ L := by
      rw [hdd t]; exact hn₀ _ hct
    have hofn : List.ofFn (fun i : Fin t => p i) = textPrefix p t :=
      (textPrefix_eq_ofFn p t).symm
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx' : x ∈ G (dedupLeft (List.ofFn (fun i : Fin t => p i))) := hx.1
      rw [hofn] at hx'
      exact hsub hx'
    · rw [Set.disjoint_left]
      intro x hx hxs
      apply hx.2
      rw [hofn]
      obtain ⟨s, hs, rfl⟩ := Generic.mem_sample_iff.mp hxs
      exact mem_textPrefix_iff.mpr ⟨s, hs, rfl⟩

/-- From the library's locking generators to a paper generator with finite
generation teaching sets. -/
theorem teachingSets_of_generatableInLimit [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) (h : Generic.GeneratableInLimit H) :
    ∃ G : Generator X, ∀ K ∈ H, ∃ T : Finset X, IsGenerationTeachingSet G K T := by
  classical
  obtain ⟨g, hg⟩ := FiniteWitness.ordinary_implies_locks hH h
  refine ⟨Generator.ofFun
    (fun σ : List X => {x | ∃ k, x = g (iterateSets g σ.toFinset k)}), fun K hK => ?_⟩
  obtain ⟨T, hTK, hT⟩ := hg K hK
  refine ⟨T, hTK, fun σ hσK hTσ => ?_⟩
  have hTS : T ⊆ σ.toFinset := fun x hx => List.mem_toFinset.mpr (hTσ hx)
  have hSK : (↑σ.toFinset : Set X) ⊆ K := fun x hx => hσK (List.mem_toFinset.mp hx)
  obtain ⟨h1, h2⟩ := iterate_subset_infinite hT hTS hSK
  rw [Generator.ofFun_apply_of_infinite h2]
  exact h1

theorem limitGeneratable_iff_generatableInLimit_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratable H ↔ Generic.GeneratableInLimit H := by
  constructor
  · intro h
    exact Generic.setGeneratableInLimit_implies_generatableInLimit
      (limitGeneratable_imp_setGeneratableInLimit hH h)
  · intro h
    obtain ⟨G, hG⟩ := teachingSets_of_generatableInLimit hH h
    exact ⟨G, isLimitGenerator_of_teachingSets hG⟩

theorem limitGeneratable_iff_setGeneratableInLimit_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratable H ↔ Generic.SetGeneratableInLimit H := by
  constructor
  · exact limitGeneratable_imp_setGeneratableInLimit hH
  · intro h
    exact (limitGeneratable_iff_generatableInLimit_proof hH).2
      (Generic.setGeneratableInLimit_implies_generatableInLimit h)

/-! ## Uniform generation -/

theorem uniformlyGeneratableAt_iff_mGeneratable_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) (i : ℕ) :
    UniformlyGeneratableAt H i ↔ ComplexityBarriers.MGeneratable H i := by
  classical
  constructor
  · rintro ⟨G, hG⟩
    have hex : ∀ S : Finset X, ∃ x, x ∈ G S.toList \ (↑S : Set X) := fun S =>
      ((G.infinite_toFun S.toList).diff S.finite_toSet).nonempty
    choose g hg using hex
    refine ⟨g, fun L hL S hSL hi => ?_⟩
    have hsub : G S.toList ⊆ L :=
      hG.subset_of_nodup hL (hH L hL) (Finset.nodup_toList S)
        (fun x hx => hSL (by simpa using hx)) (by simpa using hi)
    exact ⟨hsub (hg S).1, (hg S).2⟩
  · rintro ⟨g, hg⟩
    refine ⟨Generator.ofFun
      (fun σ : List X => {x | ∃ k, x = g (iterateSets g σ.toFinset k)}), fun K hK e he n hn => ?_⟩
    have hnd := he.textPrefix_nodup n
    have hcard : (textPrefix e n).toFinset.card = n := by
      rw [List.toFinset_card_of_nodup hnd, textPrefix_length]
    have hTK : (↑(textPrefix e n).toFinset : Set X) ⊆ K := fun x hx =>
      he.supp_textPrefix_subset n (List.mem_toFinset.mp hx)
    have hg' : ∀ S' : Finset X, (textPrefix e n).toFinset ⊆ S' → (↑S' : Set X) ⊆ K →
        g S' ∈ K ∧ g S' ∉ S' := by
      intro S' hS' hS'K
      have hc : i ≤ S'.card := by
        rw [← hcard] at hn
        exact hn.trans (Finset.card_le_card hS')
      have := hg K hK S' hS'K hc
      exact ⟨this.1, this.2⟩
    obtain ⟨h1, h2⟩ := iterate_subset_infinite hg' (Finset.Subset.refl _) hTK
    rw [Generator.ofFun_apply_of_infinite h2]
    exact h1

theorem uniformlyGeneratable_iff_generic_proof [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    UniformlyGeneratable H ↔ Generic.UniformlyGeneratable H := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨g, hg⟩ := (uniformlyGeneratableAt_iff_mGeneratable_proof hH i).1 hi
    refine ⟨fun t samples => g (Generic.sequenceSample samples), i, ?_⟩
    intro L hL stream hstream t ht s hts
    have hs : Generic.output (fun t samples => g (Generic.sequenceSample samples)) stream s =
        g (Generic.sample stream s) := by
      change g (Generic.sequenceSample (fun j : Fin s => stream j)) = _
      rw [Generic.sequenceSample_prefix]
    have hSL : (↑(Generic.sample stream s) : Set X) ⊆ L := by
      intro x hx
      exact Generic.mem_language_of_mem_sample_of_presents
        (L := Set.range stream) rfl hx |> fun ⟨n, hn⟩ => hn ▸ hstream ⟨n, rfl⟩
    have hcard : i ≤ (Generic.sample stream s).card := by
      rw [← ht]; exact Finset.card_le_card (Generic.sample_mono hts)
    have := hg L hL _ hSL hcard
    exact ⟨hs ▸ this.1, hs ▸ this.2⟩
  · rintro ⟨gen, d, hgen⟩
    refine ⟨d, (uniformlyGeneratableAt_iff_mGeneratable_proof hH d).2 ?_⟩
    refine ⟨fun S => gen S.card (fun j : Fin S.card => (S.equivFin.symm j).1), ?_⟩
    intro L hL S hSL hd
    obtain ⟨a, ha⟩ := (hH L hL).nonempty
    let stream : ℕ → X := fun n =>
      if h : n < S.card then (S.equivFin.symm ⟨n, h⟩).1 else a
    have hfun : (fun j : Fin S.card => stream j) = fun j => (S.equivFin.symm j).1 := by
      funext j
      simp [stream, j.isLt]
    have hsample : Generic.sample stream S.card = S := by
      rw [← Generic.sequenceSample_prefix, hfun, Generic.sequenceSample_equivFin_symm]
    have hin : Generic.StreamIn stream L := by
      rintro _ ⟨n, rfl⟩
      by_cases h : n < S.card
      · simp only [stream, dif_pos h]
        exact hSL (S.equivFin.symm ⟨n, h⟩).2
      · simp only [stream, dif_neg h]
        exact ha
    obtain ⟨r, hrle, hr⟩ := Generic.exists_sample_card_eq_of_le
      (stream := stream) (t := S.card) (k := d) (by rw [hsample]; exact hd)
    have := hgen L hL stream hin r hr S.card hrle
    have hout : Generic.output gen stream S.card =
        gen S.card (fun j : Fin S.card => (S.equivFin.symm j).1) := by
      change gen S.card (fun j : Fin S.card => stream j) = _
      rw [hfun]
    unfold Generic.CorrectAt at this
    rw [hout, hsample] at this
    exact ⟨this.1, this.2⟩

/-! ## Identification -/

theorem identifiableInLimit_iff_extensionallyIdentifiable_proof [Countable X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    IdentifiableInLimit H ↔ Angluin.ExtensionallyIdentifiable H := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun σ => A (dedupLeft σ), fun L hL p hp => ?_⟩
    obtain ⟨e, c, he, hmono, hunb, hdd⟩ := exists_dedup_enumeration (hH L hL) hp
    obtain ⟨n₀, hn₀⟩ := hA L hL e he
    obtain ⟨m, hm⟩ := hunb n₀
    refine ⟨L, rfl, m, fun t ht => ?_⟩
    change A (dedupLeft (textPrefix p t)) = L
    rw [hdd t]
    exact hn₀ _ (hm.trans (hmono ht))
  · rintro ⟨M, hM⟩
    refine ⟨M, fun K hK e he => ?_⟩
    obtain ⟨name, hname, T, hT⟩ := hM K hK e he.2
    exact ⟨T, fun n hn => (hT n hn).trans hname⟩

/-! ## Stable generation -/

theorem stablyGeneratable_range_iff_p05_proof [Infinite X]
    {F : Generic.LanguageFamily X} (hF : ∀ i, (F i).Infinite) :
    StablyGeneratable (Set.range F) ↔
      ∃ G : BreadthCharacterizations.SupportAlgorithm X,
        BreadthCharacterizations.IsStableGenerator G F ∧
          BreadthCharacterizations.SampleAllowingInfiniteCoverage G F := by
  constructor
  · rintro ⟨G, hG⟩
    have main : ∀ z (p : ℕ → X), Generic.Presents p (F z) → ∃ T : ℕ, ∃ S : Set X,
        S ⊆ F z ∧ ∀ t, T ≤ t → G (dedupLeft (textPrefix p t)) = S := by
      intro z p hp
      obtain ⟨e, c, he, hmono, hunb, hdd⟩ := exists_dedup_enumeration (hF z) hp
      obtain ⟨n₀, hn₀⟩ := hG (F z) ⟨z, rfl⟩ e he
      obtain ⟨m, hm⟩ := hunb n₀
      refine ⟨m, G.toFun (textPrefix e n₀), (hn₀ n₀ le_rfl).2, fun t ht => ?_⟩
      rw [hdd t]
      exact (hn₀ _ (hm.trans (hmono ht))).1
    refine ⟨fun σ => G (dedupLeft σ), ?_, ?_⟩
    · intro z p hp
      obtain ⟨T, S, -, hS⟩ := main z p hp
      refine ⟨T, fun n n' hn hn' => ?_⟩
      exact (hS n hn).trans (hS n' hn').symm
    · intro z p hp
      obtain ⟨T, S, hSF, hS⟩ := main z p hp
      refine ⟨T, fun t ht => ?_⟩
      have h1 : BreadthCharacterizations.supportAt (fun σ => G (dedupLeft σ)) p t = S := hS t ht
      rw [h1]
      refine ⟨hSF, ?_⟩
      rw [← hS t ht]
      exact G.infinite_toFun _
  · rintro ⟨G, hst, hcov⟩
    refine ⟨Generator.ofFun G, ?_⟩
    rintro K ⟨z, rfl⟩ e he
    obtain ⟨T₁, hT₁⟩ := hst z e he.2
    obtain ⟨T₂, hT₂⟩ := hcov z e he.2
    have hinf : ∀ n, T₂ ≤ n → (G (textPrefix e n)).Infinite := fun n hn => (hT₂ n hn).2
    refine ⟨max T₁ T₂, fun n hn => ?_⟩
    have hn1 : T₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : T₂ ≤ n := le_trans (le_max_right _ _) hn
    have hm1 : T₁ ≤ max T₁ T₂ := le_max_left _ _
    have hm2 : T₂ ≤ max T₁ T₂ := le_max_right _ _
    have hEq : G (textPrefix e n) = G (textPrefix e (max T₁ T₂)) :=
      hT₁ n (max T₁ T₂) hn1 hm1
    rw [Generator.ofFun_apply_of_infinite (hinf n hn2),
      Generator.ofFun_apply_of_infinite (hinf _ hm2)]
    exact ⟨hEq, (hT₂ _ hm2).1⟩

/-! ## Query feedback -/

theorem limitGeneratableWithQueries_iff_sourceSetQueryGeneratable_proof
    [Countable X] [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H) :
    LimitGeneratableWithQueries H ↔ FeedbackQueries.SourceSetQueryGeneratable H :=
  (stableQ_iff_limitQ_iff_innerCover hH).2.trans
    (FeedbackQueries.Results.theorem_3_4 H hH).symm

end GenLimit.StableCertifiableGeneration
