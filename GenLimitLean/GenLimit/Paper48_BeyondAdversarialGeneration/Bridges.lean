import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Overview
import GenLimit.Paper10_UnionClosednessOfLanguageGeneration.Results.Overview
import GenLimit.Bridges.Paper01ToPaper02
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.NonuniformNoRepetition
import GenLimit.Core.OnlineGeneration
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Dedup

/-!
# Beyond adversarial generation: bridges

Links between the paper-local models and the library:
* P10 (Hanneke–Karbasi–Mehrotra–Velegkas): the paper's adversarial model with
  repetition is literally P10's generation on injective presentations; P10's
  union counterexample is the input of Theorem 3.8.
* Core `ClassGeneration`: Core's all-presentations generation in the limit
  (repeated inputs allowed) implies the adversarial model; P02's uniform and
  non-uniform generation give neutral and active `k`-generation.
* P01 (Kleinberg–Mullainathan) and P04 (Charikar–Pabbaraju): countable
  collections are adversarially generatable, even without repetition.
* P38 (same authors): `FiniteErrorGeneratable` is the adversarial model with
  repetition, and P38's `NoOutputRepetitions` gives the paper's no-repetition
  model.
* Core `OnlineGeneration` (universe `ℕ`): `FreshGeneratesInLimit` and
  `NovelGeneratesInLimit` are the two correctness regimes along one stream.
* Core `NaturalDensity`: on `ℕ` with the natural order, the enumeration
  induced by the global ordering is `OrderedLanguage.increasing`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Bridges

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-! ## P10 and Core class generation -/

/-- The paper's adversarial model with repetition (Definition 2.6) is P10's
generation in the limit on injective presentations. -/
theorem adversariallyGenerates_R_iff_P10 {G : Generic.Generator α}
    {C : Generic.LanguageClass α} :
    AdversariallyGenerates .R G C ↔
      UnionClosedness.IsLimitGeneratorOnInjectivePresentations G C := by
  constructor
  · intro h L hL x hinj hP
    exact h L hL x ⟨hinj, hP⟩
  · intro h L hL x hx
    exact h L hL x hx.1 hx.2

theorem adversariallyGeneratable_R_iff_P10 {C : Generic.LanguageClass α} :
    AdversariallyGeneratable .R C ↔
      UnionClosedness.GeneratableInLimitOnInjectivePresentations C :=
  exists_congr fun _ => adversariallyGenerates_R_iff_P10

/-- Core's generation in the limit, which also allows repeated inputs,
implies the paper's adversarial model. -/
theorem adversariallyGeneratable_R_of_generatableInLimit {C : Generic.LanguageClass α}
    (h : Generic.GeneratableInLimit C) : AdversariallyGeneratable .R C := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, adversariallyGenerates_R_iff_P10.mpr
    (UnionClosedness.isLimitGeneratorOnInjectivePresentations_of_isLimitGenerator hG)⟩

/-- Conversely, for infinite languages over a countable universe, repeated
inputs do not matter: run the generator on the duplicate-free history. -/
theorem generatableInLimit_of_adversariallyGeneratable_R [Countable α]
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (h : AdversariallyGeneratable .R C) :
    Generic.GeneratableInLimit C := by
  obtain ⟨G, hG⟩ := h
  exact ⟨Proofs.dedupGen G, Proofs.dedupGen_isLimitGenerator hU hG⟩

/-! ## P02: uniform and non-uniform generation -/

/-- A P02 uniform generator with threshold `d` neutrally `d`-generates, for
every global ordering. -/
theorem neutrallyKGenerates_of_isUniformGeneratorAt (ord : GlobalOrder α)
    {G : Generic.Generator α} {C : Generic.LanguageClass α} {d : ℕ}
    (h : Generic.IsUniformGeneratorAt G C d) : NeutrallyKGenerates .R ord d G C := by
  intro L hL x hx t ht
  exact h L hL x (Generic.streamIn_of_presents hx.1.2) d
    (Generic.sample_card_of_injective x hx.1.1 d) t ht

/-- A P02 uniform generator with threshold `d` adversarially generates in the
limit. -/
theorem adversariallyGenerates_of_isUniformGeneratorAt {G : Generic.Generator α}
    {C : Generic.LanguageClass α} {d : ℕ} (h : Generic.IsUniformGeneratorAt G C d) :
    AdversariallyGenerates .R G C := by
  intro L hL x hx
  exact ⟨d, h L hL x (Generic.streamIn_of_presents hx.2) d
    (Generic.sample_card_of_injective x hx.1 d)⟩

/-- P02 uniform generatability implies active uniform generatability. -/
theorem activelyUniformlyGeneratable_of_uniformlyGeneratable [Countable α]
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (h : Generic.UniformlyGeneratable C) :
    ActivelyUniformlyGeneratable .R C := by
  obtain ⟨G, d, hG⟩ := h
  refine ⟨d, G, fun L hL => ?_⟩
  have hx : HallucinationRates.Enumeration (Support.infiniteEnumeration L (hU L hL)) L :=
    ⟨Support.infiniteEnumeration_injective L (hU L hL),
      Support.infiniteEnumeration_presents L (hU L hL)⟩
  exact ⟨_, hx, fun t ht => hG L hL _ (Generic.streamIn_of_presents hx.2) d
    (Generic.sample_card_of_injective _ hx.1 d) t ht⟩

/-- The paper's remark (p. 5) that non-uniform generation is redundant in the
neutral model: P02 non-uniform generatability gives neutral generation in the
limit. -/
theorem neutrallyGeneratable_of_nonuniformlyGeneratable (ord : GlobalOrder α)
    {C : Generic.LanguageClass α} (hU : Generic.UUS C) (h : Generic.NonuniformlyGeneratable C) :
    NeutrallyGeneratable .R ord C :=
  neutrallyGeneratable_of_adversarially .R ord
    (adversariallyGeneratable_R_of_generatableInLimit (Generic.nonuniform_implies_limit hU h))

/-! ## P01 and P04: countable collections -/

/-- KM's theorem (P01) in this paper's adversarial model. -/
theorem oracleFamily_adversariallyGeneratable (O : OracleFamily) :
    AdversariallyGeneratable .R (Set.range O.language) :=
  adversariallyGeneratable_R_of_generatableInLimit (KM.SetInterface.range_generatableInLimit O)

/-- P04's no-repetition refinement: a countable collection of infinite
languages over a countable universe is adversarially generatable in the limit
without repetition (used in Theorem 5.2). -/
theorem countable_adversariallyGeneratable_NR [Countable α] [Infinite α]
    (F : Generic.LanguageFamily α) (hF : ∀ i, (F i).Infinite) :
    AdversariallyGeneratable .NR (Set.range F) :=
  Proofs.adversariallyGeneratable_NR_of_family F hF

/-! ## P38 (Panigrahi–Wei–Zhang, hallucination rates) -/

/-- P38's finite-error generation is the adversarial model with repetition
(P38's generators are fresh by construction; the universe must be infinite
for a fresh generator to exist). -/
theorem adversariallyGeneratable_R_iff_finiteErrorGeneratable [Infinite α]
    {C : Generic.LanguageClass α} :
    AdversariallyGeneratable .R C ↔ HallucinationRates.FiniteErrorGeneratable C := by
  constructor
  · rintro ⟨G0, hG0⟩
    obtain ⟨G, hG, hfresh⟩ := adversarial_fresh_normalization hG0
    refine ⟨⟨G, fun t xs hmem => ?_⟩, fun K hK x hx => ?_⟩
    · obtain ⟨i, hi⟩ := Generic.mem_sequenceSample_iff.mp hmem
      exact hfresh t xs ⟨i, hi⟩
    · obtain ⟨T, hT⟩ := hG K hK x hx
      exact Filter.eventually_atTop.mpr ⟨T, fun n hn => (hT (n + 1) (by omega)).1⟩
  · rintro ⟨G, hG⟩
    refine ⟨G.run, fun K hK x hx => ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hG K hK x hx)
    refine ⟨N + 1, fun t ht => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    exact ⟨hN n (by omega), HallucinationRates.prediction_fresh G x n⟩

/-- A P38 generator with finite error and no output repetitions generates in
the paper's no-repetition adversarial model. -/
theorem adversariallyGenerates_NR_of_noOutputRepetitions
    {G : HallucinationRates.FreshGenerator α} {C : Generic.LanguageClass α}
    (hG : HallucinationRates.FiniteErrorGenerates G C)
    (hrep : HallucinationRates.NoOutputRepetitions G) :
    AdversariallyGenerates .NR G.run C := by
  intro L hL x hx
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hG L hL x hx)
  refine ⟨N + 1, fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  refine ⟨⟨hN n (by omega), HallucinationRates.prediction_fresh G x n⟩, ?_⟩
  intro s hs hst heq
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have hmn : m = n := hrep x hx.1 (a₁ := m) (a₂ := n) heq
  omega

/-- Appendix D's lower density of the output set is P38's lower breadth
(Definition 2.3 of P38), for the same fresh generator and enumeration. -/
theorem outputLowerDensity_eq_lowerBreadth (G : HallucinationRates.FreshGenerator ℕ)
    (K : Set ℕ) (hK : K.Infinite) (x : ℕ → ℕ) :
    outputLowerDensity G.run K hK x = HallucinationRates.lowerBreadth G K hK x :=
  rfl

/-- All infinite subsets of `ℕ` are not adversarially generatable, even with
repetition (P38's Theorem 1.3 gives this directly). Derived here from
Theorems 3.2 and 3.9. -/
theorem allInfinite_not_adversariallyGeneratable : ¬ AdversariallyGeneratable .R allInfinite := by
  intro h
  exact theorem_3_2_witness
    (activelyGeneratable_of_adversarially .NR (fun _ hL => hL) ((theorem_3_9 allInfinite).mpr h))

/-! ## Core online generation (universe `ℕ`) -/

/-- Along one stream, eventual correctness with repetition is Core's
`FreshGeneratesInLimit` of the output stream. -/
theorem eventuallyCorrect_R_iff_freshGeneratesInLimit (G : Generic.Generator ℕ) (L : Set ℕ)
    (x : ℕ → ℕ) :
    EventuallyCorrect .R G L x ↔ FreshGeneratesInLimit x (fun t => Generic.output G x t) L := by
  simp [EventuallyCorrect, CorrectIn, Generic.CorrectAt, FreshGeneratesInLimit]

/-- Along one stream, eventual correctness without repetition is Core's
`NovelGeneratesInLimit` of the outputs at times `t + 1` (Core's round `t`
sees `t + 1` inputs). -/
theorem eventuallyCorrect_NR_iff_novelGeneratesInLimit (G : Generic.Generator ℕ) (L : Set ℕ)
    (x : ℕ → ℕ) :
    EventuallyCorrect .NR G L x ↔
      NovelGeneratesInLimit x (fun t => Generic.output G x (t + 1)) L := by
  have hs : ∀ (y : ℕ) (t : ℕ), y ∈ GenLimit.sample x t ↔ y ∈ Generic.sample x t := by
    intro y t
    rw [Generic.mem_sample_iff]
    simp [GenLimit.sample]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hT (t + 1) (by omega)
    refine ⟨h1, fun hm => h2 ((hs _ _).mp hm), fun s hs' => h3 (s + 1) (by omega) (by omega)⟩
  · rintro ⟨T, hT⟩
    refine ⟨T + 1, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hT u (by omega)
    refine ⟨⟨h1, fun hm => h2 ((hs _ _).mpr hm)⟩, fun s hs0 hsu => ?_⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact h3 s' (by omega)

/-! ## Core natural density: the induced enumeration on `ℕ` -/

/-- On `ℕ` with the natural order, the enumeration induced by the global
ordering is Core's increasing enumeration `Nat.nth (· ∈ K)`. -/
theorem isOrderedEnumeration_natOrder_iff {K : Set ℕ} (hK : K.Infinite) (x : ℕ → ℕ) :
    IsOrderedEnumeration natOrder x K ↔
      x = (KleinbergWei.OrderedLanguage.increasing K hK).enumeration := by
  constructor
  · rintro ⟨⟨-, hP⟩, hmono⟩
    have hx : StrictMono x := hmono
    refine (StrictMono.range_inj hx (Nat.nth_strictMono hK)).mp ?_
    rw [hP]
    exact (Nat.range_nth_of_infinite hK).symm
  · rintro rfl
    exact ⟨⟨Nat.nth_injective hK, Nat.range_nth_of_infinite hK⟩, Nat.nth_strictMono hK⟩

/-! ## P10's union counterexample (the input of Theorem 3.8) -/

/-- P10's union of a countable non-uniformly generatable class and an
uncountable uniformly generatable class on `ℤ` is not adversarially
generatable in the limit. -/
theorem p10_union_not_adversariallyGeneratable :
    ¬ AdversariallyGeneratable .R
      (UnionClosedness.theorem43SecondClass ∪ UnionClosedness.theorem43FirstClass) := by
  rw [adversariallyGeneratable_R_iff_P10]
  exact UnionClosedness.theorem_3_2_witness_standard.2.2.2.2

/-- The same union is neutrally generatable in the limit without repetition
for every global ordering of `ℤ` (the proof of Theorem 3.8). Derived from
Theorem 3.9 and Corollary 3.7. -/
theorem p10_union_neutrallyGeneratable (ord : GlobalOrder ℤ) :
    NeutrallyGeneratable .NR ord
      (UnionClosedness.theorem43SecondClass ∪ UnionClosedness.theorem43FirstClass) := by
  obtain ⟨_, hN, _, hU, _⟩ := UnionClosedness.theorem_3_2_witness_standard
  obtain ⟨hUN, hUU⟩ := UnionClosedness.theorem_3_2_witness_uus
  have h₁ : AdversariallyGeneratable .R UnionClosedness.theorem43SecondClass :=
    adversariallyGeneratable_R_of_generatableInLimit (Generic.nonuniform_implies_limit hUN hN)
  have h₂ : AdversariallyGeneratable .R UnionClosedness.theorem43FirstClass :=
    adversariallyGeneratable_R_of_generatableInLimit (Generic.uniform_implies_limit hUU hU)
  exact neutrallyGeneratable_union .NR ord
    (neutrallyGeneratable_of_adversarially .NR ord ((theorem_3_9 _).mpr h₁))
    (neutrallyGeneratable_of_adversarially .NR ord ((theorem_3_9 _).mpr h₂))

end GenLimit.BeyondAdversarialGeneration.Bridges
