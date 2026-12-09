import GenLimit.Paper31_BoundedMemory.FullHistoryInterfaces
import GenLimit.Paper31_BoundedMemory.TemporalDensities
import GenLimit.Paper31_BoundedMemory.CountableIdentification
import Mathlib.Combinatorics.SetFamily.LYM

/-! # Bounded memory: additional results

Paper-facing statements for source items outside `Results/Overview.lean`:
Definition 5's three output interfaces, Fact 4.5, the temporal aggregates of
Definition 8 with their memoryless collapse and Remark 4.9, the transports of
Lemmas 4.3, 4.4, 4.8 and A.3 to every countable universe, Lemmas 4.7 and 4.12
in the fixed ambient order, and the two boundaries stated after Theorem 5.2.

As in `Overview`, a countable universe with its canonical ordering is an
enumeration `e : α ≃ ℕ`; a target inherits the order of its ranks.
-/

namespace GenLimit.BoundedMemory.Results

open Set Function Filter GenLimit.KleinbergWei

variable {α : Type*}

/-! ## Definition 5 -/

/-- Definition 5.  Full-history element generation is the Core notion of
generation in the limit; over an infinite universe, set generation (infinite
target subsets, freshness not required) is equivalent to Core set generation
and implies element generation; index generation is a special case of set
generation. -/
theorem definition_5 [Infinite α] (H : Set (Set α)) :
    (FullHistoryElementGenerable H ↔ Generic.GeneratableInLimit H) ∧
    (FullHistorySetGenerable H ↔ Generic.SetGeneratableInLimit H) ∧
    (FullHistorySetGenerable H → FullHistoryElementGenerable H) ∧
    (∀ {ι : Type*} (langs : ι → Set α), Set.range langs = H →
      FullHistoryIndexGenerable langs → FullHistorySetGenerable H) := by
  refine ⟨fullHistoryElementGenerable_iff_generatableInLimit H,
    fullHistorySetGenerable_iff_setGeneratableInLimit H,
    fullHistorySetGenerable_elementGenerable, ?_⟩
  intro ι langs hH h
  exact hH ▸ h.setGenerable

/-! ## Definition 8 and Remark 4.9 -/

/-- Definition 8's four temporal aggregates are ordered, and the selected
`limsup_t μ_up(G_t; K)` is the weakest of them. -/
theorem definition_8_temporal_aggregates (K : OrderedLanguage) (outputs : ℕ → Set ℕ) :
    temporalLiminfLowerDensity K outputs ≤ temporalLimsupLowerDensity K outputs ∧
    temporalLiminfLowerDensity K outputs ≤ temporalLiminfUpperDensity K outputs ∧
    temporalLimsupLowerDensity K outputs ≤ temporalLimsupUpperDensity K outputs ∧
    temporalLiminfUpperDensity K outputs ≤ temporalLimsupUpperDensity K outputs :=
  temporal_aggregates_le K outputs

/-- The collapse stated after Definition 8, for memoryless generators in the
fixed order of `ℕ`: the two lower-density aggregates have minimax value `0`
for every size `k ≥ 3`, the `liminf` of upper density has value `0` for every
size `k ≥ 2`, while the selected aggregate keeps the value of Theorem 4.1. -/
theorem memoryless_temporal_density_collapse (k : ℕ) :
    (3 ≤ k → fixedMemorylessAggregateValue temporalLiminfLowerDensity k = 0) ∧
    (3 ≤ k → fixedMemorylessAggregateValue temporalLimsupLowerDensity k = 0) ∧
    (2 ≤ k → fixedMemorylessAggregateValue temporalLiminfUpperDensity k = 0) ∧
    (1 ≤ k → fixedMemorylessAggregateValue temporalLimsupUpperDensity k =
      1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ)) :=
  ⟨fun hk => (fixedMemoryless_lower_aggregates_collapse k hk).1,
    fun hk => (fixedMemoryless_lower_aggregates_collapse k hk).2,
    fixedMemoryless_liminfUpper_collapse k,
    fixedMemorylessAggregateValue_limsupUpper k⟩

/-- Remark 4.9: one countable collection defeats every positive uniform
`limsup` upper-density guarantee of a memoryless generator. -/
theorem remark_4_9 :
    ∃ H : Set (Set ℕ), H.Countable ∧ (∀ K ∈ H, K.Infinite) ∧
      ∀ G : MemorylessSetGenerator ℕ, IsFinitelyRepeatingMemorylessGenerator G H →
        ∀ σ : ℝ, 0 < σ →
          ∃ K ∈ H, ∃ hK : K.Infinite, ∃ s : ℕ → ℕ,
            Generic.Presents s K ∧ FinitelyRepeating s ∧
              memorylessRunUpperDensity (OrderedLanguage.canonical K hK) G s < σ :=
  remark_4_9_no_uniform_positive_upper_density

/-! ## Fact 4.5 -/

/-- Fact 4.5 (Sperner's theorem): the largest antichain in the power set of an
`n`-element set has exactly `n choose ⌊n/2⌋` members. -/
theorem fact_4_5 (S : Type*) [Fintype S] [DecidableEq S] :
    IsGreatest
      {m : ℕ | ∃ 𝒜 : Finset (Finset S),
        IsAntichain (· ⊆ ·) (𝒜 : Set (Finset S)) ∧ 𝒜.card = m}
      ((Fintype.card S).choose (Fintype.card S / 2)) := by
  refine ⟨⟨Finset.powersetCard (Fintype.card S / 2) Finset.univ, ?_, ?_⟩, ?_⟩
  · exact (Set.sized_powersetCard _ _).isAntichain
  · rw [Finset.card_powersetCard, Finset.card_univ]
  · rintro m ⟨𝒜, h𝒜, rfl⟩
    exact h𝒜.sperner

/-! ## Lemmas 4.3, 4.4, 4.8 and A.3 on every countable universe -/

/-- Lemma 4.3 on any enumerated universe, in any ordering of the target's
ranks (in particular the inherited canonical one). -/
theorem lemma_4_3_countable (e : α ≃ ℕ) {m : ℕ} (K : Set α)
    (O : OrderedLanguage) (hO : O.carrier = e '' K)
    (pieces : Fin (m + 1) → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (pieces i) (pieces j))
    (hcover : (⋃ i, pieces i) = K) (hinf : ∀ i, (pieces i).Infinite)
    (G : MemorylessSetGenerator α)
    (hG : ∀ i, RankedUniverse.RepetitionFreeOn G (pieces i))
    (s : ℕ → α) (hp : Generic.Presents s K) (hs : Injective s) :
    ∃ T, ∀ t, T ≤ t →
      O.lowerDensity (e '' G (s t)) ≤
        maximumPartitionLowerDensity O (fun i => e '' pieces i) :=
  RankedUniverse.partition_lower_density_bound e K O hO pieces hdisj hcover hinf G hG s hp hs

/-- Lemma 4.4 on any enumerated universe, in any ordering of the target's
ranks. -/
theorem lemma_4_4_countable (e : α ≃ ℕ) (K : Set α) (O : OrderedLanguage)
    (hO : O.carrier = e '' K) (m : ℕ) (hm : 2 ≤ m) :
    ∃ pieces : Fin m → Set α,
      (∀ i j, i ≠ j → Disjoint (pieces i) (pieces j)) ∧
      (⋃ i, pieces i) = K ∧
      (∀ i, (pieces i).Infinite) ∧
      (∀ i, O.lowerDensity (e '' pieces i) = 0) :=
  RankedUniverse.zero_density_partition e K O hO m hm

/-- Lemma 4.8 on any enumerated universe: the generator has infinite outputs,
succeeds on finitely repeating presentations, and in every ordering of the
target's ranks attains the reciprocal Sperner value infinitely often. -/
theorem lemma_4_8_countable (e : α ≃ ℕ) {n : ℕ} (langs : Fin (n + 1) → Set α) :
    ∃ G : MemorylessSetGenerator α,
      (∀ x, (G x).Infinite) ∧
      IsFinitelyRepeatingMemorylessGenerator G (Set.range langs) ∧
      ∀ (target : Fin (n + 1)) (O : OrderedLanguage),
        O.carrier = e '' langs target →
        ∀ s : ℕ → α, Generic.Presents s (langs target) →
          ∃ᶠ t : ℕ in atTop,
            1 / (Nat.choose n (n / 2) : ℝ) ≤ O.upperDensity (e '' G (s t)) :=
  RankedUniverse.sperner_achievability e langs

/-- Lemma A.3 on any enumerated universe, cofinal in the canonical order
`x ≺ y ↔ e x < e y`. -/
theorem lemma_A_3_countable (e : α ≃ ℕ) {N : ℕ} (langs : Fin (N + 1) → Set α)
    (hinf : ∀ i, (langs i).Infinite) :
    ∃ cells : Fin (N + 1) → Set α,
      (∀ i, (cells i).Infinite ∧ cells i ⊆ langs i) ∧
      Pairwise (Disjoint on cells) ∧
      ∀ i x, ∃ y ∈ cells i, e x < e y :=
  RankedUniverse.cofinal_cells e langs hinf

/-! ## Lemmas 4.7 and 4.12 in the fixed ambient order -/

/-- Lemma 4.7 with the ambient order fixed before the family. -/
theorem lemma_4_7_fixed_order (e : α ≃ ℕ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (L : RankedUniverse.Family α k) (i : Fin k), ∀ G : MemorylessSetGenerator α,
      IsFinitelyRepeatingMemorylessGenerator G (Set.range L.lang) →
      ∀ s, Generic.Presents s (L.lang i) → Injective s →
        ∃ T, ∀ t, T ≤ t →
          (OrderedLanguage.canonical ((L.map e).lang i) ((L.map e).infinite i)).upperDensity
            (e '' G (s t)) ≤ 1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ) :=
  RankedUniverse.sperner_hard_instance e k hk

/-- Lemma 4.12 with the ambient order fixed before the family, the target, the
repetition-free presentation and the window width. -/
theorem lemma_4_12_fixed_order (e : α ≃ ℕ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (L : RankedUniverse.Family α k) (i : Fin k) (s : ℕ → α) (hs : Injective s),
      Generic.Presents s (L.lang i) ∧
      ∀ W, 0 < W → ∀ G : WindowSetGenerator α W,
        (∀ a, IsRepetitionFreeWindowGeneratorOn G (L.lang a)) →
        ∃ T, ∀ start, T ≤ start →
          (OrderedLanguage.canonical ((L.map e).lang i) ((L.map e).infinite i)).upperDensity
              (e '' G (windowAt s hs start W)) ≤
            1 / (Nat.choose (k - 1) ((k - 1) / 2) : ℝ) :=
  RankedUniverse.window_hard_instance e k hk

/-! ## Boundaries after Theorem 5.2 -/

/-- The countable extension of Theorem 5.2: an `ω`-type enumeration extending
strict almost-containment (so every target has finitely many predecessors)
makes the collection incrementally approximately identifiable. -/
theorem theorem_5_2_countable_extension {ι : Type*} (langs : ι → Set α)
    (rank : ι ≃ ℕ)
    (hTopo : ∀ {i j}, StrictAlmostContained (langs i) (langs j) → rank i < rank j) :
    IncrementallyApproximatelyIdentifiableIndexed langs :=
  countable_finite_predecessor_extension langs rank hTopo

/-- The weak Angluin boundary after Theorem 5.2. -/
theorem weak_angluin_boundary [Countable α] {ι : Type*} (langs : ι → Set α)
    (hne : ∀ i, (langs i).Nonempty) (hviolate : ¬WeakAngluinCondition langs) :
    ¬FullInformationApproximatelyIdentifiable langs ∧
      ¬IncrementallyApproximatelyIdentifiableIndexed langs :=
  weak_angluin_obstruction langs hne hviolate

end GenLimit.BoundedMemory.Results
