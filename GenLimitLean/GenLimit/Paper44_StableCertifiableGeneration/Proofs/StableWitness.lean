import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Dimensions

/-!
# Theorem 3.4: stable generation and finite witnesses

* If direction: from an assignment satisfying conditions (1) and (2), the
  generator `witnessGenerator` outputs the common core of the languages
  sharing the witness of any consistent language whose witness has been
  observed. Every witness is then a stable generation teaching set
  (Definition 5.3), which also gives `SGTD ≤ SNC⁺` in Theorem 5.7.
* Only-if direction: the phase construction of the paper. For each target
  `L`, phases alternately add the least unseen element of `L` and the least
  repetition-free continuation over the unseen part of `L` that changes the
  output. Stability forces termination, and the canonical choices make the
  constructions of two mutually consistent languages coincide.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

/-! ## If direction -/

/-- The generator of the if direction of Theorem 3.4: if some `L ∈ H` has
`T L ⊆ supp σ ⊆ L`, output the common core of all languages sharing the
witness `T L` (for an arbitrarily chosen such `L`); otherwise output `X`. -/
noncomputable def witnessGenerator [Infinite X] (H : Set (Set X))
    (T : Set X → Finset X) : Generator X :=
  Generator.ofFun fun σ => by
    classical
    exact if h : ∃ L, L ∈ H ∧ (↑(T L) : Set X) ⊆ supp σ ∧ supp σ ⊆ L then
      Generic.subclassCore {L' | L' ∈ H ∧ T L' = T (Classical.choose h)}
    else Set.univ

/-- Under conditions (1) and (2), every witness `T K` is a stable generation
teaching set of `K` for `witnessGenerator H T`. -/
theorem witnessGenerator_teachingSet [Infinite X] {H : Set (Set X)}
    {T : Set X → Finset X} (hT : IsStableWitnessAssignment H T) {K : Set X}
    (hK : K ∈ H) : IsStableGenerationTeachingSet (witnessGenerator H T) K (T K) := by
  sorry

/-- A generator for which every target has a stable generation teaching set
is a stable generator. -/
theorem isStableGenerator_of_teachingSets {G : Generator X} {H : Set (Set X)}
    (hG : ∀ K ∈ H, ∃ T, IsStableGenerationTeachingSet G K T) :
    IsStableGenerator G H := by
  sorry

/-- A generator for which every target has a generation teaching set is a
generator in the limit. -/
theorem isLimitGenerator_of_teachingSets {G : Generator X} {H : Set (Set X)}
    (hG : ∀ K ∈ H, ∃ T, IsGenerationTeachingSet G K T) :
    IsLimitGenerator G H := by
  sorry

/-- Theorem 3.4, if direction. -/
theorem stablyGeneratable_of_assignment [Infinite X] {H : Set (Set X)}
    {T : Set X → Finset X} (hT : IsStableWitnessAssignment H T) :
    StablyGeneratable H :=
  ⟨witnessGenerator H T, isStableGenerator_of_teachingSets fun _ hK =>
    ⟨_, witnessGenerator_teachingSet hT hK⟩⟩

/-! ## Only-if direction -/

/-- Theorem 3.4, only-if direction, with the locking property (3) of the
canonical sequences: for a stable generator `G`, there is an assignment `T`
satisfying (1) and (2), and each `T L` is the support of a repetition-free
sequence `σ ∈ L*` such that no repetition-free continuation over `L ∖ T L`
changes the output, which is contained in `L`. -/
theorem exists_assignment_of_stable [Countable X] {H : Set (Set X)}
    (hH : Generic.UUS H) {G : Generator X} (hG : IsStableGenerator G H) :
    ∃ T : Set X → Finset X, IsStableWitnessAssignment H T ∧
      ∀ L ∈ H, ∃ σ : List X, σ.Nodup ∧ supp σ = ↑(T L) ∧
        ∀ ρ : List X, ρ.Nodup → supp ρ ⊆ L \ supp σ →
          G (σ ++ ρ) = G σ ∧ G σ ⊆ L := by
  sorry

/-- Theorem 3.4. -/
theorem stablyGeneratable_iff_assignment [Countable X] [Infinite X]
    {H : Set (Set X)} (hH : Generic.UUS H) :
    StablyGeneratable H ↔ ∃ T : Set X → Finset X, IsStableWitnessAssignment H T := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨T, hT, -⟩ := exists_assignment_of_stable hH hG
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    exact stablyGeneratable_of_assignment hT

end GenLimit.StableCertifiableGeneration
