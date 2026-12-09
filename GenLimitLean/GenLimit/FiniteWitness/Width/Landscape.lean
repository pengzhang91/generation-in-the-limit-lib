import GenLimit.FiniteWitness.Width.BeyondEUC
import GenLimit.FiniteWitness.Width.ApproachTree
import GenLimit.FiniteWitness.Width.DisjointSum

/-!
# Beyond both earlier cover conditions

The separating class of `BeyondEUC` is a finite union of EUC classes without an increasing EUC
cover, and the approach tree of `ApproachTree` is the reverse. The two cover conditions of
Li--Raman--Tewari are therefore incomparable. Placed on disjoint universes, the two classes
form a generatable class of width one that satisfies neither condition.
-/

namespace GenLimit.FiniteWitness.Landscape

open GenLimit.FiniteWitness

/-- The cover conditions of Theorems 42 and 44 of Li--Raman--Tewari are incomparable. -/
theorem cover_conditions_incomparable :
    (IsFiniteEUCUnion BeyondEUC.family ∧ ¬ HasIncreasingEUCCover BeyondEUC.family) ∧
      (HasIncreasingEUCCover ApproachTree.family ∧ ¬ IsFiniteEUCUnion ApproachTree.family) :=
  ⟨⟨BeyondEUC.isFiniteEUCUnion, BeyondEUC.not_hasIncreasingEUCCover⟩,
    ⟨ApproachTree.hasIncreasingEUCCover, ApproachTree.not_isFiniteEUCUnion⟩⟩

/-- The universe of the combined class. -/
abbrev Point := BeyondEUC.Point ⊕ ApproachTree.Point

/-- The two separating classes on disjoint universes. -/
def combined : Set (Set Point) := sumClass BeyondEUC.family ApproachTree.family

/-- The transported singleton witnesses. -/
noncomputable def assignment : Set Point → Finset Point :=
  sumAssignment BeyondEUC.family ApproachTree.family BeyondEUC.assignment
    ApproachTree.assignment

theorem combined_uus : Generic.UUS combined :=
  sumClass_uus BeyondEUC.family_uus ApproachTree.family_uus

theorem assignment_valid : Valid combined assignment := by
  refine Valid.sum BeyondEUC.assignment_valid ApproachTree.assignment_valid
    BeyondEUC.family_uus ?_ ?_
  · rintro L (⟨j, rfl⟩ | ⟨f, rfl⟩)
    · rw [BeyondEUC.assignment_block]
      exact Finset.singleton_nonempty _
    · rw [BeyondEUC.assignment_upper]
      exact Finset.singleton_nonempty _
  · rintro L ⟨s, rfl⟩
    rw [ApproachTree.assignment_target]
    exact Finset.singleton_nonempty _

theorem assignment_card {M : Set Point} (hM : M ∈ combined) : (assignment M).card ≤ 1 := by
  rcases hM with ⟨L, hL, rfl⟩ | ⟨L, ⟨s, rfl⟩, rfl⟩
  · simp only [assignment, sumAssignment_inl hL, Finset.card_map]
    exact BeyondEUC.assignment_card L
  · have hs : ApproachTree.target s ∈ ApproachTree.family := ⟨s, rfl⟩
    rw [assignment, sumAssignment_inr BeyondEUC.family_uus hs, Finset.card_map,
      ApproachTree.assignment_target, Finset.card_singleton]

/-- The combined class has separation width exactly one. -/
theorem width_eq_one : separationWidth combined = finiteValue 1 := by
  refine width_eq_finite_of_bounds ⟨assignment, assignment_valid, fun M hM => assignment_card hM⟩
    ?_
  intro q hq
  by_contra hlt
  have hq0 : q = 0 := by omega
  subst hq0
  have h0 : BeyondEUC.block 0 ∈ BeyondEUC.family := Or.inl ⟨0, rfl⟩
  have h1 : ApproachTree.target [] ∈ ApproachTree.family := ⟨[], rfl⟩
  have hcore := (bounded_zero_iff_core_infinite combined).mp hq
  rw [show combined = sumClass BeyondEUC.family ApproachTree.family from rfl,
    sumClass_core_empty h0 h1] at hcore
  exact hcore Set.finite_empty

theorem generatable : Generic.GeneratableInLimit combined :=
  (ordinary_iff_finiteWitnesses combined combined_uus).mpr assignment_valid.hasFiniteWitnesses

theorem not_hasIncreasingEUCCover : ¬ HasIncreasingEUCCover combined := by
  intro h
  obtain ⟨K, hmono, hcover, hEUC⟩ := HasIncreasingEUCCover.sum_left h
  exact BeyondEUC.no_increasing_euc_cover_of_subset K hmono hcover hEUC

theorem not_isFiniteEUCUnion : ¬ IsFiniteEUCUnion combined := by
  intro h
  obtain ⟨k, K, hcover, hEUC⟩ := IsFiniteEUCUnion.sum_right h
  refine ApproachTree.no_finite_euc_cover K hEUC Finset.univ [] (fun v _ => ?_)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ⟨v, rfl⟩)
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- A generatable class of width one that is neither an increasing union nor a finite union of
EUC classes. -/
theorem beyond_both :
    separationWidth combined = finiteValue 1 ∧ Generic.GeneratableInLimit combined ∧
      ¬ HasIncreasingEUCCover combined ∧ ¬ IsFiniteEUCUnion combined :=
  ⟨width_eq_one, generatable, not_hasIncreasingEUCCover, not_isFiniteEUCUnion⟩

end GenLimit.FiniteWitness.Landscape
