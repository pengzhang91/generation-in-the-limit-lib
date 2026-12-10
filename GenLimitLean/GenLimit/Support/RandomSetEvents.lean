import GenLimit.Core.ClassGeneration
import GenLimit.Core.ClosureDimension
import GenLimit.Support.DifferentialPrivacy

/-!
# Events of a random subset of a countable type

For a countable type `X`, with the product (cylinder) σ-algebra on `Set X`:
`{Z | Z ⊆ L}` and `{Z | Z.Infinite ∧ Z ⊆ L}` are measurable, a random subset
that contains no point outside `L` with positive probability lies in `L`
almost surely, and two almost-sure measurable events hold together almost
surely.

Paper-independent; first used for P45 (Di Wang and Peng Ye), whose mechanisms
output random subsets of the domain.
-/

namespace GenLimit.Support.RandomSetEvents

open MeasureTheory

universe u

variable {X : Type u}

/-- `{Z | Z ⊆ L}` is measurable. -/
theorem measurableSet_setOf_subset [Countable X] (L : Set X) :
    MeasurableSet {Z : Set X | Z ⊆ L} := by
  have : {Z : Set X | Z ⊆ L} = ⋂ x ∈ Lᶜ, {Z : Set X | x ∉ Z} := by
    ext Z
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h x hx hxZ => hx (h hxZ), fun h x hxZ => by_contra fun hx => h x hx hxZ⟩
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun x _ => measurableSet_notMem x

/-- If no point outside `L` is output with positive probability, the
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

end GenLimit.Support.RandomSetEvents
