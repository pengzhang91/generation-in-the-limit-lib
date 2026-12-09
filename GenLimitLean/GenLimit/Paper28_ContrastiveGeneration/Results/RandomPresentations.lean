import GenLimit.Paper28_ContrastiveGeneration.Results.Overview
import Mathlib.Probability.BorelCantelli

/-!
# Paper 28: random contrastive presentations (Definition E.3)

Definition E.3 of Li--Han--Jiang--Gao, *Contrastive Identification and
Generation in the Limit* (arXiv:2605.06211v1), and its exact claim: for an
i.i.d. stream of unordered pairs with law `μ` supported on the crossing
edges of `h`, positive-side coverage holds almost surely if and only if every
positive example lies in some pair of positive `μ`-mass.

The pair space carries the discrete σ-algebra, and the example space is
countable, as in the source.  The phase-transition, spectral and rate
programme that follows Definition E.3 in the source is exploratory and is not
formalized.
-/

namespace GenLimit.ContrastiveGeneration.Results

open MeasureTheory ProbabilityTheory Filter

variable {α : Type*}

/-- Definition E.3: `X` is a `μ`-random contrastive presentation for `h` on
the probability space `(Ω, P)`: the pairs `X t` are independent, each has law
`μ`, and every pair of positive `μ`-mass crosses `h`. -/
structure IsRandomContrastivePresentation {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (UnorderedEdge α)] (P : Measure Ω)
    (μ : Measure (UnorderedEdge α)) (h : Set α)
    (X : ℕ → Ω → UnorderedEdge α) : Prop where
  measurable : ∀ t, Measurable (X t)
  independent : iIndepFun X P
  law : ∀ t, P.map (X t) = μ
  support_crosses : ∀ p, μ {p} ≠ 0 → UnorderedCrosses h p

theorem unorderedEdge_countable [Countable α] : Countable (UnorderedEdge α) :=
  Function.Injective.countable (f := UnorderedEdge.vertices)
    (fun _ _ h => UnorderedEdge.ext h)

/-- On a countable pair space, a set all of whose atoms are null is null. -/
theorem measure_eq_zero_of_atoms [Countable α] [MeasurableSpace (UnorderedEdge α)]
    (μ : Measure (UnorderedEdge α)) {S : Set (UnorderedEdge α)}
    (hS : ∀ p ∈ S, μ {p} = 0) : μ S = 0 := by
  haveI := unorderedEdge_countable (α := α)
  have hU : S = ⋃ p ∈ S, ({p} : Set (UnorderedEdge α)) := by
    simp
  rw [hU]
  exact (measure_biUnion_null_iff (Set.to_countable S)).2 hS

/-- Definition E.3, coverage criterion: positive-side coverage holds almost
surely exactly when every positive example of `h` lies in some pair of
positive `μ`-mass. -/
theorem definition_E_3_almost_sure_coverage [Countable α] {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace (UnorderedEdge α)]
    [DiscreteMeasurableSpace (UnorderedEdge α)]
    {P : Measure Ω} {μ : Measure (UnorderedEdge α)} {h : Set α}
    {X : ℕ → Ω → UnorderedEdge α} (hX : IsRandomContrastivePresentation P μ h X) :
    (∀ᵐ ω ∂P, h ⊆ {x | ∃ t, x ∈ (X t ω).vertices}) ↔
      ∀ x ∈ h, ∃ p, μ {p} ≠ 0 ∧ x ∈ p.vertices := by
  haveI : IsProbabilityMeasure P := hX.independent.isProbabilityMeasure
  -- the events `A x t`: the `t`-th pair is incident to `x`
  have hlaw : ∀ (S : Set (UnorderedEdge α)) t, P (X t ⁻¹' S) = μ S := by
    intro S t
    rw [← hX.law t, Measure.map_apply (hX.measurable t) MeasurableSet.of_discrete]
  constructor
  · intro hcov x hx
    by_contra hnone
    push_neg at hnone
    have hnull : μ {q : UnorderedEdge α | x ∈ q.vertices} = 0 :=
      measure_eq_zero_of_atoms μ fun p hp => by
        by_contra hp'
        exact hnone p hp' hp
    have hnever : ∀ᵐ ω ∂P, ¬∃ t, x ∈ (X t ω).vertices := by
      rw [ae_iff]
      have hset : {ω | ¬¬∃ t, x ∈ (X t ω).vertices} =
          ⋃ t, X t ⁻¹' {q : UnorderedEdge α | x ∈ q.vertices} := by
        ext ω
        simp
      rw [hset]
      exact measure_iUnion_null fun t => by rw [hlaw]; exact hnull
    obtain ⟨ω, hω₁, hω₂⟩ := (hcov.and hnever).exists
    exact hω₂ (hω₁ hx)
  · intro hcrit
    have hpoint : ∀ x, ∀ᵐ ω ∂P, x ∈ h → ∃ t, x ∈ (X t ω).vertices := by
      intro x
      by_cases hx : x ∈ h
      · obtain ⟨p, hp, hxp⟩ := hcrit x hx
        let S : Set (UnorderedEdge α) := {q | x ∈ q.vertices}
        let A : ℕ → Set Ω := fun t => X t ⁻¹' S
        have hAm : ∀ t, MeasurableSet (A t) :=
          fun t => hX.measurable t MeasurableSet.of_discrete
        have hSpos : μ S ≠ 0 := by
          intro h0
          apply hp
          exact measure_mono_null (fun q hq => by
            rw [Set.mem_singleton_iff.mp hq]
            exact hxp) h0
        have hindep : iIndepSet A P := by
          rw [iIndepSet_iff_meas_biInter hAm]
          intro s
          exact hX.independent.measure_inter_preimage_eq_mul s
            (sets := fun _ => S) (fun _ _ => MeasurableSet.of_discrete)
        have hsum : (∑' t, P (A t)) = ⊤ := by
          simp only [A, hlaw]
          exact ENNReal.tsum_const_eq_top_of_ne_zero hSpos
        have hlim := measure_limsup_eq_one hAm hindep hsum
        have hae : ∀ᵐ ω ∂P, ω ∈ limsup A atTop := by
          rw [ae_iff]
          have hc : P (limsup A atTop)ᶜ = 0 :=
            (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hAm)).2 hlim
          exact hc
        filter_upwards [hae] with ω hω _
        exact (mem_limsup_iff_frequently_mem.mp hω).exists
      · exact Eventually.of_forall fun _ hx' => (hx hx').elim
    filter_upwards [ae_all_iff.2 hpoint] with ω hω x hx
    exact hω x hx

/-- Definition E.3: almost surely every observed pair crosses `h`. -/
theorem definition_E_3_almost_surely_crossing [Countable α] {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace (UnorderedEdge α)]
    [DiscreteMeasurableSpace (UnorderedEdge α)]
    {P : Measure Ω} {μ : Measure (UnorderedEdge α)} {h : Set α}
    {X : ℕ → Ω → UnorderedEdge α} (hX : IsRandomContrastivePresentation P μ h X) :
    ∀ᵐ ω ∂P, ∀ t, UnorderedCrosses h (X t ω) := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  have hset : {ω | ¬UnorderedCrosses h (X t ω)} = X t ⁻¹' {q | ¬UnorderedCrosses h q} := rfl
  rw [hset, ← Measure.map_apply (hX.measurable t) MeasurableSet.of_discrete, hX.law t]
  exact measure_eq_zero_of_atoms μ fun p hp => by
    by_contra hp'
    exact hp (hX.support_crosses p hp')

/-- Definition E.3: a `μ`-random contrastive presentation is almost surely a
valid contrastive presentation of `h` (every pair crosses `h` and every
positive is covered) exactly when every positive example of `h` lies in some
pair of positive `μ`-mass. -/
theorem definition_E_3 [Countable α] {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSpace (UnorderedEdge α)]
    [DiscreteMeasurableSpace (UnorderedEdge α)]
    {P : Measure Ω} {μ : Measure (UnorderedEdge α)} {h : Set α}
    {X : ℕ → Ω → UnorderedEdge α} (hX : IsRandomContrastivePresentation P μ h X) :
    (∀ᵐ ω ∂P, (∀ t, UnorderedCrosses h (X t ω)) ∧
        h ⊆ {x | ∃ t, x ∈ (X t ω).vertices}) ↔
      ∀ x ∈ h, ∃ p, μ {p} ≠ 0 ∧ x ∈ p.vertices := by
  rw [← definition_E_3_almost_sure_coverage hX]
  constructor
  · intro hall
    filter_upwards [hall] with ω hω
    exact hω.2
  · intro hcov
    filter_upwards [definition_E_3_almost_surely_crossing hX, hcov] with ω h1 h2
    exact ⟨h1, h2⟩

end GenLimit.ContrastiveGeneration.Results
