import GenLimit.Paper39_DenseGeneration.Randomized.BatchGame
import GenLimit.Paper39_DenseGeneration.Randomized.UpperBound

/-! # The oblivious upper bound for Remark 4.14 -/

namespace GenLimit.DenseGeneration.Randomized.Batch
open MeasureTheory Oblivious
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}

/-- For every randomized batch strategy some single bijective stream of the
naturals bounds its lower expected density by the rate in Remark 4.14. -/
theorem upper (hq : 0 < q) (G : Strategy q Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ a : ℕ → ℕ, Function.Bijective a ∧
      lowerDensity (presentation q a) (output hq G a) μ Set.univ ≤ Matching.Batch.ratio q := by
  let ord (h : List ℕ) (i : ℕ) := (hard_block hq G μ h (block i)).choose
  have spec (h i) := (hard_block hq G μ h (block i)).choose_spec
  let B : BlockOrders := ⟨ord,fun h i => (spec h i).1,fun h i => (spec h i).2.1⟩
  refine ⟨B.stream,B.stream_bijective,?_⟩
  apply lowerDensity_le_of_endpoints μ _ _ ((q : ℝ)+1) (by positivity) _ _ (Matching.Batch.cap_limit hq)
  intro i
  let h := B.history i
  let L := B.order h i
  have hlen : h.length + L.length = endpoint (i+1) := by rw [B.length_history,B.order_length,endpoint_succ]
  have hprefix : inputPrefix B.stream (h.length+L.length) = h++L := by
    rw [hlen]
    exact B.inputPrefix_stream (i+1)
  have hb := (spec h i).2.2 B.stream hprefix
  rw [card_block,B.length_history] at hb
  let a := presentation q B.stream
  let g := output hq G B.stream
  have hp := (expectedCount_mem_Icc a g μ (Finset.range (endpoint i))).2
  rw [Finset.card_range] at hp
  have dis : Disjoint (Finset.range (endpoint i)) (block i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hy).1) (Finset.mem_range.mp hx)
  rw [← BlockOrders.range_union_block i,expectedCount,Finset.sum_union dis]
  change expectedCount a g μ _ + expectedCount a g μ _ ≤ _
  change expectedCount a g μ (block i) ≤ _ at hb
  linarith

end GenLimit.DenseGeneration.Randomized.Batch
