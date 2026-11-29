import GenLimit.Paper39_DenseGeneration.Patient.Main
import GenLimit.Paper39_DenseGeneration.Partial.Main
import GenLimit.Paper39_DenseGeneration.Optimality.Main
import GenLimit.Paper39_DenseGeneration.Randomized.Achievability
import GenLimit.Paper39_DenseGeneration.Randomized.UpperBound
import GenLimit.Paper39_DenseGeneration.Randomized.BatchDensity
import GenLimit.Paper39_DenseGeneration.Randomized.BatchUpper
import GenLimit.Paper39_DenseGeneration.MultiOrder.VariableDensity
import GenLimit.Paper39_DenseGeneration.MultiOrder.RandomAchievability
import GenLimit.Paper39_DenseGeneration.Blocks.Causality

/-!
# Dense Language Generation Made Simple: Deterministic, Randomized, and Multi-Order Algorithms

Ziyi Cai, Shuangping Li, Yiheng Shen, Kangning Wang, and Peng Zhang (arXiv:2608.01320v2).

The public statements use indexed families of infinite subsets of `ℕ` and finite observation histories.

- Theorem 3.15 gives the sharp deterministic density `1/2`.
- Theorems 4.2–4.4 give the finite-width lower bound and the sharp randomized
  density `1−1/e` against oblivious presentations.
- Remark 4.14 gives the sharp randomized density `q(1−exp(−1/q))` for
  every positive batch capacity.
- Theorems 5.2, 5.3 and 5.9 give simultaneous guarantees in every order of
  a given nonempty finite family.
- Theorem B.3 gives the partial-enumeration guarantee `α/2`.

The PaperMap lists the supporting declarations, source conventions, and audit scope.
-/

namespace GenLimit.DenseGeneration.Results

/-- Theorem 3.15 (Lower Density). For every exact presentation of an indexed infinite
target language, patient-scope achieves target-relative lower density at least `1/2`. -/
theorem theorem_3_15
    (O : OracleFamily) (stream : ℕ → ℕ) {z : ℕ}
    (hP : Presents stream (O.language z)) :
    (1 / 2 : ℝ) ≤ PatientMachine.patientLowerDensity O stream z :=
  PatientMachine.patientScope_lowerDensity_half O stream hP

/-- Theorem 3.15 (Lower Density). The optimality clause follows from the Section 2 upper bound.
For any fixed deterministic function of the two finite histories and current observation,
the constructed adaptive adversary enumerates `ℕ` without repetition and
forces target-relative lower density at most `1/2`. No validity or freshness
assumption on the generator is needed. -/
theorem theorem_3_15_optimality (g : Optimality.Generator) :
    Function.Injective (Optimality.adversary g) ∧
      Presents (Optimality.adversary g) Set.univ ∧
      PatientScope.relativeLowerDensity
        (GeneratorFirst (Optimality.adversary g) (Optimality.output g))
        Set.univ Set.infinite_univ ≤ (1 / 2 : ℝ) :=
  Optimality.deterministic_upper_bound g

/-- Theorem 4.2 (Lower Density of a Randomized Algorithm (Lower Bound)).
The guarantee holds against every oblivious presentation. -/
theorem theorem_4_2 (O : OracleFamily) : SingleOrderGuarantee O Randomized.optimalRatio :=
  SingleOrderGuarantee.optimalRatio O

/-- Theorem 4.3 (Lower Density of a Randomized Algorithm (Weaker Lower Bound)).
The guarantee holds for each positive fixed block width. -/
theorem theorem_4_3 (O : OracleFamily) (m : ℕ) (hm : 0 < m) :
    SingleOrderGuarantee O (Randomized.fixedBlockRatio m) :=
  SingleOrderGuarantee.fixedBlockRatio O m hm

/-- Theorem 4.4 (Lower Density of a Randomized Algorithm (Upper Bound)).
For every causal randomized generator there exists one bijective enumeration of the natural
numbers which gives expected lower density at most `1 - 1/e`. As in Remark 4.13, the input
is fixed for every seed. -/
theorem theorem_4_4 {Ω : Type*} [MeasurableSpace Ω] (G : Randomized.Strategy Ω)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] :
    ∃ a : ℕ → ℕ, Function.Bijective a ∧
      Randomized.lowerDensity a (G.output a) μ Set.univ ≤ Randomized.optimalRatio :=
  ⟨_, Randomized.Oblivious.theorem_4_4 G μ⟩

/-- Remark 4.14. A single measurable, valid strategy achieves the batch rate on
every presentation. Against every competing strategy on any probability space,
a fixed bijection of the naturals attains the matching upper bound. -/
theorem remark_4_14 (O : OracleFamily) {q : ℕ} (hq : 0 < q) :
    (∃ G : Randomized.Batch.Strategy q Randomized.SingleSeed, ∀ (a : ℕ → ℕ) (z : ℕ),
      Presents a (O.language z) → Function.Injective a →
      (∀ ω, MultiOrder.ValidRun (fun s => Randomized.Batch.output hq G a s ω)
        (Randomized.Batch.presentation q a) (O.language z)) ∧
      Matching.Batch.ratio q ≤ Randomized.lowerDensity (Randomized.Batch.presentation q a)
        (Randomized.Batch.output hq G a) (Randomized.PriorityLaw.law id) (O.language z)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (G : Randomized.Batch.Strategy q Ω)
      (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
      ∃ a : ℕ → ℕ, Function.Bijective a ∧
        Randomized.lowerDensity (Randomized.Batch.presentation q a) (Randomized.Batch.output hq G a) μ
          Set.univ ≤ Matching.Batch.ratio q) ∧
    (1 - 1/((q : ℝ)+1) ≤ Matching.Batch.ratio q ∧ Matching.Batch.ratio q ≤ 1) :=
  ⟨⟨Randomized.Batch.generator O q,fun _ _ hp hi =>
    ⟨Randomized.Batch.generator_valid O hq hp,Randomized.Batch.achievable O hq hp hi⟩⟩,
    fun G μ => Randomized.Batch.upper hq G μ, Matching.Batch.ratio_bounds hq⟩

/-- Theorem 5.2 (Lower Density under `k` Orders). One finite-history generator, fixed
independently of the target, play and desired accuracy, attains simultaneous lower density one half. -/
theorem theorem_5_2 (O : OracleFamily) {k : ℕ} (orders : Fin (k+1) → Equiv.Perm ℕ) :
    ∃ G : Generic.Generator ℕ, ∀ (a : ℕ → ℕ) (z : ℕ), Presents a (O.language z) →
      Function.Injective a →
      let g := fun t => Generic.historyOutput G a (t+1)
      MultiOrder.ValidRun g a (O.language z) ∧
        (1/2 : ℝ) ≤ MultiOrder.lowerDensity orders (GeneratorFirst a g) (O.language z) (O.infinite' z) := by
  refine ⟨Blocks.historyOperator (MultiOrder.variablePairedRule O orders),?_⟩
  intro a z hp hi
  simpa only [Blocks.historyOutput_eq] using MultiOrder.theorem_5_2 O orders hp hi

/-- Theorem 5.3 (Lower Density under `k` Orders (Weaker Lower Bound)).
In the causal formulation, choose one finite-history generator before
the target, presentation, or coordinate. Each round uses the samples through
that round; the same run satisfies every coordinate bound. -/
theorem theorem_5_3 (O : OracleFamily) {k : ℕ} (orders : Fin (k+1) → Equiv.Perm ℕ)
    (m : ℕ) (hm : 0 < m) :
    ∃ G : Generic.Generator ℕ, ∀ (a : ℕ → ℕ) (z : ℕ), Presents a (O.language z) →
      Function.Injective a →
      let g := fun t => Generic.historyOutput G a (t+1)
      MultiOrder.ValidRun g a (O.language z) ∧
        (1/2 : ℝ) * MultiOrder.pairedFactor (k+1) m ≤
          MultiOrder.lowerDensity orders (GeneratorFirst a g) (O.language z) (O.infinite' z) := by
  refine ⟨Blocks.historyOperator (MultiOrder.fixedPairedRule O orders m hm),?_⟩
  intro a z hp hi
  simpa only [Blocks.historyOutput_eq] using MultiOrder.theorem_5_3 O orders m hm hp hi

/-- Theorem 5.9 (Lower Density of a Randomized Algorithm under `k` Orders).
The strategy, its law, and all its sampled priorities are
shared across the orders. Each coordinate attains the optimal single-order
expected lower density on the same oblivious presentation. -/
theorem theorem_5_9 (O : OracleFamily) {k : ℕ} (orders : Fin (k+1) → Equiv.Perm ℕ) :
    ∃ G : Randomized.Strategy MultiOrder.GroupedSeed, ∀ (a : ℕ → ℕ) (z : ℕ),
      Presents a (O.language z) → Function.Injective a →
      (∀ ω, MultiOrder.ValidRun (fun t => G.output a t ω) a (O.language z)) ∧
      Randomized.optimalRatio ≤ MultiOrder.expectedLowerDensity orders a (G.output a)
        (Randomized.PriorityLaw.law (Finset.card (α := ℕ))) (O.language z) := by
  exact ⟨MultiOrder.groupedStrategy O orders,fun _ _ hp hi => MultiOrder.theorem_5_9 O orders hp hi⟩

/-- Theorem B.3 (Lower Density from Partial Enumeration).
If the enumerated infinite subset has relative lower density
`α` in the target, patient-scope on the filtered finite-intersection closure
generates with target-relative lower density at least `α / 2`. -/
theorem theorem_B_3
    (O : OracleFamily) {stream : ℕ → ℕ} {E : Language} {z : ℕ}
    (hP : Presents stream E) (hE : E.Infinite)
    (hsub : E ⊆ O.language z) (α : ℝ)
    (hα : PatientScope.relativeLowerDensity E (O.language z) (O.infinite' z) = α) :
    α / 2 ≤ PartialEnumeration.partialPatientLowerDensity O stream z :=
  PartialEnumeration.theorem_B_3 O hP hE hsub α hα

end GenLimit.DenseGeneration.Results
