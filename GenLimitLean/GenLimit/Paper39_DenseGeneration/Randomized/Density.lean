import GenLimit.Core.GenericGeneration
import GenLimit.Paper39_DenseGeneration.Abstract.TargetDensity
import GenLimit.Support.TurnTaking.Announcements
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Expected prefix counts against a fixed presentation

One seed determines an entire run. The input in round `t` is visible before
that round's output. For Definition 4.1 we sum the probabilities of winning
individual target elements, equivalently integrating the cardinality of the
won part of the prefix. The probability space can have infinite support.
-/

namespace GenLimit.DenseGeneration.Randomized

open MeasureTheory Filter PatientScope
open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A single random seed is shared across all evaluations of the history operator. -/
structure Strategy (Ω : Type*) [MeasurableSpace Ω] where
  play : Generic.FiniteHistoryOperator ℕ (Ω → ℕ)
  measurable_play : ∀ t history, Measurable (play t history)

/-- The stream is fixed outside the random experiment. -/
def Strategy.output (G : Strategy Ω) (a : ℕ → ℕ) (t : ℕ) : Ω → ℕ :=
  Generic.historyOutput G.play a (t + 1)

theorem Strategy.measurable_output (G : Strategy Ω) (a : ℕ → ℕ) (t : ℕ) :
    Measurable (G.output a t) := G.measurable_play _ _

variable (a : ℕ → ℕ) (out : ℕ → Ω → ℕ)

/-- The seed event that the generator announces `x` strictly before the adversary. -/
def winEvent (x : ℕ) : Set Ω :=
  {ω | x ∈ GeneratorFirst a (fun t => out t ω)}

theorem measurableSet_winEvent (ho : ∀ t, Measurable (out t)) (x : ℕ) :
    MeasurableSet (winEvent a out x) := by
  classical
  have heq : winEvent a out x = ⋃ t : ℕ,
      if ∀ s ≤ t, a s ≠ x then out t ⁻¹' {x} else ∅ := by
    ext ω
    simp only [winEvent, GeneratorFirst, Set.mem_setOf_eq, Set.mem_iUnion]
    apply exists_congr
    intro t
    split_ifs with h
    · simp only [and_iff_left h, Set.mem_preimage, Set.mem_singleton_iff]
    · simp [h]
  rw [heq]
  apply MeasurableSet.iUnion
  intro t
  split_ifs
  · exact ho t (measurableSet_singleton x)
  · exact MeasurableSet.empty

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Expected number of generator-first elements of a finite test set. -/
noncomputable def expectedCount (P : Finset ℕ) : ℝ :=
  ∑ x ∈ P, μ.real (winEvent a out x)

theorem expectedCount_eq_integral (ho : ∀ t, Measurable (out t)) (P : Finset ℕ) :
    expectedCount a out μ P =
      ∫ ω, ((P.filter (fun x => x ∈ GeneratorFirst a (fun t => out t ω))).card : ℝ) ∂μ := by
  classical
  let f (x : ℕ) := (winEvent a out x).indicator (1 : Ω → ℝ)
  have hf (x : ℕ) : Integrable (f x) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_winEvent a out ho x)
  calc
    _ = ∑ x ∈ P, ∫ ω, f x ω ∂μ :=
      Finset.sum_congr rfl fun x _ => (integral_indicator_one (measurableSet_winEvent a out ho x)).symm
    _ = ∫ ω, ∑ x ∈ P, f x ω ∂μ := (integral_finset_sum P fun x _ => hf x).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ GeneratorFirst a (fun t => out t ω) <;>
        simp [f, winEvent, hx]

theorem expectedCount_mem_Icc (P : Finset ℕ) :
    expectedCount a out μ P ∈ Set.Icc 0 (P.card : ℝ) := by
  refine ⟨Finset.sum_nonneg fun _ _ => measureReal_nonneg, ?_⟩
  calc
    _ ≤ ∑ _x ∈ P, (1 : ℝ) := Finset.sum_le_sum fun _ _ => measureReal_le_one
    _ = _ := by simp

/-- Definition 4.1. Ambient prefixes are zero-based. Division at an empty
prefix is zero and has no effect on the liminf for an infinite target. -/
noncomputable def lowerDensity (K : Language) : ℝ :=
  liminf (fun n => expectedCount a out μ (prefixFinset K n) / (prefixCount K n : ℝ)) atTop

theorem expectedFraction_mem_Icc (P : Finset ℕ) :
    expectedCount a out μ P / (P.card : ℝ) ∈ Set.Icc 0 1 := by
  have h := expectedCount_mem_Icc a out μ P
  refine ⟨div_nonneg h.1 (by positivity), ?_⟩
  by_cases hP : P.card = 0
  · simp [hP]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hP)).2 h.2

theorem lowerDensity_mem_Icc (K : Language) : lowerDensity a out μ K ∈ Set.Icc 0 1 := by
  let u (n : ℕ) := expectedCount a out μ (prefixFinset K n) / (prefixCount K n : ℝ)
  have h (n : ℕ) : u n ∈ Set.Icc 0 1 := expectedFraction_mem_Icc a out μ _
  have hl : atTop.IsBoundedUnder (· ≥ ·) u := isBoundedUnder_of ⟨0, fun n => (h n).1⟩
  have hu : atTop.IsBoundedUnder (· ≤ ·) u := isBoundedUnder_of ⟨1, fun n => (h n).2⟩
  exact ⟨le_liminf_of_le hu.isCoboundedUnder_ge (Eventually.of_forall fun n => (h n).1),
    liminf_le_of_le hl fun _ hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (h n).2⟩

/-- A deterministic run measured on any probability space recovers Definition 2.2. -/
theorem lowerDensity_const (g : ℕ → ℕ) (K : Language) (hK : K.Infinite) :
    lowerDensity a (fun t (_ω : Ω) => g t) μ K =
      relativeLowerDensity (GeneratorFirst a g ∩ K) K hK := by
  classical
  rw [relativeLowerDensity_eq_liminf _ _ hK Set.inter_subset_right]
  unfold lowerDensity
  congr 1
  funext n
  congr 1
  rw [expectedCount_eq_integral _ _ _ (fun _ => measurable_const)]
  have hp : ((prefixFinset K n).filter fun x => x ∈ GeneratorFirst a g) =
      prefixFinset (GeneratorFirst a g ∩ K) n := by
    ext x
    simp only [Finset.mem_filter, mem_prefixFinset, Set.mem_inter_iff]
    tauto
  simp only [hp, integral_const, measureReal_univ_eq_one, one_smul, prefixCount]

/-- Endgame used for random blocks. A bounded good fraction tending to one
almost surely also tends to one in expectation. It suffices to give a
finite-prefix lower bound in expectation; the settling time may depend on
the seed and need not have finite expectation. -/
theorem lowerDensity_of_good_fraction (K : Language) (c : ℝ) (good : ℕ → Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (good n) μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, good n ω ∈ Set.Icc 0 1)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => good n ω) atTop (𝓝 1))
    (hc : ∀ᶠ n in atTop, c * (∫ ω, good n ω ∂μ) ≤
        expectedCount a out μ (prefixFinset K n) / (prefixCount K n : ℝ)) :
    c ≤ lowerDensity a out μ K := by
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := fun _ : Ω => (1 : ℝ)) (fun _ => (1 : ℝ)) hm (integrable_const _)
    (fun n => (hb n).mono fun _ h => by simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2) ht
  have hcomp : Tendsto (fun n => c * ∫ ω, good n ω ∂μ) atTop (𝓝 c) := by
    simpa using hlim.const_mul c
  have hub : atTop.IsBoundedUnder (· ≤ ·) (fun n =>
      expectedCount a out μ (prefixFinset K n) / (prefixCount K n : ℝ)) :=
    isBoundedUnder_of ⟨1, fun n => (expectedFraction_mem_Icc a out μ (prefixFinset K n)).2⟩
  exact hcomp.liminf_eq.symm.trans_le (liminf_le_liminf hc hcomp.isBoundedUnder_ge hub.isCoboundedUnder_ge)

end GenLimit.DenseGeneration.Randomized
