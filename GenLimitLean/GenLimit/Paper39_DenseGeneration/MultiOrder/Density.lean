import GenLimit.Paper39_DenseGeneration.Randomized.Density
import GenLimit.Paper39_DenseGeneration.Optimality.Main
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Densities in several enumeration orders

An order is a bijection from positions to strings. Pulling streams back to
positions preserves the winner of each string, including the rule for ties.
Definitions 5.1 and 5.8 take a finite minimum after computing the liminf in
each order. The input stream and the random seed are shared across orders.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open PatientScope MeasureTheory Filter

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Generator-first positions are exactly the ranks of generator-first strings. -/
theorem generatorFirst_ranks (σ : Equiv.Perm ℕ) (a g : ℕ → ℕ) :
    GeneratorFirst (σ.symm ∘ a) (σ.symm ∘ g) = σ ⁻¹' GeneratorFirst a g := by
  ext x
  simp only [GeneratorFirst, Set.mem_setOf_eq, Set.mem_preimage, Function.comp_apply,
    ne_eq, Equiv.symm_apply_eq]

theorem infinite_ranks (σ : Equiv.Perm ℕ) {K : Language} (hK : K.Infinite) :
    (σ ⁻¹' K).Infinite := hK.preimage (σ.surjective.range_eq ▸ Set.subset_univ K)

/-- The target-relative density measured in one of the supplied orders. -/
noncomputable def densityIn (σ : Equiv.Perm ℕ) (D K : Language) (hK : K.Infinite) : ℝ :=
  relativeLowerDensity (σ ⁻¹' (D ∩ K)) (σ ⁻¹' K) (infinite_ranks σ hK)

theorem densityIn_eq_liminf (σ : Equiv.Perm ℕ) (D K : Language) (hK : K.Infinite) :
    densityIn σ D K hK = liminf (fun n : ℕ =>
      (prefixCount (σ ⁻¹' (D ∩ K)) n : ℝ) / (prefixCount (σ ⁻¹' K) n : ℝ)) atTop :=
  relativeLowerDensity_eq_liminf _ _ _ (Set.preimage_mono Set.inter_subset_right)

/-- Definition 5.1. The same play supplies `D` for every coordinate. -/
noncomputable def lowerDensity (orders : ι → Equiv.Perm ℕ) (D K : Language)
    (hK : K.Infinite) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => densityIn (orders i) D K hK

theorem le_lowerDensity_iff (orders : ι → Equiv.Perm ℕ) (D K : Language)
    (hK : K.Infinite) (c : ℝ) :
    c ≤ lowerDensity orders D K hK ↔ ∀ i, c ≤ densityIn (orders i) D K hK := by
  simp [lowerDensity, Finset.le_inf'_iff]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expected-count density of one coordinate. Relabels values in a
single run, so no extra independence assumptions arise. -/
noncomputable def expectedDensityIn (σ : Equiv.Perm ℕ) (a : ℕ → ℕ)
    (out : ℕ → Ω → ℕ) (μ : Measure Ω) (K : Language) : ℝ :=
  Randomized.lowerDensity (σ.symm ∘ a) (fun t => σ.symm ∘ out t) μ (σ ⁻¹' K)

/-- Definition 5.8. -/
noncomputable def expectedLowerDensity (orders : ι → Equiv.Perm ℕ) (a : ℕ → ℕ)
    (out : ℕ → Ω → ℕ) (μ : Measure Ω) (K : Language) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => expectedDensityIn (orders i) a out μ K

theorem le_expectedLowerDensity_iff (orders : ι → Equiv.Perm ℕ) (a : ℕ → ℕ)
    (out : ℕ → Ω → ℕ) (μ : Measure Ω) (K : Language) (c : ℝ) :
    c ≤ expectedLowerDensity orders a out μ K ↔ ∀ i, c ≤ expectedDensityIn (orders i) a out μ K := by
  simp [expectedLowerDensity, Finset.le_inf'_iff]

theorem expectedLowerDensity_const (orders : ι → Equiv.Perm ℕ) (a g : ℕ → ℕ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Language) (hK : K.Infinite) :
    expectedLowerDensity orders a (fun t (_ : Ω) => g t) μ K =
      lowerDensity orders (GeneratorFirst a g) K hK := by
  unfold expectedLowerDensity lowerDensity
  congr 1
  funext i
  unfold expectedDensityIn densityIn
  change Randomized.lowerDensity ((orders i).symm ∘ a) (fun t (_ : Ω) => ((orders i).symm ∘ g) t) μ ((orders i) ⁻¹' K) = _
  rw [Randomized.lowerDensity_const ((orders i).symm ∘ a) μ ((orders i).symm ∘ g) _ (infinite_ranks (orders i) hK), generatorFirst_ranks]
  rfl

/-- The upper bound immediately after Definition 5.1, for *any* fixed
nonempty family of orders. The two streams describe a causal play of `g`. -/
theorem deterministic_upper_bound (orders : ι → Equiv.Perm ℕ) (g : Optimality.Generator) :
    ∃ a out : ℕ → ℕ, Function.Bijective a ∧
      (∀ t, out t = g ((List.range t).map a) ((List.range t).map out) (a t)) ∧
      lowerDensity orders (GeneratorFirst a out) Set.univ Set.infinite_univ ≤ 1 / 2 := by
  classical
  let i : ι := Classical.arbitrary ι
  let σ := orders i
  let g' : Optimality.Generator := fun xs ys x => σ.symm (g (xs.map σ) (ys.map σ) (σ x))
  let a := Optimality.adversary g'
  let o := Optimality.output g'
  obtain ⟨hinj, hpres, hdens⟩ := Optimality.deterministic_upper_bound g'
  have hsurj : Function.Surjective a := Set.range_eq_univ.mp hpres
  refine ⟨σ ∘ a, σ ∘ o, σ.bijective.comp ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro t
    change σ (g' (Optimality.run g' t).observations (Optimality.run g' t).outputs (a t)) = _
    simp [g', Optimality.observations_eq, Optimality.outputs_eq, a, o, List.map_map]
  · apply (Finset.inf'_le (f := fun j => densityIn (orders j)
        (GeneratorFirst (σ ∘ a) (σ ∘ o)) Set.univ Set.infinite_univ) (Finset.mem_univ i)).trans
    change densityIn σ _ _ _ ≤ _
    have heq : σ ⁻¹' GeneratorFirst (σ ∘ a) (σ ∘ o) = GeneratorFirst a o := by
      rw [← generatorFirst_ranks]
      have cancel (f : ℕ → ℕ) : σ.symm ∘ (σ ∘ f) = f := by funext x; simp
      rw [cancel, cancel]
    simpa only [densityIn, Set.inter_univ, Set.preimage_univ, heq] using
      (show relativeLowerDensity (GeneratorFirst a o) Set.univ Set.infinite_univ ≤ 1 / 2 from hdens)

end GenLimit.DenseGeneration.MultiOrder
