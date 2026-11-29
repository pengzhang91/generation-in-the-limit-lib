import GenLimit.Paper39_DenseGeneration.Randomized.GoodMass

/-! # Expected lower density from gains on sparse ordered target prefixes -/

namespace GenLimit.DenseGeneration.MultiOrder

open Randomized MeasureTheory Filter PatientScope
open scoped Classical Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem expectedCount_ranks (σ : Equiv.Perm ℕ) (a : ℕ → ℕ) (out : ℕ → Ω → ℕ) (P : Finset ℕ) :
    expectedCount (σ.symm ∘ a) (fun t => σ.symm ∘ out t) μ P =
      expectedCount a out μ (P.map σ.toEmbedding) := by
  rw [expectedCount,expectedCount,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg μ.real
  ext ω
  change x ∈ GeneratorFirst (σ.symm ∘ a) (σ.symm ∘ (fun t => out t ω)) ↔ _
  rw [generatorFirst_ranks]
  rfl

theorem map_target_prefix (σ : Equiv.Perm ℕ) {K : Language} (hK : K.Infinite) (n : ℕ) :
    (prefixFinset (σ ⁻¹' K) n).map σ.toEmbedding = headSet σ K (prefixCount (σ ⁻¹' K) n) := by
  rw [← head_refl_prefix (infinite_ranks σ hK)]
  unfold headSet
  ext x
  simp only [Finset.mem_map,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨y,⟨j,hj,rfl⟩,rfl⟩; exact ⟨j,hj,rfl⟩
  · rintro ⟨j,hj,rfl⟩; exact ⟨_,⟨j,hj,rfl⟩,rfl⟩

theorem expectedDensityIn_of_gain (σ : Equiv.Perm ℕ) (a : ℕ → ℕ) (out : ℕ → Ω → ℕ)
    (K : Language) (hK : K.Infinite) (γ : ℝ) (total : ℕ → Ω → ℕ)
    (hm : ∀ n, Integrable (fun ω => (total n ω : ℝ)) μ) (hub : ∀ n ω, total n ω ≤ n)
    (hloss : ∀ ω, ∃ err : ℕ → ℕ, Tendsto (fun n : ℕ => (err n:ℝ)/n) atTop (𝓝 0) ∧
      ∀ n, n ≤ total n ω + err n)
    (he : ∀ n, γ * (∫ ω, (total n ω : ℝ) ∂μ) ≤ expectedCount a out μ (headSet σ K n)) :
    γ ≤ expectedDensityIn σ a out μ K := by
  let R := σ ⁻¹' K
  let N := prefixCount R
  let good (n : ℕ) (ω : Ω) := ((total (N n) ω : ℝ)/N n)
  apply lowerDensity_of_good_fraction (σ.symm ∘ a) (fun t => σ.symm ∘ out t) μ R γ good
    (fun n => ((hm _).div_const _).aestronglyMeasurable)
  · intro n
    filter_upwards with ω
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr (hub _ ω)) (Nat.cast_nonneg _)⟩
  · filter_upwards with ω
    obtain ⟨err,herr,hlo⟩ := hloss ω
    exact (fraction_of_error _ err (fun n => hub n ω) hlo herr).comp (tendsto_prefixCount_atTop (infinite_ranks σ hK))
  · apply Eventually.of_forall
    intro n
    rw [expectedCount_ranks,map_target_prefix σ hK]
    change γ*(∫ ω, (total (N n) ω : ℝ)/N n ∂μ) ≤ _
    rw [integral_div,mul_div_assoc']
    exact div_le_div_of_nonneg_right (he _) (Nat.cast_nonneg _)

end GenLimit.DenseGeneration.MultiOrder
