import GenLimit.Paper46_PACLearningToSample.Proofs.TV

/-!
# P46 proofs: uniform laws on finite sets (blueprint UN1–UN11)

Probabilities and total variation of `uniformOn`, Proposition A.1, the
remark after Definition 11, Remark 1 (memorizer) and the freshness bridge.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u v

variable {α : Type u} {β : Type v}

/-- UN1. -/
theorem support_uniformOn [Inhabited α] (s : Finset α) (hs : s.Nonempty) :
    (uniformOn s).support = ↑s := by
  sorry

/-- UN2. -/
theorem uniformOn_apply_toReal [DecidableEq α] [Inhabited α] (s : Finset α) (hs : s.Nonempty) (x : α) :
    (uniformOn s x).toReal = if x ∈ s then 1 / (s.card : ℝ) else 0 := by
  sorry

/-- UN3. -/
theorem probability_uniformOn [Inhabited α] (s : Finset α) (hs : s.Nonempty) (E : Set α)
    [DecidablePred (· ∈ E)] :
    probability (uniformOn s) E = ((s.filter (· ∈ E)).card : ℝ) / s.card := by
  sorry

/-- UN4. -/
theorem probability_uniformOn_finset [DecidableEq α] [Inhabited α] (s t : Finset α)
    (hs : s.Nonempty) : probability (uniformOn s) ↑t = ((s ∩ t).card : ℝ) / s.card := by
  sorry

/-- UN5 (`tvDist_uniformOn`). -/
theorem tvDist_uniformOn' [DecidableEq α] [Inhabited α] (S L : Finset α) (hS : S.Nonempty)
    (hL : L.Nonempty) :
    tvDist (uniformOn S) (uniformOn L) =
      max (1 - ((S ∩ L).card : ℝ) / S.card) (1 - ((S ∩ L).card : ℝ) / L.card) := by
  sorry

/-- UN6 (`mass_eq_probability`). -/
theorem mass_eq_probability' [Fintype α] [Nonempty α] (s : Finset α) :
    mass s = probability (PMF.uniformOfFintype α) ↑s := by
  sorry

/-- UN7 (`remark_1_memorizer`). -/
theorem remark_1_memorizer' [DecidableEq α] [Inhabited α] (S L : Finset α) (hS : S.Nonempty)
    (hSL : S ⊆ L) : tvDist (uniformOn S) (uniformOn L) = 1 - (S.card : ℝ) / L.card := by
  sorry

/-- UN8 (`fresh_probability_ge`). -/
theorem fresh_probability_ge' [DecidableEq α] [Inhabited α] (μ : PMF α) (L S : Finset α)
    (hL : L.Nonempty) (hS : S ⊆ L) (ε : ℝ) (hμ : tvDist μ (uniformOn L) ≤ ε) :
    1 - ε - (S.card : ℝ) / L.card ≤ probability μ ↑(L \ S) := by
  sorry

/-- UN9 (`proposition_A_1`). -/
theorem proposition_A_1' [Fintype α] [DecidableEq α] [Inhabited α] (μ : PMF α) (L : Finset α)
    (hL : L.Nonempty) (hbal : IsBalanced μ) (ε ε' : ℝ) (hbr : 1 - ε ≤ breadth μ L)
    (hcons : 1 - ε' ≤ consistency μ L) : tvDist μ (uniformOn L) ≤ max ε ε' := by
  sorry

/-- UN10: the law `D` of the generation specification is within `δ/2` of
uniform. -/
theorem tvDist_genSpec_law_le [Inhabited α] (s : Finset α) (hs : s.Nonempty) (D : PMF α)
    (δ : ℝ) (hδ : 0 < δ) (hsupp : ∀ x, x ∉ s → D x = 0)
    (hb : ∀ x ∈ s, 1 / (1 + δ) / s.card ≤ (D x).toReal ∧ (D x).toReal ≤ (1 + δ) / s.card) :
    tvDist D (uniformOn s) ≤ δ / 2 := by
  sorry

/-- UN11 (`genSpec_failure_replaced`). -/
theorem genSpec_failure_replaced' [Inhabited α] (s : Finset α) (hs : s.Nonempty)
    (out : PMF (Option α)) (δ : ℝ) (hδ : 0 < δ) (h : GenSpec s out δ) (x₀ : α) :
    tvDist (out.map fun o => o.getD x₀) (uniformOn s) ≤ δ := by
  sorry

/-- UN12: an injective map from a finite type onto `s` pushes the uniform law
to `U⁺_s`. -/
theorem map_uniformOfFintype_eq_uniformOn [Fintype β] [Nonempty β] [Inhabited α]
    (g : β → α) (hg : Function.Injective g) (s : Finset α) (hs : Set.range g = ↑s) :
    (PMF.uniformOfFintype β).map g = uniformOn s := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
