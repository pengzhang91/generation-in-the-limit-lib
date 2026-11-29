import GenLimit.Paper39_DenseGeneration.Randomized.FiniteBooks
import GenLimit.Paper39_DenseGeneration.Randomized.GroupPlay

/-! # Uniform group rewards on measurable events of the past -/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

noncomputable def won {Ω : Type*} (a : ℕ → ℕ) (out : ℕ → Ω → ℕ) (P : Finset ℕ) (ω : Ω) : ℝ :=
  ((P.filter (fun x => x ∈ GeneratorFirst a (fun t => out t ω))).card : ℝ)

theorem won_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : ℕ → ℕ) (out : ℕ → Ω → ℕ) (hm : ∀ t, Measurable (out t)) (P : Finset ℕ) :
    Integrable (won a out P) μ := by
  let f (x : ℕ) := (winEvent a out x).indicator (1 : Ω → ℝ)
  have hf (x : ℕ) : Integrable (f x) μ := (integrable_const _).indicator (measurableSet_winEvent a out hm x)
  apply (integrable_finset_sum P (fun x _ => hf x)).congr
  filter_upwards with ω
  simp only [won,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ GeneratorFirst a (fun t => out t ω) <;> simp [f,winEvent,hx]

namespace PriorityLaw

variable {ι : Type*} (size : ι → ℕ)

theorem restricted_mean (r : ℕ) (j : ι) (H : Set ((i : Finset.range r) → Row size))
    (hH : MeasurableSet H) (f : Equiv.Perm (Fin (size j)) → ℝ) :
    ∫ ω in past size r ⁻¹' H, f (draw size r j ω).perm ∂law size =
      (law size).real (past size r ⁻¹' H) * 𝔼 π, f π := by
  let Q := past size r ⁻¹' H
  have hQ : MeasurableSet Q := past_measurable size r hH
  have h := mean_on_history size r j (H.indicator (1 : ((i : Finset.range r) → Row size) → ℝ)) (measurable_const.indicator hH) f
  have hI (ω : Seed size) : H.indicator (1 : ((i : Finset.range r) → Row size) → ℝ) (past size r ω) = Q.indicator (1 : Seed size → ℝ) ω := by rfl
  simp_rw [hI] at h
  rw [integral_indicator_one hQ] at h
  change (∫ ω in Q, f (draw size r j ω).perm ∂law size) = _
  rw [← h,← integral_indicator hQ]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases he : ω ∈ Q <;> simp [he]

theorem group_mean (r : ℕ) (j : ι) (H : Set ((i : Finset.range r) → Row size))
    (hH : MeasurableSet H) (f : Equiv.Perm (Fin (size j)) → ℝ) (V : Seed size → ℝ)
    (hV : Integrable V (law size)) (bound : ℝ) (havg : bound ≤ 𝔼 π, f π)
    (hdom : ∀ ω ∈ past size r ⁻¹' H, f (draw size r j ω).perm ≤ V ω) :
    (law size).real (past size r ⁻¹' H)*bound ≤ ∫ ω in past size r ⁻¹' H, V ω ∂law size := by
  refine (mul_le_mul_of_nonneg_left havg measureReal_nonneg).trans ?_
  rw [← restricted_mean size r j H hH f]
  have hpres := draw_uniform size r j
  have hf : Integrable (fun p : Draw (size j) => f p.perm) (uniform (size j)) := Integrable.of_finite
  exact setIntegral_mono_on (hpres.integrable_comp_of_integrable hf).integrableOn hV.integrableOn
    (past_measurable size r hH) hdom

end PriorityLaw

end GenLimit.DenseGeneration.Randomized
