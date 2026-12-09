import GenLimit.Paper45_PrivateUniformGeneration.InteriorPoint
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Tools for approximate differential privacy

General facts about the library's `Privacy.DifferentiallyPrivate` used in
Sections 5 and 6 of Wang and Ye (arXiv:2611.00797v1): post-processing,
re-encoding of inputs, monotonicity in the parameters, the bound on
expectations of `[0, 1]`-valued functions (the "level sets" step in the proof
of Theorem 5.17, p. 20), composition with a Markov kernel that is nearly
insensitive to the input, and mixtures over a public seed (Lemma 6.10).
P25's `PrivateLimit.private_transcript_map` is the post-processing lemma for
`ℕ`-indexed inputs; `dp_map` is the same statement for any index type.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- PT1. Post-processing by a measurable map. -/
theorem dp_map {ι Z Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {law : (ι → Z) → Measure Y} {ε : ℝ} {δ : ℝ≥0∞}
    (dp : Privacy.DifferentiallyPrivate ε δ law) {f : Y → W} (hf : Measurable f) :
    Privacy.DifferentiallyPrivate ε δ (fun u => (law u).map f) := by
  intro u v adj E hE
  simp only [Measure.map_apply hf hE]
  exact dp u v adj _ (hf hE)

/-- PT2. Re-encoding the input by a map that sends neighbours to neighbours. -/
theorem dp_comp {ι ι' Z Z' Y : Type*} [MeasurableSpace Y]
    {law : (ι → Z) → Measure Y} {ε : ℝ} {δ : ℝ≥0∞}
    (dp : Privacy.DifferentiallyPrivate ε δ law) (g : (ι' → Z') → (ι → Z))
    (hg : ∀ u v, Privacy.Neighbors u v → Privacy.Neighbors (g u) (g v)) :
    Privacy.DifferentiallyPrivate ε δ (fun u => law (g u)) :=
  fun u v huv E hE => dp _ _ (hg u v huv) E hE

/-- PT3. Privacy is monotone in both parameters. -/
theorem dp_mono {ι Z Y : Type*} [MeasurableSpace Y] {law : (ι → Z) → Measure Y}
    {ε ε' : ℝ} {δ δ' : ℝ≥0∞} (hε : ε ≤ ε') (hδ : δ ≤ δ')
    (dp : Privacy.DifferentiallyPrivate ε δ law) : Privacy.DifferentiallyPrivate ε' δ' law := by
  intro u v huv E hE
  calc law u E ≤ ENNReal.ofReal (Real.exp ε) * law v E + δ := dp u v huv E hE
    _ ≤ ENNReal.ofReal (Real.exp ε') * law v E + δ' := by
      gcongr

/-- PT4. `IsPrivate` is monotone in both (real) parameters. -/
theorem IsPrivate.mono {X : Type*} {n : ℕ} {A : SetMechanism X n} {ε ε' δ δ' : ℝ}
    (h : IsPrivate ε δ A) (hε : ε ≤ ε') (hδ : δ ≤ δ') : IsPrivate ε' δ' A :=
  dp_mono hε (ENNReal.ofReal_le_ofReal hδ) h

/-- PT5. Privacy bounds expectations of measurable `[0, 1]`-valued functions
(integrate the event inequality over the level sets `{f > t}`, `t ∈ [0, 1]`). -/
theorem dp_lintegral {ι Z Y : Type*} [MeasurableSpace Y] {law : (ι → Z) → Measure Y}
    {ε : ℝ} {δ : ℝ≥0∞} (dp : Privacy.DifferentiallyPrivate ε δ law) {u v : ι → Z}
    (huv : Privacy.Neighbors u v) {f : Y → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) :
    ∫⁻ y, f y ∂(law u) ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ y, f y ∂(law v) + δ := by
  sorry

/-- PT6. Composing a private mechanism with Markov kernels that move each
event's probability by at most `τ` between neighbouring inputs costs an
additive `e^ε τ` (the proof of Theorem 5.17, p. 20). -/
theorem dp_bind {ι Z Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {law : (ι → Z) → Measure Y} [∀ u, IsProbabilityMeasure (law u)] {ε : ℝ} {δ : ℝ≥0∞}
    (dp : Privacy.DifferentiallyPrivate ε δ law) (κ : (ι → Z) → Kernel Y W)
    [∀ u, IsMarkovKernel (κ u)] {τ : ℝ≥0∞}
    (hκ : ∀ u v, Privacy.Neighbors u v → ∀ y E, MeasurableSet E → κ u y E ≤ κ v y E + τ) :
    Privacy.DifferentiallyPrivate ε (δ + ENNReal.ofReal (Real.exp ε) * τ)
      (fun u => (law u).bind (κ u)) := by
  sorry

/-- PT7. A mixture, with input-independent weights summing to one, of private
mechanisms is private (averaging over a public seed in Lemma 6.10). -/
theorem dp_mixture {ι Z Y Θ : Type*} [Fintype Θ] [MeasurableSpace Y]
    {law : Θ → (ι → Z) → Measure Y} {ε : ℝ} {δ : ℝ≥0∞}
    (dp : ∀ θ, Privacy.DifferentiallyPrivate ε δ (law θ)) {w : Θ → ℝ≥0∞} (hw : ∑ θ, w θ = 1) :
    Privacy.DifferentiallyPrivate ε δ (fun u => ∑ θ, w θ • law θ u) := by
  intro u v huv E hE
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  calc ∑ θ, w θ * law θ u E
      ≤ ∑ θ, w θ * (ENNReal.ofReal (Real.exp ε) * law θ v E + δ) :=
        Finset.sum_le_sum fun θ _ => by gcongr; exact dp θ u v huv E hE
    _ = ENNReal.ofReal (Real.exp ε) * ∑ θ, w θ * law θ v E + δ * ∑ θ, w θ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun θ _ => by ring
    _ = _ := by rw [hw, mul_one]

end GenLimit.PrivateUniformGeneration
