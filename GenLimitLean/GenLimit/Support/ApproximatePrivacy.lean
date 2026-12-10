import GenLimit.Core.GenericGeneration
import GenLimit.Support.DifferentialPrivacy
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Approximate differential privacy: closure properties

General facts about the library's `(ε, δ)`-differential privacy
`Privacy.DifferentiallyPrivate`, for any index type, input type and
measurable output space:

* post-processing by a measurable map (`dp_map`) and re-encoding of the input
  by a map that sends neighbours to neighbours (`dp_comp`);
* monotonicity in both parameters (`dp_mono`);
* the bound on expectations of measurable `[0, 1]`-valued functions
  (`dp_lintegral`), by integrating the event inequality over the level sets;
* composition with Markov kernels that move each event's probability by at
  most `τ` between neighbouring inputs (`dp_bind`), and mixtures with
  input-independent weights summing to one (`dp_mixture`);
* two facts about neighbouring datasets: their sample sets differ in at most
  one point (`neighbors_sdiff_card`), and `List.ofFn` of a dataset that
  differs from `u` only at `j` splits at `j` (`ofFn_eq_split`).

P25's `PrivateLimit.private_transcript_map` is the post-processing lemma for
`ℕ`-indexed inputs; `dp_map` is the same statement for any index type.

Paper-independent; first used for P45 (Di Wang and Peng Ye).
-/

namespace GenLimit.Support.ApproximatePrivacy

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

variable {X : Type u}

/-- Post-processing by a measurable map. -/
theorem dp_map {ι Z Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {law : (ι → Z) → Measure Y} {ε : ℝ} {δ : ℝ≥0∞}
    (dp : Privacy.DifferentiallyPrivate ε δ law) {f : Y → W} (hf : Measurable f) :
    Privacy.DifferentiallyPrivate ε δ (fun u => (law u).map f) := by
  intro u v adj E hE
  simp only [Measure.map_apply hf hE]
  exact dp u v adj _ (hf hE)

/-- Re-encoding the input by a map that sends neighbours to neighbours. -/
theorem dp_comp {ι ι' Z Z' Y : Type*} [MeasurableSpace Y]
    {law : (ι → Z) → Measure Y} {ε : ℝ} {δ : ℝ≥0∞}
    (dp : Privacy.DifferentiallyPrivate ε δ law) (g : (ι' → Z') → (ι → Z))
    (hg : ∀ u v, Privacy.Neighbors u v → Privacy.Neighbors (g u) (g v)) :
    Privacy.DifferentiallyPrivate ε δ (fun u => law (g u)) :=
  fun u v huv E hE => dp _ _ (hg u v huv) E hE

/-- Privacy is monotone in both parameters. -/
theorem dp_mono {ι Z Y : Type*} [MeasurableSpace Y] {law : (ι → Z) → Measure Y}
    {ε ε' : ℝ} {δ δ' : ℝ≥0∞} (hε : ε ≤ ε') (hδ : δ ≤ δ')
    (dp : Privacy.DifferentiallyPrivate ε δ law) : Privacy.DifferentiallyPrivate ε' δ' law := by
  intro u v huv E hE
  calc law u E ≤ ENNReal.ofReal (Real.exp ε) * law v E + δ := dp u v huv E hE
    _ ≤ ENNReal.ofReal (Real.exp ε') * law v E + δ' := by
      gcongr

/-- Privacy bounds expectations of measurable `[0, 1]`-valued functions
(integrate the event inequality over the level sets `{f > t}`, `t ∈ [0, 1]`). -/
theorem dp_lintegral {ι Z Y : Type*} [MeasurableSpace Y] {law : (ι → Z) → Measure Y}
    {ε : ℝ} {δ : ℝ≥0∞} (dp : Privacy.DifferentiallyPrivate ε δ law) {u v : ι → Z}
    (huv : Privacy.Neighbors u v) {f : Y → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) :
    ∫⁻ y, f y ∂(law u) ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ y, f y ∂(law v) + δ := by
  set g : Y → ℝ := fun y => (f y).toReal with hg
  have hfg : ∀ y, ENNReal.ofReal (g y) = f y := fun y =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 y))
  have hgm : Measurable g := hf.ennreal_toReal
  have hg1 : ∀ y, g y ≤ 1 := fun y => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hf1 y)
    simpa using this
  have hgnn : ∀ y, 0 ≤ g y := fun y => ENNReal.toReal_nonneg
  have hrepr : ∀ μ : Measure Y, ∫⁻ y, f y ∂μ = ∫⁻ t in Set.Ioi 0, μ {a | t < g a} := by
    intro μ
    rw [← lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hgnn) hgm.aemeasurable]
    simp only [hfg]
  rw [hrepr, hrepr]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), law u {a | t < g a} ≤
      ENNReal.ofReal (Real.exp ε) * law v {a | t < g a} +
        (Set.Iio (1 : ℝ)).indicator (fun _ => δ) t := by
    intro t _
    by_cases h1 : t < 1
    · rw [Set.indicator_of_mem (show t ∈ Set.Iio (1 : ℝ) from h1)]
      exact dp u v huv _ (measurableSet_lt measurable_const hgm)
    · have : {a | t < g a} = ∅ := by
        ext a
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hg1 a).trans (not_lt.1 h1)
      simp [this]
  calc ∫⁻ t in Set.Ioi 0, law u {a | t < g a}
      ≤ ∫⁻ t in Set.Ioi 0, (ENNReal.ofReal (Real.exp ε) * law v {a | t < g a} +
          (Set.Iio (1 : ℝ)).indicator (fun _ => δ) t) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioi 0, law v {a | t < g a}) +
          ∫⁻ t in Set.Ioi 0, (Set.Iio (1 : ℝ)).indicator (fun _ => δ) t := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ t in Set.Ioi 0, law v {a | t < g a}) + δ := by
        rw [lintegral_indicator measurableSet_Iio, setLIntegral_const,
          Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
        norm_num

/-- Composing a private mechanism with Markov kernels that move each
event's probability by at most `τ` between neighbouring inputs costs an
additive `e^ε τ` (the proof of Theorem 5.17, p. 20). -/
theorem dp_bind {ι Z Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {law : (ι → Z) → Measure Y} [∀ u, IsProbabilityMeasure (law u)] {ε : ℝ} {δ : ℝ≥0∞}
    (dp : Privacy.DifferentiallyPrivate ε δ law) (κ : (ι → Z) → Kernel Y W)
    [∀ u, IsMarkovKernel (κ u)] {τ : ℝ≥0∞}
    (hκ : ∀ u v, Privacy.Neighbors u v → ∀ y E, MeasurableSet E → κ u y E ≤ κ v y E + τ) :
    Privacy.DifferentiallyPrivate ε (δ + ENNReal.ofReal (Real.exp ε) * τ)
      (fun u => (law u).bind (κ u)) := by
  intro u v huv E hE
  have hm : ∀ w, Measurable fun y => κ w y E := fun w => Kernel.measurable_coe (κ w) hE
  rw [Measure.bind_apply hE (κ u).measurable.aemeasurable,
    Measure.bind_apply hE (κ v).measurable.aemeasurable]
  calc ∫⁻ y, κ u y E ∂(law u)
      ≤ ENNReal.ofReal (Real.exp ε) * (∫⁻ y, κ u y E ∂(law v)) + δ :=
        dp_lintegral dp huv (hm u) (fun y => prob_le_one)
    _ ≤ ENNReal.ofReal (Real.exp ε) * (∫⁻ y, (κ v y E + τ) ∂(law v)) + δ :=
        add_le_add_right (mul_le_mul_left' (lintegral_mono fun y => hκ u v huv y E hE) _) _
    _ = ENNReal.ofReal (Real.exp ε) * (∫⁻ y, κ v y E ∂(law v)) +
          (δ + ENNReal.ofReal (Real.exp ε) * τ) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          mul_add]
        ring

/-- A mixture, with input-independent weights summing to one, of private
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

open GenLimit.Generic in
/-- The sample sets `Ŝ`, `Ŝ'` of neighbouring datasets satisfy `|Ŝ ∖ Ŝ'| ≤ 1`. -/
theorem neighbors_sdiff_card [DecidableEq X] {n : ℕ} {S S' : Fin n → X}
    (hSS : Privacy.Neighbors S S') : (sequenceSample S \ sequenceSample S').card ≤ 1 := by
  obtain ⟨j, hj⟩ := hSS
  refine (Finset.card_le_card (t := {S j}) ?_).trans (by simp)
  intro x hx
  rw [Finset.mem_sdiff, mem_sequenceSample_iff, mem_sequenceSample_iff] at hx
  obtain ⟨⟨i, rfl⟩, hn⟩ := hx
  by_cases hij : i = j
  · subst hij
    simp
  · exact absurd ⟨i, (hj i hij).symm⟩ hn

/-- Splitting `List.ofFn w` at a coordinate `j` where `w` may differ from `u`. -/
theorem ofFn_eq_split {Z : Type*} {n : ℕ} (u w : Fin n → Z) (j : Fin n)
    (hw : ∀ i, i ≠ j → w i = u i) :
    List.ofFn w = (List.ofFn u).take j ++ w j :: (List.ofFn u).drop (j + 1) := by
  have htake : (List.ofFn w).take j = (List.ofFn u).take j := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    apply hw
    intro h
    simp only [List.length_take, List.length_ofFn] at h1
    rw [Fin.ext_iff] at h
    simp only at h
    omega
  have hdrop : (List.ofFn w).drop (j + 1) = (List.ofFn u).drop (j + 1) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn]
    apply hw
    intro h
    rw [Fin.ext_iff] at h
    simp only at h
    omega
  rw [← htake, ← hdrop]
  conv_lhs => rw [← List.take_append_drop j (List.ofFn w)]
  rw [List.drop_eq_getElem_cons (by simp)]
  simp

end GenLimit.Support.ApproximatePrivacy
