import GenLimit.Paper30_TimeSensitiveLanguageGeneration.Results.Overview

/-!
# Paper 30: the Hallucination Barrier (Lemma 1)

Ganju, McVoy, Dughmi, and Teng, *A Theory of Time-Sensitive Language Generation:
Sparse Hallucination Beats Mode Collapse* (arXiv:2605.11302v2), Lemma 1.

The printed lemma says: for every nondecreasing deadline `D` there is a family on
which every randomized generator with worst-case expected hallucination rate
`o(D⁻¹(t)/t)` has lower timely density zero almost surely. `Results.lemma_1`
proves a stronger form by an argument independent of the source proof in
Appendix C, which the PaperMap records as needing repair.

* One family, `sparseFamily`, works for every deadline at once.
* The rate condition is required only on each presentation separately, not
  uniformly over presentations.
* The source's `D⁻¹(t) = min {n : D n ≥ t}` exists only for unbounded `D`. For a
  bounded deadline the rate condition is dropped: the conclusion then holds for
  every generator, because only boundedly many outputs ever count as timely.
* The bad presentation of the target `ℕ` is fixed before the random tape.

Proof. Fix the cutoff `T = max_{j<n} D j`. The timely credit of the first `n`
target elements is at most the target's intersection with the sparse language
plus the hallucinations up to `T`, and `D⁻¹(T) < n`. So the expected
hallucination term is at most `(T/n) · ε · D⁻¹(T)/T ≤ ε`. The sparse
presentation diagonal and Fatou's lemma then give almost-sure lower density zero,
as in the proofs of Theorems 1 and 2.
-/

namespace GenLimit.TimeSensitive

open Filter MeasureTheory GenLimit.KleinbergWei
open scoped Topology

namespace HallucinationBarrier

private theorem count_ratio (K : Set ℕ) {n : ℕ} (hn : n ≠ 0) :
    (targetIntersectionCount id K n : ℝ) / n = naturalNumbersOrder.prefixRatio K n := by
  classical
  simp [targetIntersectionCount, targetPrefix, sequencePrefix, OrderedLanguage.prefixRatio,
    OrderedLanguage.prefixCount, naturalNumbersOrder, hn]

private theorem pow_cofinal : Tendsto (fun m : ℕ => (3:ℕ)^m) atTop atTop :=
  Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide)

/-- For an unbounded deadline, the common cutoff of the first `3^m` ranks
tends to infinity. -/
theorem horizon_tendsto (D : Deadline) (hD : D.IsUnbounded) :
    Tendsto (fun m : ℕ => timelyHorizon D (3^m)) atTop atTop := by
  rw [tendsto_atTop]
  intro N
  obtain ⟨k, hk⟩ := hD N
  filter_upwards [tendsto_atTop.mp pow_cofinal (k + 1)] with m hm
  exact hk.trans (Finset.le_sup (f := ⇑D) (Finset.mem_range.mpr (by omega)))

/-- The generalized inverse of the common cutoff of the first `n` ranks is a
rank below `n`. -/
theorem inverse_horizon_lt (D : Deadline) (hD : D.IsUnbounded) {n : ℕ} (hn : 0 < n) :
    D.inverse hD (timelyHorizon D n) < n := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Finset.range n)
    (Finset.nonempty_range_iff.mpr hn.ne') ⇑D
  have hle : timelyHorizon D n ≤ D i := by rw [timelyHorizon, heq]
  exact lt_of_le_of_lt (D.inverse_min hD hle) (Finset.mem_range.mp hi)

end HallucinationBarrier

namespace RandomizedGenerator

variable {Ω : Type*} [MeasurableSpace Ω] (A : RandomizedGenerator Ω)
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem expectedRate_nonneg (s : ℕ → ℕ) (K : Set ℕ) (t : ℕ) : 0 ≤ A.expectedRate μ s K t :=
  integral_nonneg fun ω => A.loss_nonneg s K t ω

theorem expectedRate_le_one (s : ℕ → ℕ) (K : Set ℕ) (t : ℕ) : A.expectedRate μ s K t ≤ 1 := by
  have h := integral_mono (A.integrable_loss μ s K t) (integrable_const (1:ℝ))
    (fun ω => A.loss_le_one s K t ω)
  simpa [expectedRate] using h

/-- Expected timely density of the first `n` ranks is at most the target's
prefix ratio plus `T/n` times the expected hallucination rate at the common
cutoff `T`. -/
theorem expectedTimely_le_prefixRatio_add_rate (D : ℕ → ℕ) (s : ℕ → ℕ) (K : Set ℕ)
    {n : ℕ} (hn : n ≠ 0) :
    A.expectedTimely μ s D n ≤ naturalNumbersOrder.prefixRatio K n +
      ((timelyHorizon D n : ℝ) / n) * A.expectedRate μ s K (timelyHorizon D n) := by
  classical
  let T := timelyHorizon D n
  let q := naturalNumbersOrder.prefixRatio K n
  let c : ℝ := (T:ℝ) / n
  have pointwise (ω : Ω) : timelyDensity (A.run s ω) id D n ≤ q + c * A.loss s K T ω := by
    have count := (timely_credit_le_common_cutoff (A.run s ω) D n T
      (fun i hi => Finset.le_sup (f := D) (Finset.mem_range.mpr hi))).trans
      (prefix_credit_le_target_intersection_add_hallucinations _ _ K n T)
    have heq : c * A.loss s K T ω = (hallucinationCount (A.run s ω) K T : ℝ) / n := by
      by_cases hT : T = 0
      · simp [c, hT, loss]
      · unfold loss
        simp only [c]
        field_simp
    rw [heq, show q = _ from (HallucinationBarrier.count_ratio K hn).symm, ← add_div]
    simp only [timelyDensity, if_neg hn]
    exact div_le_div_of_nonneg_right (by exact_mod_cast count) (Nat.cast_nonneg _)
  have h := integral_mono (A.integrable_timely μ s D n)
    ((integrable_const q).add ((A.integrable_loss μ s K T).const_mul c)) pointwise
  simpa only [expectedTimely, expectedRate, Pi.add_apply, Pi.mul_apply, integral_add
    (integrable_const q) ((A.integrable_loss μ s K T).const_mul c),
    integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul, q, c, T] using h

end RandomizedGenerator

namespace Results

open HallucinationBarrier

/-- Lemma 1 (Hallucination Barrier), in a stronger form. One fixed countable
family of infinite languages, `sparseFamily`, works for every nondecreasing
deadline `D` and every randomized generator `A`. If `D` is unbounded and, on
every exact presentation of every language in the family, the expected
hallucination rate is `o(D⁻¹(t)/t)`, then some exact presentation of the target
`sparseFamily 0 = ℕ` has lower timely density zero almost surely. If `D` is
bounded, where the source's `D⁻¹` is undefined, the conclusion holds with no
rate condition. The presentation is chosen before the random tape. The printed
hypothesis bounds the supremum of the rate over targets and presentations; this
form needs the bound only for each presentation separately. -/
theorem lemma_1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : RandomizedGenerator Ω) (D : Deadline)
    (rate : ∀ hD : D.IsUnbounded, ∀ (z : ℕ) (s : Generic.Stream ℕ),
      Generic.Presents s (sparseFamily z) →
        (fun t => A.expectedRate μ s (sparseFamily z) t) =o[atTop]
          (fun t => (D.inverse hD t : ℝ) / t)) :
    ∃ s : Generic.Stream ℕ, Generic.Presents s (sparseFamily 0) ∧
      ∀ᵐ ω ∂μ, lowerTimelyDensity (A.run s ω) id D = 0 := by
  have small : ∀ j s, Generic.Presents s (markerIntervalLanguage j) →
      Tendsto (fun m => A.expectedTimely μ s D (3^m)) atTop (𝓝 0) := by
    intro j s hs
    let K := markerIntervalLanguage j
    let e : ℕ → ℝ := fun m => ((timelyHorizon D (3^m) : ℝ) / ((3^m : ℕ) : ℝ)) *
      A.expectedRate μ s K (timelyHorizon D (3^m))
    have e_nonneg (m : ℕ) : 0 ≤ e m :=
      mul_nonneg (by positivity) (A.expectedRate_nonneg μ s K _)
    have term : Tendsto e atTop (𝓝 0) := by
      by_cases hD : D.IsUnbounded
      · have r := rate hD (j+1) s hs
        change (fun t => A.expectedRate μ s K t) =o[atTop] _ at r
        rw [tendsto_order]
        refine ⟨fun a ha => .of_forall fun m => lt_of_lt_of_le ha (e_nonneg m), fun a ha => ?_⟩
        have ev := (horizon_tendsto D hD).eventually
          ((r.def (half_pos ha)).and (eventually_ge_atTop 1))
        filter_upwards [ev] with m hm
        obtain ⟨h1, h2⟩ := hm
        set T := timelyHorizon D (3^m) with hTdef
        have hn : (0:ℝ) < ((3^m : ℕ) : ℝ) := by positivity
        have hT : (0:ℝ) < T := by exact_mod_cast h2
        have hinv : (D.inverse hD T : ℝ) < ((3^m : ℕ) : ℝ) := by
          exact_mod_cast inverse_horizon_lt D hD (pow_pos (by decide) m)
        rw [Real.norm_of_nonneg (A.expectedRate_nonneg μ s K T),
          Real.norm_of_nonneg (by positivity)] at h1
        calc e m = (T:ℝ) / ((3^m : ℕ) : ℝ) * A.expectedRate μ s K T := rfl
          _ ≤ (T:ℝ) / ((3^m : ℕ) : ℝ) * (a / 2 * ((D.inverse hD T : ℝ) / T)) := by gcongr
          _ = a / 2 * ((D.inverse hD T : ℝ) / ((3^m : ℕ) : ℝ)) := by field_simp
          _ ≤ a / 2 * 1 := by
              gcongr
              rw [div_le_one hn]
              exact hinv.le
          _ < a := by linarith
      · simp only [Deadline.IsUnbounded, not_forall, not_exists, not_le] at hD
        obtain ⟨b, hb⟩ := hD
        have up (m : ℕ) : e m ≤ (b:ℝ) / ((3^m : ℕ) : ℝ) := by
          have hT : timelyHorizon D (3^m) ≤ b := Finset.sup_le fun i _ => (hb i).le
          calc e m ≤ ((timelyHorizon D (3^m) : ℝ) / ((3^m : ℕ) : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (A.expectedRate_le_one μ s K _) (by positivity)
            _ ≤ (b:ℝ) / ((3^m : ℕ) : ℝ) := by
                rw [mul_one]
                gcongr
        exact squeeze_zero e_nonneg up
          ((tendsto_const_div_atTop_nhds_zero_nat (b:ℝ)).comp pow_cofinal)
    have up (m : ℕ) : A.expectedTimely μ s D (3^m) ≤
        naturalNumbersOrder.prefixRatio K (3^m) + e m :=
      A.expectedTimely_le_prefixRatio_add_rate μ D s K (pow_ne_zero _ (by decide))
    exact squeeze_zero (fun _ => integral_nonneg fun _ => timelyDensity_nonneg ..) up
      (by simpa [K] using (tendsto_marker_prefixRatio_pow j).add term)
  obtain ⟨s, hs, pos, hpos, bound⟩ := sparse_presentation_diagonal
    (fun s n => A.expectedTimely μ s D n) (timelyHorizon D)
    (fun _ _ n => A.expectedTimely_congr μ D n) small
  refine ⟨s, hs, A.lowerTimely_zero_ae μ s D pos hpos ?_⟩
  exact squeeze_zero (fun _ => integral_nonneg fun _ => timelyDensity_nonneg ..)
    bound tendsto_one_div_add_atTop_nhds_zero_nat

end Results
end GenLimit.TimeSensitive
