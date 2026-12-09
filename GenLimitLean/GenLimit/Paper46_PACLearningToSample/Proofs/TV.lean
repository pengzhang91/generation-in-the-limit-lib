import GenLimit.Paper46_PACLearningToSample.Algorithm2
import GenLimit.Paper46_PACLearningToSample.Constructions

/-!
# P46 proofs: total variation on discrete laws (blueprint TV1–TV14)

`tvDist` is paper-local (no total-variation declaration exists in the
library). Everything is reduced to the event characterization
`tvDist p q = p(E⁺) − q(E⁺)` with `E⁺ = {q ≤ p}` (TV5), from which the
bound for every event (TV6), data processing (TV11, TV13) and convexity
(TV12) follow.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u v

variable {α : Type u} {β : Type v}

/-- TV1. -/
theorem toReal_summable (p : PMF α) : Summable fun x => (p x).toReal :=
  ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)

/-- TV2. -/
theorem tsum_toReal (p : PMF α) : ∑' x, (p x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => p.apply_ne_top x), PMF.tsum_coe, ENNReal.toReal_one]

/-- TV3. -/
theorem probability_eq_tsum (p : PMF α) (E : Set α) :
    probability p E = ∑' x, E.indicator (fun x => (p x).toReal) x := by
  unfold probability
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr; intro x
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx]
  · intro x
    by_cases hx : x ∈ E <;> simp [Set.indicator, hx, p.apply_ne_top]

/-- TV4. -/
theorem absDiff_summable (p q : PMF α) :
    Summable fun x => |(p x).toReal - (q x).toReal| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_)
    ((toReal_summable p).add (toReal_summable q))
  have h1 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The indicator of a real-valued law is summable. -/
theorem indicator_summable (p : PMF α) (E : Set α) :
    Summable (E.indicator fun x => (p x).toReal) :=
  Summable.of_nonneg_of_le (fun x => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) x)
    (fun x => Set.indicator_le_self' (fun _ _ => ENNReal.toReal_nonneg) x) (toReal_summable p)

theorem toReal_le_iff (p q : PMF α) (x : α) : q x ≤ p x ↔ (q x).toReal ≤ (p x).toReal :=
  (ENNReal.toReal_le_toReal (q.apply_ne_top x) (p.apply_ne_top x)).symm

theorem tvDist_comm' (p q : PMF α) : tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  exact tsum_congr fun x => abs_sub_comm _ _

/-- TV5: the event characterization. -/
theorem tvDist_eq_probability_sub (p q : PMF α) :
    tvDist p q = probability p {x | q x ≤ p x} - probability q {x | q x ≤ p x} := by
  set E : Set α := {x | q x ≤ p x} with hE
  have hp := toReal_summable p
  have hq := toReal_summable q
  have hpE := indicator_summable p E
  have hqE := indicator_summable q E
  have key : ∀ x, |(p x).toReal - (q x).toReal| =
      2 * (E.indicator (fun x => (p x).toReal) x - E.indicator (fun x => (q x).toReal) x) -
        ((p x).toReal - (q x).toReal) := by
    intro x
    by_cases hx : x ∈ E
    · have h' : (q x).toReal ≤ (p x).toReal := (toReal_le_iff p q x).mp hx
      simp only [Set.indicator, hx, if_true]
      rw [abs_of_nonneg (by linarith)]; ring
    · have h' : ¬ (q x).toReal ≤ (p x).toReal := fun h => hx ((toReal_le_iff p q x).mpr h)
      simp only [Set.indicator, hx, if_false]
      rw [abs_of_neg (by linarith)]; ring
  unfold tvDist
  rw [tsum_congr key, Summable.tsum_sub ((hpE.sub hqE).mul_left 2) (hp.sub hq), tsum_mul_left,
    Summable.tsum_sub hpE hqE, Summable.tsum_sub hp hq, tsum_toReal p, tsum_toReal q,
    ← probability_eq_tsum, ← probability_eq_tsum]
  ring

/-- TV6. -/
theorem probability_sub_le_tvDist (p q : PMF α) (E : Set α) :
    probability p E - probability q E ≤ tvDist p q := by
  rw [tvDist_eq_probability_sub, probability_eq_tsum p E, probability_eq_tsum q E,
    probability_eq_tsum p, probability_eq_tsum q,
    ← Summable.tsum_sub (indicator_summable p E) (indicator_summable q E),
    ← Summable.tsum_sub (indicator_summable p _) (indicator_summable q _)]
  refine Summable.tsum_le_tsum (fun x => ?_) ((indicator_summable p E).sub (indicator_summable q E))
    ((indicator_summable p _).sub (indicator_summable q _))
  have hiff := toReal_le_iff p q x
  by_cases hx : x ∈ E <;> by_cases hx' : q x ≤ p x <;>
    simp only [Set.indicator, hx, hx', Set.mem_setOf_eq, if_true, if_false] <;>
    [exact le_rfl; linarith [not_le.mp (fun h => hx' (hiff.mpr h))]; linarith [hiff.mp hx'];
      exact le_rfl]

/-- TV7. -/
theorem abs_probability_sub_le_tvDist' (p q : PMF α) (E : Set α) :
    |probability p E - probability q E| ≤ tvDist p q := by
  refine abs_sub_le_iff.mpr ⟨probability_sub_le_tvDist p q E, ?_⟩
  rw [tvDist_comm']
  exact probability_sub_le_tvDist q p E

/-- TV8. -/
theorem tvDist_le_of_forall (p q : PMF α) (c : ℝ)
    (h : ∀ E : Set α, probability p E - probability q E ≤ c) : tvDist p q ≤ c := by
  rw [tvDist_eq_probability_sub]
  exact h _

/-- TV9. -/
theorem tvDist_le_one' (p q : PMF α) : tvDist p q ≤ 1 := by
  rw [tvDist_eq_probability_sub]
  linarith [probability_le_one p {x | q x ≤ p x}, probability_nonneg q {x | q x ≤ p x}]

/-- TV10. -/
theorem tvDist_triangle' (p q r : PMF α) : tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← Summable.tsum_add (absDiff_summable p q) (absDiff_summable q r)]
  exact mul_le_mul_of_nonneg_left
    (Summable.tsum_le_tsum (fun x => abs_sub_le _ _ _) (absDiff_summable p r)
      ((absDiff_summable p q).add (absDiff_summable q r))) (by norm_num)

/-- TV11: data processing through a kernel. -/
theorem tvDist_bind_left_le (p q : PMF α) (K : α → PMF β) :
    tvDist (p.bind K) (q.bind K) ≤ tvDist p q := by
  apply tvDist_le_of_forall
  intro E
  rw [probability_bind_eq_tsum, probability_bind_eq_tsum, tvDist_eq_probability_sub,
    probability_eq_tsum p, probability_eq_tsum q]
  have hk0 : ∀ a, 0 ≤ probability (K a) E := fun a => probability_nonneg _ _
  have hk1 : ∀ a, probability (K a) E ≤ 1 := fun a => probability_le_one _ _
  have sm : ∀ r : PMF α, Summable fun a => (r a).toReal * probability (K a) E := fun r =>
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (hk0 a))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (hk1 a)) (toReal_summable r)
  rw [← Summable.tsum_sub (sm p) (sm q),
    ← Summable.tsum_sub (indicator_summable p _) (indicator_summable q _)]
  refine Summable.tsum_le_tsum (fun a => ?_) ((sm p).sub (sm q))
    ((indicator_summable p _).sub (indicator_summable q _))
  have h0 := hk0 a
  have h1 := hk1 a
  by_cases ha : q a ≤ p a
  · have h2 : (q a).toReal ≤ (p a).toReal := (toReal_le_iff p q a).mp ha
    simp only [Set.indicator, Set.mem_setOf_eq, ha, if_true]
    nlinarith
  · have h2 : (p a).toReal ≤ (q a).toReal := ENNReal.toReal_mono (q.apply_ne_top a) (le_of_not_ge ha)
    simp only [Set.indicator, Set.mem_setOf_eq, ha, if_false]
    nlinarith

/-- TV12: convexity in the kernel. -/
theorem tvDist_bind_right_le (p : PMF α) (K₁ K₂ : α → PMF β) (c : ℝ)
    (h : ∀ a ∈ p.support, tvDist (K₁ a) (K₂ a) ≤ c) :
    tvDist (p.bind K₁) (p.bind K₂) ≤ c := by
  apply tvDist_le_of_forall
  intro E
  rw [probability_bind_eq_tsum, probability_bind_eq_tsum]
  have sm : ∀ K : α → PMF β, Summable fun a => (p a).toReal * probability (K a) E := fun K =>
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (probability_nonneg _ _))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (probability_le_one _ _))
      (toReal_summable p)
  rw [← Summable.tsum_sub (sm K₁) (sm K₂)]
  calc _ ≤ ∑' a, (p a).toReal * c :=
        Summable.tsum_le_tsum (fun a => ?_) ((sm K₁).sub (sm K₂)) ((toReal_summable p).mul_right c)
    _ = c := by rw [tsum_mul_right, tsum_toReal, one_mul]
  by_cases ha : a ∈ p.support
  · have := (probability_sub_le_tvDist (K₁ a) (K₂ a) E).trans (h a ha)
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left this ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- TV13: data processing through a map. -/
theorem tvDist_map_le' (p q : PMF α) (f : α → β) :
    tvDist (p.map f) (q.map f) ≤ tvDist p q := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact tvDist_bind_left_le _ _ _

/-- TV14: the adaptive union bound for one `bind`. -/
theorem probability_bind_le (p : PMF α) (q : α → PMF β) (B : Set α) (E : Set β) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ a ∈ p.support, a ∉ B → probability (q a) E ≤ c) :
    probability (p.bind q) E ≤ probability p B + c := by
  rw [probability_bind_eq_tsum, probability_eq_tsum p B]
  have s : Summable fun a => (p a).toReal * probability (q a) E :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (probability_nonneg _ _))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (probability_le_one _ _))
      (toReal_summable p)
  calc _ ≤ ∑' a, (B.indicator (fun x => (p x).toReal) a + (p a).toReal * c) :=
        Summable.tsum_le_tsum (fun a => ?_) s
          ((indicator_summable p B).add ((toReal_summable p).mul_right c))
    _ = _ := by
        rw [Summable.tsum_add (indicator_summable p B) ((toReal_summable p).mul_right c),
          tsum_mul_right, tsum_toReal, one_mul]
  have hk0 := probability_nonneg (q a) E
  have hk1 := probability_le_one (q a) E
  have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  by_cases hB : a ∈ B
  · simp only [Set.indicator, hB, if_true]
    nlinarith
  · simp only [Set.indicator, hB, if_false, zero_add]
    by_cases ha : a ∈ p.support
    · exact mul_le_mul_of_nonneg_left (h a ha hB) hp0
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]

end

end GenLimit.PACLearningToSample.Proofs
