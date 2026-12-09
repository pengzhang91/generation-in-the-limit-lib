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
  sorry

/-- TV4. -/
theorem absDiff_summable (p q : PMF α) :
    Summable fun x => |(p x).toReal - (q x).toReal| := by
  sorry

/-- TV5: the event characterization. -/
theorem tvDist_eq_probability_sub (p q : PMF α) :
    tvDist p q = probability p {x | q x ≤ p x} - probability q {x | q x ≤ p x} := by
  sorry

/-- TV6. -/
theorem probability_sub_le_tvDist (p q : PMF α) (E : Set α) :
    probability p E - probability q E ≤ tvDist p q := by
  sorry

/-- TV7. -/
theorem abs_probability_sub_le_tvDist' (p q : PMF α) (E : Set α) :
    |probability p E - probability q E| ≤ tvDist p q := by
  sorry

/-- TV8. -/
theorem tvDist_le_of_forall (p q : PMF α) (c : ℝ)
    (h : ∀ E : Set α, probability p E - probability q E ≤ c) : tvDist p q ≤ c := by
  sorry

/-- TV9. -/
theorem tvDist_le_one' (p q : PMF α) : tvDist p q ≤ 1 := by
  sorry

/-- TV10. -/
theorem tvDist_triangle' (p q r : PMF α) : tvDist p r ≤ tvDist p q + tvDist q r := by
  sorry

/-- TV11: data processing through a kernel. -/
theorem tvDist_bind_left_le (p q : PMF α) (K : α → PMF β) :
    tvDist (p.bind K) (q.bind K) ≤ tvDist p q := by
  sorry

/-- TV12: convexity in the kernel. -/
theorem tvDist_bind_right_le (p : PMF α) (K₁ K₂ : α → PMF β) (c : ℝ)
    (h : ∀ a ∈ p.support, tvDist (K₁ a) (K₂ a) ≤ c) :
    tvDist (p.bind K₁) (p.bind K₂) ≤ c := by
  sorry

/-- TV13: data processing through a map. -/
theorem tvDist_map_le' (p q : PMF α) (f : α → β) :
    tvDist (p.map f) (q.map f) ≤ tvDist p q := by
  sorry

/-- TV14: the adaptive union bound for one `bind`. -/
theorem probability_bind_le (p : PMF α) (q : α → PMF β) (B : Set α) (E : Set β) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ a ∈ p.support, a ∉ B → probability (q a) E ≤ c) :
    probability (p.bind q) E ≤ probability p B + c := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
