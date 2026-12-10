import GenLimit.Paper46_PACLearningToSample.Algorithm2
import GenLimit.Paper46_PACLearningToSample.Constructions
import GenLimit.Support.TotalVariation
import GenLimit.Support.DiscreteSampleEstimates
import GenLimit.Support.BinomialPascal

/-!
# P46 proofs: total variation on discrete laws (blueprint TV1–TV14)

The paper-local `tvDist` (`Definitions.lean`) is, by definition, the library's
`Support.TotalVariation.tvDist` (`tvDist_eq_support`). The proofs of TV1–TV14
live in `GenLimit.Support.TotalVariation`; this file restates the facts about
`tvDist` for the paper's definition, under the names the rest of the P46
proofs use, and exports the general facts of `Support.TotalVariation`,
`Support.DiscreteSampleEstimates` and `Support.BinomialPascal` that do not
mention `tvDist` into the `Proofs` namespace.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

export GenLimit.Support.TotalVariation (toReal_summable tsum_toReal probability_eq_tsum
  absDiff_summable indicator_summable toReal_le_iff probability_bind_le)

export GenLimit.Support.DiscreteSampleEstimates (probability_pure_of_mem
  probability_pure_of_not_mem bind_congr_support bind_map_comm tsum_bind_mul tsum_map_mul
  tsum_samples_count probability_all_mem_le_exp mul_exp_le_of_log_le)

export GenLimit.Support.BinomialPascal (binN binN_apply le_of_mem_support_binN binN_succ
  tsum_bernoulli_mul)

noncomputable section

universe u v

variable {α : Type u} {β : Type v}

/-- The paper's total variation is the library's `Support.TotalVariation.tvDist`. -/
theorem tvDist_eq_support (p q : PMF α) : tvDist p q = Support.TotalVariation.tvDist p q :=
  rfl

theorem tvDist_comm' (p q : PMF α) : tvDist p q = tvDist q p :=
  Support.TotalVariation.tvDist_comm p q

/-- TV5: the event characterization. -/
theorem tvDist_eq_probability_sub (p q : PMF α) :
    tvDist p q = probability p {x | q x ≤ p x} - probability q {x | q x ≤ p x} :=
  Support.TotalVariation.tvDist_eq_probability_sub p q

/-- TV6. -/
theorem probability_sub_le_tvDist (p q : PMF α) (E : Set α) :
    probability p E - probability q E ≤ tvDist p q :=
  Support.TotalVariation.probability_sub_le_tvDist p q E

/-- TV7. -/
theorem abs_probability_sub_le_tvDist' (p q : PMF α) (E : Set α) :
    |probability p E - probability q E| ≤ tvDist p q :=
  Support.TotalVariation.abs_probability_sub_le_tvDist p q E

/-- TV8. -/
theorem tvDist_le_of_forall (p q : PMF α) (c : ℝ)
    (h : ∀ E : Set α, probability p E - probability q E ≤ c) : tvDist p q ≤ c :=
  Support.TotalVariation.tvDist_le_of_forall p q c h

/-- TV9. -/
theorem tvDist_le_one' (p q : PMF α) : tvDist p q ≤ 1 :=
  Support.TotalVariation.tvDist_le_one p q

/-- TV10. -/
theorem tvDist_triangle' (p q r : PMF α) : tvDist p r ≤ tvDist p q + tvDist q r :=
  Support.TotalVariation.tvDist_triangle p q r

/-- TV11: data processing through a kernel. -/
theorem tvDist_bind_left_le (p q : PMF α) (K : α → PMF β) :
    tvDist (p.bind K) (q.bind K) ≤ tvDist p q :=
  Support.TotalVariation.tvDist_bind_left_le p q K

/-- TV12: convexity in the kernel. -/
theorem tvDist_bind_right_le (p : PMF α) (K₁ K₂ : α → PMF β) (c : ℝ)
    (h : ∀ a ∈ p.support, tvDist (K₁ a) (K₂ a) ≤ c) :
    tvDist (p.bind K₁) (p.bind K₂) ≤ c :=
  Support.TotalVariation.tvDist_bind_right_le p K₁ K₂ c h

/-- TV13: data processing through a map. -/
theorem tvDist_map_le' (p q : PMF α) (f : α → β) :
    tvDist (p.map f) (q.map f) ≤ tvDist p q :=
  Support.TotalVariation.tvDist_map_le p q f

/-- `tvDist p q = 1 − ∑ min(p, q)`. -/
theorem tvDist_eq_one_sub_tsum_min (p q : PMF α) :
    tvDist p q = 1 - ∑' x, min (p x).toReal (q x).toReal :=
  Support.TotalVariation.tvDist_eq_one_sub_tsum_min p q

/-- Weighted version of TV12 over a finite index type. -/
theorem tvDist_bind_weighted [Fintype α] (q : PMF α) (K₁ K₂ : α → PMF β) (c : α → ℝ)
    (hc : ∀ a, tvDist (K₁ a) (K₂ a) ≤ c a) :
    tvDist (q.bind K₁) (q.bind K₂) ≤ ∑' a, (q a).toReal * c a :=
  Support.TotalVariation.tvDist_bind_weighted q K₁ K₂ c hc

/-- SA1 (`tvDist_samples_le`). -/
theorem tvDist_samples_le' (p q : PMF α) (N : ℕ) :
    tvDist (samples p N) (samples q N) ≤ N * tvDist p q :=
  Support.TotalVariation.tvDist_samples_le p q N

end

end GenLimit.PACLearningToSample.Proofs
