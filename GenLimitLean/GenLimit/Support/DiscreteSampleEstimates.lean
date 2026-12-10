import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import GenLimit.Support.DiscreteIID

/-!
# Sums against discrete kernels and i.i.d. sample estimates

Paper-independent facts about laws `PMF α` and the ordered i.i.d. samples of
`DiscreteIID`:

* point masses (`probability_pure_of_mem`, `probability_pure_of_not_mem`);
* two rewriting rules for `bind`: congruence on the support
  (`bind_congr_support`) and commuting a `bind` past a `map`
  (`bind_map_comm`);
* sums against `bind` and `map` (`tsum_bind_mul`, `tsum_map_mul`), and the
  expected number of copies of `y` in `n` draws, `n · p(y)`
  (`tsum_samples_count`);
* all `N` draws land in a set of probability at most `1 − ε` with probability
  at most `e^{−εN}` (`probability_all_mem_le_exp`), and the sample-size
  arithmetic `N ≥ (1/ε) log(K/δ) ⇒ K e^{−εN} ≤ δ` (`mul_exp_le_of_log_le`).

First used for P46 (Alkis Kalavasis, Shuchen Li and Manolis Zampetakis).
-/

namespace GenLimit.Support.DiscreteSampleEstimates

open GenLimit.DiscreteIID
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-! ## Point masses and `bind` -/

theorem probability_pure_of_mem {β : Type*} (b : β) (E : Set β) (h : b ∈ E) :
    probability (PMF.pure b) E = 1 := by
  unfold probability
  rw [PMF.toOuterMeasure_pure_apply, if_pos h]
  rfl

theorem probability_pure_of_not_mem {β : Type*} (b : β) (E : Set β) (h : b ∉ E) :
    probability (PMF.pure b) E = 0 := by
  unfold probability
  rw [PMF.toOuterMeasure_pure_apply, if_neg h]
  rfl

/-- Two kernels that agree on the support give the same `bind`. -/
theorem bind_congr_support {β γ : Type*} (q : PMF β) (f f' : β → PMF γ)
    (h : ∀ a ∈ q.support, f a = f' a) : q.bind f = q.bind f' := by
  ext y
  simp only [PMF.bind_apply]
  congr 1
  funext a
  by_cases ha : q a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff _ _).mpr ha)]

/-- Commuting a `bind` past a `map` of an independent law. -/
theorem bind_map_comm {β γ δ : Type*} (S : PMF β) (Q : PMF γ) (f : γ → β → δ) :
    (S.bind fun T => Q.map fun o => f o T) = Q.bind fun o => S.map (f o) := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm S Q _

/-! ## Sums against `bind`, `map` and i.i.d. samples -/

theorem tsum_bind_mul {β γ : Type*} (p : PMF β) (f : β → PMF γ) (g : γ → ℝ≥0∞) :
    ∑' b, p.bind f b * g b = ∑' a, p a * ∑' b, f a b * g b := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1
  funext a
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext b
  ring

theorem tsum_map_mul {β γ : Type*} (p : PMF β) (h : β → γ) (g : γ → ℝ≥0∞) :
    ∑' b, p.map h b * g b = ∑' a, p a * g (h a) := by
  rw [← PMF.bind_pure_comp, tsum_bind_mul]
  congr 1
  funext a
  congr 1
  rw [tsum_eq_single (h a) (fun b hb => by simp [PMF.pure_apply, hb])]
  simp

/-- The expected number of copies of `y` in `n` i.i.d. draws is `n · p(y)`. -/
theorem tsum_samples_count [DecidableEq α] (p : PMF α) (n : ℕ) (y : α) :
    ∑' xs, samples p n xs * (xs.count y : ℝ≥0∞) = n * p y := by
  induction n with
  | zero => simp [samples, PMF.pure_apply]
  | succ n ih =>
    rw [samples, tsum_bind_mul]
    have hin : ∀ x, ∑' b, ((samples p n).map (List.cons x)) b * ((b.count y : ℕ) : ℝ≥0∞) =
        n * p y + if x = y then 1 else 0 := by
      intro x
      rw [tsum_map_mul]
      simp_rw [List.count_cons, Nat.cast_add, mul_add]
      rw [ENNReal.tsum_add, ih, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      congr 1
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy]
    simp_rw [hin, mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [tsum_eq_single y (fun b hb => by simp [hb])]
    simp only [if_true, mul_one]
    push_cast
    ring

/-! ## Exponential tail of "all draws in a set" -/

/-- All `N` draws land in a set of probability at most `1 − ε` with probability
at most `e^{−εN}`. -/
theorem probability_all_mem_le_exp (p : PMF α) (A : Set α) (ε : ℝ)
    (h : probability p A ≤ 1 - ε) (N : ℕ) :
    probability (samples p N) {S | ∀ x ∈ S, x ∈ A} ≤ Real.exp (-(ε * N)) := by
  have hall : probability (samples p N) {S | ∀ x ∈ S, x ∈ A} = (probability p A) ^ N := by
    unfold probability
    rw [samples_all, ENNReal.toReal_pow]
  rw [hall]
  have h0 := probability_nonneg p A
  calc probability p A ^ N ≤ (Real.exp (-ε)) ^ N :=
        pow_le_pow_left₀ h0 (h.trans (by linarith [Real.add_one_le_exp (-ε)])) N
    _ = Real.exp (-(ε * N)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The sample-size arithmetic: `N ≥ (1/ε) log(K/δ)` gives `K e^{−εN} ≤ δ`. -/
theorem mul_exp_le_of_log_le (K : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N : ℕ)
    (hN : (1 / ε) * Real.log (K / δ) ≤ N) : (K : ℝ) * Real.exp (-(ε * N)) ≤ δ := by
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0]; simp; linarith
  · have hc : (0 : ℝ) < K := by exact_mod_cast hpos
    have hlog : Real.log (K / δ) ≤ ε * N := by
      have := mul_le_mul_of_nonneg_left hN hε.le
      rwa [← mul_assoc, mul_one_div_cancel hε.ne', one_mul] at this
    have hexp : Real.exp (-(ε * N)) ≤ δ / K := by
      rw [show δ / K = Real.exp (Real.log (δ / K)) from (Real.exp_log (by positivity)).symm]
      apply Real.exp_le_exp.mpr
      rw [Real.log_div hδ.ne' hc.ne']
      rw [Real.log_div hc.ne' hδ.ne'] at hlog
      linarith
    calc (K : ℝ) * Real.exp (-(ε * N)) ≤ K * (δ / K) := mul_le_mul_of_nonneg_left hexp hc.le
      _ = δ := by field_simp

end

end GenLimit.Support.DiscreteSampleEstimates
