import GenLimit.Paper38_HallucinationRates.BlockUpperBound

/-! # Integer budgets for every real rate in `[0,1]` -/

namespace GenLimit.HallucinationRates

open Filter
open scoped Topology

/-- Ceiling budgets approach the desired rate from above. At zero we keep
one possible error per block, which separates zero rate from finite error. -/
noncomputable def rateBudget (β : ℝ) (hβ : β ≤ 1) : BlockBudget where
  errors := fun i => max 1 ⌈β * (i + 1)⌉₊
  positive := fun _ => le_max_left _ _
  le_size := by
    intro i
    apply max_le (by omega)
    rw [Nat.ceil_le]
    have hi : (0 : ℝ) ≤ i + 1 := by positivity
    simpa using mul_le_mul_of_nonneg_right hβ hi

theorem rateBudget_lower (β : ℝ) (hβ : β ≤ 1) (i : ℕ) :
    β * (i + 1) ≤ ((rateBudget β hβ).errors i : ℝ) := by
  change β * (i + 1) ≤ ((max 1 ⌈β * (i + 1)⌉₊ : ℕ) : ℝ)
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈β * (i + 1)⌉₊)

theorem rateBudget_upper (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (i : ℕ) :
    ((rateBudget β hβ₁).errors i : ℝ) ≤ β * (i + 1) + 1 := by
  change ((max 1 ⌈β * (i + 1)⌉₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  constructor
  · have : 0 ≤ β * (i + 1 : ℝ) := mul_nonneg hβ₀ (by positivity)
    linarith
  · exact (Nat.ceil_lt_add_one (mul_nonneg hβ₀ (by positivity))).le

theorem rateBudget_tail (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ i, N ≤ i → ((rateBudget β hβ₁).errors i : ℝ) ≤ (β + ε) * (i + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro i hi
  have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hprod : 1 < ε * (N : ℝ) := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hiR hε.le
  have := rateBudget_upper β hβ₀ hβ₁ i
  nlinarith

theorem rateBudget_generatable (β : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    RateGeneratable (blockClass (rateBudget β hβ₁)) β :=
  ⟨blockGenerator _, block_rateGenerates _ β hβ₀ (rateBudget_tail β hβ₀ hβ₁)⟩

end GenLimit.HallucinationRates
