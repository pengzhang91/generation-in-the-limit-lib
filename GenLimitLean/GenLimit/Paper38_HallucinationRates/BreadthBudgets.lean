import GenLimit.Paper38_HallucinationRates.RateBudgets
import GenLimit.Support.FiniteBlocks

/-!
# Budgets with room for a distinguished safe pair

Clipping the rounded error budget at `q - 2` leaves three safe tokens in
every layer after the first two. The clipping changes the limiting rate by
zero, including at the endpoint `β = 1`.
-/

namespace GenLimit.HallucinationRates

open Filter

noncomputable def breadthBudget (β : ℝ) : BlockBudget where
  errors := fun i => max 1 (min (i - 1) ⌊β * (i + 1)⌋₊)
  positive := fun _ => le_max_left _ _
  le_size := fun i => max_le (by omega) ((min_le_left _ _).trans (by omega))

theorem breadthBudget_upper (β : ℝ) (hβ : 0 ≤ β) (i : ℕ) :
    ((breadthBudget β).errors i : ℝ) ≤ β * (i + 1) + 1 := by
  change ((max 1 (min (i - 1) ⌊β * (i + 1)⌋₊) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  have hprod : 0 ≤ β * (i + 1 : ℝ) := mul_nonneg hβ (by positivity)
  constructor
  · linarith
  · have hm : ((min (i - 1) ⌊β * (i + 1)⌋₊ : ℕ) : ℝ) ≤ ⌊β * (i + 1)⌋₊ := by
      exact_mod_cast min_le_right (i - 1) ⌊β * (i + 1)⌋₊
    have := Nat.floor_le hprod
    linarith

theorem breadthBudget_lower (β : ℝ) (hβ : β ≤ 1) (i : ℕ) :
    β * (i + 1) - 2 ≤ ((breadthBudget β).errors i : ℝ) := by
  have hi : β * (i + 1) - 2 ≤ ((i - 1 : ℕ) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hβ (by positivity : (0 : ℝ) ≤ i + 1)
    by_cases hi : i = 0
    · subst i
      norm_num at *
      linarith
    · have hs : ((i - 1 : ℕ) : ℝ) + 1 = i := by exact_mod_cast (show i - 1 + 1 = i by omega)
      nlinarith
  have hf : β * (i + 1) - 2 ≤ (⌊β * (i + 1)⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor (β * (i + 1))
    linarith
  have hm : β * (i + 1) - 2 ≤ ((min (i - 1) ⌊β * (i + 1)⌋₊ : ℕ) : ℝ) := by
    simpa only [Nat.cast_min] using le_min hi hf
  change β * (i + 1) - 2 ≤ ((max 1 (min (i - 1) ⌊β * (i + 1)⌋₊) : ℕ) : ℝ)
  exact hm.trans (by exact_mod_cast le_max_right 1 (min (i - 1) ⌊β * (i + 1)⌋₊))

theorem breadthBudget_safe_pair (β : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    2 ≤ (breadthBudget β).safeSize i := by
  have hp : (breadthBudget β).errors i ≤ i :=
    max_le hi ((min_le_left _ _).trans (by omega))
  have hs := (breadthBudget β).safeSize_add_errors i
  omega

theorem breadthBudget_safe_three (β : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    3 ≤ (breadthBudget β).safeSize i := by
  have hp : (breadthBudget β).errors i ≤ i - 1 :=
    max_le (by omega) (min_le_left _ _)
  have hs := (breadthBudget β).safeSize_add_errors i
  omega

theorem breadthBudget_eventually_two (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ N, ∀ i, N ≤ i → 2 ≤ (breadthBudget β).errors i := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / β)
  refine ⟨N, ?_⟩
  intro i hi
  have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hm := mul_le_mul_of_nonneg_left hiR hβ₀.le
  have hprod := (div_lt_iff₀ hβ₀).mp hN
  have hp := breadthBudget_lower β hβ₁ i
  have hp' : (1 : ℝ) < (breadthBudget β).errors i := by nlinarith
  have : 1 < (breadthBudget β).errors i := by exact_mod_cast hp'
  omega

theorem breadthBudget_generates (β : ℝ) (hβ : 0 ≤ β) :
    RateGenerates (blockGenerator (breadthBudget β)) (blockClass (breadthBudget β)) β := by
  apply block_rateGenerates _ β hβ
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro i hi
  have hiR : (N : ℝ) ≤ i := by exact_mod_cast hi
  have hprod := (div_lt_iff₀ hε).mp hN
  have hmul := mul_le_mul_of_nonneg_left hiR hε.le
  have := breadthBudget_upper β hβ i
  nlinarith

end GenLimit.HallucinationRates
