import GenLimit.Paper39_DenseGeneration.Matching.Credits
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Ranking credits when each input permits several announcements

Each of the `q` slots in a benchmark row can charge the entire online
credit of its slot and one `q`-th of its benchmark partner's offline credit.
-/

namespace GenLimit.DenseGeneration.Matching.Batch

open scoped BigOperators Topology
open Filter

noncomputable def ratio (q : ℕ) : ℝ := q * (1 - Real.exp (-(1 / (q : ℝ))))

noncomputable def price (q b j : ℕ) : ℝ := (1 - 1 / ((q*b : ℕ) + 1 : ℝ)) ^ (b-j)

theorem price_bounds (q b j : ℕ) : price q b j ∈ Set.Icc 0 1 := by
  obtain ⟨h₀,h₁⟩ := Randomized.base_mem_Icc (q*b)
  exact ⟨pow_nonneg h₀ _, pow_le_one₀ h₀ h₁⟩

theorem price_monotone (q b : ℕ) : Monotone (price q b) := fun _ _ h =>
  pow_le_pow_of_le_one (Randomized.base_mem_Icc (q*b)).1 (Randomized.base_mem_Icc (q*b)).2
    (Nat.sub_le_sub_left h b)

@[simp] theorem price_last (q b : ℕ) : price q b b = 1 := by simp [price]

theorem price_step (q : ℕ) {b j : ℕ} (hj : j < b) :
    (q*b : ℝ) * (price q b (j+1) - price q b j) = price q b j := by
  have h : b-j = b-(j+1)+1 := by omega
  unfold price
  rw [h,pow_succ]
  push_cast
  field_simp
  ring

theorem price_sum {q : ℕ} (hq : 0 < q) (b l : ℕ) (hl : l ≤ b) :
    ∑ j ∈ Finset.range l, price q b j / q = (b : ℝ) * (price q b l - price q b 0) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih (by omega), ← eq_sub_iff_add_eq']
    apply (div_eq_iff hqR.ne').2
    linarith only [price_step q (b := b) (j := l) (by omega)]

theorem threshold_sum {q b l : ℕ} (hq : 0 < q) (hl : l ≤ b) :
    ∑ j : Fin b, ((1 - price q b l) + (if j.val < l then price q b j else 0) / q) =
      (b : ℝ) * (1 - price q b 0) := by
  have hf : (∑ j : Fin b, (if j.val < l then price q b j else 0) / q) =
      ∑ j ∈ Finset.range l, price q b j / q := by
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ j ∈ Finset.range b, (if j < l then price q b j / q else 0) :=
        Finset.sum_congr rfl fun j hj => by
          rw [dif_pos (Finset.mem_range.mp hj)]
          split_ifs <;> simp
      _ = _ := by
        rw [← Finset.sum_filter]
        congr
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
  rw [Finset.sum_add_distrib, hf, price_sum hq b l hl]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem expected_edge {q b n : ℕ} (hq : 0 < q) (hb : 0 < b) (rows : ℕ → Finset (Fin n))
    {m t : ℕ} (ht : t < m) {v : Fin n} (hv : v ∈ rows t) :
    1 - price q b 0 ≤ 𝔼 f : Fin n → Fin b,
      (onlineAt (price q b) f rows t + offlineAt (price q b) f rows m v / q) := by
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  rw [← expect_update hb v, ← Fintype.expect_const (ι := Fin n → Fin b) (1 - price q b 0)]
  apply Finset.expect_le_expect
  intro f _
  obtain ⟨l,hl,h⟩ := gain_threshold (price q b) (price_bounds q b) (price_monotone q b)
    (price_last q b) f rows ht hv
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, le_div_iff₀ (by exact_mod_cast hb), mul_comm,
    ← threshold_sum hq hl]
  exact Finset.sum_le_sum fun j _ => add_le_add (h j).1 (div_le_div_of_nonneg_right (h j).2 (Nat.cast_nonneg _))

theorem price_limit {q : ℕ} (hq : 0 < q) :
    Tendsto (fun b : ℕ => price q b 0) atTop (𝓝 (Real.exp (-(1/(q : ℝ))))) := by
  rw [Real.exp_neg]
  apply ((Real.tendsto_one_add_div_pow_exp (1/(q : ℝ))).inv₀ (Real.exp_pos _).ne').congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [price, Nat.sub_zero, Nat.cast_mul, ← inv_pow]
  congr 1
  field_simp
  ring

/-- In particular the loss from unit density is at most `1/(q+1)`. -/
theorem ratio_bounds {q : ℕ} (hq : 0 < q) : 1 - 1/((q : ℝ)+1) ≤ ratio q ∧ ratio q ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp := Real.add_one_le_exp (1/(q : ℝ))
  have hn := Real.add_one_le_exp (-(1/(q : ℝ)))
  unfold ratio
  constructor
  · rw [Real.exp_neg]
    have h := inv_anti₀ (by positivity : 0 < 1/(q : ℝ)+1) hp
    calc
      _ = (q : ℝ) * (1 - (1/(q : ℝ)+1)⁻¹) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hqR.le
  · calc
      _ ≤ (q : ℝ) * (1 - (-(1/(q : ℝ))+1)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hn 1) hqR.le
      _ = 1 := by field_simp; ring

end GenLimit.DenseGeneration.Matching.Batch
