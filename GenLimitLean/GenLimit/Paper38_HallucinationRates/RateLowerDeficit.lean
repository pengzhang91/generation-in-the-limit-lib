import GenLimit.Paper38_HallucinationRates.BlockLowerBound
import GenLimit.Paper38_HallucinationRates.BreadthBudgets

/-! # A bounded loss per block does not change the adversarial rate -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.KleinbergWei
open scoped Classical BigOperators

theorem adversaryHistory_length_quadratic (P : BlockBudget) (G : FreshGenerator BlockWord)
    (R : StageRule P G) (n : ℕ) :
    2 * (adversaryHistory P G R n).length = n * (n + 1) := by
  induction n with
  | zero => simp [adversaryHistory]
  | succ n ih =>
    rw [adversaryHistory_succ, List.length_append, chosenStage_length]
    nlinarith

theorem blockStream_rate_ge_of_deficit (P : BlockBudget) (G : FreshGenerator BlockWord)
    (R : StageRule P G) (β c : ℝ) (hc : 0 ≤ c)
    (hbudget : ∀ i, β * (i + 1) - c ≤ (P.errors i : ℝ)) :
    β ≤ hallucinationRate G (adversaryData P G R).language (blockStream P G R) := by
  let W := wrongTimes G (adversaryData P G R).language (blockStream P G R)
  have hcount : ∀ n, β * ((adversaryHistory P G R n).length : ℝ) - c * n ≤
      (timeOrder.prefixCount W (adversaryHistory P G R n).length : ℝ) := by
    intro n
    have hs := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hbudget i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    have hl : (∑ i ∈ Finset.range n, (i + 1 : ℝ)) = (adversaryHistory P G R n).length := by
      exact_mod_cast (adversaryHistory_length_sum P G R n).symm
    simp only [hl, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    have hle := (show (∑ i ∈ Finset.range n, (P.errors i : ℝ)) ≤
      timeOrder.prefixCount W (adversaryHistory P G R n).length by
        exact_mod_cast blockStream_error_count P G R n)
    nlinarith
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * c / (β - r))
  have hδ : 0 < β - r := sub_pos.mpr hr
  have hM' : 2 * c < (M : ℝ) * (β - r) := (div_lt_iff₀ hδ).mp hM
  apply le_limsup_of_frequently_le
  · apply frequently_atTop.mpr
    intro N
    let s := max M N + 1
    let n := (adversaryHistory P G R s).length
    have hs : 0 < s := by dsimp [s]; omega
    have hNs : N < s := by dsimp [s]; omega
    have hMs : (M : ℝ) ≤ s := by exact_mod_cast (show M ≤ s by dsimp [s]; omega)
    have hsn : s ≤ n := adversaryHistory_progress P G R s
    have hn : 0 < n := lt_of_lt_of_le hs hsn
    have hquad : (2 : ℝ) * n = (s : ℝ) * (s + 1) := by
      exact_mod_cast adversaryHistory_length_quadratic P G R s
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hm := mul_le_mul_of_nonneg_right hMs hδ.le
    have hscaled := mul_le_mul_of_nonneg_right (show 2 * c ≤ (s : ℝ) * (β - r) by linarith) hsR.le
    have hgap : c * s ≤ (β - r) * n := by nlinarith
    refine ⟨n, by omega, ?_⟩
    change r ≤ timeOrder.prefixRatio W n
    rw [OrderedLanguage.prefixRatio, if_neg (by omega)]
    apply (le_div_iff₀ (by exact_mod_cast hn)).mpr
    have hb := hcount s
    change β * (n : ℝ) - c * s ≤ _ at hb
    nlinarith
  · exact isBoundedUnder_of ⟨1, timeOrder.prefixRatio_le_one W⟩

theorem breadthBudget_adversarial_rate (β : ℝ) (hβ : β ≤ 1)
    (G : FreshGenerator BlockWord) (R : StageRule (breadthBudget β) G) :
    β ≤ hallucinationRate G (adversaryData (breadthBudget β) G R).language
      (blockStream (breadthBudget β) G R) :=
  blockStream_rate_ge_of_deficit _ G R β 2 (by norm_num) (breadthBudget_lower β hβ)

end GenLimit.HallucinationRates
