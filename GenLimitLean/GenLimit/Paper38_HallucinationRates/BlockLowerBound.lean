import GenLimit.Paper38_HallucinationRates.BlockAdversary
import GenLimit.Paper38_HallucinationRates.RateBudgets

/-! # The rate lower bound and infinitely many errors -/

namespace GenLimit.HallucinationRates

open Filter GenLimit.Generic GenLimit.KleinbergWei
open scoped Classical BigOperators

theorem adversaryHistory_length_sum (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (n : ℕ) :
    (adversaryHistory P G R n).length = ∑ i ∈ Finset.range n, (i + 1) := by
  induction n with
  | zero => simp [adversaryHistory]
  | succ n ih => simp [adversaryHistory_succ, chosenStage_length, Finset.sum_range_succ, ih]

theorem blockStream_error_count (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (n : ℕ) :
    ∑ i ∈ Finset.range n, P.errors i ≤
      timeOrder.prefixCount (wrongTimes G (adversaryData P G R).language (blockStream P G R))
        (adversaryHistory P G R n).length := by
  let W := wrongTimes G (adversaryData P G R).language (blockStream P G R)
  change _ ≤ ((Finset.range _).filter (fun t => t ∈ W)).card
  rw [← Nat.count_eq_card_filter_range]
  induction n with
  | zero => simp [adversaryHistory]
  | succ i ih =>
    rw [adversaryHistory_succ, List.length_append, chosenStage_length,
      Nat.count_add, Finset.sum_range_succ]
    apply Nat.add_le_add ih
    rw [Nat.count_eq_card_filter_range]
    have hsub : Finset.Ico (P.safeSize i - 1) (i + 1) ⊆
        (Finset.range (i + 1)).filter
          (fun k => (adversaryHistory P G R i).length + k ∈ W) := by
      intro k hk
      obtain ⟨hkl, hku⟩ := Finset.mem_Ico.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hku, ?_⟩
      apply blockStream_wrong P G R i
      · have := P.safeSize_pos i
        omega
      · rw [adversaryHistory_succ, List.length_append, chosenStage_length]
        omega
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hs := P.safeSize_add_errors i
    have hsp := P.safeSize_pos i
    have hp := P.positive i
    omega

theorem blockStream_rate_ge (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G)
    (β : ℝ) (hbudget : ∀ i, β * (i + 1) ≤ (P.errors i : ℝ)) :
    β ≤ hallucinationRate G (adversaryData P G R).language (blockStream P G R) := by
  let W := wrongTimes G (adversaryData P G R).language (blockStream P G R)
  have hcount : ∀ n, β * ((adversaryHistory P G R n).length : ℝ) ≤
      (timeOrder.prefixCount W (adversaryHistory P G R n).length : ℝ) := by
    intro n
    have hs := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hbudget i)
    rw [← Finset.mul_sum] at hs
    have hl : (∑ i ∈ Finset.range n, (i + 1 : ℝ)) = (adversaryHistory P G R n).length := by
      exact_mod_cast (adversaryHistory_length_sum P G R n).symm
    rw [hl] at hs
    exact hs.trans (by exact_mod_cast blockStream_error_count P G R n)
  apply le_limsup_of_frequently_le
  · apply frequently_atTop.mpr
    intro N
    let n := (adversaryHistory P G R (N + 1)).length
    have hn : N + 1 ≤ n := adversaryHistory_progress P G R (N + 1)
    refine ⟨n, by omega, ?_⟩
    change β ≤ timeOrder.prefixRatio W n
    rw [OrderedLanguage.prefixRatio, if_neg (by omega)]
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega))).mpr
    exact hcount (N + 1)
  · exact isBoundedUnder_of ⟨1, timeOrder.prefixRatio_le_one W⟩

theorem blockClass_not_finiteError (P : BlockBudget) :
    ¬FiniteErrorGeneratable (blockClass P) := by
  rintro ⟨G, hG⟩
  let R := defaultStageRule P G
  have hevent := hG (adversaryData P G R).language ⟨adversaryData P G R, rfl⟩
    (blockStream P G R) (blockStream_enumeration P G R)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  let n := (adversaryHistory P G R (T + 1)).length - 1
  have hlen := adversaryHistory_progress P G R (T + 1)
  have hbad : n ∈ wrongTimes G (adversaryData P G R).language (blockStream P G R) := by
    apply blockStream_wrong P G R T
    · have hs := P.safeSize_add_errors T
      have hp := P.positive T
      have heq := adversaryHistory_succ P G R T
      have hlength : (adversaryHistory P G R (T + 1)).length =
          (adversaryHistory P G R T).length + (T + 1) := by
        rw [heq, List.length_append, chosenStage_length]
      dsimp [n]
      omega
    · dsimp [n]
      omega
  exact hbad (hT n (by dsimp [n]; omega))

theorem rateBudget_not_lower (β : ℝ) (hβ : β ≤ 1) (β' : ℝ) (hβ' : β' < β) :
    ¬RateGeneratable (blockClass (rateBudget β hβ)) β' := by
  rintro ⟨G, hG⟩
  let R := defaultStageRule (rateBudget β hβ) G
  have hu := hG (adversaryData (rateBudget β hβ) G R).language
    ⟨adversaryData (rateBudget β hβ) G R, rfl⟩
    (blockStream (rateBudget β hβ) G R) (blockStream_enumeration _ G R)
  have hl := blockStream_rate_ge (rateBudget β hβ) G R β (rateBudget_lower β hβ)
  linarith

end GenLimit.HallucinationRates
