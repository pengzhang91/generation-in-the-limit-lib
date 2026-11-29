import GenLimit.Paper38_HallucinationRates.NonrepeatingGenerator

/-! # Reconstructed policy outputs agree with actual run prefixes -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic
open scoped Classical

theorem policyOutputs_ofFn {α : Type*} (R : NonrepeatingPolicy α) (h : List α) (n : ℕ) :
    policyOutputs R h n = List.ofFn (fun i : Fin n =>
      R.choose (h.take (i.val + 1)) (policyOutputs R h i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [policyOutputs, ih, List.ofFn_succ']
    simp only [List.concat_eq_append, Fin.coe_castSucc, Fin.val_last, ih]

theorem policyOutputs_nodup {α : Type*} (R : NonrepeatingPolicy α) (h : List α) (n : ℕ) :
    (policyOutputs R h n).Nodup := by
  rw [policyOutputs_ofFn]
  apply List.nodup_ofFn.mpr
  exact (policyChoice_injective R h).comp Fin.val_injective

theorem policyOutputs_stream {α : Type*} (R : NonrepeatingPolicy α) (x : Stream α) (n : ℕ) :
    policyOutputs R (List.ofFn (fun i : Fin n => x i)) n =
      List.ofFn (fun i : Fin n => prediction (policyGenerator R) x i) := by
  rw [policyOutputs_ofFn]
  congr 1
  funext i
  rw [prediction_eq_listPrediction _ x n i i.isLt,
    listPrediction_policy R _ i (by simp)]

theorem policyOutputs_stream_prefix {α : Type*} (R : NonrepeatingPolicy α)
    (x : Stream α) (N n : ℕ) (hn : n ≤ N) :
    policyOutputs R (List.ofFn (fun i : Fin N => x i)) n =
      List.ofFn (fun i : Fin n => prediction (policyGenerator R) x i) := by
  rw [policyOutputs_ofFn]
  congr 1
  funext i
  have hi : i.val < N := i.isLt.trans_le hn
  rw [prediction_eq_listPrediction _ x N i hi,
    listPrediction_policy R _ i (by simpa only [List.length_ofFn] using hi)]

theorem length_filter_ofFn_eq_count {α : Type*} (f : ℕ → α) (p : α → Prop)
    [DecidablePred p] (n : ℕ) :
    ((List.ofFn (fun i : Fin n => f i)).filter (fun w => p w)).length =
      Nat.count (fun i => p (f i)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ']
    simp only [List.concat_eq_append, List.filter_append, List.length_append,
      Fin.coe_castSucc, Fin.val_last]
    rw [ih, Nat.count_succ]
    by_cases h : p (f n) <;> simp [h]

theorem policyOutputs_error_count {α : Type*} (R : NonrepeatingPolicy α) (x : Stream α)
    (K : Set α) (n : ℕ) :
    ((policyOutputs R (List.ofFn (fun i : Fin n => x i)) n).filter (fun w => w ∉ K)).length =
      timeOrder.prefixCount (wrongTimes (policyGenerator R) K x) n := by
  rw [policyOutputs_stream, length_filter_ofFn_eq_count]
  rw [Nat.count_eq_card_filter_range]
  simp only [timeOrder, GenLimit.KleinbergWei.OrderedLanguage.prefixCount,
    wrongTimes, correctTimes, id_eq, Set.mem_compl_iff, Set.mem_setOf_eq]

end GenLimit.HallucinationRates
