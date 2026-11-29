import GenLimit.Paper38_HallucinationRates.InterleavedBinnedSilence

/-! # A correct binned prediction can only use an already started layer -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support
open scoped Classical

def startPosition (i : ℕ) : ActivePosition := ⟨i, ⟨0, Nat.zero_lt_succ _⟩⟩

theorem activePosition_boundary (i : ℕ) : activePositionOrder.symm (activeBoundary i) = startPosition i := by
  apply activePositionOrder.injective
  rw [Equiv.apply_symm_apply, activePositionOrder_apply]
  simp only [startPosition, Nat.add_zero]

theorem activeInput_boundary (D : BinnedData (breadthBudget 1)) (i : ℕ) :
    activeInput D (activeBoundary i) = (activeLayer i, D.label (activeLayer i), 0) := by
  rw [activeInput, activePosition_boundary]
  simp only [activeWord, activeToken, startPosition, show (0 : ℕ) < 3 by omega, if_true]

theorem binned_input_index (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (H : BinnedUnbounded Q G R) (n : ℕ) (w : BlockWord)
    (hw : stream Q G R (n + 1) = Sum.inr w) :
    activeInput (finalData Q G R H) (state Q G R n).localInputs = w := by
  obtain ⟨hnext, he⟩ := input_right_step Q G R n w hw
  have hn : (state Q G R n).localInputs < (state Q G R (n + 1)).localInputs := by
    rw [hnext]
    exact Nat.lt_succ_self _
  have hf := finalData_input Q G R H (n + 1) (state Q G R n).localInputs hn
  rw [hnext] at hf
  exact hf.trans he.symm

theorem binned_zero_target (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (H : BinnedUnbounded Q G R) (i : ℕ) :
    (activeLayer i, (finalData Q G R H).label (activeLayer i), 0) ∈ binnedTarget Q G R := by
  rw [binnedTarget_eq Q G R H, ← activeInput_range]
  exact ⟨activeBoundary i, activeInput_boundary _ i⟩

theorem binned_prediction_layer_bound (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (H : BinnedUnbounded Q G R) (t i : ℕ) (w : BlockWord) (hw : w ∈ binnedTarget Q G R)
    (hi : w.1 = activeLayer i) (hp : prediction G (stream Q G R) t = Sum.inr w) :
    activeBoundary i ≤ t := by
  let D := finalData Q G R H
  have hwD : w ∈ activeBinnedLanguage D := by rw [← binnedTarget_eq Q G R H]; exact hw
  have hl : w.2.1 = D.label (activeLayer i) := by
    have hh := hwD.1.1
    change w.2.1 = D.label w.1 at hh
    rwa [hi] at hh
  obtain ⟨s, hs⟩ := binned_zero_target Q G R H i
  cases s with
  | zero =>
    have hf := finalData_input Q G R H 0 0 (by change 0 < 1; omega)
    change activeInput D 0 = activeInput ActiveBinnedProtocol.initialData 0 at hf
    have he : activeInput D (activeBoundary i) = activeInput D 0 := by
      rw [activeInput_boundary, hf]
      exact Sum.inr.inj (hs.symm.trans (stream_zero Q G R))
    have hb := activeInput_injective D he
    rw [hb]
    exact Nat.zero_le t
  | succ n =>
    let S := state Q G R n
    have hidx := binned_input_index Q G R H n _ hs
    have hm : S.localInputs = activeBoundary i := activeInput_injective D
      (hidx.trans (activeInput_boundary D i).symm)
    obtain ⟨_, hwstep⟩ := input_right_step Q G R n _ hs
    have hlabel : S.binnedStep.data.label (activeLayer i) = D.label (activeLayer i) := by
      have he := hwstep.symm
      change activeInput S.binnedStep.data S.localInputs = (activeLayer i, D.label (activeLayer i), 0) at he
      have hstart := (congrArg (activeInput S.binnedStep.data) hm).trans
        (activeInput_boundary S.binnedStep.data i)
      exact congrArg (fun a : BlockWord => a.2.1) (hstart.symm.trans he)
    have hpos : (activePositionOrder.symm S.localInputs).2.val = 0 := by
      rw [hm, activePosition_boundary]
      rfl
    by_cases ht : t < n + 1
    · have ht' : t < S.history.length := by change t < (state Q G R n).history.length; rw [state_length]; exact ht
      have ho := listPrediction_mem_outputs G S.history ht'
      have he := chain_prediction_eq G (chain Q G R) n t ht'
      change prediction G (stream Q G R) t = listPrediction G S.history t at he
      rw [← he, hp, ← historyPredictionList_toFinset G S.history] at ho
      have hr := (mem_rightHistory _ _).mpr (List.mem_toFinset.mp ho)
      have hnew := S.binnedStep.new_label hpos w hr
      have hcur : (activePositionOrder.symm S.localInputs).1 = i := by
        rw [hm, activePosition_boundary]
        rfl
      rw [hcur] at hnew
      exact False.elim (hnew (hl.trans hlabel.symm))
    · have hb := state_localInputs_le_time Q G R n
      change S.localInputs ≤ n + 1 at hb
      rw [hm] at hb
      exact hb.trans (Nat.le_of_not_gt ht)

theorem binned_prediction_layer_le_sqrt (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (H : BinnedUnbounded Q G R) (t i : ℕ) (w : BlockWord) (hw : w ∈ binnedTarget Q G R)
    (hi : w.1 = activeLayer i) (hp : prediction G (stream Q G R) t = Sum.inr w) : i ≤ Nat.sqrt t := by
  have hb := binned_prediction_layer_bound Q G R H t i w hw hi hp
  rw [activeBoundary_eq] at hb
  exact Nat.le_sqrt.mpr (by omega)

end GenLimit.HallucinationRates.JointAdversary
