import GenLimit.Paper38_HallucinationRates.ActiveBinnedProtocol
import GenLimit.Paper38_HallucinationRates.BoxInputProtocol
import GenLimit.Paper38_HallucinationRates.InterleavingSchedule
import GenLimit.Support.SumHistories

/-! # The finite state of a concrete interleaved adversary

The prediction ledger contains every output except the current final one.
Processing that final output chooses the next input. This timing makes the
local scheduling counts precise, including the first and last rounds.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support InterleavingSchedule
open scoped Classical

abbrev Word (Q : BoxBudget) := BoxWord Q ⊕ BlockWord

structure State (Q : BoxBudget) (G : FreshGenerator (Word Q)) where
  history : List (Word Q)
  nodup : history.Nodup
  data : BinnedData (breadthBudget 1)
  localInputs : ℕ
  input_eq : rightHistory history = activeInputHistory data localInputs
  processed : List (Word Q)
  predictions : historyPredictionList G history = processed ++ [evalList G history]
  progress : binnedProgress (rightHistory processed).length ≤ localInputs

theorem State.right_length {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) :
    (rightHistory S.history).length = S.localInputs := by rw [S.input_eq, activeInputHistory_length]

theorem State.outputs_le {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) :
    (rightHistory (historyPredictionList G S.history)).length ≤ (rightHistory S.processed).length + 1 := by
  rw [S.predictions, rightHistory_append, List.length_append]
  have hh := rightHistory_length_le ([evalList G S.history] : List (Word Q))
  simpa only [List.length_singleton] using Nat.add_le_add_left hh (rightHistory S.processed).length

theorem State.pool_bound {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) :
    (rightHistory (historyPredictionList G S.history)).length ≤ 2 * S.localInputs + 4 := by
  have hh := S.outputs_le
  have hp := S.progress
  have hb := binnedProgress_bound (rightHistory S.processed).length
  omega

noncomputable def initial (Q : BoxBudget) (G : FreshGenerator (Word Q)) : State Q G where
  history := [Sum.inr (activeInput ActiveBinnedProtocol.initialData 0)]
  nodup := by simp
  data := ActiveBinnedProtocol.initialData
  localInputs := 1
  input_eq := by simp [activeInputHistory, rightHistory]
  processed := []
  predictions := by
    change historyPredictionList G ([] ++ [Sum.inr (activeInput ActiveBinnedProtocol.initialData 0)]) = _
    rw [historyPredictionList_append]
    simp [historyPredictionList]
  progress := by simp

noncomputable def State.extend {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (w : Word Q) (D : BinnedData (breadthBudget 1)) (m : ℕ) (hw : w ∉ S.history)
    (hinput : rightHistory (S.history ++ [w]) = activeInputHistory D m)
    (hprogress : binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ m) :
    State Q G where
  history := S.history ++ [w]
  nodup := by
    rw [List.nodup_append]
    refine ⟨S.nodup, by simp, ?_⟩
    intro a ha b hb hab
    have he : b = w := by simpa only [List.mem_singleton] using hb
    exact hw ((hab.trans he) ▸ ha)
  data := D
  localInputs := m
  input_eq := hinput
  processed := historyPredictionList G S.history
  predictions := historyPredictionList_append G S.history w
  progress := hprogress

noncomputable def State.binnedStep {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) :
    ActiveBinnedProtocol.Step S.data S.localInputs (rightHistory (historyPredictionList G S.history)) :=
  ActiveBinnedProtocol.step S.data S.localInputs _ S.pool_bound

noncomputable def State.extendBinned {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) :
    State Q G :=
  S.extend (Sum.inr (activeInput S.binnedStep.data S.localInputs)) S.binnedStep.data
    (S.localInputs + 1)
    (by
      intro hm
      have hr := (mem_rightHistory S.history _).mpr hm
      rw [S.input_eq] at hr
      exact S.binnedStep.fresh hr)
    (by
      rw [rightHistory_append, rightHistory_singleton_inr, S.input_eq]
      exact S.binnedStep.extends.symm)
    (by
      have hmono := binnedProgress_mono S.outputs_le
      have hs : binnedProgress ((rightHistory S.processed).length + 1) ≤
          binnedProgress (rightHistory S.processed).length + 1 := by
        rw [binnedProgress_succ]
        split_ifs <;> omega
      exact hmono.trans (hs.trans (Nat.add_le_add_right S.progress 1)))

noncomputable def State.baseStep {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (cleanup : Prop) (last : ℕ) :
    BoxProtocol.Step Q (leftHistory S.history) (leftHistory (historyPredictionList G S.history)) cleanup last :=
  BoxProtocol.step Q _ _ cleanup last

noncomputable def State.extendBase {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (cleanup : Prop) (last : ℕ)
    (hp : binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ S.localInputs) :
    State Q G :=
  S.extend (Sum.inl (S.baseStep cleanup last).word) S.data S.localInputs
    (fun hm => (S.baseStep cleanup last).fresh ((mem_leftHistory S.history _).mpr hm))
    (by simpa only [rightHistory_append, rightHistory_singleton_inl, List.append_nil] using S.input_eq)
    hp

@[simp] theorem State.extendBinned_history {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) :
    S.extendBinned.history = S.history ++ [Sum.inr (activeInput S.binnedStep.data S.localInputs)] := rfl

@[simp] theorem State.extendBase_history {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (cleanup : Prop) (last : ℕ)
    (hp : binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ S.localInputs) :
    (S.extendBase cleanup last hp).history = S.history ++ [Sum.inl (S.baseStep cleanup last).word] := rfl

@[simp] theorem State.extendBinned_processed {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) :
    S.extendBinned.processed = historyPredictionList G S.history := rfl

@[simp] theorem State.extendBase_processed {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (cleanup : Prop) (last : ℕ)
    (hp : binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ S.localInputs) :
    (S.extendBase cleanup last hp).processed = historyPredictionList G S.history := rfl

theorem State.base_progress_of_left {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (a : BoxWord Q) (ha : evalList G S.history = Sum.inl a) :
    binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ S.localInputs := by
  simpa only [S.predictions, ha, rightHistory_append, rightHistory_singleton_inl, List.append_nil]
    using S.progress

theorem State.base_progress_of_square {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (a : BlockWord) (ha : evalList G S.history = Sum.inr a)
    (hs : GenLimit.SparseSquares.IsSquare ((rightHistory S.processed).length + 1)) :
    binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ S.localInputs := by
  rw [S.predictions, ha, rightHistory_append, rightHistory_singleton_inr, List.length_append,
    List.length_singleton, binnedProgress_succ, if_pos hs, Nat.add_zero]
  exact S.progress

end GenLimit.HallucinationRates.JointAdversary
