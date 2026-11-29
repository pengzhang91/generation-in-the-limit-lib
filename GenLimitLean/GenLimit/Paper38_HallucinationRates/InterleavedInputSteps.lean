import GenLimit.Paper38_HallucinationRates.InterleavedBaseCompletion

/-! # Recovering the chosen component step from the next stream input -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support InterleavingSchedule
open scoped Classical

theorem next_cases {Q : BoxBudget} {G : FreshGenerator (Word Q)} (R : BaseRule Q G) (S : State Q G) :
    (∃ (cleanup : Prop) (last : ℕ)
      (hp : binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ S.localInputs),
        next R S = S.extendBase cleanup last hp) ∨ next R S = S.extendBinned := by
  unfold next
  split
  · rename_i a he
    split
    · exact Or.inl ⟨False, a.1, S.base_progress_of_left a he, rfl⟩
    · exact Or.inl ⟨True, a.1, S.base_progress_of_left a he, rfl⟩
    · exact Or.inr rfl
  · rename_i a he
    split
    · rename_i hs
      exact Or.inl ⟨True, 0, S.base_progress_of_square a he hs, rfl⟩
    · exact Or.inr rfl

theorem input_right_step (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (n : ℕ) (w : BlockWord) (hw : stream Q G R (n + 1) = Sum.inr w) :
    (state Q G R (n + 1)) = (state Q G R n).extendBinned ∧
      w = activeInput (state Q G R n).binnedStep.data (state Q G R n).localInputs := by
  rcases next_cases R (state Q G R n) with ⟨cleanup, last, hp, he⟩ | he
  · have hx := stream_next_input Q G R n (Sum.inl ((state Q G R n).baseStep cleanup last).word)
      (by change (next R (state Q G R n)).history = _; rw [he, State.extendBase_history])
    have hbad := hw.symm.trans hx
    cases hbad
  · refine ⟨he, ?_⟩
    have hx := stream_next_input Q G R n
      (Sum.inr (activeInput (state Q G R n).binnedStep.data (state Q G R n).localInputs))
      (by change (next R (state Q G R n)).history = _; rw [he, State.extendBinned_history])
    exact Sum.inr.inj (hw.symm.trans hx)

theorem input_left_step (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (n : ℕ) (w : BoxWord Q) (hw : stream Q G R (n + 1) = Sum.inl w) :
    ∃ (cleanup : Prop) (last : ℕ)
      (hp : binnedProgress (rightHistory (historyPredictionList G (state Q G R n).history)).length ≤
        (state Q G R n).localInputs),
      state Q G R (n + 1) = (state Q G R n).extendBase cleanup last hp ∧
        w = ((state Q G R n).baseStep cleanup last).word := by
  rcases next_cases R (state Q G R n) with ⟨cleanup, last, hp, he⟩ | he
  · refine ⟨cleanup, last, hp, he, ?_⟩
    have hx := stream_next_input Q G R n (Sum.inl ((state Q G R n).baseStep cleanup last).word)
      (by change (next R (state Q G R n)).history = _; rw [he, State.extendBase_history])
    exact Sum.inl.inj (hw.symm.trans hx)
  · have hx := stream_next_input Q G R n
      (Sum.inr (activeInput (state Q G R n).binnedStep.data (state Q G R n).localInputs))
      (by change (next R (state Q G R n)).history = _; rw [he, State.extendBinned_history])
    have hbad := hw.symm.trans hx
    cases hbad

theorem stream_zero (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    stream Q G R 0 = Sum.inr (activeInput ActiveBinnedProtocol.initialData 0) := by
  have hn : 0 < (state Q G R 0).history.length := by rw [state_length]; omega
  rw [stream, (chain Q G R).stream_eq_get 0 0 hn]
  rfl

theorem state_localInputs_le_time (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) : (state Q G R n).localInputs ≤ n + 1 := by
  rw [← (state Q G R n).right_length, ← state_length Q G R n]
  exact rightHistory_length_le _

end GenLimit.HallucinationRates.JointAdversary
