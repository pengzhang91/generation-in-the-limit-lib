import GenLimit.Paper38_HallucinationRates.InterleavedState

/-! # Concrete interleaved adversarial histories

The two adversaries differ only in how a base prediction schedules its next
input. A binned prediction always follows the same square-cleanup rule.
Every choice uses the original generator on its full history.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support InterleavingSchedule
open scoped Classical

inductive BaseAction where
  | mirror
  | complete
  | binned

abbrev BaseRule (Q : BoxBudget) (G : FreshGenerator (Word Q)) := State Q G → BoxWord Q → BaseAction

noncomputable def rateRule (Q : BoxBudget) (G : FreshGenerator (Word Q)) : BaseRule Q G :=
  fun S _ =>
    let m := (leftHistory S.processed).length + 1
    if BaseCross m then .binned else if BaseCleanup m then .complete else .mirror

noncomputable def breadthRule (Q : BoxBudget) (G : FreshGenerator (Word Q)) : BaseRule Q G :=
  fun S a =>
    let visited := (leftHistory S.processed).toFinset.image Sigma.fst
    if a.1 ∈ visited then .mirror else if visited.card % 2 = 0 then .binned else .complete

noncomputable def next {Q : BoxBudget} {G : FreshGenerator (Word Q)}
    (R : BaseRule Q G) (S : State Q G) : State Q G :=
  match he : evalList G S.history with
  | .inl a =>
    match R S a with
    | .mirror => S.extendBase False a.1 (S.base_progress_of_left a he)
    | .complete => S.extendBase True a.1 (S.base_progress_of_left a he)
    | .binned => S.extendBinned
  | .inr a =>
    if hs : GenLimit.SparseSquares.IsSquare ((rightHistory S.processed).length + 1) then
      S.extendBase True 0 (S.base_progress_of_square a he hs)
    else S.extendBinned

theorem next_history_append {Q : BoxBudget} {G : FreshGenerator (Word Q)}
    (R : BaseRule Q G) (S : State Q G) :
    ∃ w, (next R S).history = S.history ++ [w] := by
  unfold next
  split
  · split <;> exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem next_processed {Q : BoxBudget} {G : FreshGenerator (Word Q)}
    (R : BaseRule Q G) (S : State Q G) :
    (next R S).processed = historyPredictionList G S.history := by
  unfold next
  split
  · split <;> rfl
  · split <;> rfl

theorem next_length {Q : BoxBudget} {G : FreshGenerator (Word Q)}
    (R : BaseRule Q G) (S : State Q G) : (next R S).history.length = S.history.length + 1 := by
  obtain ⟨w, hw⟩ := next_history_append R S
  simp only [hw, List.length_append, List.length_singleton]

noncomputable def state (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    ℕ → State Q G
  | 0 => initial Q G
  | n + 1 => next R (state Q G R n)

@[simp] theorem state_length (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) : (state Q G R n).history.length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state, next_length, ih]

noncomputable def chain (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    HistoryChain (Word Q) where
  history := fun n => (state Q G R n).history
  prefix_succ := by
    intro n
    obtain ⟨w, hw⟩ := next_history_append R (state Q G R n)
    change _ <+: (next R (state Q G R n)).history
    rw [hw]
    exact List.prefix_append _ _
  le_length := fun n => by rw [state_length]; omega

noncomputable def stream (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    Stream (Word Q) := (chain Q G R).stream

theorem stream_injective (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    Function.Injective (stream Q G R) := by
  intro a b hab
  let n := max a b
  have ha : a < (state Q G R n).history.length := by rw [state_length]; dsimp [n]; omega
  have hb : b < (state Q G R n).history.length := by rw [state_length]; dsimp [n]; omega
  change (chain Q G R).stream a = (chain Q G R).stream b at hab
  rw [(chain Q G R).stream_eq_get n a ha, (chain Q G R).stream_eq_get n b hb] at hab
  exact congrArg Fin.val ((state Q G R n).nodup.get_inj_iff.mp hab)

theorem stream_history (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    List.ofFn (fun i : Fin (n + 1) => stream Q G R i) = (state Q G R n).history := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, state_length]
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    exact (chain Q G R).stream_eq_get n i hi'

theorem stream_prediction (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    prediction G (stream Q G R) n = evalList G (state Q G R n).history := by
  have h := chain_prediction_eq G (chain Q G R) n n (by
    change n < (state Q G R n).history.length
    rw [state_length]
    omega)
  change prediction G (stream Q G R) n = listPrediction G (state Q G R n).history n at h
  rw [h]
  exact listPrediction_last G _ (state_length Q G R n).symm

theorem state_outputs_nodup (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (R : BaseRule Q G) (n : ℕ) :
    (historyPredictionList G (state Q G R n).history).Nodup := by
  rw [← stream_history]
  exact historyPredictionList_nodup_stream G hG _ (stream_injective Q G R) (n + 1)

theorem stream_enumeration (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    Enumeration (stream Q G R) (Set.range (stream Q G R)) := ⟨stream_injective Q G R, rfl⟩

end GenLimit.HallucinationRates.JointAdversary
