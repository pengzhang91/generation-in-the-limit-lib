import GenLimit.Paper38_HallucinationRates.InterleavedHistories

/-! # Quotas and permanent forbidden predictions in the interleaved run -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support InterleavingSchedule
open scoped Classical

structure BaseInvariant {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G) : Prop where
  quota : ∀ i, boxListCount Q i (leftHistory S.history) ≤ boxQuota Q i
  avoids : ∀ i w, w ∈ BoxProtocol.forbidden Q (leftHistory (historyPredictionList G S.history)) i →
    w ∉ leftHistory S.history

theorem forbidden_after_input (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (h : List (Word Q)) (a : Word Q)
    (ha : ∀ i w, w ∈ BoxProtocol.forbidden Q (leftHistory (historyPredictionList G h)) i →
      w ∉ leftHistory (h ++ [a])) :
    ∀ i w, w ∈ BoxProtocol.forbidden Q (leftHistory (historyPredictionList G (h ++ [a]))) i →
      w ∉ leftHistory (h ++ [a]) := by
  intro i w hw
  rw [historyPredictionList_append, leftHistory_append] at hw
  cases he : evalList G (h ++ [a]) with
  | inl b =>
    rw [he, leftHistory_singleton_inl] at hw
    have hf := BoxProtocol.forbidden_append_subset Q (leftHistory (historyPredictionList G h)) b i hw
    rcases Finset.mem_insert.mp hf with rfl | hf
    · intro hm
      have hh := (mem_leftHistory (h ++ [a]) w).mp hm
      exact evalList_fresh G (h ++ [a]) (he.symm ▸ hh)
    · exact ha i w hf
  | inr b =>
    rw [he, leftHistory_singleton_inr, List.append_nil] at hw
    exact ha i w hw

theorem baseInvariant_extendBase {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (hS : BaseInvariant S) (cleanup : Prop) (last : ℕ)
    (hp : binnedProgress (rightHistory (historyPredictionList G S.history)).length ≤ S.localInputs) :
    BaseInvariant (S.extendBase cleanup last hp) := by
  constructor
  · intro i
    rw [State.extendBase_history, leftHistory_append, leftHistory_singleton_inl,
      boxListCount_append, boxListCount_singleton]
    split_ifs with hi
    · have hr := (S.baseStep cleanup last).room
      rw [hi] at hr
      omega
    · simpa only [Nat.add_zero] using hS.quota i
  · rw [State.extendBase_history]
    apply forbidden_after_input
    intro i w hw hm
    rw [leftHistory_append, leftHistory_singleton_inl] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hS.avoids i w hw hm
    · have he : w = (S.baseStep cleanup last).word := by simpa only [List.mem_singleton] using hm
      exact (S.baseStep cleanup last).avoids i (he ▸ hw)

theorem baseInvariant_extendBinned {Q : BoxBudget} {G : FreshGenerator (Word Q)} (S : State Q G)
    (hS : BaseInvariant S) : BaseInvariant S.extendBinned := by
  constructor
  · intro i
    simpa only [State.extendBinned_history, leftHistory_append, leftHistory_singleton_inr,
      List.append_nil] using hS.quota i
  · rw [State.extendBinned_history]
    apply forbidden_after_input
    intro i w hw
    simpa only [leftHistory_append, leftHistory_singleton_inr, List.append_nil] using hS.avoids i w hw

theorem baseInvariant_next {Q : BoxBudget} {G : FreshGenerator (Word Q)} (R : BaseRule Q G)
    (S : State Q G) (hS : BaseInvariant S) : BaseInvariant (next R S) := by
  unfold next
  split
  · split
    · exact baseInvariant_extendBase S hS _ _ _
    · exact baseInvariant_extendBase S hS _ _ _
    · exact baseInvariant_extendBinned S hS
  · split
    · exact baseInvariant_extendBase S hS _ _ _
    · exact baseInvariant_extendBinned S hS

theorem state_baseInvariant (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) : BaseInvariant (state Q G R n) := by
  induction n with
  | zero =>
    constructor
    · intro i
      simp [state, initial, leftHistory, boxListCount]
    · intro i w _
      simp [state, initial, leftHistory]
  | succ n ih => exact baseInvariant_next R _ ih

def baseTarget (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) : Set (BoxWord Q) :=
  {w | Sum.inl w ∈ Set.range (stream Q G R)}

def binnedTarget (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) : Set BlockWord :=
  {w | Sum.inr w ∈ Set.range (stream Q G R)}

theorem stream_range_split (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) :
    Set.range (stream Q G R) = sumLanguage (baseTarget Q G R) (binnedTarget Q G R) := by
  ext w
  cases w <;> rfl

theorem state_sample (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    Generic.sample (stream Q G R) (n + 1) = (state Q G R n).history.toFinset := by
  have hh := (chain Q G R).sample_stream_at_history n
  change Generic.sample (stream Q G R) (state Q G R n).history.length = _ at hh
  simpa only [state_length] using hh

theorem forbidden_not_target (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n i : ℕ) {w : BoxWord Q}
    (hw : w ∈ BoxProtocol.forbidden Q (leftHistory (historyPredictionList G (state Q G R n).history)) i) :
    w ∉ baseTarget Q G R := by
  rintro ⟨t, ht⟩
  let m := max n t
  have hnm : n ≤ m := Nat.le_max_left _ _
  have hp := (chain Q G R).toPrefixChain.prefix_of_le hnm
  have hw' := BoxProtocol.forbidden_mono Q (leftHistory_prefix (historyPredictionList_prefix G hp)) i hw
  have hm : w ∈ leftHistory (state Q G R m).history := by
    apply (mem_leftHistory _ _).mpr
    apply List.mem_toFinset.mp
    rw [← state_sample]
    exact Generic.mem_sample_iff.mpr ⟨t, by dsimp [m]; omega, ht⟩
  exact (state_baseInvariant Q G R m).avoids i w hw' hm

end GenLimit.HallucinationRates.JointAdversary
