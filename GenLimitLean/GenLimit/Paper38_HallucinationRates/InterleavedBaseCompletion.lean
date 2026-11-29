import GenLimit.Paper38_HallucinationRates.InterleavedRateProgress

/-! # Infinite cleanup completes the base target exactly -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support InterleavingSchedule
open scoped Classical

theorem stream_next_input (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (n : ℕ) (w : Word Q)
    (hw : (state Q G R (n + 1)).history = (state Q G R n).history ++ [w]) :
    stream Q G R (n + 1) = w := by
  have hn : n + 1 < (state Q G R (n + 1)).history.length := by rw [state_length]; omega
  rw [stream, (chain Q G R).stream_eq_get (n + 1) (n + 1) hn]
  change (state Q G R (n + 1)).history.get ⟨n + 1, hn⟩ = w
  simp only [List.get_eq_getElem, hw]
  rw [List.getElem_append_right (by rw [state_length])]
  simp only [state_length, Nat.sub_self, List.getElem_cons_zero]

def CompleteAt (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G) (n : ℕ) : Prop :=
  ∃ w, stream Q G R (n + 1) = Sum.inl w ∧
    w.1 = leastIncompleteBox Q (leftHistory (state Q G R n).history)

theorem completeAt_of_append (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (n last : ℕ)
    (hw : (state Q G R (n + 1)).history = (state Q G R n).history ++
      [Sum.inl ((state Q G R n).baseStep True last).word]) : CompleteAt Q G R n := by
  exact ⟨_, stream_next_input Q G R n _ hw, ((state Q G R n).baseStep True last).complete trivial⟩

theorem completeAt_of_right_square (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (n : ℕ) (a : BlockWord) (ha : prediction G (stream Q G R) n = Sum.inr a)
    (hs : GenLimit.SparseSquares.IsSquare ((rightHistory (state Q G R n).processed).length + 1)) :
    CompleteAt Q G R n := by
  have he : evalList G (state Q G R n).history = Sum.inr a := (stream_prediction Q G R n).symm.trans ha
  apply completeAt_of_append Q G R n 0
  change (next R (state Q G R n)).history = _
  unfold next
  split
  · rename_i b hb
    have hbad := he.symm.trans hb
    cases hbad
  · simp only [dif_pos hs, State.extendBase_history]

theorem base_eventually_full (Q : BoxBudget) (G : FreshGenerator (Word Q)) (R : BaseRule Q G)
    (H : {n | CompleteAt Q G R n}.Infinite) (i : ℕ) :
    ∃ n, boxListCount Q i (leftHistory (state Q G R n).history) = boxQuota Q i := by
  by_contra h
  have hr : ∀ n, boxListCount Q i (leftHistory (state Q G R n).history) < boxQuota Q i := by
    intro n
    exact lt_of_le_of_ne ((state_baseInvariant Q G R n).quota i) (fun he => h ⟨n, he⟩)
  let F := ((Finset.range (i + 1)).biUnion (box Q)).image (Sum.inl : BoxWord Q → Word Q)
  have hinj : Function.Injective (fun n => stream Q G R (n + 1)) :=
    (stream_injective Q G R).comp (fun _ _ h => Nat.add_right_cancel h)
  have hi := H.image hinj.injOn
  apply hi
  apply F.finite_toSet.subset
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨w, hw, hwi⟩ := hn
  change stream Q G R (n + 1) ∈ F
  rw [hw]
  apply Finset.mem_image.mpr
  refine ⟨w, ?_, rfl⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨leastIncompleteBox Q (leftHistory (state Q G R n).history), ?_, (mem_box Q _ w).mpr hwi⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (leastIncompleteBox_le Q _ i (hr n)))

theorem baseTarget_class_of_completion (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (H : {n | CompleteAt Q G R n}.Infinite) : baseTarget Q G R ∈ boxClass Q := by
  intro i
  let S := (box Q i).filter (· ∈ baseTarget Q G R)
  let F := S.image (Sum.inl : BoxWord Q → Word Q)
  obtain ⟨T, hT⟩ := Generic.finset_eventually_subset_sample (stream := stream Q G R) rfl F
    (by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hw).2)
  have hTF : F ⊆ (state Q G R T).history.toFinset := by
    rw [← state_sample]
    exact fun _ hw => Generic.sample_mono (Nat.le_succ T) (hT hw)
  have hsub : S ⊆ boxSeen Q i (leftHistory (state Q G R T).history) := by
    intro w hw
    apply (mem_boxSeen Q i _ w).mpr
    refine ⟨(mem_leftHistory _ _).mpr (List.mem_toFinset.mp ?_), ?_⟩
    · exact hTF (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
    · exact (mem_box Q i w).mp (Finset.mem_filter.mp hw).1
  have hu : S.card ≤ boxQuota Q i := by
    have hh := Finset.card_le_card hsub
    rw [boxSeen_card_eq Q i _ (leftHistory_nodup (state Q G R T).nodup)] at hh
    exact hh.trans ((state_baseInvariant Q G R T).quota i)
  obtain ⟨U, hU⟩ := base_eventually_full Q G R H i
  have hsub' : boxSeen Q i (leftHistory (state Q G R U).history) ⊆ S := by
    intro w hw
    obtain ⟨hh, hi⟩ := (mem_boxSeen Q i _ w).mp hw
    refine Finset.mem_filter.mpr ⟨(mem_box Q i w).mpr hi, ?_⟩
    exact (chain Q G R).history_toFinset_subset_stream_range U
      (List.mem_toFinset.mpr ((mem_leftHistory _ _).mp hh))
  have hl := Finset.card_le_card hsub'
  rw [boxSeen_card_eq Q i _ (leftHistory_nodup (state Q G R U).nodup), hU] at hl
  exact Nat.le_antisymm hu hl

end GenLimit.HallucinationRates.JointAdversary
