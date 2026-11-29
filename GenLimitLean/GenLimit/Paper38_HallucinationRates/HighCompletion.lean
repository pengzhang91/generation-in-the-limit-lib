import GenLimit.Paper38_HallucinationRates.HighAdversary

/-! # Every high quota and every low word is eventually presented -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem highSeen_append (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) (w : BoxWord Q) :
    highSeen Q i (h ++ [w]) = if w ∈ highBox Q i then insert w (highSeen Q i h) else highSeen Q i h := by
  ext a
  by_cases hw : w ∈ highBox Q i
  · simp only [if_pos hw, highSeen, Finset.mem_filter, List.mem_append,
      List.mem_singleton, Finset.mem_insert]
    aesop
  · simp only [if_neg hw, highSeen, Finset.mem_filter, List.mem_append, List.mem_singleton]
    aesop

theorem highHistory_quota (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n i : ℕ) :
    (highSeen Q i (highHistory Q G n)).card ≤ Q.errors i := by
  induction n with
  | zero => simp [highHistory, highSeen]
  | succ n ih =>
    rw [highHistory, highSeen_append]
    split_ifs with hh
    · have hm := (mem_highBox Q i _).mp hh
      have hr := (highInputStep Q G (highHistory Q G n)).room hm.2
      rw [hm.1] at hr
      have hc := Finset.card_insert_le (highInputStep Q G (highHistory Q G n)).word
        (highSeen Q i (highHistory Q G n))
      omega
    · exact ih

theorem highHistory_eventually_complete (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i : ℕ) :
    ∃ n, ¬HighIncomplete Q (highHistory Q G n) i := by
  by_contra h
  have hi : ∀ n, HighIncomplete Q (highHistory Q G n) i := by simpa using h
  let z := prediction G (highStream Q G)
  let V := {t | FirstBoxVisit Q z t}
  let F := (Finset.range (i + 1)).biUnion (box Q)
  have hv : V.Infinite := firstBoxVisits_infinite Q z (hG _ (highStream_injective Q G))
  have hsub : (fun t => highStream Q G (t + 1)) '' V ⊆ (F : Set (BoxWord Q)) := by
    rintro _ ⟨t, ht, rfl⟩
    have hc : NewOutputBox Q G (highHistory Q G (t + 1)) := by
      rw [← highStream_history]
      exact (newOutputBox_ofFn Q G (highStream Q G) t).mpr ht
    dsimp only
    rw [highStream_eq_step]
    have hl := (highInputStep Q G (highHistory Q G (t + 1))).cleanup hc
    apply Finset.mem_biUnion.mpr
    refine ⟨leastHighIncomplete Q (highHistory Q G (t + 1)), ?_, (mem_box Q _ _).mpr hl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (leastHighIncomplete_le Q _ i (hi _)))
  have hinj : Function.Injective (fun t => highStream Q G (t + 1)) := by
    intro a b hab
    have := highStream_injective Q G hab
    omega
  exact hv.image hinj.injOn (F.finite_toSet.subset hsub)

theorem highStream_high_target_card (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i : ℕ) :
    ((highBox Q i).filter (· ∈ Set.range (highStream Q G))).card = Q.errors i := by
  let S := (highBox Q i).filter (· ∈ Set.range (highStream Q G))
  obtain ⟨T, hT⟩ := Generic.finset_eventually_subset_sample (stream := highStream Q G) rfl S
    (fun w hw => (Finset.mem_filter.mp hw).2)
  rw [highStream_sample] at hT
  have hsub : S ⊆ highSeen Q i (highHistory Q G T) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, List.mem_toFinset.mp (hT hw)⟩
  have hu := (Finset.card_le_card hsub).trans (highHistory_quota Q G T i)
  obtain ⟨U, hU⟩ := highHistory_eventually_complete Q G hG i
  have hfull : (highSeen Q i (highHistory Q G U)).card = Q.errors i := by
    have hnot : ¬(highSeen Q i (highHistory Q G U)).card < Q.errors i := fun hh => hU (Or.inl hh)
    exact Nat.le_antisymm (highHistory_quota Q G U i) (Nat.le_of_not_gt hnot)
  have hsub' : highSeen Q i (highHistory Q G U) ⊆ S := by
    intro w hw
    obtain ⟨hh, hm⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hh, (highChain Q G).history_toFinset_subset_stream_range U
      (List.mem_toFinset.mpr hm)⟩
  have hl := Finset.card_le_card hsub'
  rw [hfull] at hl
  exact Nat.le_antisymm hu hl

theorem highStream_low_subset_target (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i : ℕ) :
    (lowBox Q i : Set (BoxWord Q)) ⊆ Set.range (highStream Q G) := by
  obtain ⟨U, hU⟩ := highHistory_eventually_complete Q G hG i
  intro w hw
  have hm : w ∈ (highHistory Q G U).toFinset := by
    by_contra hn
    exact hU (Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hn⟩⟩)
  exact (highChain Q G).history_toFinset_subset_stream_range U hm

theorem highStream_target_class (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) : Set.range (highStream Q G) ∈ boxClass Q := by
  intro i
  have heq : (box Q i).filter (· ∈ Set.range (highStream Q G)) =
      (highBox Q i).filter (· ∈ Set.range (highStream Q G)) ∪ lowBox Q i := by
    rw [← highBox_union_lowBox, Finset.filter_union]
    congr 1
    exact Finset.filter_eq_self.mpr (highStream_low_subset_target Q G hG i)
  have hd : Disjoint ((highBox Q i).filter (· ∈ Set.range (highStream Q G))) (lowBox Q i) :=
    (highBox_disjoint_lowBox Q i).mono_left (Finset.filter_subset _ _)
  rw [heq, Finset.card_union_of_disjoint hd, highStream_high_target_card Q G hG, lowBox_card]
  have := Q.errors_le i
  omega

theorem high_correct_prediction_room (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i t : ℕ)
    (hh : prediction G (highStream Q G) t ∈ highBox Q i)
    (hc : prediction G (highStream Q G) t ∈ Set.range (highStream Q G)) :
    (highSeen Q i (highHistory Q G (t + 1))).card < Q.errors i := by
  have hsub : highSeen Q i (highHistory Q G (t + 1)) ⊆
      (highBox Q i).filter (· ∈ Set.range (highStream Q G)) := by
    intro w hw
    obtain ⟨hwH, hwIn⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwH, (highChain Q G).history_toFinset_subset_stream_range (t + 1)
      (List.mem_toFinset.mpr hwIn)⟩
  have hnot : prediction G (highStream Q G) t ∉ highSeen Q i (highHistory Q G (t + 1)) := by
    intro hm
    have hi := (Finset.mem_filter.mp hm).2
    apply prediction_fresh G (highStream Q G) t
    rw [highStream_sample]
    exact List.mem_toFinset.mpr hi
  have hstrict : highSeen Q i (highHistory Q G (t + 1)) ⊂
      (highBox Q i).filter (· ∈ Set.range (highStream Q G)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq =>
      hnot (heq ▸ Finset.mem_filter.mpr ⟨hh, hc⟩)⟩
  have hcard := Finset.card_lt_card hstrict
  rwa [highStream_high_target_card Q G hG] at hcard

end GenLimit.HallucinationRates
