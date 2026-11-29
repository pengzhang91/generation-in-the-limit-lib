import GenLimit.Paper38_HallucinationRates.HighMirroring

/-! # At most one correct high word is generated in each box -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic
open scoped Classical

noncomputable def highOutputTimes (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun t => prediction G (highStream Q G) t ∈ highBox Q i)

noncomputable def highOutputWords (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) :
    Finset (BoxWord Q) := (highOutputTimes Q G i n).image (prediction G (highStream Q G))

theorem highOutputWords_card (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ) :
    (highOutputWords Q G i n).card = (highOutputTimes Q G i n).card :=
  Finset.card_image_of_injective _ (hG _ (highStream_injective Q G))

theorem highForbidden_card (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ) :
    (highForbidden Q G (highHistory Q G n) i).card = min (Q.errors i) (highOutputTimes Q G i n).card := by
  have hn : (historyPredictionList G (highHistory Q G n)).Nodup := by
    rw [← highStream_history]
    exact historyPredictionList_nodup_stream G hG _ (highStream_injective Q G) n
  change (((historyPredictionList G (highHistory Q G n)).filter
    (fun w => decide (w ∈ highBox Q i))).take (Q.errors i)).toFinset.card = _
  rw [List.toFinset_card_of_nodup ((hn.filter _).take (i := Q.errors i)), List.length_take,
    ← highStream_history, historyPredictionList_stream, length_filter_ofFn_eq_count,
    Nat.count_eq_card_filter_range]
  rfl

theorem highForbidden_subset_words (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) :
    highForbidden Q G (highHistory Q G n) i ⊆ highOutputWords Q G i n := by
  intro w hw
  have hh := highForbidden_subset Q G _ i hw
  have ho := highForbidden_subset_outputs Q G _ i hw
  rw [← historyPredictionList_toFinset, List.mem_toFinset, ← highStream_history,
    historyPredictionList_stream] at ho
  obtain ⟨t, ht⟩ := List.mem_ofFn.mp ho
  exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr t.isLt, ht ▸ hh⟩, ht⟩

theorem highCorrect_prefix_le_one (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ)
    (hroom : (highSeen Q i (highHistory Q G n)).card < Q.errors i) :
    ((highOutputWords Q G i n).filter (· ∈ Set.range (highStream Q G))).card ≤ 1 := by
  let F := highForbidden Q G (highHistory Q G n) i
  let C := (highOutputWords Q G i n).filter (· ∈ Set.range (highStream Q G))
  have hd : Disjoint F C := by
    apply Finset.disjoint_left.mpr
    intro w hwF hwC
    exact highForbidden_not_target Q G n i hwF (Finset.mem_filter.mp hwC).2
  have hs : F ∪ C ⊆ highOutputWords Q G i n :=
    Finset.union_subset (highForbidden_subset_words Q G i n) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at hc
  have hf : F.card = min (Q.errors i) (highOutputTimes Q G i n).card := highForbidden_card Q G hG i n
  rw [hf, highOutputWords_card Q G hG] at hc
  have hb := high_output_count_bound Q G hG i n hroom
  change (highOutputTimes Q G i n).card ≤ Q.errors i + 1 at hb
  change C.card ≤ 1
  omega

/-- The bound concerns the complete output set, not only a time prefix. -/
theorem highCorrect_card_le_one (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i : ℕ) :
    ((highBox Q i).filter (fun w => w ∈ Set.range (highStream Q G) ∧
      w ∈ outputSet G (highStream Q G))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haH, haK, t, ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbH, hbK, u, hu⟩ := Finset.mem_filter.mp hb
  let n := max t u + 1
  have hmaxH : prediction G (highStream Q G) (max t u) ∈ highBox Q i := by
    rcases le_total t u with h | h
    · simpa only [max_eq_right h, hu] using hbH
    · simpa only [max_eq_left h, ht] using haH
  have hmaxK : prediction G (highStream Q G) (max t u) ∈ Set.range (highStream Q G) := by
    rcases le_total t u with h | h
    · simpa only [max_eq_right h, hu] using hbK
    · simpa only [max_eq_left h, ht] using haK
  have hr := high_correct_prediction_room Q G hG i (max t u) hmaxH hmaxK
  have hc := Finset.card_le_one.mp (highCorrect_prefix_le_one Q G hG i n hr)
  apply hc
  · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, ?_, ht⟩, haK⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [n]; omega), ht ▸ haH⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u, ?_, hu⟩, hbK⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [n]; omega), hu ▸ hbH⟩

end GenLimit.HallucinationRates
