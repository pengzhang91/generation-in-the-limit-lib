import GenLimit.Paper38_HallucinationRates.BoxAdversary

/-! # Error and overlap counts on the finite-box adversarial run -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical BigOperators

noncomputable def boxPredictions (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) : List (BoxWord Q) :=
  historyPredictionList G (boxHistory Q G n)

theorem boxPredictions_stream (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    boxPredictions Q G n = List.ofFn (fun i : Fin n => prediction G (boxStream Q G) i) := by
  rw [boxPredictions, ← boxStream_history, historyPredictionList_stream]

@[simp] theorem boxPredictions_length (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    (boxPredictions Q G n).length = n := by simp [boxPredictions]

theorem boxPredictions_nodup (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (n : ℕ) : (boxPredictions Q G n).Nodup := by
  rw [boxPredictions_stream]
  exact List.nodup_ofFn.mpr ((hG _ (boxStream_injective Q G)).comp Fin.val_injective)

theorem mem_boxPredictions (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) (w : BoxWord Q) :
    w ∈ boxPredictions Q G n ↔ ∃ t < n, prediction G (boxStream Q G) t = w := by
  rw [boxPredictions_stream, List.mem_ofFn]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, t.isLt, ht⟩
  · rintro ⟨t, ht, heq⟩
    exact ⟨⟨t, ht⟩, heq⟩

noncomputable def boxWrongCount (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) : ℕ :=
  boxListCount Q i ((boxPredictions Q G n).filter (fun w => w ∉ Set.range (boxStream Q G)))

noncomputable def boxInputCleanupCount (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun t => BoxCleanup t ∧ (boxStream Q G t).1 = i)).card

noncomputable def boxOutputCleanupCount (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun t => BoxCleanup (t + 1) ∧ (prediction G (boxStream Q G) t).1 = i)).card

theorem boxForbidden_card (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ) :
    (boxForbidden Q G (boxHistory Q G n) i).card =
      min (Q.errors i) (boxListCount Q i (boxPredictions Q G n)) := by
  have hz := boxPredictions_nodup Q G hG n
  change (((boxPredictions Q G n).filter (fun w => w.1 = i)).take (Q.errors i)).toFinset.card = _
  rw [List.toFinset_card_of_nodup ((hz.filter (fun w : BoxWord Q => w.1 = i)).take
    (i := Q.errors i)), List.length_take]
  rfl

theorem boxWrongCount_ge (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ) :
    min (Q.errors i) (boxListCount Q i (boxPredictions Q G n)) ≤ boxWrongCount Q G i n := by
  rw [← boxForbidden_card Q G hG i n]
  change _ ≤ boxListCount Q i _
  rw [← boxSeen_card_eq Q i _ ((boxPredictions_nodup Q G hG n).filter _)]
  apply Finset.card_le_card
  intro w hw
  apply (mem_boxSeen Q i _ w).mpr
  refine ⟨List.mem_filter.mpr ⟨?_, decide_eq_true (boxForbidden_not_target Q G n i hw)⟩,
    boxForbidden_layer Q G _ i hw⟩
  have ho := boxForbidden_subset_outputs Q G _ i hw
  rw [← historyPredictionList_toFinset G (boxHistory Q G n), List.mem_toFinset] at ho
  exact ho

theorem box_overlap_cleanup_bound (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) :
    ((boxSeen Q i (boxHistory Q G n)) ∩ (boxSeen Q i (boxPredictions Q G n))).card ≤
      boxInputCleanupCount Q G i n := by
  let times := (Finset.range n).filter (fun t => BoxCleanup t ∧ (boxStream Q G t).1 = i)
  have hs : boxSeen Q i (boxHistory Q G n) ∩ boxSeen Q i (boxPredictions Q G n) ⊆
      times.image (boxStream Q G) := by
    intro w hw
    obtain ⟨hin, hout⟩ := Finset.mem_inter.mp hw
    obtain ⟨hin, hi⟩ := (mem_boxSeen Q i _ w).mp hin
    have hsamp : w ∈ Generic.sample (boxStream Q G) n := by
      rw [boxStream_sample]
      exact List.mem_toFinset.mpr hin
    obtain ⟨t, ht, htw⟩ := Generic.mem_sample_iff.mp hsamp
    have hout' : w ∈ outputSet G (boxStream Q G) := by
      obtain ⟨s, _, hs⟩ := (mem_boxPredictions Q G n w).mp ((mem_boxSeen Q i _ w).mp hout).1
      exact ⟨s, hs⟩
    have hc : BoxCleanup t := by
      by_contra hc
      exact boxStream_ordinary_not_output Q G t hc (htw.symm ▸ hout')
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ht, hc, htw ▸ hi⟩, htw⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem box_input_output_bound (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ) :
    boxListCount Q i (boxHistory Q G n) + boxListCount Q i (boxPredictions Q G n) ≤
      2 * Q.halfSize i + boxInputCleanupCount Q G i n := by
  let A := boxSeen Q i (boxHistory Q G n)
  let B := boxSeen Q i (boxPredictions Q G n)
  have hunion : A ∪ B ⊆ box Q i := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (mem_box Q i w).mpr ((mem_boxSeen Q i _ w).mp hw).2
    · exact (mem_box Q i w).mpr ((mem_boxSeen Q i _ w).mp hw).2
  have hu : (A ∪ B).card ≤ 2 * Q.halfSize i := by simpa using Finset.card_le_card hunion
  have he := Finset.card_union_add_card_inter A B
  have hA : A.card = boxListCount Q i (boxHistory Q G n) := boxSeen_card_eq Q i _ (boxHistory_nodup Q G n)
  have hB : B.card = boxListCount Q i (boxPredictions Q G n) := boxSeen_card_eq Q i _ (boxPredictions_nodup Q G hG n)
  have ho := box_overlap_cleanup_bound Q G i n
  change (A ∩ B).card ≤ _ at ho
  omega

theorem boxWrongCount_sum (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (n : ℕ) :
    ∑ i ∈ (boxPredictions Q G n).toFinset.image Sigma.fst, boxWrongCount Q G i n =
      timeOrder.prefixCount (wrongTimes G (Set.range (boxStream Q G)) (boxStream Q G)) n := by
  rw [show (fun i => boxWrongCount Q G i n) =
      (fun i => boxListCount Q i ((boxPredictions Q G n).filter
        (fun w => w ∉ Set.range (boxStream Q G)))) from rfl,
    sum_boxListCount_filter Q _ (boxPredictions_nodup Q G hG n), boxPredictions_stream,
    length_filter_ofFn_eq_count, Nat.count_eq_card_filter_range]
  simp only [timeOrder, GenLimit.KleinbergWei.OrderedLanguage.prefixCount, wrongTimes, correctTimes,
    Set.mem_compl_iff, Set.mem_setOf_eq, id_eq]

end GenLimit.HallucinationRates
