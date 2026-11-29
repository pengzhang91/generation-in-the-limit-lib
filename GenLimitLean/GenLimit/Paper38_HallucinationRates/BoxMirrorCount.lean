import GenLimit.Paper38_HallucinationRates.BoxAdversaryCounting

/-! # Every nonfinal box prediction is mirrored except at cleanup times -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem box_input_count_times (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) :
    boxListCount Q i (boxHistory Q G n) =
      ((Finset.range n).filter (fun t => (boxStream Q G t).1 = i)).card := by
  rw [← boxStream_history]
  unfold boxListCount
  rw [length_filter_ofFn_eq_count, Nat.count_eq_card_filter_range]

theorem box_output_count_times (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i n : ℕ) :
    boxListCount Q i (boxPredictions Q G n) =
      ((Finset.range n).filter (fun t => (prediction G (boxStream Q G) t).1 = i)).card := by
  rw [boxPredictions_stream]
  unfold boxListCount
  rw [length_filter_ofFn_eq_count, Nat.count_eq_card_filter_range]

theorem box_input_count_mono (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i : ℕ) :
    Monotone (fun n => boxListCount Q i (boxHistory Q G n)) := by
  intro n m hnm
  exact ((boxChain Q G).toPrefixChain.prefix_of_le hnm |>.filter
    (fun w : BoxWord Q => w.1 = i)).length_le

theorem box_prediction_last (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (n : ℕ) :
    prediction G (boxStream Q G) n = evalList G (boxHistory Q G (n + 1)) := by
  have h := chain_prediction_eq G (boxChain Q G) (n + 1) n (by
    change n < (boxHistory Q G (n + 1)).length
    simp)
  change prediction G (boxStream Q G) n = listPrediction G (boxHistory Q G (n + 1)) n at h
  exact h.trans (listPrediction_last G _ (by simp))

theorem later_prediction_available (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i s u : ℕ) (hsu : s < u)
    (hui : (prediction G (boxStream Q G) u).1 = i) :
    (boxAvailable Q (boxHistory Q G (s + 1))
      (historyPredictionList G (boxHistory Q G (s + 1))) i).Nonempty := by
  let w := prediction G (boxStream Q G) u
  refine ⟨w, (mem_boxAvailable Q _ _ i w).mpr ⟨hui, ?_, ?_⟩⟩
  · intro hw
    have hsamp : w ∈ Generic.sample (boxStream Q G) (s + 1) := by
      rw [boxStream_sample]
      exact List.mem_toFinset.mpr hw
    exact prediction_fresh G (boxStream Q G) u
      (Generic.sample_mono (by omega : s + 1 ≤ u + 1) hsamp)
  · intro hw
    obtain ⟨t, ht, heq⟩ := (mem_boxPredictions Q G (s + 1) w).mp hw
    have htu : t = u := hG _ (boxStream_injective Q G) heq
    omega

theorem box_mirror_if_later (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n s u : ℕ)
    (hnotfull : boxListCount Q i (boxHistory Q G n) < boxQuota Q i)
    (hsu : s < u) (hun : u < n)
    (hsi : (prediction G (boxStream Q G) s).1 = i)
    (hui : (prediction G (boxStream Q G) u).1 = i) (hc : ¬BoxCleanup (s + 1)) :
    (boxStream Q G (s + 1)).1 = i := by
  have hlast : (evalList G (boxHistory Q G (s + 1))).1 = i := by
    rw [← box_prediction_last]
    exact hsi
  have hroom : boxListCount Q i (boxHistory Q G (s + 1)) < boxQuota Q i :=
    (box_input_count_mono Q G i (by omega : s + 1 ≤ n)).trans_lt hnotfull
  have hav := later_prediction_available Q G hG i s u hsu hui
  rw [boxStream_eq_step]
  apply Eq.trans ((boxInputStep Q G (boxHistory Q G (s + 1))).mirror
    (by simpa using hc) ?_ ?_) hlast
  · simpa only [hlast] using hroom
  · simpa only [hlast] using hav

theorem box_mirror_count (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ)
    (hnotfull : boxListCount Q i (boxHistory Q G n) < boxQuota Q i) :
    boxListCount Q i (boxPredictions Q G n) ≤
      boxListCount Q i (boxHistory Q G n) + boxOutputCleanupCount Q G i n + 1 := by
  let A := (Finset.range n).filter (fun t => (prediction G (boxStream Q G) t).1 = i)
  let good := A.filter (fun t => ¬BoxCleanup (t + 1) ∧ ∃ u ∈ A, t < u)
  let exc := A.filter (fun t => BoxCleanup (t + 1))
  let last := A.filter (fun t => ¬∃ u ∈ A, t < u)
  let inputs := (Finset.range n).filter (fun t => (boxStream Q G t).1 = i)
  have hgood : good.card ≤ inputs.card := by
    apply Finset.card_le_card_of_injOn (fun t => t + 1)
    · intro t ht
      obtain ⟨htA, hc, u, hu, htu⟩ := Finset.mem_filter.mp ht
      have hti := (Finset.mem_filter.mp htA).2
      obtain ⟨hun, hui⟩ := Finset.mem_filter.mp hu
      have hun' := Finset.mem_range.mp hun
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        box_mirror_if_later Q G hG i n t u hnotfull htu hun' hti hui hc⟩
    · intro a _ b _ hab
      dsimp at hab
      omega
  have hlast : last.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haA, haLast⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbLast⟩ := Finset.mem_filter.mp hb
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (haLast ⟨b, hbA, h⟩)
    · exact h
    · exact False.elim (hbLast ⟨a, haA, h⟩)
  have hcover : A ⊆ good ∪ exc ∪ last := by
    intro t ht
    by_cases hc : BoxCleanup (t + 1)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hc⟩))
    · by_cases hl : ∃ u ∈ A, t < u
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hc, hl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hl⟩)
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcard' := Finset.card_union_le good exc
  have hexc : exc.card = boxOutputCleanupCount Q G i n := by
    simp only [exc, A, boxOutputCleanupCount, Finset.filter_filter, and_comm]
  rw [box_output_count_times, box_input_count_times]
  change A.card ≤ inputs.card + boxOutputCleanupCount Q G i n + 1
  omega

end GenLimit.HallucinationRates
