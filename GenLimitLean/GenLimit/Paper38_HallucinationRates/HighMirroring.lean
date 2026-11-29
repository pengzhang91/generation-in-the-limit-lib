import GenLimit.Paper38_HallucinationRates.HighCompletion

/-! # At most `p + 1` high predictions before a high quota is full

Every high prediction except the final one and the first box visit is
followed by a distinct high input that is never generated. Both sets fit
inside the `2p` high words. This count does not charge cleanup inputs as
if they were disjoint from the output set.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic
open scoped Classical

theorem highSeen_history_mono (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (i : ℕ)
    {n m : ℕ} (hnm : n ≤ m) : highSeen Q i (highHistory Q G n) ⊆ highSeen Q i (highHistory Q G m) := by
  intro w hw
  obtain ⟨hh, hm⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hh, ((highChain Q G).toPrefixChain.prefix_of_le hnm).subset hm⟩

theorem high_prediction_last (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (t : ℕ) :
    prediction G (highStream Q G) t = evalList G (highHistory Q G (t + 1)) := by
  rw [← highStream_history, evalList_ofFn]
  rfl

theorem later_high_available (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i s u : ℕ) (hsu : s < u)
    (hu : prediction G (highStream Q G) u ∈ highBox Q i) :
    (highAvailable Q G (highHistory Q G (s + 1)) i).Nonempty := by
  let w := prediction G (highStream Q G) u
  refine ⟨w, (mem_highAvailable Q G _ i w).mpr ⟨hu, ?_, ?_⟩⟩
  · intro hm
    have hs : w ∈ Generic.sample (highStream Q G) (s + 1) := by
      rw [highStream_sample]
      exact List.mem_toFinset.mpr hm
    exact prediction_fresh G (highStream Q G) u
      (Generic.sample_mono (by omega : s + 1 ≤ u + 1) hs)
  · rw [← historyPredictionList_toFinset, List.mem_toFinset, ← highStream_history,
      historyPredictionList_stream]
    intro hm
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp hm
    have heq : t.val = u := hG _ (highStream_injective Q G) ht
    have := t.isLt
    omega

theorem high_mirror_if_later (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n s u : ℕ)
    (hroom : (highSeen Q i (highHistory Q G n)).card < Q.errors i)
    (hsu : s < u) (hun : u < n)
    (hs : prediction G (highStream Q G) s ∈ highBox Q i)
    (hu : prediction G (highStream Q G) u ∈ highBox Q i)
    (hc : ¬FirstBoxVisit Q (prediction G (highStream Q G)) s) :
    highStream Q G (s + 1) ∈ highBox Q i ∧
      highStream Q G (s + 1) ∉ outputSet G (highStream Q G) := by
  have hn : ¬NewOutputBox Q G (highHistory Q G (s + 1)) := by
    rw [← highStream_history, newOutputBox_ofFn]
    exact hc
  refine ⟨?_, highStream_ordinary_not_output Q G (s + 1) hn⟩
  have hi : (evalList G (highHistory Q G (s + 1))).1 = i := by
    rw [← high_prediction_last]
    exact (mem_highBox Q i _).mp hs |>.1
  have hroom' : (highSeen Q i (highHistory Q G (s + 1))).card < Q.errors i :=
    (Finset.card_le_card (highSeen_history_mono Q G i (by omega : s + 1 ≤ n))).trans_lt hroom
  have ha := later_high_available Q G hG i s u hsu hu
  rw [highStream_eq_step]
  have hm := (highInputStep Q G (highHistory Q G (s + 1))).mirror hn
    (by simpa only [hi] using hroom') (by simpa only [hi] using ha)
  simpa only [hi] using hm

theorem high_output_count_bound (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (hG : NoOutputRepetitions G) (i n : ℕ)
    (hroom : (highSeen Q i (highHistory Q G n)).card < Q.errors i) :
    ((Finset.range n).filter (fun t => prediction G (highStream Q G) t ∈ highBox Q i)).card ≤ Q.errors i + 1 := by
  let z := prediction G (highStream Q G)
  let A := (Finset.range n).filter (fun t => z t ∈ highBox Q i)
  let good := A.filter (fun t => ¬FirstBoxVisit Q z t ∧ ∃ u ∈ A, t < u)
  let first := A.filter (FirstBoxVisit Q z)
  let last := A.filter (fun t => ¬∃ u ∈ A, t < u)
  have hfirst : first.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨hsA, hs⟩ := Finset.mem_filter.mp hs
    obtain ⟨htA, ht⟩ := Finset.mem_filter.mp ht
    have hsi := (mem_highBox Q i _).mp (Finset.mem_filter.mp hsA).2 |>.1
    have hti := (mem_highBox Q i _).mp (Finset.mem_filter.mp htA).2 |>.1
    exact firstBoxVisits_same_box Q z hs ht (hsi.trans hti.symm)
  have hlast : last.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨hsA, hs⟩ := Finset.mem_filter.mp hs
    obtain ⟨htA, ht⟩ := Finset.mem_filter.mp ht
    rcases lt_trichotomy s t with h | h | h
    · exact False.elim (hs ⟨t, htA, h⟩)
    · exact h
    · exact False.elim (ht ⟨s, hsA, h⟩)
  have hcover : A ⊆ good ∪ first ∪ last := by
    intro t ht
    by_cases hf : FirstBoxVisit Q z t
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hf⟩))
    · by_cases hl : ∃ u ∈ A, t < u
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hf, hl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hl⟩)
  have ha := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have ha' := Finset.card_union_le good first
  let I := good.image (fun t => highStream Q G (t + 1))
  let O := A.image z
  have himirror : ∀ t ∈ good, highStream Q G (t + 1) ∈ highBox Q i ∧
      highStream Q G (t + 1) ∉ outputSet G (highStream Q G) := by
    intro t ht
    obtain ⟨htA, hc, u, huA, htu⟩ := Finset.mem_filter.mp ht
    obtain ⟨hun, hui⟩ := Finset.mem_filter.mp huA
    exact high_mirror_if_later Q G hG i n t u hroom htu (Finset.mem_range.mp hun)
      (Finset.mem_filter.mp htA).2 hui hc
  have hIcard : I.card = good.card := by
    apply Finset.card_image_of_injective
    intro s t hst
    have := highStream_injective Q G hst
    omega
  have hOcard : O.card = A.card := Finset.card_image_of_injective _ (hG _ (highStream_injective Q G))
  have hdis : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro w hwI hwO
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwI
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hwO
    exact (himirror t ht).2 ⟨s, hs⟩
  have hsub : I ∪ O ⊆ highBox Q i := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      exact (himirror t ht).1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp ht).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hIcard, hOcard, highBox_card] at hc
  change A.card ≤ Q.errors i + 1
  omega

end GenLimit.HallucinationRates
