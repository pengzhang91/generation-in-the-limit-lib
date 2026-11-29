import GenLimit.Paper38_HallucinationRates.InterleavedBreadthTarget
import GenLimit.Paper38_HallucinationRates.InterleavedRateMirroring

/-! # At most one correct word in every half-subset base box

In the breadth schedule, only the first prediction in a box can interrupt
mirroring. Ordinary mirrored inputs never occur in the complete output set.
Together with the first forbidden predictions, this bounds correct output
words in each box whose target occupies exactly half its words.
-/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support
open scoped Classical

theorem breadth_mirror_if_later (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (i n s u : ℕ)
    (hroom : boxListCount Q i (baseInputs Q G (breadthRule Q G) n) < boxQuota Q i)
    (hsu : s < u) (hun : u < n + 1)
    (hsi : InBaseBox Q i (prediction G (stream Q G (breadthRule Q G)) s))
    (hui : InBaseBox Q i (prediction G (stream Q G (breadthRule Q G)) u))
    (hc : ¬FirstBaseVisit Q (prediction G (stream Q G (breadthRule Q G))) s) :
    InBaseBox Q i (stream Q G (breadthRule Q G) (s + 1)) ∧
      stream Q G (breadthRule Q G) (s + 1) ∉ outputSet G (stream Q G (breadthRule Q G)) := by
  obtain ⟨a, ha, hi⟩ := hsi
  let R := breadthRule Q G
  let S := state Q G R s
  obtain ⟨hp, hnext⟩ := breadth_next_mirror_of_seen Q G s a ha hc
  have hr : boxListCount Q a.1 (baseInputs Q G R s) < boxQuota Q a.1 := by
    rw [hi]
    exact (base_input_count_mono Q G R i (by omega : s ≤ n)).trans_lt hroom
  have hav : (boxAvailable Q (baseInputs Q G R s) (basePredictions Q G R s) a.1).Nonempty := by
    rw [hi]
    exact base_later_prediction_available Q G hG R i s u hsu hui
  have hword := (S.baseStep False a.1).mirror (by simp) hr hav
  have hx : stream Q G R (s + 1) = Sum.inl (S.baseStep False a.1).word :=
    stream_next_input Q G R s _ (by rw [hnext, State.extendBase_history])
  refine ⟨⟨_, hx, hword.trans hi⟩, ?_⟩
  rw [hx]
  exact ordinary_base_input_silent Q G R s a.1 hp hnext

theorem breadth_base_output_count_bound (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (i n : ℕ)
    (hroom : boxListCount Q i (baseInputs Q G (breadthRule Q G) n) < boxQuota Q i) :
    boxListCount Q i (basePredictions Q G (breadthRule Q G) n) ≤ Q.halfSize i + 1 := by
  let R := breadthRule Q G
  let z := prediction G (stream Q G R)
  let A := (Finset.range (n + 1)).filter (fun t => InBaseBox Q i (z t))
  let good := A.filter (fun t => ¬FirstBaseVisit Q z t ∧ ∃ u ∈ A, t < u)
  let first := A.filter (FirstBaseVisit Q z)
  let last := A.filter (fun t => ¬∃ u ∈ A, t < u)
  have hfirst : first.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨hsA, hs⟩ := Finset.mem_filter.mp hs
    obtain ⟨htA, ht⟩ := Finset.mem_filter.mp ht
    exact firstBaseVisits_same_box Q z i s t hs ht
      (Finset.mem_filter.mp hsA).2 (Finset.mem_filter.mp htA).2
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
    by_cases hf : FirstBaseVisit Q z t
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hf⟩))
    · by_cases hl : ∃ u ∈ A, t < u
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hf, hl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hl⟩)
  have ha := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have ha' := Finset.card_union_le good first
  let I := good.image (fun t => stream Q G R (t + 1))
  let O := A.image z
  let pool := (box Q i).image (Sum.inl : BoxWord Q → Word Q)
  have hmirror : ∀ t ∈ good, InBaseBox Q i (stream Q G R (t + 1)) ∧
      stream Q G R (t + 1) ∉ outputSet G (stream Q G R) := by
    intro t ht
    obtain ⟨htA, hc, u, huA, htu⟩ := Finset.mem_filter.mp ht
    obtain ⟨hun, hui⟩ := Finset.mem_filter.mp huA
    exact breadth_mirror_if_later Q G hG i n t u hroom htu (Finset.mem_range.mp hun)
      (Finset.mem_filter.mp htA).2 hui hc
  have hIcard : I.card = good.card := by
    apply Finset.card_image_of_injective
    intro s t hst
    have h := stream_injective Q G R hst
    change s + 1 = t + 1 at h
    omega
  have hOcard : O.card = A.card := Finset.card_image_of_injective _ (hG _ (stream_injective Q G R))
  have hdis : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro w hwI hwO
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwI
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hwO
    exact (hmirror t ht).2 ⟨s, hs⟩
  have hpool : ∀ w, InBaseBox Q i w → w ∈ pool := by
    rintro w ⟨a, rfl, hi⟩
    exact Finset.mem_image.mpr ⟨a, (mem_box Q i a).mpr hi, rfl⟩
  have hsub : I ∪ O ⊆ pool := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      exact hpool _ (hmirror t ht).1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      exact hpool _ (Finset.mem_filter.mp ht).2
  have hp : pool.card = 2 * Q.halfSize i := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, card_box]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hIcard, hOcard, hp] at hcard
  rw [base_output_count_times]
  change A.card ≤ Q.halfSize i + 1
  omega

theorem base_correct_prediction_room (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (hK : baseTarget Q G R ∈ boxClass Q) (i t : ℕ) (a : BoxWord Q)
    (hi : a.1 = i) (ha : prediction G (stream Q G R) t = Sum.inl a)
    (hcorrect : a ∈ baseTarget Q G R) : boxListCount Q i (baseInputs Q G R t) < boxQuota Q i := by
  have hsub : boxSeen Q i (baseInputs Q G R t) ⊆ (box Q i).filter (· ∈ baseTarget Q G R) := by
    intro w hw
    obtain ⟨hm, hi⟩ := (mem_boxSeen Q i _ w).mp hw
    obtain ⟨s, _, hs⟩ := (mem_baseInputs Q G R t w).mp hm
    exact Finset.mem_filter.mpr ⟨(mem_box Q i w).mpr hi, s, hs⟩
  have hnot : a ∉ boxSeen Q i (baseInputs Q G R t) := by
    intro hm
    obtain ⟨s, hs, he⟩ := (mem_baseInputs Q G R t a).mp ((mem_boxSeen Q i _ a).mp hm).1
    apply prediction_fresh G (stream Q G R) t
    rw [ha]
    exact Generic.mem_sample_iff.mpr ⟨s, hs, he⟩
  have hstrict : boxSeen Q i (baseInputs Q G R t) ⊂ (box Q i).filter (· ∈ baseTarget Q G R) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he =>
      hnot (he ▸ Finset.mem_filter.mpr ⟨(mem_box Q i a).mpr hi, hcorrect⟩)⟩
  have hc := Finset.card_lt_card hstrict
  rwa [boxSeen_card_eq Q i _ (baseInputs_nodup Q G R t), hK i] at hc

theorem breadth_base_correct_prefix_le_one (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (i n : ℕ) (hhalf : Q.errors i = Q.halfSize i)
    (hroom : boxListCount Q i (baseInputs Q G (breadthRule Q G) n) < boxQuota Q i) :
    ((boxSeen Q i (basePredictions Q G (breadthRule Q G) n)).filter
      (· ∈ baseTarget Q G (breadthRule Q G))).card ≤ 1 := by
  let R := breadthRule Q G
  let F := BoxProtocol.forbidden Q (basePredictions Q G R n) i
  let C := (boxSeen Q i (basePredictions Q G R n)).filter (· ∈ baseTarget Q G R)
  have hd : Disjoint F C := by
    apply Finset.disjoint_left.mpr
    intro a haF haC
    exact forbidden_not_target Q G R n i haF (Finset.mem_filter.mp haC).2
  have hs : F ∪ C ⊆ boxSeen Q i (basePredictions Q G R n) := by
    apply Finset.union_subset _ (Finset.filter_subset _ _)
    intro a ha
    exact (mem_boxSeen Q i _ a).mpr
      ⟨BoxProtocol.forbidden_mem Q _ i ha, BoxProtocol.forbidden_layer Q _ i ha⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, BoxProtocol.forbidden_card Q _
    (basePredictions_nodup Q G hG R n), boxSeen_card_eq Q i _ (basePredictions_nodup Q G hG R n),
    hhalf] at hc
  have hb := breadth_base_output_count_bound Q G hG i n hroom
  change boxListCount Q i (basePredictions Q G R n) ≤ Q.halfSize i + 1 at hb
  change C.card ≤ 1
  omega

/-- This bound concerns the complete output set, without a time cutoff. -/
theorem breadth_base_correct_card_le_one (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (i : ℕ) (hhalf : Q.errors i = Q.halfSize i) :
    ((box Q i).filter (fun a => a ∈ baseTarget Q G (breadthRule Q G) ∧
      Sum.inl a ∈ outputSet G (stream Q G (breadthRule Q G)))).card ≤ 1 := by
  let R := breadthRule Q G
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨hai, haK, t, ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbi, hbK, u, hu⟩ := Finset.mem_filter.mp hb
  have hK : baseTarget Q G R ∈ boxClass Q :=
    baseTarget_class_of_completion Q G R (breadth_completeAt_infinite Q G hG)
  have hroom : boxListCount Q i (baseInputs Q G R (max t u)) < boxQuota Q i := by
    rcases le_total t u with h | h
    · rw [max_eq_right h]
      exact base_correct_prediction_room Q G R hK i u b ((mem_box Q i b).mp hbi) hu hbK
    · rw [max_eq_left h]
      exact base_correct_prediction_room Q G R hK i t a ((mem_box Q i a).mp hai) ht haK
  have hc := Finset.card_le_one.mp (breadth_base_correct_prefix_le_one Q G hG i (max t u) hhalf hroom)
  apply hc
  · refine Finset.mem_filter.mpr ⟨(mem_boxSeen Q i _ a).mpr ⟨?_, (mem_box Q i a).mp hai⟩, haK⟩
    exact (mem_basePredictions Q G R (max t u) a).mpr ⟨t, by omega, ht⟩
  · refine Finset.mem_filter.mpr ⟨(mem_boxSeen Q i _ b).mpr ⟨?_, (mem_box Q i b).mp hbi⟩, hbK⟩
    exact (mem_basePredictions Q G R (max t u) b).mpr ⟨u, by omega, hu⟩

end GenLimit.HallucinationRates.JointAdversary
