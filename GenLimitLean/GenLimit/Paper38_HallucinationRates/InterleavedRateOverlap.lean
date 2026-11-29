import GenLimit.Paper38_HallucinationRates.InterleavedRateExceptions
import GenLimit.Paper38_HallucinationRates.InterleavedBaseCounting
import GenLimit.Paper38_HallucinationRates.InterleavedInputSteps
import GenLimit.Paper38_HallucinationRates.BinnedAdversary

/-! # Charging base input/output overlaps to exceptional rounds -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Generic GenLimit.Support
open scoped Classical BigOperators

theorem ordinary_base_input_silent (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n last : ℕ)
    (hp : InterleavingSchedule.binnedProgress
      (rightHistory (historyPredictionList G (state Q G R n).history)).length ≤
        (state Q G R n).localInputs)
    (hn : state Q G R (n + 1) = (state Q G R n).extendBase False last hp) :
    Sum.inl ((state Q G R n).baseStep False last).word ∉ outputSet G (stream Q G R) := by
  let S := state Q G R n
  let w := (S.baseStep False last).word
  have ho : Sum.inl w ∉ listOutputs G S.history := by
    intro hm
    rw [← historyPredictionList_toFinset G S.history] at hm
    exact (S.baseStep False last).ordinary (by simp)
      ((mem_leftHistory _ _).mpr (List.mem_toFinset.mp hm))
  apply chain_not_output_of_prefix G (chain Q G R) (n + 1) (S.history ++ [Sum.inl w])
  · change _ <+: (state Q G R (n + 1)).history
    rw [hn, State.extendBase_history]
  · simp [w, S]
  · exact not_output_append G S.history (Sum.inl w) (Sum.inl w) (by simp) ho

theorem rate_input_overlap_exception (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (n : ℕ) (w : BoxWord Q) (hw : stream Q G (rateRule Q G) (n + 1) = Sum.inl w)
    (ho : Sum.inl w ∈ outputSet G (stream Q G (rateRule Q G))) : RateException Q G n := by
  by_contra hn
  let R := rateRule Q G
  let S := state Q G R n
  cases he : prediction G (stream Q G R) n with
  | inl a =>
    obtain ⟨hp, hnext⟩ := rate_next_mirror_of_nonexception Q G n a he hn
    have hx := stream_next_input Q G R n (Sum.inl (S.baseStep False a.1).word)
      (by rw [hnext, State.extendBase_history])
    have hew : w = (S.baseStep False a.1).word := Sum.inl.inj (hw.symm.trans hx)
    exact ordinary_base_input_silent Q G R n a.1 hp hnext (hew ▸ ho)
  | inr a =>
    have he' : evalList G S.history = Sum.inr a := (stream_prediction Q G R n).symm.trans he
    have hs : ¬GenLimit.SparseSquares.IsSquare ((rightHistory S.processed).length + 1) :=
      fun h => hn (rateException_of_right_square Q G n a he h)
    have hnext : state Q G R (n + 1) = S.extendBinned := by
      change next R S = _
      unfold next
      split
      · rename_i b hb
        cases hb.symm.trans he'
      · rename_i b hb
        rw [dif_neg hs]
    have hx := stream_next_input Q G R n
      (Sum.inr (activeInput S.binnedStep.data S.localInputs))
      (by rw [hnext, State.extendBinned_history])
    cases hw.symm.trans hx

noncomputable def baseInputExceptionCount (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (i n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun t => RateException Q G t ∧
    InBaseBox Q i (stream Q G (rateRule Q G) (t + 1)))).card

noncomputable def baseOutputExceptionCount (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (i n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun t => RateException Q G t ∧
    InBaseBox Q i (prediction G (stream Q G (rateRule Q G)) t))).card

theorem base_overlap_exception_bound (Q : BoxBudget) (G : FreshGenerator (Word Q)) (i n : ℕ) :
    ((boxSeen Q i (baseInputs Q G (rateRule Q G) n)) ∩
      (boxSeen Q i (basePredictions Q G (rateRule Q G) n))).card ≤ baseInputExceptionCount Q G i n := by
  let R := rateRule Q G
  let times := (Finset.range (n + 1)).filter
    (fun t => RateException Q G t ∧ InBaseBox Q i (stream Q G R (t + 1)))
  have hs : boxSeen Q i (baseInputs Q G R n) ∩ boxSeen Q i (basePredictions Q G R n) ⊆
      times.biUnion (fun t => ((box Q i).filter (fun a => stream Q G R (t + 1) = Sum.inl a))) := by
    intro a ha
    obtain ⟨hin, hout⟩ := Finset.mem_inter.mp ha
    obtain ⟨hin, hi⟩ := (mem_boxSeen Q i _ a).mp hin
    obtain ⟨s, hsn, hs⟩ := (mem_baseInputs Q G R n a).mp hin
    obtain ⟨u, _, hu⟩ := (mem_basePredictions Q G R n a).mp ((mem_boxSeen Q i _ a).mp hout).1
    cases s with
    | zero => rw [stream_zero] at hs; cases hs
    | succ t =>
      have hexc := rate_input_overlap_exception Q G t a hs ⟨u, hu⟩
      exact Finset.mem_biUnion.mpr ⟨t,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hexc, a, hs, hi⟩,
        Finset.mem_filter.mpr ⟨(mem_box Q i a).mpr hi, hs⟩⟩
  have hsingle : ∀ t, ((box Q i).filter (fun a => stream Q G R (t + 1) = Sum.inl a)).card ≤ 1 := by
    intro t
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact Sum.inl.inj ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hc := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hsum := Finset.sum_le_sum (s := times) (fun t _ => hsingle t)
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hc.trans hsum

theorem base_input_output_bound (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (hG : NoOutputRepetitions G) (i n : ℕ) :
    boxListCount Q i (baseInputs Q G (rateRule Q G) n) +
      boxListCount Q i (basePredictions Q G (rateRule Q G) n) ≤
        2 * Q.halfSize i + baseInputExceptionCount Q G i n := by
  let R := rateRule Q G
  let A := boxSeen Q i (baseInputs Q G R n)
  let B := boxSeen Q i (basePredictions Q G R n)
  have hu : (A ∪ B).card ≤ 2 * Q.halfSize i := by
    rw [← card_box]
    apply Finset.card_le_card
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (mem_box Q i a).mpr ((mem_boxSeen Q i _ a).mp ha).2
    · exact (mem_box Q i a).mpr ((mem_boxSeen Q i _ a).mp ha).2
  have he := Finset.card_union_add_card_inter A B
  have hA := boxSeen_card_eq Q i _ (baseInputs_nodup Q G R n)
  have hB := boxSeen_card_eq Q i _ (basePredictions_nodup Q G hG R n)
  have ho := base_overlap_exception_bound Q G i n
  change A.card = _ at hA
  change B.card = _ at hB
  change (A ∩ B).card ≤ _ at ho
  change boxListCount Q i (baseInputs Q G R n) + boxListCount Q i (basePredictions Q G R n) ≤ _
  omega

theorem sum_inBaseBox_counts_le (Q : BoxBudget) (f : ℕ → Word Q) (p : ℕ → Prop)
    (S : Finset ℕ) (n : ℕ) :
    ∑ i ∈ S, ((Finset.range n).filter (fun t => p t ∧ InBaseBox Q i (f t))).card ≤ Nat.count p n := by
  let layer : ℕ → ℕ := fun t => (f t).elim Sigma.fst (fun _ => 0)
  have hf : ∀ i, (Finset.range n).filter (fun t => p t ∧ InBaseBox Q i (f t)) =
      ((Finset.range n).filter (fun t => p t ∧ (f t).isLeft)).filter (fun t => layer t = i) := by
    intro i
    ext t
    simp only [Finset.mem_filter]
    cases he : f t <;> simp [InBaseBox, layer, he, and_assoc]
  simp_rw [hf]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht, _⟩ := Finset.mem_filter.mp ht
  obtain ⟨htn, hp, _⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨htn, hp⟩

theorem sum_baseInputExceptionCount_le (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (S : Finset ℕ) (n : ℕ) :
    ∑ i ∈ S, baseInputExceptionCount Q G i n ≤ Nat.count (RateException Q G) (n + 1) :=
  sum_inBaseBox_counts_le Q (fun t => stream Q G (rateRule Q G) (t + 1)) _ S (n + 1)

theorem sum_baseOutputExceptionCount_le (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (S : Finset ℕ) (n : ℕ) :
    ∑ i ∈ S, baseOutputExceptionCount Q G i n ≤ Nat.count (RateException Q G) (n + 1) :=
  sum_inBaseBox_counts_le Q (prediction G (stream Q G (rateRule Q G))) _ S (n + 1)

end GenLimit.HallucinationRates.JointAdversary
