import GenLimit.Paper38_HallucinationRates.BlockStage

/-! # The exact infinite presentation assembled from adaptive stages -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

noncomputable def adversaryHistory (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) : ℕ → List BlockWord
  | 0 => []
  | i + 1 => adversaryHistory P G R i ++ (R.stage i (adversaryHistory P G R i)).block

noncomputable def chosenStage (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (i : ℕ) :=
  R.stage i (adversaryHistory P G R i)

@[simp] theorem chosenStage_length (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (i : ℕ) :
    (chosenStage P G R i).block.length = i + 1 := R.length i _

theorem adversaryHistory_succ (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (i : ℕ) :
    adversaryHistory P G R (i + 1) = adversaryHistory P G R i ++ (chosenStage P G R i).block := rfl

theorem adversaryHistory_progress (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (i : ℕ) :
    i ≤ (adversaryHistory P G R i).length := by
  induction i with
  | zero => simp [adversaryHistory]
  | succ i ih =>
    rw [adversaryHistory_succ, List.length_append, chosenStage_length]
    omega

noncomputable def adversaryChain (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) :
    HistoryChain BlockWord where
  history := adversaryHistory P G R
  prefix_succ := fun _ => List.prefix_append _ _
  le_length := adversaryHistory_progress P G R

noncomputable def blockStream (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) : Stream BlockWord :=
  (adversaryChain P G R).stream

theorem adversaryHistory_nodup (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (i : ℕ) :
    (adversaryHistory P G R i).Nodup := by
  induction i with
  | zero => simp [adversaryHistory]
  | succ i ih =>
    rw [adversaryHistory_succ, List.nodup_append]
    refine ⟨ih, (chosenStage P G R i).nodup, ?_⟩
    intro w hw z hz hwz
    exact ((chosenStage P G R i).avoids z hz).1 (hwz ▸ hw)

theorem blockStream_injective (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) :
    Function.Injective (blockStream P G R) := by
  intro a b hab
  let m := max a b + 1
  have ha : a < (adversaryHistory P G R m).length := by
    have := adversaryHistory_progress P G R m
    omega
  have hb : b < (adversaryHistory P G R m).length := by
    have := adversaryHistory_progress P G R m
    omega
  change (adversaryChain P G R).stream a = (adversaryChain P G R).stream b at hab
  rw [(adversaryChain P G R).stream_eq_get m a ha,
    (adversaryChain P G R).stream_eq_get m b hb] at hab
  exact congrArg Fin.val ((adversaryHistory_nodup P G R m).get_inj_iff.mp hab)

theorem mem_adversaryHistory (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G)
    (n : ℕ) (w : BlockWord) :
    w ∈ adversaryHistory P G R n ↔ ∃ i < n, w ∈ (chosenStage P G R i).block := by
  induction n with
  | zero => simp [adversaryHistory]
  | succ n ih =>
    rw [adversaryHistory_succ, List.mem_append, ih]
    constructor
    · rintro (⟨i, hi, hw⟩ | hw)
      · exact ⟨i, by omega, hw⟩
      · exact ⟨n, by omega, hw⟩
    · rintro ⟨i, hi, hw⟩
      by_cases hin : i < n
      · exact Or.inl ⟨i, hin, hw⟩
      · have : i = n := by omega
        exact Or.inr (this ▸ hw)

noncomputable def adversaryData (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) : BlockData P where
  label := fun i => (chosenStage P G R i).label
  tokens := fun i => (chosenStage P G R i).block.toFinset.image (fun w => w.2.2)
  card_tokens := by
    intro i
    rw [Finset.card_image_iff.mpr, List.toFinset_card_of_nodup (chosenStage P G R i).nodup,
      chosenStage_length]
    intro a ha b hb hab
    have hsa := (chosenStage P G R i).shape a (List.mem_toFinset.mp ha)
    have hsb := (chosenStage P G R i).shape b (List.mem_toFinset.mp hb)
    exact Prod.ext (hsa.1.trans hsb.1.symm) (Prod.ext (hsa.2.trans hsb.2.symm) hab)
  safe_subset := by
    intro i k hk
    exact Finset.mem_image.mpr ⟨(i, (chosenStage P G R i).label, k),
      List.mem_toFinset.mpr ((chosenStage P G R i).safe k (Finset.mem_range.mp hk)), rfl⟩

theorem mem_adversaryData_iff (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) (w : BlockWord) :
    w ∈ (adversaryData P G R).language ↔ ∃ i, w ∈ (chosenStage P G R i).block := by
  constructor
  · rintro ⟨hl, ht⟩
    obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp ht
    have hz' := List.mem_toFinset.mp hz
    have hs := (chosenStage P G R w.1).shape z hz'
    have heq : z = w := Prod.ext hs.1 (Prod.ext (hs.2.trans hl.symm) hzw)
    exact ⟨w.1, heq ▸ hz'⟩
  · rintro ⟨i, hw⟩
    have hs := (chosenStage P G R i).shape w hw
    refine ⟨?_, ?_⟩
    · simpa only [adversaryData, hs.1] using hs.2
    · change w.2.2 ∈ (chosenStage P G R w.1).block.toFinset.image (fun w => w.2.2)
      rw [hs.1]
      exact Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, rfl⟩

theorem blockStream_presents (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) :
    Generic.Presents (blockStream P G R) (adversaryData P G R).language := by
  ext w
  rw [mem_adversaryData_iff]
  constructor
  · rintro ⟨n, rfl⟩
    have hm : blockStream P G R n ∈ adversaryHistory P G R (n + 1) := List.get_mem _ _
    obtain ⟨i, _, hi⟩ := (mem_adversaryHistory P G R (n + 1) _).mp hm
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact (adversaryChain P G R).history_toFinset_subset_stream_range (i + 1)
      (List.mem_toFinset.mpr ((mem_adversaryHistory P G R (i + 1) w).mpr ⟨i, by omega, hi⟩))

theorem blockStream_enumeration (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G) :
    Enumeration (blockStream P G R) (adversaryData P G R).language :=
  ⟨blockStream_injective P G R, blockStream_presents P G R⟩

/-- Each stage's last `errors i` predictions remain wrong forever: later
stages avoid every prediction already made. -/
theorem blockStream_wrong (P : BlockBudget) (G : FreshGenerator BlockWord) (R : StageRule P G)
    (i n : ℕ)
    (hnlo : (adversaryHistory P G R i).length + P.safeSize i ≤ n + 1)
    (hnhi : n < (adversaryHistory P G R (i + 1)).length) :
    n ∈ wrongTimes G (adversaryData P G R).language (blockStream P G R) := by
  have heq := chain_prediction_eq G (adversaryChain P G R) (i + 1) n hnhi
  change prediction G (blockStream P G R) n = listPrediction G (adversaryHistory P G R (i + 1)) n at heq
  change prediction G (blockStream P G R) n ∉ (adversaryData P G R).language
  intro hmem
  obtain ⟨j, hj⟩ := (mem_adversaryData_iff P G R _).mp hmem
  by_cases hji : j < i + 1
  · have hm := (mem_adversaryHistory P G R (i + 1) _).mpr ⟨j, hji, hj⟩
    rw [heq] at hm
    exact (chosenStage P G R i).wrong n hnlo hnhi hm
  · have hp := (adversaryChain P G R).toPrefixChain.prefix_of_le (by omega : i + 1 ≤ j)
    have ho : prediction G (blockStream P G R) n ∈ listOutputs G (adversaryHistory P G R j) := by
      rw [heq]
      exact listOutputs_mono G hp (listPrediction_mem_outputs G _ hnhi)
    exact ((chosenStage P G R j).avoids _ hj).2 ho

end GenLimit.HallucinationRates
