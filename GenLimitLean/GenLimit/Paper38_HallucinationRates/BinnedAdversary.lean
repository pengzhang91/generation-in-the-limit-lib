import GenLimit.Paper38_HallucinationRates.BinnedStages
import GenLimit.Paper38_HallucinationRates.RateLowerDeficit

/-! # The finite-bin target and its rate obstruction -/

namespace GenLimit.HallucinationRates

open GenLimit.Support GenLimit.Generic
open scoped Classical

theorem binnedHistory_length (P : BlockBudget) (G : FreshGenerator BlockWord) (i : ℕ) :
    (adversaryHistory P G (binnedStageRule P G) i).length = stageBoundary i :=
  adversaryHistory_length_sum P G (binnedStageRule P G) i

theorem binned_localBinSize (P : BlockBudget) (G : FreshGenerator BlockWord) (i : ℕ) :
    localBinSize i (adversaryHistory P G (binnedStageRule P G) i) = binSize i := by
  simp only [localBinSize, binSize, binnedHistory_length]

noncomputable def adversarialBinnedData (P : BlockBudget) (G : FreshGenerator BlockWord) :
    BinnedData P where
  label := fun i => (binnedStage P G i (adversaryHistory P G (binnedStageRule P G) i)).stage.label
  label_lt := by
    intro i
    have h := (binnedStage P G i (adversaryHistory P G (binnedStageRule P G) i)).label_bound
    rw [binnedHistory_length] at h
    exact Nat.lt_succ_of_le h
  choice := fun i => (binnedStage P G i (adversaryHistory P G (binnedStageRule P G) i)).choice
  choice_lt := by
    intro i j hj
    have h := (binnedStage P G i (adversaryHistory P G (binnedStageRule P G) i)).choice_lt j hj
    rwa [binned_localBinSize] at h

theorem binnedChosen_block (P : BlockBudget) (G : FreshGenerator BlockWord) (i : ℕ) :
    (chosenStage P G (binnedStageRule P G) i).block =
      (List.range (P.safeSize i)).map (fun k => (i, (adversarialBinnedData P G).label i, k)) ++
      (List.range (P.errors i - 1)).map (fun j =>
        (i, (adversarialBinnedData P G).label i, (adversarialBinnedData P G).optionalToken i j)) := by
  have h := (binnedStage P G i (adversaryHistory P G (binnedStageRule P G) i)).block_eq
  rw [binned_localBinSize] at h
  exact h

theorem binnedChosen_mem (P : BlockBudget) (G : FreshGenerator BlockWord) (i : ℕ) (w : BlockWord) :
    w ∈ (chosenStage P G (binnedStageRule P G) i).block ↔
      w.1 = i ∧ w ∈ (adversarialBinnedData P G).toBlockData.language := by
  rw [binnedChosen_block]
  constructor
  · intro hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      exact ⟨rfl, rfl, (adversarialBinnedData P G).toBlockData.safe_subset i
        (Finset.mem_range.mpr (List.mem_range.mp hk))⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      refine ⟨rfl, rfl, ?_⟩
      exact ((adversarialBinnedData P G).mem_tokens i _).mpr
        (Or.inr ⟨j, List.mem_range.mp hj, rfl⟩)
  · rintro ⟨hi, hl, ht⟩
    rcases ((adversarialBinnedData P G).mem_tokens w.1 w.2.2).mp ht with hk | ⟨j, hj, heq⟩
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨w.2.2, List.mem_range.mpr (hi ▸ hk),
        Prod.ext hi.symm (Prod.ext (by simpa only [hi] using hl.symm) rfl)⟩
    · apply List.mem_append_right
      refine List.mem_map.mpr ⟨j, List.mem_range.mpr (hi ▸ hj), ?_⟩
      exact Prod.ext hi.symm (Prod.ext (by simpa only [hi] using hl.symm) (by simpa only [hi] using heq))

theorem adversarialBinnedData_language (P : BlockBudget) (G : FreshGenerator BlockWord) :
    (adversarialBinnedData P G).toBlockData.language =
      (adversaryData P G (binnedStageRule P G)).language := by
  ext w
  rw [mem_adversaryData_iff]
  constructor
  · intro hw
    exact ⟨w.1, (binnedChosen_mem P G w.1 w).mpr ⟨rfl, hw⟩⟩
  · rintro ⟨i, hi⟩
    exact ((binnedChosen_mem P G i w).mp hi).2

theorem binnedClass_not_lower (β : ℝ) (hβ : β ≤ 1) (β' : ℝ) (hβ' : β' < β) :
    ¬RateGeneratable (binnedClass (breadthBudget β)) β' := by
  rintro ⟨G, hG⟩
  let P := breadthBudget β
  let R := binnedStageRule P G
  have hK : (adversaryData P G R).language ∈ binnedClass P :=
    ⟨adversarialBinnedData P G, adversarialBinnedData_language P G⟩
  have hu := hG _ hK _ (blockStream_enumeration P G R)
  have hl := breadthBudget_adversarial_rate β hβ G R
  linarith

theorem chain_not_output_of_prefix {α : Type*} (G : FreshGenerator α) (c : HistoryChain α)
    (s : ℕ) (h : List α) (hp : h <+: c.history s) (w : α)
    (hw : w ∈ h) (ho : w ∉ listOutputs G h) : w ∉ outputSet G c.stream := by
  rintro ⟨n, hn⟩
  by_cases hnh : n < h.length
  · apply ho
    rw [← hn, chain_prediction_eq G c s n (hnh.trans_le hp.length_le),
      ← listPrediction_of_prefix G hp hnh]
    exact listPrediction_mem_outputs G h hnh
  · obtain ⟨k, hk⟩ := List.mem_iff_get.mp hw
    have hk' : k.val < (c.history s).length := k.isLt.trans_le hp.length_le
    have heq : c.stream k = w := by
      rw [c.stream_eq_get s k hk']
      exact ((List.prefix_iff_getElem.mp hp).2 k k.isLt).symm.trans hk
    apply prediction_fresh G c.stream n
    rw [hn]
    exact Generic.mem_sample_iff.mpr ⟨k, by omega, heq⟩

theorem binned_optional_not_output (P : BlockBudget) (G : FreshGenerator BlockWord)
    (i j : ℕ) (hj : j < P.errors i - 1) :
    (i, (adversarialBinnedData P G).label i, (adversarialBinnedData P G).optionalToken i j) ∉
      outputSet G (blockStream P G (binnedStageRule P G)) := by
  let R := binnedStageRule P G
  let S := binnedStage P G i (adversaryHistory P G R i)
  apply chain_not_output_of_prefix G (adversaryChain P G R) (i + 1)
    (adversaryHistory P G R (i + 1)) (by exact ⟨[], by simp [adversaryChain]⟩)
  · rw [adversaryHistory_succ]
    apply List.mem_append_right
    rw [binnedChosen_block]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  · have hs := S.silent j hj
    dsimp [S, R] at hs
    rw [binned_localBinSize] at hs
    exact hs

theorem binned_zero_not_output (P : BlockBudget) (G : FreshGenerator BlockWord) (i : ℕ) :
    (i, (adversarialBinnedData P G).label i, 0) ∉
      outputSet G (blockStream P G (binnedStageRule P G)) := by
  let R := binnedStageRule P G
  let h := adversaryHistory P G R i
  let w : BlockWord := (i, (adversarialBinnedData P G).label i, 0)
  have hsafe : P.safeSize i = (P.safeSize i - 1) + 1 := by have := P.safeSize_pos i; omega
  have hp : h ++ [w] <+: adversaryHistory P G R (i + 1) := by
    rw [adversaryHistory_succ, binnedChosen_block, hsafe, List.range_succ_eq_map, List.map_cons]
    refine ⟨(List.range (P.safeSize i - 1)).map (fun k =>
      (i, (adversarialBinnedData P G).label i, k + 1)) ++
      (List.range (P.errors i - 1)).map (fun j =>
        (i, (adversarialBinnedData P G).label i,
          (adversarialBinnedData P G).optionalToken i j)), ?_⟩
    simp [h, w, List.append_assoc]
  have hw : w ∈ (chosenStage P G R i).block :=
    (chosenStage P G R i).safe 0 (P.safeSize_pos i)
  have ho := ((chosenStage P G R i).avoids w hw).2
  exact chain_not_output_of_prefix G (adversaryChain P G R) (i + 1) (h ++ [w]) hp w
    (by simp) (not_output_append G h w w (by simp) ho)

end GenLimit.HallucinationRates
