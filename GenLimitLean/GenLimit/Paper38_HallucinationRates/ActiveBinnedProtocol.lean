import GenLimit.Paper38_HallucinationRates.ActiveBinnedUpdates

/-! # A concrete binned input step with an interleaved prediction history

The current data is revised only at an input position not yet presented.
At the start of a layer its label avoids all past predicted labels. Each
optional token avoids all past predictions. The finite pools suffice when
the projected prediction count is at most twice the local input count plus
four; the joint schedule establishes that bound separately.
-/

namespace GenLimit.HallucinationRates.ActiveBinnedProtocol

open GenLimit.Support
open scoped Classical

noncomputable def initialData : BinnedData (breadthBudget 1) where
  label := fun _ => 0
  label_lt := labelLimit_pos
  choice := fun _ _ => 0
  choice_lt := fun i _ _ => binSize_pos i

structure Step (D : BinnedData (breadthBudget 1)) (n : ℕ) (z : List BlockWord) where
  data : BinnedData (breadthBudget 1)
  history_eq : activeInputHistory data n = activeInputHistory D n
  silent : (activePositionOrder.symm n).2.val = 0 ∨ 3 ≤ (activePositionOrder.symm n).2.val →
    activeInput data n ∉ z
  new_label : (activePositionOrder.symm n).2.val = 0 →
    ∀ w ∈ z, w.2.1 ≠ data.label (activeLayer (activePositionOrder.symm n).1)

theorem Step.fresh {D : BinnedData (breadthBudget 1)} {n : ℕ} {z : List BlockWord}
    (S : Step D n z) : activeInput S.data n ∉ activeInputHistory D n := by
  rw [← S.history_eq]
  exact activeInput_not_history S.data n

theorem Step.extends {D : BinnedData (breadthBudget 1)} {n : ℕ} {z : List BlockWord}
    (S : Step D n z) :
    activeInputHistory S.data (n + 1) = activeInputHistory D n ++ [activeInput S.data n] := by
  rw [activeInputHistory_succ, S.history_eq]

theorem exists_step (D : BinnedData (breadthBudget 1)) (n : ℕ) (z : List BlockWord)
    (hz : z.length ≤ 2 * n + 4) : Nonempty (Step D n z) := by
  let v := activePositionOrder.symm n
  have hn : n = activeBoundary v.1 + v.2.val := (activePositionOrder.apply_symm_apply n).symm
  by_cases hzero : v.2.val = 0
  · let labels := z.toFinset.image (fun w => w.2.1)
    have hcard : labels.card < (Finset.range (labelLimit (activeLayer v.1))).card := by
      have hc := (Finset.card_image_le (s := z.toFinset) (f := fun w : BlockWord => w.2.1)).trans
        (List.toFinset_card_le z)
      have hcap := active_label_capacity v.1
      rw [Finset.card_range]
      change labels.card ≤ z.length at hc
      omega
    obtain ⟨l, hl, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hl' : l < labelLimit (activeLayer v.1) := Finset.mem_range.mp hl
    let E := D.withLabel (activeLayer v.1) l hl'
    have hlabel : E.label (activeLayer v.1) = l := Function.update_self _ _ _
    have hav : ∀ w ∈ z, w.2.1 ≠ l := by
      intro w hw heq
      exact hnot (Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, heq⟩)
    have hw : activeInput E n = (activeLayer v.1, l, 0) := by
      change activeWord E v = _
      simp only [activeWord, hlabel, activeToken, hzero, show (0 : ℕ) < 3 by omega, if_true]
    exact ⟨{
      data := E
      history_eq := activeInputHistory_congr E D n (fun t ht =>
        activeInput_withLabel_before D v.1 l hl' t (by omega))
      silent := by
        intro _ hm
        rw [hw] at hm
        exact hav _ hm rfl
      new_label := by
        intro _ w hm
        change w.2.1 ≠ E.label (activeLayer v.1)
        rw [hlabel]
        exact hav w hm }⟩
  · by_cases hsmall : v.2.val < 3
    · exact ⟨{
        data := D
        history_eq := rfl
        silent := by
          intro h
          change v.2.val = 0 ∨ 3 ≤ v.2.val at h
          omega
        new_label := fun h => False.elim (hzero h) }⟩
    · let j := v.2.val - 3
      let word := fun c => (activeLayer v.1, D.label (activeLayer v.1),
        3 + j * binSize (activeLayer v.1) + c)
      let pool := (Finset.range (binSize (activeLayer v.1))).image word
      have hpool : pool.card = binSize (activeLayer v.1) := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range _
        · intro a b hab
          have hh := congrArg (fun w : BlockWord => w.2.2) hab
          change 3 + j * binSize (activeLayer v.1) + a =
            3 + j * binSize (activeLayer v.1) + b at hh
          omega
      have hcard : z.toFinset.card < pool.card := by
        rw [hpool]
        have hcap := active_bin_capacity v.1
        have hlen := List.toFinset_card_le z
        have hv := v.2.isLt
        omega
      obtain ⟨w, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
      have hc' : c < binSize (activeLayer v.1) := Finset.mem_range.mp hc
      let E := D.withChoice (activeLayer v.1) j c hc'
      have hk : 3 + j = v.2.val := by dsimp [j]; omega
      have hword : activeInput E n = word c := by
        change activeWord E v = _
        simp only [activeWord, activeToken, if_neg hsmall, BinnedData.optionalToken,
          active_safeSize, E, BinnedData.withChoice, j, Function.update_self]
        rfl
      exact ⟨{
        data := E
        history_eq := activeInputHistory_congr E D n (fun t ht =>
          activeInput_withChoice_before D v.1 j c hc' (by rw [hk]; exact v.2.isLt) t (by omega))
        silent := by
          intro _ hm
          rw [hword] at hm
          exact hnot (List.mem_toFinset.mpr hm)
        new_label := fun h => False.elim (hzero h) }⟩

noncomputable def step (D : BinnedData (breadthBudget 1)) (n : ℕ) (z : List BlockWord)
    (hz : z.length ≤ 2 * n + 4) : Step D n z :=
  Classical.choice (exists_step D n z hz)

end GenLimit.HallucinationRates.ActiveBinnedProtocol
