import GenLimit.Paper38_HallucinationRates.BoxInputStep
import GenLimit.Support.FirstPredictions

/-! # Finite-box adversary steps with externally supplied histories

The input and prediction lists may be projections of an interleaved run.
The protocol does not assume that the projected predictions are generated
by a separate causal generator. The surrounding construction supplies the
cleanup schedule and the box to mirror.
-/

namespace GenLimit.HallucinationRates.BoxProtocol

open GenLimit.Support
open scoped Classical

def forbidden (Q : BoxBudget) (z : List (BoxWord Q)) (i : ℕ) : Finset (BoxWord Q) :=
  FirstPredictions.first (Q.errors i) (fun w => w.1 = i) z

theorem forbidden_card_le (Q : BoxBudget) (z : List (BoxWord Q)) (i : ℕ) :
    (forbidden Q z i).card ≤ Q.errors i := FirstPredictions.card_le _ _ _

theorem forbidden_layer (Q : BoxBudget) (z : List (BoxWord Q)) (i : ℕ)
    {w : BoxWord Q} (hw : w ∈ forbidden Q z i) : w.1 = i :=
  FirstPredictions.mem_pred (Q.errors i) (fun w : BoxWord Q => w.1 = i) z hw

theorem forbidden_mem (Q : BoxBudget) (z : List (BoxWord Q)) (i : ℕ)
    {w : BoxWord Q} (hw : w ∈ forbidden Q z i) : w ∈ z :=
  FirstPredictions.mem_list _ _ _ hw

theorem forbidden_mono (Q : BoxBudget) {z z' : List (BoxWord Q)} (hz : z <+: z') (i : ℕ) :
    forbidden Q z i ⊆ forbidden Q z' i := FirstPredictions.mono _ _ hz

theorem forbidden_append_subset (Q : BoxBudget) (z : List (BoxWord Q)) (a : BoxWord Q) (i : ℕ) :
    forbidden Q (z ++ [a]) i ⊆ insert a (forbidden Q z i) :=
  FirstPredictions.append_subset _ _ _ _

theorem forbidden_card (Q : BoxBudget) (z : List (BoxWord Q)) (hz : z.Nodup) (i : ℕ) :
    (forbidden Q z i).card = min (Q.errors i) (boxListCount Q i z) :=
  FirstPredictions.card_eq_min _ _ _ hz

def allowed (Q : BoxBudget) (h z : List (BoxWord Q)) (i : ℕ) : Finset (BoxWord Q) :=
  box Q i \ (boxSeen Q i h ∪ forbidden Q z i)

theorem mem_allowed (Q : BoxBudget) (h z : List (BoxWord Q)) (i : ℕ) (w : BoxWord Q) :
    w ∈ allowed Q h z i ↔ w.1 = i ∧ w ∉ h ∧ w ∉ forbidden Q z i := by
  simp only [allowed, Finset.mem_sdiff, mem_box, Finset.mem_union, mem_boxSeen]
  tauto

theorem allowed_nonempty (Q : BoxBudget) (h z : List (BoxWord Q)) (i : ℕ)
    (hi : boxListCount Q i h < boxQuota Q i) : (allowed Q h z i).Nonempty := by
  apply Finset.sdiff_nonempty_of_card_lt_card
  have hc := Finset.card_union_le (boxSeen Q i h) (forbidden Q z i)
  have hh := boxSeen_card_le Q i h
  have hf := forbidden_card_le Q z i
  have hp := Q.errors_le i
  rw [card_box]
  dsimp [boxQuota] at hi
  omega

/-- One input, including the quantitative properties needed after projection. -/
structure Step (Q : BoxBudget) (h z : List (BoxWord Q)) (cleanup : Prop) (last : ℕ) where
  word : BoxWord Q
  fresh : word ∉ h
  avoids : ∀ i, word ∉ forbidden Q z i
  room : boxListCount Q word.1 h < boxQuota Q word.1
  complete : cleanup → word.1 = leastIncompleteBox Q h
  ordinary : ¬cleanup → word ∉ z
  mirror : ¬cleanup → boxListCount Q last h < boxQuota Q last →
    (boxAvailable Q h z last).Nonempty → word.1 = last

noncomputable def step (Q : BoxBudget) (h z : List (BoxWord Q)) (cleanup : Prop) (last : ℕ) :
    Step Q h z cleanup last := by
  by_cases hc : cleanup
  · let i := leastIncompleteBox Q h
    let hex := allowed_nonempty Q h z i (leastIncompleteBox_room Q h)
    let w := hex.choose
    have hw := (mem_allowed Q h z i w).mp hex.choose_spec
    exact {
      word := w
      fresh := hw.2.1
      avoids := by
        intro j hj
        have he : j = i := (forbidden_layer Q z j hj).symm.trans hw.1
        exact hw.2.2 (he ▸ hj)
      room := by rw [hw.1]; exact leastIncompleteBox_room Q h
      complete := fun _ => hw.1
      ordinary := fun hn => False.elim (hn hc)
      mirror := fun hn => False.elim (hn hc) }
  · by_cases hm : boxListCount Q last h < boxQuota Q last ∧ (boxAvailable Q h z last).Nonempty
    · let w := hm.2.choose
      have hw := (mem_boxAvailable Q h z last w).mp hm.2.choose_spec
      exact {
        word := w
        fresh := hw.2.1
        avoids := fun j hj => hw.2.2 (forbidden_mem Q z j hj)
        room := by rw [hw.1]; exact hm.1
        complete := fun hh => False.elim (hc hh)
        ordinary := fun _ => hw.2.2
        mirror := fun _ _ _ => hw.1 }
    · let j := untouchedBox Q h z
      let hex := untouchedBox_available Q h z
      let w := hex.choose
      have hw := (mem_boxAvailable Q h z j w).mp hex.choose_spec
      have hzero : boxListCount Q j h = 0 := by
        unfold boxListCount
        have he : h.filter (fun w => w.1 = j) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          simp only [Bool.not_eq_true, decide_eq_false_iff_not]
          intro heq
          exact (untouchedBox_avoids Q h z a heq).1 ha
        rw [he]
        rfl
      exact {
        word := w
        fresh := hw.2.1
        avoids := fun i hi => hw.2.2 (forbidden_mem Q z i hi)
        room := by rw [hw.1, hzero]; exact boxQuota_pos Q j
        complete := fun hh => False.elim (hc hh)
        ordinary := fun _ => hw.2.2
        mirror := fun _ hroom havail => False.elim (hm ⟨hroom, havail⟩) }

end GenLimit.HallucinationRates.BoxProtocol
