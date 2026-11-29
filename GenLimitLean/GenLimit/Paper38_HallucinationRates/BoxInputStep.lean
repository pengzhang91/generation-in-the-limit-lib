import GenLimit.Paper38_HallucinationRates.BoxForbidden

/-! # One causal input step of the finite-box adversary

Square times complete the least unfinished target box. All other inputs
avoid both players' previous outputs; when possible they mirror the box
of the generator's last prediction. Forbidden words are excluded before
the input is selected.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Support
open scoped Classical

def boxQuota (Q : BoxBudget) (i : ℕ) : ℕ := 2 * Q.halfSize i - Q.errors i

theorem boxQuota_pos (Q : BoxBudget) (i : ℕ) : 0 < boxQuota Q i := by
  have := Q.positive i
  have := Q.errors_le i
  dsimp [boxQuota]
  omega

def boxAllowedInput (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : Finset (BoxWord Q) :=
  box Q i \ (boxSeen Q i h ∪ boxForbidden Q G h i)

theorem mem_boxAllowedInput (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) (w : BoxWord Q) :
    w ∈ boxAllowedInput Q G h i ↔ w.1 = i ∧ w ∉ h ∧ w ∉ boxForbidden Q G h i := by
  simp only [boxAllowedInput, Finset.mem_sdiff, mem_box, Finset.mem_union, mem_boxSeen]
  tauto

theorem boxAllowedInput_nonempty (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) (hi : boxListCount Q i h < boxQuota Q i) :
    (boxAllowedInput Q G h i).Nonempty := by
  apply Finset.sdiff_nonempty_of_card_lt_card
  have hc := Finset.card_union_le (boxSeen Q i h) (boxForbidden Q G h i)
  have hh := boxSeen_card_le Q i h
  have hf := boxForbidden_card_le Q G h i
  have hp := Q.errors_le i
  rw [card_box]
  dsimp [boxQuota] at hi
  omega

theorem exists_incompleteBox (Q : BoxBudget) (h : List (BoxWord Q)) :
    ∃ i, boxListCount Q i h < boxQuota Q i := by
  refine ⟨untouchedBox Q h [], ?_⟩
  have hz : boxListCount Q (untouchedBox Q h []) h = 0 := by
    unfold boxListCount
    have he : h.filter (fun w => w.1 = untouchedBox Q h []) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w hw
      simp only [Bool.not_eq_true, decide_eq_false_iff_not]
      intro heq
      exact (untouchedBox_avoids Q h [] w heq).1 hw
    rw [he]
    rfl
  rw [hz]
  exact boxQuota_pos Q _

noncomputable def leastIncompleteBox (Q : BoxBudget) (h : List (BoxWord Q)) : ℕ :=
  Nat.find (exists_incompleteBox Q h)

theorem leastIncompleteBox_room (Q : BoxBudget) (h : List (BoxWord Q)) :
    boxListCount Q (leastIncompleteBox Q h) h < boxQuota Q (leastIncompleteBox Q h) :=
  Nat.find_spec (exists_incompleteBox Q h)

theorem leastIncompleteBox_le (Q : BoxBudget) (h : List (BoxWord Q)) (i : ℕ)
    (hi : boxListCount Q i h < boxQuota Q i) : leastIncompleteBox Q h ≤ i :=
  Nat.find_min' (exists_incompleteBox Q h) hi

def BoxCleanup (n : ℕ) : Prop := GenLimit.SparseSquares.IsSquare n

structure BoxInputStep (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (h : List (BoxWord Q)) where
  word : BoxWord Q
  fresh : word ∉ h
  forbidden : ∀ i, word ∉ boxForbidden Q G h i
  room : boxListCount Q word.1 h < boxQuota Q word.1
  cleanup : BoxCleanup h.length → word.1 = leastIncompleteBox Q h
  ordinary : ¬BoxCleanup h.length → word ∉ listOutputs G h
  mirror : ¬BoxCleanup h.length →
    boxListCount Q (evalList G h).1 h < boxQuota Q (evalList G h).1 →
    (boxAvailable Q h (historyPredictionList G h) (evalList G h).1).Nonempty →
    word.1 = (evalList G h).1

theorem available_not_forbidden (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) {w : BoxWord Q}
    (hw : w ∈ boxAvailable Q h (historyPredictionList G h) i) :
    w ∉ listOutputs G h ∧ ∀ j, w ∉ boxForbidden Q G h j := by
  have hn := ((mem_boxAvailable Q h _ i w).mp hw).2.2
  have ho : w ∉ listOutputs G h := by
    rw [← historyPredictionList_toFinset G h]
    simpa using hn
  exact ⟨ho, fun j hj => ho (boxForbidden_subset_outputs Q G h j hj)⟩

noncomputable def boxInputStep (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) : BoxInputStep Q G h := by
  by_cases hc : BoxCleanup h.length
  · let i := leastIncompleteBox Q h
    let hex := boxAllowedInput_nonempty Q G h i (leastIncompleteBox_room Q h)
    let w := hex.choose
    have hw := (mem_boxAllowedInput Q G h i w).mp hex.choose_spec
    exact {
      word := w
      fresh := hw.2.1
      forbidden := by
        intro j hj
        have hj' := boxForbidden_layer Q G h j hj
        have hji : j = i := hj'.symm.trans hw.1
        exact hw.2.2 (hji ▸ hj)
      room := by rw [hw.1]; exact leastIncompleteBox_room Q h
      cleanup := fun _ => hw.1
      ordinary := fun hn => False.elim (hn hc)
      mirror := fun hn => False.elim (hn hc) }
  · let i := (evalList G h).1
    by_cases hm : boxListCount Q i h < boxQuota Q i ∧
        (boxAvailable Q h (historyPredictionList G h) i).Nonempty
    · let w := hm.2.choose
      have hw := (mem_boxAvailable Q h _ i w).mp hm.2.choose_spec
      have ho := available_not_forbidden Q G h i hm.2.choose_spec
      exact {
        word := w
        fresh := hw.2.1
        forbidden := ho.2
        room := by rw [hw.1]; exact hm.1
        cleanup := fun hh => False.elim (hc hh)
        ordinary := fun _ => ho.1
        mirror := fun _ _ _ => hw.1 }
    · let j := untouchedBox Q h (historyPredictionList G h)
      let hex := untouchedBox_available Q h (historyPredictionList G h)
      let w := hex.choose
      have hw := (mem_boxAvailable Q h _ j w).mp hex.choose_spec
      have ho := available_not_forbidden Q G h j hex.choose_spec
      have hzero : boxListCount Q j h = 0 := by
        unfold boxListCount
        have he : h.filter (fun w => w.1 = j) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          simp only [Bool.not_eq_true, decide_eq_false_iff_not]
          intro heq
          exact (untouchedBox_avoids Q h (historyPredictionList G h) a heq).1 ha
        rw [he]
        rfl
      exact {
        word := w
        fresh := hw.2.1
        forbidden := ho.2
        room := by rw [hw.1, hzero]; exact boxQuota_pos Q j
        cleanup := fun hh => False.elim (hc hh)
        ordinary := fun _ => ho.1
        mirror := fun _ hroom havail => False.elim (hm ⟨hroom, havail⟩) }

end GenLimit.HallucinationRates
