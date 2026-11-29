import GenLimit.Paper38_HallucinationRates.BoxLanguages
import GenLimit.Paper38_HallucinationRates.BreadthAdversary

/-! # A nonrepeating policy that exhausts an untouched finite box -/

namespace GenLimit.HallucinationRates

open GenLimit.Support
open scoped Classical

def boxListCount (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) : ℕ :=
  (h.filter (fun w => w.1 = i)).length

def boxSeen (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) : Finset (BoxWord Q) :=
  (h.filter (fun w => w.1 = i)).toFinset

@[simp] theorem mem_boxSeen (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) (w : BoxWord Q) :
    w ∈ boxSeen Q i h ↔ w ∈ h ∧ w.1 = i := by simp [boxSeen]

theorem boxSeen_card_le (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) :
    (boxSeen Q i h).card ≤ boxListCount Q i h := List.toFinset_card_le _

@[simp] theorem boxListCount_append (Q : BoxBudget) (i : ℕ) (h z : List (BoxWord Q)) :
    boxListCount Q i (h ++ z) = boxListCount Q i h + boxListCount Q i z := by
  simp [boxListCount]

@[simp] theorem boxListCount_singleton (Q : BoxBudget) (i : ℕ) (w : BoxWord Q) :
    boxListCount Q i [w] = if w.1 = i then 1 else 0 := by
  by_cases hw : w.1 = i <;> simp [boxListCount, hw]

def boxAvailable (Q : BoxBudget) (h z : List (BoxWord Q)) (i : ℕ) : Finset (BoxWord Q) :=
  box Q i \ (boxSeen Q i h ∪ boxSeen Q i z)

@[simp] theorem mem_boxAvailable (Q : BoxBudget) (h z : List (BoxWord Q)) (i : ℕ) (w : BoxWord Q) :
    w ∈ boxAvailable Q h z i ↔ w.1 = i ∧ w ∉ h ∧ w ∉ z := by
  simp only [boxAvailable, Finset.mem_sdiff, mem_box, Finset.mem_union, mem_boxSeen]
  tauto

theorem boxAvailable_empty_bound (Q : BoxBudget) (h z : List (BoxWord Q)) (i : ℕ)
    (he : boxAvailable Q h z i = ∅) : 2 * Q.halfSize i ≤ boxListCount Q i h + boxListCount Q i z := by
  have hs : box Q i ⊆ boxSeen Q i h ∪ boxSeen Q i z := Finset.sdiff_eq_empty_iff_subset.mp he
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [card_box] at hc
  exact hc.trans (Nat.add_le_add (boxSeen_card_le Q i h) (boxSeen_card_le Q i z))

def touchedBoxes (Q : BoxBudget) (h z : List (BoxWord Q)) : Finset ℕ :=
  (h ++ z).toFinset.image Sigma.fst

noncomputable def untouchedBox (Q : BoxBudget) (h z : List (BoxWord Q)) : ℕ :=
  leastFreshFromInfinite Set.univ Set.infinite_univ (touchedBoxes Q h z)

theorem untouchedBox_not_mem (Q : BoxBudget) (h z : List (BoxWord Q)) :
    untouchedBox Q h z ∉ touchedBoxes Q h z := leastFreshFromInfinite_not_mem _ _ _

theorem untouchedBox_bound (Q : BoxBudget) (h z : List (BoxWord Q)) :
    untouchedBox Q h z ≤ h.length + z.length := by
  calc
    _ ≤ (touchedBoxes Q h z).card := leastFresh_nat_le_card _
    _ ≤ (h ++ z).toFinset.card := Finset.card_image_le
    _ ≤ (h ++ z).length := List.toFinset_card_le _
    _ = _ := List.length_append

theorem untouchedBox_avoids (Q : BoxBudget) (h z : List (BoxWord Q))
    (w : BoxWord Q) (hw : w.1 = untouchedBox Q h z) : w ∉ h ∧ w ∉ z := by
  have hn := untouchedBox_not_mem Q h z
  have hnot : w ∉ h ++ z := by
    intro hm
    exact hn (Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hm, hw⟩)
  exact ⟨fun hh => hnot (List.mem_append_left _ hh), fun hz => hnot (List.mem_append_right _ hz)⟩

theorem untouchedBox_available (Q : BoxBudget) (h z : List (BoxWord Q)) :
    (boxAvailable Q h z (untouchedBox Q h z)).Nonempty := by
  let w : BoxWord Q := ⟨untouchedBox Q h z, ⟨0, Nat.mul_pos (by omega) (Q.positive _)⟩⟩
  exact ⟨w, (mem_boxAvailable Q h z _ w).mpr ⟨rfl, untouchedBox_avoids Q h z w rfl⟩⟩

def lastBox (Q : BoxBudget) (z : List (BoxWord Q)) : Option ℕ := z.getLast?.map Sigma.fst

@[simp] theorem lastBox_append (Q : BoxBudget) (z : List (BoxWord Q)) (w : BoxWord Q) :
    lastBox Q (z ++ [w]) = some w.1 := by simp [lastBox]

noncomputable def boxToUse (Q : BoxBudget) (h z : List (BoxWord Q)) : ℕ :=
  match lastBox Q z with
  | none => untouchedBox Q h z
  | some i => if (boxAvailable Q h z i).Nonempty then i else untouchedBox Q h z

theorem boxToUse_available (Q : BoxBudget) (h z : List (BoxWord Q)) :
    (boxAvailable Q h z (boxToUse Q h z)).Nonempty := by
  unfold boxToUse
  split
  · exact untouchedBox_available Q h z
  · split_ifs with hi
    · exact hi
    · exact untouchedBox_available Q h z

noncomputable def boxPolicy (Q : BoxBudget) : NonrepeatingPolicy (BoxWord Q) where
  choose := fun h z => (boxToUse_available Q h z).choose
  fresh := fun h z => ((mem_boxAvailable Q h z _ _).mp (boxToUse_available Q h z).choose_spec).2

theorem boxPolicy_layer (Q : BoxBudget) (h z : List (BoxWord Q)) :
    ((boxPolicy Q).choose h z).1 = boxToUse Q h z :=
  ((mem_boxAvailable Q h z _ _).mp (boxToUse_available Q h z).choose_spec).1

theorem boxToUse_cases (Q : BoxBudget) (h z : List (BoxWord Q)) :
    (lastBox Q z = some (boxToUse Q h z) ∧ (boxAvailable Q h z (boxToUse Q h z)).Nonempty) ∨
      (boxToUse Q h z = untouchedBox Q h z ∧
        ∀ i, lastBox Q z = some i → boxAvailable Q h z i = ∅) := by
  cases heq : lastBox Q z with
  | none =>
    right
    refine ⟨by simp [boxToUse, heq], ?_⟩
    intro i hi
    contradiction
  | some j =>
    by_cases ha : (boxAvailable Q h z j).Nonempty
    · left
      simpa only [boxToUse, heq, if_pos ha] using (show some j = some j ∧
        (boxAvailable Q h z j).Nonempty from ⟨rfl, ha⟩)
    · right
      refine ⟨by simp [boxToUse, heq, ha], ?_⟩
      intro i hi
      have hi' := Option.some.inj hi
      subst i
      exact Finset.not_nonempty_iff_eq_empty.mp ha

end GenLimit.HallucinationRates
