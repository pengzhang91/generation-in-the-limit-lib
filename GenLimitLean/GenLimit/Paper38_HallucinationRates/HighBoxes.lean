import GenLimit.Paper38_HallucinationRates.BoxCounting
import GenLimit.Paper38_HallucinationRates.BoxForbidden

/-! # High-priority words and their forbidden prefixes

In a box of size `2q`, designate `2p` high words. The zero-breadth adversary
will include exactly `p` of them and every low word in its target. Such a
target belongs to the same finite-box class used for the rate hierarchy.
-/

namespace GenLimit.HallucinationRates

open scoped Classical

noncomputable section

def IsHighBoxWord (Q : BoxBudget) (w : BoxWord Q) : Prop := w.2.val < 2 * Q.errors w.1

def highBox (Q : BoxBudget) (i : ℕ) : Finset (BoxWord Q) :=
  (box Q i).filter (IsHighBoxWord Q)

def lowBox (Q : BoxBudget) (i : ℕ) : Finset (BoxWord Q) :=
  (box Q i).filter (fun w => ¬IsHighBoxWord Q w)

@[simp] theorem mem_highBox (Q : BoxBudget) (i : ℕ) (w : BoxWord Q) :
    w ∈ highBox Q i ↔ w.1 = i ∧ IsHighBoxWord Q w := by simp [highBox]

@[simp] theorem mem_lowBox (Q : BoxBudget) (i : ℕ) (w : BoxWord Q) :
    w ∈ lowBox Q i ↔ w.1 = i ∧ ¬IsHighBoxWord Q w := by simp [lowBox]

theorem highBox_card (Q : BoxBudget) (i : ℕ) : (highBox Q i).card = 2 * Q.errors i := by
  let f : Fin (2 * Q.errors i) → BoxWord Q := fun k =>
    ⟨i, ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_left 2 (Q.errors_le i))⟩⟩
  have heq : highBox Q i = Finset.univ.image f := by
    ext w
    constructor
    · intro hw
      obtain ⟨hi, hh⟩ := (mem_highBox Q i w).mp hw
      rcases w with ⟨j, k⟩
      dsimp at hi
      subst j
      exact Finset.mem_image.mpr ⟨⟨k.val, hh⟩, Finset.mem_univ _, rfl⟩
    · intro hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      exact (mem_highBox Q i _).mpr ⟨rfl, k.isLt⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Fin.ext
    exact congrArg (fun w : BoxWord Q => w.2.val) hab

theorem highBox_disjoint_lowBox (Q : BoxBudget) (i : ℕ) :
    Disjoint (highBox Q i) (lowBox Q i) := by
  apply Finset.disjoint_left.mpr
  intro w hh hl
  exact (mem_lowBox Q i w).mp hl |>.2 ((mem_highBox Q i w).mp hh).2

theorem highBox_union_lowBox (Q : BoxBudget) (i : ℕ) : highBox Q i ∪ lowBox Q i = box Q i := by
  exact Finset.filter_union_filter_neg_eq _ _

theorem lowBox_card (Q : BoxBudget) (i : ℕ) : (lowBox Q i).card = 2 * (Q.halfSize i - Q.errors i) := by
  have h := Finset.card_union_of_disjoint (highBox_disjoint_lowBox Q i)
  rw [highBox_union_lowBox, card_box, highBox_card] at h
  have := Q.errors_le i
  omega

def highSeen (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) : Finset (BoxWord Q) :=
  (highBox Q i).filter (· ∈ h)

def lowSeen (Q : BoxBudget) (i : ℕ) (h : List (BoxWord Q)) : Finset (BoxWord Q) :=
  (lowBox Q i).filter (· ∈ h)

def highForbidden (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : Finset (BoxWord Q) :=
  (((historyPredictionList G h).filter (fun w => w ∈ highBox Q i)).take (Q.errors i)).toFinset

theorem highForbidden_card_le (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : (highForbidden Q G h i).card ≤ Q.errors i :=
  (List.toFinset_card_le _).trans (by simp only [List.length_take]; exact Nat.min_le_left _ _)

theorem highForbidden_subset (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : highForbidden Q G h i ⊆ highBox Q i := by
  intro w hw
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hw))).2

theorem highForbidden_subset_outputs (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : highForbidden Q G h i ⊆ listOutputs G h := by
  intro w hw
  rw [← historyPredictionList_toFinset G h]
  exact List.mem_toFinset.mpr (List.mem_filter.mp
    (List.mem_of_mem_take (List.mem_toFinset.mp hw))).1

theorem highForbidden_mono (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    {h h' : List (BoxWord Q)} (hp : h <+: h') (i : ℕ) :
    highForbidden Q G h i ⊆ highForbidden Q G h' i :=
  take_subset_of_prefix ((historyPredictionList_prefix G hp).filter
    (fun w : BoxWord Q => w ∈ highBox Q i)) (Q.errors i)

theorem highForbidden_append_subset (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (a : BoxWord Q) (i : ℕ) :
    highForbidden Q G (h ++ [a]) i ⊆ insert (evalList G (h ++ [a])) (highForbidden Q G h i) := by
  intro w hw
  change w ∈ (((historyPredictionList G (h ++ [a])).filter (fun w => w ∈ highBox Q i)).take (Q.errors i)).toFinset at hw
  rw [historyPredictionList_append, List.filter_append, List.take_append, List.mem_toFinset, List.mem_append] at hw
  rcases hw with hw | hw
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hw)
  · have hm := (List.mem_filter.mp (List.mem_of_mem_take hw)).1
    have heq : w = evalList G (h ++ [a]) := by simpa using hm
    exact Finset.mem_insert.mpr (Or.inl heq)

theorem highAllowed_nonempty (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) (hi : (highSeen Q i h).card < Q.errors i) :
    (highBox Q i \ (highSeen Q i h ∪ highForbidden Q G h i)).Nonempty := by
  apply Finset.sdiff_nonempty_of_card_lt_card
  have hc := Finset.card_union_le (highSeen Q i h) (highForbidden Q G h i)
  have hf := highForbidden_card_le Q G h i
  rw [highBox_card]
  omega

end

end GenLimit.HallucinationRates
