import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-! # The first bounded number of predictions satisfying a predicate -/

namespace GenLimit.Support.FirstPredictions

variable {α : Type*} [DecidableEq α]

def first (p : ℕ) (test : α → Prop) [DecidablePred test] (z : List α) : Finset α :=
  ((z.filter test).take p).toFinset

theorem card_le (p : ℕ) (test : α → Prop) [DecidablePred test] (z : List α) :
    (first p test z).card ≤ p :=
  (List.toFinset_card_le _).trans (by simp only [List.length_take]; exact Nat.min_le_left _ _)

theorem mem_list (p : ℕ) (test : α → Prop) [DecidablePred test] (z : List α)
    {w : α} (hw : w ∈ first p test z) : w ∈ z :=
  (List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hw))).1

theorem mem_pred (p : ℕ) (test : α → Prop) [DecidablePred test] (z : List α)
    {w : α} (hw : w ∈ first p test z) : test w :=
  of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hw))).2

theorem take_subset_of_prefix {h z : List α} (hz : h <+: z) (p : ℕ) :
    (h.take p).toFinset ⊆ (z.take p).toFinset := by
  obtain ⟨tail, rfl⟩ := hz
  rw [List.take_append]
  intro w hw
  exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hw))

theorem mono (p : ℕ) (test : α → Prop) [DecidablePred test] {h z : List α} (hz : h <+: z) :
    first p test h ⊆ first p test z := by
  unfold first
  exact take_subset_of_prefix (hz.filter (fun w => decide (test w))) p

theorem append_subset (p : ℕ) (test : α → Prop) [DecidablePred test] (z : List α) (a : α) :
    first p test (z ++ [a]) ⊆ insert a (first p test z) := by
  intro w hw
  change w ∈ (((z ++ [a]).filter test).take p).toFinset at hw
  rw [List.filter_append, List.take_append, List.mem_toFinset, List.mem_append] at hw
  rcases hw with hw | hw
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hw)
  · have hm := (List.mem_filter.mp (List.mem_of_mem_take hw)).1
    exact Finset.mem_insert.mpr (Or.inl (by simpa using hm))

theorem card_eq_min (p : ℕ) (test : α → Prop) [DecidablePred test] (z : List α) (hz : z.Nodup) :
    (first p test z).card = min p (z.filter test).length := by
  rw [first, List.toFinset_card_of_nodup ((hz.filter _).take (i := p)), List.length_take]

end GenLimit.Support.FirstPredictions
