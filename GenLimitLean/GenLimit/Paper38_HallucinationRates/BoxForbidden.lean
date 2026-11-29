import GenLimit.Paper38_HallucinationRates.BoxPolicy
import GenLimit.Paper38_HallucinationRates.ObservedOutputs

/-! # The first `p` predictions in each box are forbidden

These sets are computed from the complete past history before choosing the
next input. Their monotonicity prevents a later input from revealing any
word previously declared wrong.
-/

namespace GenLimit.HallucinationRates

open scoped Classical

def boxForbidden (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (h : List (BoxWord Q)) (i : ℕ) :
    Finset (BoxWord Q) :=
  (((historyPredictionList G h).filter (fun w => w.1 = i)).take (Q.errors i)).toFinset

theorem boxForbidden_card_le (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : (boxForbidden Q G h i).card ≤ Q.errors i :=
  (List.toFinset_card_le _).trans (by simp only [List.length_take]; exact Nat.min_le_left _ _)

theorem boxForbidden_layer (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) {w : BoxWord Q} (hw : w ∈ boxForbidden Q G h i) : w.1 = i := by
  have hm := List.mem_of_mem_take (List.mem_toFinset.mp hw)
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem boxForbidden_subset_outputs (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (i : ℕ) : boxForbidden Q G h i ⊆ listOutputs G h := by
  intro w hw
  rw [← historyPredictionList_toFinset G h]
  exact List.mem_toFinset.mpr (List.mem_filter.mp
    (List.mem_of_mem_take (List.mem_toFinset.mp hw))).1

theorem take_subset_of_prefix {α : Type*} [DecidableEq α] {h h' : List α} (hp : h <+: h') (n : ℕ) :
    (h.take n).toFinset ⊆ (h'.take n).toFinset := by
  obtain ⟨tail, rfl⟩ := hp
  rw [List.take_append]
  intro w hw
  exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hw))

theorem boxForbidden_mono (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    {h h' : List (BoxWord Q)} (hp : h <+: h') (i : ℕ) :
    boxForbidden Q G h i ⊆ boxForbidden Q G h' i :=
  take_subset_of_prefix ((historyPredictionList_prefix G hp).filter
    (fun w : BoxWord Q => w.1 = i)) (Q.errors i)

theorem boxForbidden_append_subset (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (h : List (BoxWord Q)) (a : BoxWord Q) (i : ℕ) :
    boxForbidden Q G (h ++ [a]) i ⊆ insert (evalList G (h ++ [a])) (boxForbidden Q G h i) := by
  intro w hw
  change w ∈ (((historyPredictionList G (h ++ [a])).filter (fun w => w.1 = i)).take (Q.errors i)).toFinset at hw
  rw [historyPredictionList_append, List.filter_append, List.take_append, List.mem_toFinset, List.mem_append] at hw
  rcases hw with hw | hw
  · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hw)
  · have hm := (List.mem_filter.mp (List.mem_of_mem_take hw)).1
    have heq : w = evalList G (h ++ [a]) := by simpa using hm
    exact Finset.mem_insert.mpr (Or.inl heq)

end GenLimit.HallucinationRates
