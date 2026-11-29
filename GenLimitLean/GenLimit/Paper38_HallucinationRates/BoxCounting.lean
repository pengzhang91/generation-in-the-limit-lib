import GenLimit.Paper38_HallucinationRates.BoxPolicyInvariant
import GenLimit.Paper38_HallucinationRates.PolicyOutputs

/-! # Counting distinct generated words by finite box -/

namespace GenLimit.HallucinationRates

open scoped Classical BigOperators

theorem boxSeen_eq_filter (Q : BoxBudget) (i : ℕ) (z : List (BoxWord Q)) :
    boxSeen Q i z = z.toFinset.filter (fun w => w.1 = i) := by
  ext w
  simp

theorem boxSeen_card_eq (Q : BoxBudget) (i : ℕ) (z : List (BoxWord Q)) (hz : z.Nodup) :
    (boxSeen Q i z).card = boxListCount Q i z :=
  List.toFinset_card_of_nodup (hz.filter _)

theorem boxListCount_le_size (Q : BoxBudget) (i : ℕ) (z : List (BoxWord Q)) (hz : z.Nodup) :
    boxListCount Q i z ≤ 2 * Q.halfSize i := by
  rw [← boxSeen_card_eq Q i z hz, ← card_box]
  apply Finset.card_le_card
  intro w hw
  exact (mem_box Q i w).mpr ((mem_boxSeen Q i z w).mp hw).2

theorem sum_boxListCount (Q : BoxBudget) (z : List (BoxWord Q)) (hz : z.Nodup) :
    ∑ i ∈ z.toFinset.image Sigma.fst, boxListCount Q i z = z.length := by
  simp_rw [← boxSeen_card_eq Q _ z hz, boxSeen_eq_filter]
  exact (Finset.card_eq_sum_card_image Sigma.fst z.toFinset).symm.trans
    (List.toFinset_card_of_nodup hz)

theorem sum_boxListCount_filter (Q : BoxBudget) (z : List (BoxWord Q)) (hz : z.Nodup)
    (p : BoxWord Q → Prop) [DecidablePred p] :
    ∑ i ∈ z.toFinset.image Sigma.fst, boxListCount Q i (z.filter (fun w => p w)) =
      (z.filter (fun w => p w)).length := by
  simp_rw [← boxSeen_card_eq Q _ _ (hz.filter _), boxSeen_eq_filter]
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (z.filter (fun w => p w)).toFinset) (t := z.toFinset.image Sigma.fst)
    (f := Sigma.fst) (by
      intro w hw
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_toFinset.mp hw)).1))
  exact h.symm.trans (List.toFinset_card_of_nodup (hz.filter _))

theorem boxListCount_filter_le (Q : BoxBudget) (i : ℕ) (z : List (BoxWord Q)) (hz : z.Nodup)
    (p : BoxWord Q → Prop) [DecidablePred p] :
    boxListCount Q i (z.filter (fun w => p w)) ≤ boxListCount Q i z := by
  rw [← boxSeen_card_eq Q i _ (hz.filter _), ← boxSeen_card_eq Q i z hz]
  apply Finset.card_le_card
  intro w hw
  have h := (mem_boxSeen Q i _ w).mp hw
  exact (mem_boxSeen Q i z w).mpr ⟨(List.mem_filter.mp h.1).1, h.2⟩

theorem boxListCount_wrong_le (Q : BoxBudget) {K : Set (BoxWord Q)} (hK : K ∈ boxClass Q)
    (z : List (BoxWord Q)) (hz : z.Nodup) (i : ℕ) :
    boxListCount Q i (z.filter (fun w => w ∉ K)) ≤ Q.errors i := by
  rw [← boxSeen_card_eq Q i _ (hz.filter _), ← boxClass_wrong_card Q hK i]
  apply Finset.card_le_card
  intro w hw
  have h := (mem_boxSeen Q i _ w).mp hw
  have hp := List.mem_filter.mp h.1
  exact Finset.mem_filter.mpr ⟨(mem_box Q i w).mpr h.2, of_decide_eq_true hp.2⟩

end GenLimit.HallucinationRates
