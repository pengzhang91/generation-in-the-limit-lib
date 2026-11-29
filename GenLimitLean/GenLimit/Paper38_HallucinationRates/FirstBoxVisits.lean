import GenLimit.Paper38_HallucinationRates.BoxLanguages
import GenLimit.Paper38_HallucinationRates.ObservedOutputs
import GenLimit.Paper38_HallucinationRates.BoxPolicy

/-! # Cleanup on the first prediction in a new finite box

An injective output stream must visit infinitely many finite boxes.
Scheduling one cleanup after each first visit gives infinitely many
cleanup opportunities, with at most one interruption charged to any box.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic
open scoped Classical

def FirstBoxVisit (Q : BoxBudget) (z : Stream (BoxWord Q)) (t : ℕ) : Prop :=
  ∀ s, s < t → (z s).1 ≠ (z t).1

def NewOutputBox (Q : BoxBudget) (G : FreshGenerator (BoxWord Q)) (h : List (BoxWord Q)) : Prop :=
  ∀ w ∈ (historyPredictionList G h).dropLast, w.1 ≠ (evalList G h).1

theorem firstBoxVisits_same_box (Q : BoxBudget) (z : Stream (BoxWord Q))
    {s t : ℕ} (hs : FirstBoxVisit Q z s) (ht : FirstBoxVisit Q z t)
    (heq : (z s).1 = (z t).1) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (ht s h heq)
  · exact h
  · exact False.elim (hs t h heq.symm)

theorem exists_firstBoxVisit (Q : BoxBudget) (z : Stream (BoxWord Q)) (t : ℕ) :
    ∃ s, FirstBoxVisit Q z s ∧ (z s).1 = (z t).1 := by
  let hex : ∃ s, (z s).1 = (z t).1 := ⟨t, rfl⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro s hs heq
  exact Nat.find_min hex hs (heq.trans (Nat.find_spec hex))

theorem firstBoxVisits_infinite (Q : BoxBudget) (z : Stream (BoxWord Q))
    (hz : Function.Injective z) : {t | FirstBoxVisit Q z t}.Infinite := by
  intro hfin
  let S := hfin.toFinset.image (fun t => (z t).1)
  let F := S.biUnion (box Q)
  have hsub : Set.range z ⊆ (F : Set (BoxWord Q)) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, hst⟩ := exists_firstBoxVisit Q z t
    apply Finset.mem_biUnion.mpr
    refine ⟨(z s).1, Finset.mem_image.mpr ⟨s, hfin.mem_toFinset.mpr hs, rfl⟩, ?_⟩
    exact (mem_box Q _ _).mpr hst.symm
  exact Set.infinite_range_of_injective hz (F.finite_toSet.subset hsub)

theorem firstBoxVisits_count_le_one (Q : BoxBudget) (z : Stream (BoxWord Q)) (i n : ℕ) :
    ((Finset.range n).filter (fun t => FirstBoxVisit Q z t ∧ (z t).1 = i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro s hs t ht
  obtain ⟨_, hs, hsi⟩ := Finset.mem_filter.mp hs
  obtain ⟨_, ht, hti⟩ := Finset.mem_filter.mp ht
  exact firstBoxVisits_same_box Q z hs ht (hsi.trans hti.symm)

theorem newOutputBox_ofFn (Q : BoxBudget) (G : FreshGenerator (BoxWord Q))
    (x : Stream (BoxWord Q)) (t : ℕ) :
    NewOutputBox Q G (List.ofFn (fun i : Fin (t + 1) => x i)) ↔
      FirstBoxVisit Q (prediction G x) t := by
  have hl : evalList G (List.ofFn (fun i : Fin (t + 1) => x i)) = prediction G x t :=
    evalList_ofFn G (fun i : Fin (t + 1) => x i)
  unfold NewOutputBox
  rw [historyPredictionList_stream, hl, List.ofFn_succ']
  simp only [List.concat_eq_append, List.dropLast_concat, Fin.coe_castSucc]
  constructor
  · intro h s hs
    exact h _ (List.mem_ofFn.mpr ⟨⟨s, hs⟩, rfl⟩)
  · intro h w hw
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hw
    exact h s s.isLt

end GenLimit.HallucinationRates
