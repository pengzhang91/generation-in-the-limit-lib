import GenLimit.Paper38_HallucinationRates.FiniteHistories
import GenLimit.Paper38_HallucinationRates.NonrepeatingGenerator

/-! # Ordered lists of an arbitrary generator's past predictions -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic
open scoped Classical

def historyPredictionList {α : Type*} (G : FreshGenerator α) (h : List α) : List α :=
  List.ofFn (fun i : Fin h.length => listPrediction G h i)

@[simp] theorem historyPredictionList_length {α : Type*} (G : FreshGenerator α) (h : List α) :
    (historyPredictionList G h).length = h.length := List.length_ofFn

theorem historyPredictionList_toFinset {α : Type*} [DecidableEq α] (G : FreshGenerator α) (h : List α) :
    (historyPredictionList G h).toFinset = listOutputs G h := by
  ext w
  simp only [List.mem_toFinset, historyPredictionList, List.mem_ofFn, listOutputs, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, i.isLt, hi⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨⟨i, hi⟩, heq⟩

theorem historyPredictionList_append {α : Type*} (G : FreshGenerator α) (h : List α) (w : α) :
    historyPredictionList G (h ++ [w]) = historyPredictionList G h ++ [evalList G (h ++ [w])] := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [historyPredictionList, List.getElem_ofFn]
    by_cases hih : i < h.length
    · rw [List.getElem_append_left (by simpa using hih)]
      simp only [List.getElem_ofFn]
      exact (listPrediction_of_prefix G (List.prefix_append h [w]) hih).symm
    · have hiLen : i < h.length + 1 := by simpa using hi
      have heq : i = h.length := by omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
      exact listPrediction_last G _ (by simp)

theorem historyPredictionList_prefix {α : Type*} (G : FreshGenerator α) {h h' : List α} (hp : h <+: h') :
    historyPredictionList G h <+: historyPredictionList G h' := by
  obtain ⟨tail, rfl⟩ := hp
  induction tail using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton tail w ih =>
    rw [← List.append_assoc, historyPredictionList_append]
    exact ih.trans (List.prefix_append _ _)

theorem historyPredictionList_stream {α : Type*} (G : FreshGenerator α) (x : Stream α) (n : ℕ) :
    historyPredictionList G (List.ofFn (fun i : Fin n => x i)) =
      List.ofFn (fun i : Fin n => prediction G x i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hin : i < n := by simpa using hi'
    simp only [historyPredictionList, List.getElem_ofFn]
    exact (prediction_eq_listPrediction G x n i hin).symm

theorem historyPredictionList_nodup_stream {α : Type*} (G : FreshGenerator α) (hG : NoOutputRepetitions G)
    (x : Stream α) (hx : Function.Injective x) (n : ℕ) :
    (historyPredictionList G (List.ofFn (fun i : Fin n => x i))).Nodup := by
  rw [historyPredictionList_stream]
  exact List.nodup_ofFn.mpr ((hG x hx).comp Fin.val_injective)

end GenLimit.HallucinationRates
