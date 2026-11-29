import GenLimit.Paper38_HallucinationRates.Blocks
import GenLimit.Support.HistoryChain
import Mathlib.Data.List.OfFn

/-! # Finite-history bookkeeping for the adaptive block adversary -/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.Support
open scoped Classical

def evalList {α : Type*} (G : FreshGenerator α) (h : List α) : α :=
  G.run h.length h.get

def listPrediction {α : Type*} (G : FreshGenerator α) (h : List α) (n : ℕ) : α :=
  evalList G (h.take (n + 1))

noncomputable def listOutputs {α : Type*} (G : FreshGenerator α) (h : List α) : Finset α :=
  (Finset.range h.length).image (listPrediction G h)

theorem listOutputs_card_le {α : Type*} (G : FreshGenerator α) (h : List α) :
    (listOutputs G h).card ≤ h.length :=
  (Finset.card_image_le).trans (by simp)

theorem evalList_fresh {α : Type*} (G : FreshGenerator α) (h : List α) :
    evalList G h ∉ h := by
  have hf := G.fresh h.length h.get
  simpa only [Generic.sequenceSample_list_get, List.mem_toFinset] using hf

theorem take_eq_of_prefix {α : Type*} {h h' : List α} (hp : h <+: h')
    {n : ℕ} (hn : n ≤ h.length) : h.take n = h'.take n := by
  obtain ⟨tail, rfl⟩ := hp
  exact (List.take_append_of_le_length hn).symm

theorem listPrediction_of_prefix {α : Type*} (G : FreshGenerator α)
    {h h' : List α} (hp : h <+: h') {n : ℕ} (hn : n < h.length) :
    listPrediction G h n = listPrediction G h' n := by
  unfold listPrediction
  rw [take_eq_of_prefix hp (by omega : n + 1 ≤ h.length)]

theorem listPrediction_mem_outputs {α : Type*} (G : FreshGenerator α)
    (h : List α) {n : ℕ} (hn : n < h.length) :
    listPrediction G h n ∈ listOutputs G h :=
  Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩

theorem listOutputs_mono {α : Type*} (G : FreshGenerator α)
    {h h' : List α} (hp : h <+: h') : listOutputs G h ⊆ listOutputs G h' := by
  intro w hw
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
  have hn' := Finset.mem_range.mp hn
  rw [listPrediction_of_prefix G hp hn']
  exact listPrediction_mem_outputs G h' (lt_of_lt_of_le hn' hp.length_le)

theorem listPrediction_last {α : Type*} (G : FreshGenerator α) (h : List α)
    {n : ℕ} (hn : n + 1 = h.length) : listPrediction G h n = evalList G h := by
  simp [listPrediction, hn]

theorem evalList_ofFn {α : Type*} (G : FreshGenerator α) {n : ℕ} (xs : Fin n → α) :
    evalList G (List.ofFn xs) = G.run n xs := by
  unfold evalList
  congr 1
  · exact List.length_ofFn
  · apply Function.hfunext
    · simp
    · intro a b hab
      have hv : a.val = b.val := (Fin.heq_ext_iff (by simp)).mp hab
      simp only [List.get_ofFn]
      congr 1
      exact Fin.ext hv

theorem chain_prediction_eq {α : Type*} (G : FreshGenerator α) (c : HistoryChain α)
    (s n : ℕ) (hn : n < (c.history s).length) :
    prediction G c.stream n = listPrediction G (c.history s) n := by
  have hl : List.ofFn (fun i : Fin (n + 1) => c.stream i) =
      (c.history s).take (n + 1) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left (by omega : n + 1 ≤ (c.history s).length)]
    · intro i hi hi'
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, List.getElem_take]
      exact c.stream_eq_get s i (by omega)
  rw [listPrediction, ← hl, evalList_ofFn]
  rfl

end GenLimit.HallucinationRates
