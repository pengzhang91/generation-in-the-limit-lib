import GenLimit.Paper38_HallucinationRates.InterleavedBaseCounting
import GenLimit.Paper38_HallucinationRates.InterleavedCounts

/-! # First visits to finite base boxes on an interleaved output stream -/

namespace GenLimit.HallucinationRates.JointAdversary

open GenLimit.Support
open scoped Classical

noncomputable def baseVisited (Q : BoxBudget) (z : ℕ → Word Q) (n : ℕ) : Finset ℕ :=
  (leftHistory (List.ofFn (fun t : Fin n => z t))).toFinset.image Sigma.fst

def FirstBaseVisit (Q : BoxBudget) (z : ℕ → Word Q) (t : ℕ) : Prop :=
  ∃ a, z t = Sum.inl a ∧ a.1 ∉ baseVisited Q z t

theorem mem_baseVisited (Q : BoxBudget) (z : ℕ → Word Q) (i n : ℕ) :
    i ∈ baseVisited Q z n ↔ ∃ t < n, InBaseBox Q i (z t) := by
  constructor
  · rintro hi
    obtain ⟨a, ha, hi⟩ := Finset.mem_image.mp hi
    have hm := (mem_leftHistory _ a).mp (List.mem_toFinset.mp ha)
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp hm
    exact ⟨t, t.isLt, a, ht, hi⟩
  · rintro ⟨t, ht, a, ha, hi⟩
    exact Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr
      ((mem_leftHistory _ a).mpr (List.mem_ofFn.mpr ⟨⟨t, ht⟩, ha⟩)), hi⟩

theorem baseVisited_succ_inl (Q : BoxBudget) (z : ℕ → Word Q) (n : ℕ)
    (a : BoxWord Q) (ha : z n = Sum.inl a) :
    baseVisited Q z (n + 1) = insert a.1 (baseVisited Q z n) := by
  simp only [baseVisited, List.ofFn_succ', List.concat_eq_append, Fin.coe_castSucc,
    Fin.val_last, ha, leftHistory_append, leftHistory_singleton_inl,
    List.toFinset_append, Finset.image_union]
  simp

theorem baseVisited_succ_inr (Q : BoxBudget) (z : ℕ → Word Q) (n : ℕ)
    (b : BlockWord) (hb : z n = Sum.inr b) : baseVisited Q z (n + 1) = baseVisited Q z n := by
  simp only [baseVisited, List.ofFn_succ', List.concat_eq_append, Fin.coe_castSucc,
    Fin.val_last, hb, leftHistory_append, leftHistory_singleton_inr, List.append_nil]

theorem baseVisited_card_eq_count (Q : BoxBudget) (z : ℕ → Word Q) (n : ℕ) :
    (baseVisited Q z n).card = Nat.count (FirstBaseVisit Q z) n := by
  induction n with
  | zero => simp [baseVisited]
  | succ n ih =>
    rw [Nat.count_succ]
    cases he : z n with
    | inl a =>
      rw [baseVisited_succ_inl Q z n a he]
      have hf : FirstBaseVisit Q z n ↔ a.1 ∉ baseVisited Q z n := by
        simp [FirstBaseVisit, he]
      by_cases ha : a.1 ∈ baseVisited Q z n
      · rw [Finset.card_insert_of_mem ha, if_neg (fun h => (hf.mp h) ha), ih, Nat.add_zero]
      · rw [Finset.card_insert_of_notMem ha, if_pos (hf.mpr ha), ih]
    | inr b =>
      rw [baseVisited_succ_inr Q z n b he, if_neg (by simp [FirstBaseVisit, he]), ih, Nat.add_zero]

theorem state_visited_eq (Q : BoxBudget) (G : FreshGenerator (Word Q))
    (R : BaseRule Q G) (n : ℕ) :
    (leftHistory (state Q G R n).processed).toFinset.image Sigma.fst =
      baseVisited Q (prediction G (stream Q G R)) n := by
  rw [state_processed]
  rfl

theorem exists_firstBaseVisit (Q : BoxBudget) (z : ℕ → Word Q) (i t : ℕ)
    (ht : InBaseBox Q i (z t)) :
    ∃ s, FirstBaseVisit Q z s ∧ InBaseBox Q i (z s) := by
  let hex : ∃ s, InBaseBox Q i (z s) := ⟨t, ht⟩
  obtain ⟨a, ha, hi⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨a, ha, ?_⟩, a, ha, hi⟩
  intro hm
  rw [hi, mem_baseVisited] at hm
  obtain ⟨s, hs, hsi⟩ := hm
  exact Nat.find_min hex hs hsi

theorem firstBaseVisits_same_box (Q : BoxBudget) (z : ℕ → Word Q) (i s t : ℕ)
    (hs : FirstBaseVisit Q z s) (ht : FirstBaseVisit Q z t)
    (hsi : InBaseBox Q i (z s)) (hti : InBaseBox Q i (z t)) : s = t := by
  have hnot : ∀ u, FirstBaseVisit Q z u → InBaseBox Q i (z u) → i ∉ baseVisited Q z u := by
    rintro u ⟨a, ha, hn⟩ ⟨b, hb, hi⟩
    have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
    simpa only [hab, hi] using hn
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (hnot t ht hti ((mem_baseVisited Q z i t).mpr ⟨s, h, hsi⟩))
  · exact h
  · exact False.elim (hnot s hs hsi ((mem_baseVisited Q z i s).mpr ⟨t, h, hti⟩))

theorem firstBaseVisits_infinite (Q : BoxBudget) (z : ℕ → Word Q)
    (hz : Function.Injective z) (hleft : {t | (z t).isLeft}.Infinite) :
    {t | FirstBaseVisit Q z t}.Infinite := by
  intro hfin
  let I := hfin.toFinset.image (fun t => (z t).elim Sigma.fst (fun _ => 0))
  let F := (I.biUnion (box Q)).image (Sum.inl : BoxWord Q → Word Q)
  have hsub : z '' {t | (z t).isLeft} ⊆ (F : Set (Word Q)) := by
    rintro _ ⟨t, ht, rfl⟩
    cases he : z t with
    | inr b => simp [he] at ht
    | inl a =>
      obtain ⟨s, hs, b, hb, hi⟩ := exists_firstBaseVisit Q z a.1 t ⟨a, he, rfl⟩
      have hI : a.1 ∈ I := Finset.mem_image.mpr
        ⟨s, hfin.mem_toFinset.mpr hs, by simpa only [hb, Sum.elim_inl] using hi⟩
      exact Finset.mem_image.mpr ⟨a,
        Finset.mem_biUnion.mpr ⟨a.1, hI, (mem_box Q a.1 a).mpr rfl⟩, rfl⟩
  exact (hleft.image hz.injOn) (F.finite_toSet.subset hsub)

end GenLimit.HallucinationRates.JointAdversary
