import GenLimit.Paper48_BeyondAdversarialGeneration.Definitions

/-!
# Beyond adversarial generation: removing repeated inputs

Bridge to Core's generation in the limit (presentations may repeat strings):
run an adversarial generator on the distinct strings of the history, in order
of first appearance. For an infinite target these form an enumeration without
repetition, whose prefixes are exactly the deduplicated histories.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration

universe u

variable {α : Type u}

/-- `s` is the first time its string appears in `x`. -/
def FirstOcc (x : Generic.Stream α) (s : ℕ) : Prop := ∀ j < s, x j ≠ x s

theorem exists_firstOcc (x : Generic.Stream α) (s : ℕ) : ∃ j ≤ s, FirstOcc x j ∧ x j = x s := by
  classical
  have hex : ∃ j, x j = x s := ⟨s, rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex rfl, fun i hi he => ?_, Nat.find_spec hex⟩
  exact Nat.find_min hex hi (he.trans (Nat.find_spec hex))

open Classical in
/-- The distinct strings of a history, in order of first appearance. -/
noncomputable def firstList (d : α) {t : ℕ} (xs : Fin t → α) : List α :=
  let y : Generic.Stream α := fun n => if h : n < t then xs ⟨n, h⟩ else d
  ((List.range t).filter fun s => decide (FirstOcc y s)).map y

/-- Run `G` on the deduplicated history. -/
noncomputable def dedupGen (G : Generic.Generator α) : Generic.Generator α := fun _ xs =>
  G (firstList (G 0 Fin.elim0) xs).length (firstList (G 0 Fin.elim0) xs).get

open Classical in
theorem firstList_stream (d : α) (x : Generic.Stream α) (t : ℕ) :
    firstList d (fun i : Fin t => x i) = ((List.range t).filter fun s => decide (FirstOcc x s)).map x := by
  unfold firstList
  simp only
  have hy : ∀ n < t, (if h : n < t then x n else d) = x n := fun n hn => by simp [hn]
  rw [List.filter_congr fun s hs => ?_]
  · exact List.map_congr_left fun s hs => hy s (List.mem_range.mp (List.mem_filter.mp hs).1)
  · have hs := List.mem_range.mp hs
    simp only [FirstOcc, decide_eq_decide]
    exact forall₂_congr fun j hj => by rw [hy j (by omega), hy s hs]

open Classical in
theorem filter_firstOcc_eq (x : Generic.Stream α) (t : ℕ) :
    ((List.range t).filter fun s => decide (FirstOcc x s)).map x =
      (List.range (Nat.count (FirstOcc x) t)).map fun k => x (Nat.nth (FirstOcc x) k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.filter_append, List.map_append, ih, Nat.count_succ]
    by_cases hP : FirstOcc x t
    · rw [if_pos hP, List.range_succ, List.map_append]
      simp [hP, Nat.nth_count hP]
    · rw [if_neg hP]
      simp [hP]

theorem apply_map_range (G : Generic.Generator α) (z : Generic.Stream α) (m : ℕ) (l : List α)
    (hl : l = (List.range m).map z) : G l.length l.get = Generic.output G z m := by
  have key : ∀ n (h : n = m) (f : Fin n → α), (∀ i : Fin n, f i = z i) →
      G n f = Generic.output G z m := by
    intro n h f hf
    subst h
    simp only [Generic.output]
    congr 1
    funext i
    exact hf i
  refine key l.length (by simp [hl]) l.get fun i => ?_
  have hi : i.1 < ((List.range m).map z).length := hl ▸ i.2
  simp only [List.get_eq_getElem]
  rw [List.getElem_of_eq hl i.2, List.getElem_map, List.getElem_range]

/-- Adversarial generation (with repetition) of a class of infinite languages
gives Core's generation in the limit, via `dedupGen`. -/
theorem dedupGen_isLimitGenerator {C : Generic.LanguageClass α} (hU : Generic.UUS C)
    {G : Generic.Generator α} (hG : AdversariallyGenerates .R G C) :
    Generic.IsLimitGenerator (dedupGen G) C := by
  classical
  intro L hL x hx
  set P := FirstOcc x with hPdef
  have hPinf : (setOf P).Infinite := by
    have hsub : Set.range x ⊆ x '' setOf P := by
      rintro _ ⟨s, rfl⟩
      obtain ⟨j, -, hj, he⟩ := exists_firstOcc x s
      exact ⟨j, hj, he⟩
    have hL' : (Set.range x).Infinite := by rw [hx]; exact hU L hL
    exact (hL'.mono hsub).of_image _
  let z : Generic.Stream α := fun k => x (Nat.nth P k)
  have hz : HallucinationRates.Enumeration z L := by
    refine ⟨fun a b hab => ?_, ?_⟩
    · have hPa := Nat.nth_mem_of_infinite hPinf a
      have hPb := Nat.nth_mem_of_infinite hPinf b
      rcases lt_trichotomy (Nat.nth P a) (Nat.nth P b) with h | h | h
      · exact absurd hab (hPb _ h)
      · exact Nat.nth_injective hPinf h
      · exact absurd hab.symm (hPa _ h)
    · apply Set.Subset.antisymm
      · rintro _ ⟨k, rfl⟩
        rw [← hx]
        exact Set.mem_range_self _
      · intro y hy
        rw [← hx] at hy
        obtain ⟨s, rfl⟩ := hy
        obtain ⟨j, -, hj, he⟩ := exists_firstOcc x s
        have : j ∈ Set.range (Nat.nth P) := by
          rw [Nat.range_nth_of_infinite hPinf]
          exact hj
        obtain ⟨k, hk⟩ := this
        exact ⟨k, by simp only [z, hk, he]⟩
  obtain ⟨T, hT⟩ := hG L hL z hz
  refine ⟨Nat.nth P T, fun t ht => ?_⟩
  have hm : T ≤ Nat.count P t := by
    have := Nat.count_monotone P ht
    rwa [Nat.count_nth_of_infinite hPinf] at this
  have hout : Generic.output (dedupGen G) x t = Generic.output G z (Nat.count P t) := by
    simp only [Generic.output, dedupGen]
    apply apply_map_range
    rw [firstList_stream, filter_firstOcc_eq]
  obtain ⟨h1, h2⟩ := hT _ hm
  refine ⟨hout ▸ h1, ?_⟩
  rw [hout, Generic.mem_sample_iff]
  rintro ⟨s, hs, hse⟩
  obtain ⟨j, hjs, hj, he⟩ := exists_firstOcc x s
  have : j ∈ Set.range (Nat.nth P) := by
    rw [Nat.range_nth_of_infinite hPinf]
    exact hj
  obtain ⟨k, hk⟩ := this
  have hkm : k < Nat.count P t := by
    have := Nat.count_strict_mono hj (show j < t by omega)
    rwa [← hk, Nat.count_nth_of_infinite hPinf] at this
  exact h2 (Generic.mem_sample_iff.mpr ⟨k, hkm, by simp only [z, hk, he, hse]⟩)

end GenLimit.BeyondAdversarialGeneration.Proofs
