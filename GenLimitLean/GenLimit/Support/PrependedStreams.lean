import GenLimit.Support.StreamPrefix
import GenLimit.Core.FiniteContamination

/-!
# Samples and noise of a list followed by a presentation

Facts about `Support.prependStream xs tail`, the stream that lists `xs` and
then continues with `tail`:

* its first `xs.length` values are `xs` (`prependStream_prefix`);
* after the length of any prefix `l` of `xs`, the set of observed values is
  `l.toFinset` (`sample_prependStream_of_prefix`);
* if `xs` has no repeated entries and `tail` presents `K`, the stream covers
  `K` and has at most as many positions outside `K` as `xs` has entries
  outside `K` (`occurrenceContaminated_prependStream`).

Paper-independent; first used for P47 (Alexandra Butoi and Ryan Cotterell),
in the noisy adversary of Proposition 2.
-/

namespace GenLimit.Support

variable {α : Type*}

/-- The `n`-th value of `prependStream xs tail`, for `n < xs.length`. -/
theorem prependStream_apply_getElem {xs : List α} {tail : Generic.Stream α} {n : ℕ}
    (h : n < xs.length) : prependStream xs tail n = xs[n] := by
  simp [prependStream, h]

/-- The first `xs.length` values of `prependStream xs tail` are the entries
of `xs`. -/
theorem prependStream_prefix (xs : List α) (tail : Generic.Stream α) :
    (fun i : Fin xs.length => prependStream xs tail i) = xs.get := by
  funext i
  simp only [List.get_eq_getElem]
  exact prependStream_apply_getElem i.isLt

/-- After the length of a prefix `l` of `xs`, the stream has shown exactly
the entries of `l`. -/
theorem sample_prependStream_of_prefix [DecidableEq α] {l xs : List α}
    (tail : Generic.Stream α) (h : l <+: xs) :
    Generic.sample (prependStream xs tail) l.length = l.toFinset := by
  obtain ⟨u, rfl⟩ := h
  ext x
  simp only [Generic.mem_sample_iff, List.mem_toFinset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [prependStream_apply_getElem (by simp; omega), List.getElem_append_left hs]
    exact List.getElem_mem hs
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine ⟨i, hi, ?_⟩
    rw [prependStream_apply_getElem (by simp; omega), List.getElem_append_left hi]

open scoped Classical in
/-- A list without repetitions followed by a presentation of `K`: the
stream covers `K`, and its positions outside `K` are at most the entries of
the list outside `K`. -/
theorem occurrenceContaminated_prependStream {l : List α} (hl : l.Nodup) {K : Set α}
    {e : Generic.Stream α} (he : Generic.Presents e K) {k : ℕ}
    (hk : (l.toFinset.filter (· ∉ K)).card ≤ k) :
    Generic.OccurrenceContaminatedPresentationAtMost (prependStream l e) K k := by
  have hsub : Generic.ViolationIndices (prependStream l e) (fun x => x ∈ K) ⊆
      ↑((Finset.range l.length).filter fun n => prependStream l e n ∉ K) := by
    intro n hn
    simp only [Generic.ViolationIndices, Set.mem_setOf_eq] at hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    refine ⟨?_, hn⟩
    by_contra hlt
    apply hn
    rw [prependStream_apply_of_not_lt l e hlt, ← he]
    exact ⟨_, rfl⟩
  have hfin := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_, ?_⟩
  · calc (Generic.ViolationIndices (prependStream l e) (fun x => x ∈ K)).ncard
        ≤ (↑((Finset.range l.length).filter fun n => prependStream l e n ∉ K) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((Finset.range l.length).filter fun n => prependStream l e n ∉ K).card :=
          Set.ncard_coe_finset _
      _ ≤ (l.toFinset.filter (· ∉ K)).card := by
          apply Finset.card_le_card_of_injOn (prependStream l e)
          · intro n hn
            simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn
            simp only [Finset.coe_filter, List.mem_toFinset, Set.mem_setOf_eq]
            refine ⟨?_, hn.2⟩
            rw [prependStream_apply_getElem hn.1]
            exact List.getElem_mem hn.1
          · intro n hn n' hn' hnn
            simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hn hn'
            rw [prependStream_apply_getElem hn.1, prependStream_apply_getElem hn'.1] at hnn
            exact (hl.getElem_inj_iff).mp hnn
      _ ≤ k := hk
  · intro x hx
    rw [← he] at hx
    obtain ⟨n, rfl⟩ := hx
    exact ⟨l.length + n, prependStream_add l e n⟩

end GenLimit.Support
