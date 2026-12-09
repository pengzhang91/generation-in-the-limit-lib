import GenLimit.Core.Text
import GenLimit.Support.PrefixCompletion
import GenLimit.Support.Presentations

/-!
# Ordered prefixes of repetition-free enumerations

Paper-independent facts about the list prefixes `textPrefix e n` of an
injective presentation `e` of a language:

* prefixes are duplicate-free and lie in the target;
* a later prefix is an earlier prefix followed by fresh target elements;
* every finite subset of the target is eventually contained in the prefix;
* every duplicate-free list inside an infinite target over a countable type
  is the prefix of some injective presentation of that target.
-/

namespace GenLimit.Support

open GenLimit.Generic

variable {α : Type*}

theorem textPrefix_nodup {e : ℕ → α} (he : Function.Injective e) (n : ℕ) :
    (textPrefix e n).Nodup :=
  List.Nodup.map he List.nodup_range

theorem mem_textPrefix_of_presents {e : ℕ → α} {L : Set α}
    (hP : Generic.Presents e L) {n : ℕ} {x : α} (hx : x ∈ textPrefix e n) : x ∈ L := by
  obtain ⟨s, -, rfl⟩ := mem_textPrefix_iff.mp hx
  rw [← hP]
  exact ⟨s, rfl⟩

/-- A later prefix is the earlier prefix followed by the intermediate
entries. -/
theorem textPrefix_eq_append_drop (e : ℕ → α) {n m : ℕ} (hnm : n ≤ m) :
    textPrefix e m = textPrefix e n ++ (textPrefix e m).drop n := by
  obtain ⟨t, ht⟩ := textPrefix_prefix e hnm
  have hlen : (textPrefix e n).length = n := textPrefix_length e n
  rw [← ht]
  congr 1
  rw [List.drop_append_of_le_length (le_of_eq hlen.symm)]
  simp [hlen]

theorem mem_drop_textPrefix {e : ℕ → α} {n m : ℕ} {x : α}
    (hx : x ∈ (textPrefix e m).drop n) : ∃ s, n ≤ s ∧ s < m ∧ e s = x := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [List.length_drop, textPrefix_length] at hi
  refine ⟨n + i, by omega, by omega, ?_⟩
  simp [textPrefix]

/-- The entries of an injective stream after position `n` avoid its first
`n` entries. -/
theorem drop_textPrefix_disjoint {e : ℕ → α} (he : Function.Injective e)
    {n m : ℕ} {x : α} (hx : x ∈ (textPrefix e m).drop n) : x ∉ textPrefix e n := by
  obtain ⟨s, hns, -, rfl⟩ := mem_drop_textPrefix hx
  intro hmem
  obtain ⟨r, hr, hrs⟩ := mem_textPrefix_iff.mp hmem
  have := he hrs
  omega

theorem drop_textPrefix_nodup {e : ℕ → α} (he : Function.Injective e) (n m : ℕ) :
    ((textPrefix e m).drop n).Nodup :=
  (textPrefix_nodup he m).sublist (List.drop_sublist _ _)

/-- Every finite subset of a presented language is contained in all
sufficiently long prefixes. -/
theorem eventually_subset_textPrefix {e : ℕ → α} {L : Set α}
    (hP : Generic.Presents e L) (T : Finset α) (hT : (↑T : Set α) ⊆ L) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ x ∈ T, x ∈ textPrefix e n := by
  classical
  obtain ⟨n₀, hn₀⟩ := finite_eventually_subset_sample hP T hT
  refine ⟨n₀, fun n hn x hx => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Generic.mem_sample_iff.mp (hn₀ n hn hx)
  exact mem_textPrefix_iff.mpr ⟨s, hs, rfl⟩

/-- A duplicate-free list inside an infinite language over a countable type
is the prefix of an injective presentation of that language. -/
theorem exists_injectivePresentation_extending [Countable α] {L : Set α}
    (hL : L.Infinite) {σ : List α} (hσ : σ.Nodup) (hσL : ∀ x ∈ σ, x ∈ L) :
    ∃ e : ℕ → α, InjectivePresentation e L ∧ textPrefix e σ.length = σ := by
  classical
  let xs : Fin σ.length → α := fun i => σ.get i
  have hxs : Function.Injective xs := List.nodup_iff_injective_get.mp hσ
  have hrest : (L \ (sequenceSample xs : Set α)).Infinite :=
    hL.diff (sequenceSample xs).finite_toSet
  refine ⟨prefixThenTarget xs L hrest,
    ⟨prefixThenTarget_injective hxs L hrest,
      prefixThenTarget_range L (fun i => hσL _ (List.get_mem σ i)) hrest⟩, ?_⟩
  apply List.ext_get
  · simp
  · intro i h₁ h₂
    simp only [textPrefix, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact prefixThenTarget_prefix xs L hrest ⟨i, h₂⟩

/-- Every infinite language over a countable type has an injective
presentation. -/
theorem exists_injectivePresentation [Countable α] {L : Set α}
    (hL : L.Infinite) : ∃ e : ℕ → α, InjectivePresentation e L := by
  obtain ⟨e, he, -⟩ :=
    exists_injectivePresentation_extending hL (σ := []) List.nodup_nil (by simp)
  exact ⟨e, he⟩

end GenLimit.Support
