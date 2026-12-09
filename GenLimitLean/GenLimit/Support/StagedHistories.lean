import GenLimit.Core.VersionSpace
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.List.Infix

/-!
# Finite histories as streams, and staged listings of a chain

Paper-independent facts about Core's samples and finite histories:

* `sample_succ_eq_insert`: one more round adds the next stream value to the
  sample.
* `historyThenFallback_of_lt`, `historyThenFallback_prefix_eq` and
  `sample_historyThenFallback_prefix`: Core's padded history
  `Generic.historyThenFallback l d` agrees with `l` on its indices, two padded
  lists with a common prefix `l₁` agree before round `|l₁|`, and the sample at
  round `|l₁|` is the set of entries of `l₁` (extending Core's
  `sample_historyThenFallback_length` from the whole list to its prefixes).
* `stagedList A k`: a growing chain of finite sets `A 0 ⊆ A 1 ⊆ ⋯` listed stage
  by stage, first `A 0`, then `A 1 \ A 0`, and so on, each block in the fixed
  order `Finset.toList`. For a monotone chain the list has no repetitions and
  lists exactly `A k` (`stagedList_nodup_mem`, `length_stagedList`); earlier
  stages are prefixes of later ones (`stagedList_prefix`); and the list up to
  stage `k` depends only on `A 0, …, A k` (`stagedList_congr`). So a
  generator's output at the end of a stage depends only on the chain so far.
  First used for the random adversaries of P34 (Jimenez, Kozachinskiy and
  Opazo, Proposition 23 and Corollary 24 e).
-/

namespace GenLimit.Support.StagedHistories

open GenLimit.Generic

universe u

variable {α : Type u}

/-! ## Samples and padded histories -/

/-- One more round adds the next stream value to the sample. -/
theorem sample_succ_eq_insert [DecidableEq α] (x : Generic.Stream α) (i : ℕ) :
    Generic.sample x (i + 1) = insert (x i) (Generic.sample x i) := by
  ext y
  simp only [Finset.mem_insert, Generic.mem_sample_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inr ⟨j, hj, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self i, rfl⟩
    · exact ⟨j, by omega, rfl⟩

/-- A padded history agrees with the list on the list's indices. -/
theorem historyThenFallback_of_lt {l : List α} (d : α) {i : ℕ} (hi : i < l.length) :
    Generic.historyThenFallback l d i = l[i] := by
  simp [Generic.historyThenFallback, hi]

/-- Up to the length of a common prefix `l₁`, the padded histories of `l` and `l'`
agree; so the samples and a generator's outputs at round `|l₁|` coincide. -/
theorem historyThenFallback_prefix_eq {l₁ l l' : List α} (h : l₁ <+: l) (h' : l₁ <+: l')
    (d d' : α) :
    ∀ i < l₁.length, Generic.historyThenFallback l d i = Generic.historyThenFallback l' d' i := by
  intro i hi
  have g1 : Generic.historyThenFallback l d i = l₁[i] :=
    (historyThenFallback_of_lt d (Nat.le_trans hi h.length_le)).trans (h.getElem hi).symm
  have g2 : Generic.historyThenFallback l' d' i = l₁[i] :=
    (historyThenFallback_of_lt d' (Nat.le_trans hi h'.length_le)).trans (h'.getElem hi).symm
  rw [g1, g2]

/-- The words seen before round `|l₁|` of the padded history of `l` are the entries
of its prefix `l₁` (Core's `sample_historyThenFallback_length` is `l₁ = l`). -/
theorem sample_historyThenFallback_prefix [DecidableEq α] {l₁ l : List α} (h : l₁ <+: l)
    (d : α) : Generic.sample (Generic.historyThenFallback l d) l₁.length = l₁.toFinset := by
  rw [Generic.sample_eq_of_eq_on_prefix (stream₁ := Generic.historyThenFallback l d)
      (stream₂ := Generic.historyThenFallback l₁ d)
      (historyThenFallback_prefix_eq h (List.prefix_refl l₁) d d),
    Generic.sample_historyThenFallback_length]

/-! ## Staged listings of a chain -/

/-- The staged list of a chain: `A 0`, then `A 1 \ A 0`, …, then `A k \ A (k - 1)`. -/
noncomputable def stagedList [DecidableEq α] (A : ℕ → Finset α) : ℕ → List α
  | 0 => (A 0).toList
  | k + 1 => stagedList A k ++ (A (k + 1) \ A k).toList

/-- For a monotone chain the staged list has no repetitions and lists
exactly `A k`. -/
theorem stagedList_nodup_mem [DecidableEq α] {A : ℕ → Finset α} (hA : Monotone A) (k : ℕ) :
    (stagedList A k).Nodup ∧ ∀ a, a ∈ stagedList A k ↔ a ∈ A k := by
  induction k with
  | zero => exact ⟨Finset.nodup_toList _, fun a => by simp [stagedList]⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [stagedList]
      rw [List.nodup_append]
      refine ⟨ih1, Finset.nodup_toList _, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [ih2] at ha
      rw [Finset.mem_toList] at hb
      exact (Finset.mem_sdiff.1 hb).2 ha
    · intro a
      simp only [stagedList, List.mem_append, ih2, Finset.mem_toList, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact hA (Nat.le_succ k) h
        · exact h
      · intro h
        by_cases h' : a ∈ A k
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩

/-- The staged list of a monotone chain has length `|A k|`. -/
theorem length_stagedList [DecidableEq α] {A : ℕ → Finset α} (hA : Monotone A) (k : ℕ) :
    (stagedList A k).length = (A k).card := by
  induction k with
  | zero => simp [stagedList]
  | succ k ih =>
    simp only [stagedList, List.length_append, ih, Finset.length_toList]
    have := Finset.card_sdiff_add_card_eq_card (hA (Nat.le_succ k))
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- Earlier staged lists are prefixes of later ones. -/
theorem stagedList_prefix [DecidableEq α] (A : ℕ → Finset α) {k k' : ℕ} (h : k ≤ k') :
    stagedList A k <+: stagedList A k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (List.prefix_append _ _)

/-- The staged list up to stage `k` depends only on `A 0, …, A k`. -/
theorem stagedList_congr [DecidableEq α] {A A' : ℕ → Finset α} {k : ℕ}
    (h : ∀ j ≤ k, A j = A' j) : stagedList A k = stagedList A' k := by
  induction k with
  | zero => simp only [stagedList, h 0 le_rfl]
  | succ k ih =>
      simp only [stagedList, ih fun j hj => h j (by omega), h (k + 1) le_rfl, h k (by omega)]

end GenLimit.Support.StagedHistories
