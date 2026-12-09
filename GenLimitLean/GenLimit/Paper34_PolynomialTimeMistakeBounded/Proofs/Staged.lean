import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Plays

/-!
# Paper 34 proofs: staged listings

Source: the adversaries in the proofs of Proposition 23 and Corollary 24 e of
Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3 (pp. 14–16).

Both adversaries list a growing chain of finite sets `A 0 ⊆ A 1 ⊆ ⋯`: first
`A 0`, then the new words of `A 1`, and so on. Each block is listed in the fixed
order `Finset.toList`, so the first `|A k|` listed words depend only on
`A 0, …, A k`. That is what makes the generator's output at the end of a stage
a function of the adversary's earlier choices.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u}

/-- The staged list of a chain: `A 0`, then `A 1 \ A 0`, …, then `A k \ A (k - 1)`. -/
noncomputable def stagedList [DecidableEq α] (A : ℕ → Finset α) : ℕ → List α
  | 0 => (A 0).toList
  | k + 1 => stagedList A k ++ (A (k + 1) \ A k).toList

/-- A list as a stream, padded with `d` after its end. -/
def listStream (l : List α) (d : α) : Generic.Stream α := fun i => l.getD i d

/-- ST1. For a monotone chain the staged list has no repetitions and lists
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

/-- ST2. The staged list of a monotone chain has length `|A k|`. -/
theorem length_stagedList [DecidableEq α] {A : ℕ → Finset α} (hA : Monotone A) (k : ℕ) :
    (stagedList A k).length = (A k).card := by
  induction k with
  | zero => simp [stagedList]
  | succ k ih =>
    simp only [stagedList, List.length_append, ih, Finset.length_toList]
    have := Finset.card_sdiff_add_card_eq_card (hA (Nat.le_succ k))
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- ST3. Earlier staged lists are prefixes of later ones. -/
theorem stagedList_prefix [DecidableEq α] (A : ℕ → Finset α) {k k' : ℕ} (h : k ≤ k') :
    stagedList A k <+: stagedList A k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (List.prefix_append _ _)

/-- ST4. The staged list up to stage `k` depends only on `A 0, …, A k`. -/
theorem stagedList_congr [DecidableEq α] {A A' : ℕ → Finset α} {k : ℕ}
    (h : ∀ j ≤ k, A j = A' j) : stagedList A k = stagedList A' k := by
  induction k with
  | zero => simp only [stagedList, h 0 le_rfl]
  | succ k ih =>
      simp only [stagedList, ih fun j hj => h j (by omega), h (k + 1) le_rfl, h k (by omega)]

/-- ST5. A list without repetitions, as a stream, lists the set of its entries. -/
theorem listStream_listsExactly {l : List α} (hl : l.Nodup) (d : α) :
    ListsExactly (listStream l d) {a | a ∈ l} l.length := by
  have hget : ∀ i (hi : i < l.length), listStream l d i = l[i] := by
    intro i hi
    simp [listStream, List.getD_eq_getElem?_getD, hi]
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a < l.length := ha
    have hb' : b < l.length := hb
    rw [hget a ha', hget b hb'] at hab
    exact (List.Nodup.getElem_inj_iff hl).1 hab
  · ext z
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hget i hi]; exact List.getElem_mem _
    · intro hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
      exact ⟨i, hi, hget i hi⟩

/-- ST6. Up to the length of a prefix `l₁`, the stream of `l` agrees with the
stream of any other list with prefix `l₁`; so the samples and the generator's
outputs at round `|l₁|` coincide, and the seen words are the entries of `l₁`. -/
theorem listStream_prefix_eq {l₁ l l' : List α} (h : l₁ <+: l) (h' : l₁ <+: l') (d d' : α) :
    ∀ i < l₁.length, listStream l d i = listStream l' d' i := by
  intro i hi
  have e1 := h.getElem hi
  have e2 := h'.getElem hi
  have g1 : listStream l d i = l₁[i] := by
    rw [e1]; simp [listStream, List.getD_eq_getElem?_getD, List.IsPrefix.length_le h |>.trans_lt' hi]
  have g2 : listStream l' d' i = l₁[i] := by
    rw [e2]; simp [listStream, List.getD_eq_getElem?_getD, List.IsPrefix.length_le h' |>.trans_lt' hi]
  rw [g1, g2]

/-- ST7. The words seen before round `|l₁|` are the entries of the prefix `l₁`. -/
theorem sample_listStream_prefix [DecidableEq α] {l₁ l : List α} (h : l₁ <+: l) (d : α) :
    sample (listStream l d) l₁.length = l₁.toFinset := by
  have hl := listStream_prefix_eq h (List.prefix_refl l₁) d d
  ext a
  rw [mem_sample_iff, List.mem_toFinset]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hl j hj]
    simp [listStream, List.getD_eq_getElem?_getD, hj]
  · intro ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    refine ⟨i, hi, ?_⟩
    rw [hl i hi]
    simp [listStream, List.getD_eq_getElem?_getD, hi]

end GenLimit.PolynomialTimeMistakeBounded.Proofs
