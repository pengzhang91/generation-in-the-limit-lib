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
  sorry

/-- ST2. The staged list of a monotone chain has length `|A k|`. -/
theorem length_stagedList [DecidableEq α] {A : ℕ → Finset α} (hA : Monotone A) (k : ℕ) :
    (stagedList A k).length = (A k).card := by
  sorry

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
  sorry

/-- ST6. Up to the length of a prefix `l₁`, the stream of `l` agrees with the
stream of any other list with prefix `l₁`; so the samples and the generator's
outputs at round `|l₁|` coincide, and the seen words are the entries of `l₁`. -/
theorem listStream_prefix_eq {l₁ l l' : List α} (h : l₁ <+: l) (h' : l₁ <+: l') (d d' : α) :
    ∀ i < l₁.length, listStream l d i = listStream l' d' i := by
  sorry

/-- ST7. The words seen before round `|l₁|` are the entries of the prefix `l₁`. -/
theorem sample_listStream_prefix [DecidableEq α] {l₁ l : List α} (h : l₁ <+: l) (d : α) :
    sample (listStream l d) l₁.length = l₁.toFinset := by
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
