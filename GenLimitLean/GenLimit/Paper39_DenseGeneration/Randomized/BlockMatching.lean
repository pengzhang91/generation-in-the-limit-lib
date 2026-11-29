import GenLimit.Paper39_DenseGeneration.Matching.Competitive

/-!
# The finite permutation game in one block

The rank of a string in the adversary's fixed block order determines when
it becomes unavailable. In the warm-up (Lemma 4.5) the first move follows
the first deletion. A newly created block (Lemma 4.10) has an additional
opening move before any deletion. In both games all moves use the *same*
uniformly chosen permutation of the block.
-/

namespace GenLimit.DenseGeneration.Randomized

open Matching
open scoped BigOperators

variable {m : ℕ}

/-- The available row after `t+1` observations in the warm-up, or after
`t` observations if the block has a creation move. -/
def blockRow (arrival : Equiv.Perm (Fin m)) (opening : Bool) (t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => if opening then t ≤ (arrival.symm x).val else t < (arrival.symm x).val

def rounds (m : ℕ) (opening : Bool) := if opening then m+1 else m

/-- Within-block outputs. Skipping an exhausted row gives no credit. -/
noncomputable def blockMove (π arrival : Equiv.Perm (Fin m)) (opening : Bool) (t : ℕ) : Option (Fin m) :=
  decision (fun x => (π x).val) (blockRow arrival opening) Finset.univ t

/-- Strings first announced by the algorithm during this finite block game. -/
noncomputable def blockWins (π arrival : Equiv.Perm (Fin m)) (opening : Bool) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun x => ∃ t < rounds m opening, blockMove π arrival opening t = some x ∧
    (if opening then t ≤ (arrival.symm x).val else t < (arrival.symm x).val)

theorem blockMove_available (π arrival : Equiv.Perm (Fin m)) (opening : Bool)
    {t : ℕ} {x : Fin m} (hx : blockMove π arrival opening t = some x) :
    (if opening then t ≤ (arrival.symm x).val else t < (arrival.symm x).val) ∧
      ∀ u < t, blockMove π arrival opening u ≠ some x := by
  have hrow := (Finset.mem_inter.mp (pick_spec hx).1).2
  exact ⟨(Finset.mem_filter.mp hrow).2,fun u hu heq =>
    hu.ne (decision_injective heq hx)⟩

/-- A survivor is exactly a string that has not occurred among past outputs. -/
private theorem mem_free_iff (score : Fin m → ℕ) (rows : ℕ → Finset (Fin m)) (t : ℕ) (x : Fin m) :
    x ∈ free score rows Finset.univ t ↔ ∀ u < t, decision score rows Finset.univ u ≠ some x := by
  induction t with
  | zero => simp [free]
  | succ t ih =>
    rw [mem_free_succ,ih,Nat.forall_lt_succ_right]

/-- The chosen vertex is the first still unannounced string in permutation
order, exactly as in the generator's pseudocode. -/
theorem ranked_choice (π : Equiv.Perm (Fin m)) (rows : ℕ → Finset (Fin m)) (t : ℕ) (x : Fin m) :
    decision (fun x => (π x).val) rows Finset.univ t = some x ↔
      x ∈ rows t ∧ (∀ u < t, decision (fun x => (π x).val) rows Finset.univ u ≠ some x) ∧
      ∀ y ∈ rows t, (∀ u < t, decision (fun x => (π x).val) rows Finset.univ u ≠ some y) → π x ≤ π y := by
  unfold decision
  rw [pick_eq_some_iff (score := fun x => (π x).val) (Fin.val_injective.comp π.injective)]
  simp only [Finset.mem_inter, mem_free_iff]
  constructor
  · rintro ⟨⟨hx,hrow⟩,hmin⟩
    exact ⟨hrow,hx,fun y hy hav => hmin y ⟨hav,hy⟩⟩
  · rintro ⟨hrow,hx,hmin⟩
    exact ⟨⟨hx,hrow⟩,fun y hy => hmin y hy.2 hy.1⟩

theorem blockMove_eq_some_iff (π arrival : Equiv.Perm (Fin m)) (opening : Bool) (t : ℕ) (x : Fin m) :
    blockMove π arrival opening t = some x ↔
      x ∈ blockRow arrival opening t ∧ (∀ u < t, blockMove π arrival opening u ≠ some x) ∧
      ∀ y ∈ blockRow arrival opening t, (∀ u < t, blockMove π arrival opening u ≠ some y) → π x ≤ π y := ranked_choice π _ t x

theorem blockWins_card (π arrival : Equiv.Perm (Fin m)) (opening : Bool) :
    (blockWins π arrival opening).card = rankingSize π (blockRow arrival opening) (rounds m opening) := by
  classical
  let move := blockMove π arrival opening
  let times := (Finset.range (rounds m opening)).filter fun t => (move t).isSome
  change _ = times.card
  symm
  apply Finset.card_bij (fun t (ht : t ∈ times) => (move t).get (Finset.mem_filter.mp ht).2)
  · intro t ht
    obtain ⟨htR,hmt⟩ := Finset.mem_filter.mp ht
    have heq := Option.some_get hmt
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,t,Finset.mem_range.mp htR,heq.symm,
      (blockMove_available π arrival opening heq.symm).1⟩
  · intro s hs t ht h
    have hs' := Option.some_get (Finset.mem_filter.mp hs).2
    have ht' := Option.some_get (Finset.mem_filter.mp ht).2
    exact decision_injective hs'.symm (ht'.symm.trans (congrArg some h.symm))
  · intro x hx
    obtain ⟨t,ht,heq,_⟩ := (Finset.mem_filter.mp hx).2
    have hm : (move t).isSome := by simp [move,heq]
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hm⟩,Option.some.inj ((Option.some_get hm).trans heq)⟩

/-- Lemma 4.5. The expected number of owned strings in the warm-up block,
for every fixed permutation of the adversary's `m` announcements. -/
theorem lemma_4_5 (arrival : Equiv.Perm (Fin m)) :
    ((m-1 : ℕ) : ℝ) * rankingRatio m ≤
      𝔼 π : Equiv.Perm (Fin m), ((blockWins π arrival false).card : ℝ) := by
  classical
  let U := Finset.range (m-1)
  let mate : U ↪ Fin m :=
    ⟨fun t => arrival ⟨t.val+1,by have := Finset.mem_range.mp t.property; omega⟩,
      fun t u h => Subtype.ext (Nat.add_right_cancel (congrArg Fin.val (arrival.injective h)))⟩
  have hU : U ⊆ Finset.range m := Finset.range_mono (Nat.sub_le ..)
  have edge (t : U) : mate t ∈ blockRow arrival false t := by simp [mate,blockRow]
  simpa only [blockWins_card, rounds, Bool.false_eq_true, if_false, U, Finset.card_range] using
    theorem_2_3 (blockRow arrival false) m U hU mate edge

/-- The local estimate in Lemma 4.10: conditional on a fixed new block
and its induced arrival order, a uniform fresh permutation earns at least
`m * f(m+1)` strings. The extra creation move is row zero. -/
theorem creation_block_bound (arrival : Equiv.Perm (Fin m)) :
    (m : ℝ) * rankingRatio (m+1) ≤
      𝔼 π : Equiv.Perm (Fin m), ((blockWins π arrival true).card : ℝ) := by
  classical
  let U := Finset.range m
  let mate : U ↪ Fin m :=
    ⟨fun t => arrival ⟨t.val,Finset.mem_range.mp t.property⟩,
      fun t u h => Subtype.ext (congrArg Fin.val (arrival.injective h))⟩
  have hU : U ⊆ Finset.range (m+1) := Finset.range_mono (Nat.le_succ _)
  have edge (t : U) : mate t ∈ blockRow arrival true t := by simp [mate,blockRow]
  simpa only [blockWins_card, rounds, if_true, U, Finset.card_range] using
    theorem_2_3 (blockRow arrival true) (m+1) U hU mate edge

/-- A full new block and its optional trigger have at most `m+1` points.
This gives the complete-block credit coefficient of Lemma 4.10. -/
theorem complete_block_credit (arrival : Equiv.Perm (Fin m)) {mass : ℕ} (hmass : mass ≤ m+1) :
    fixedBlockRatio m * mass ≤ 𝔼 π : Equiv.Perm (Fin m), ((blockWins π arrival true).card : ℝ) := by
  apply le_trans _ (creation_block_bound arrival)
  calc
    _ ≤ fixedBlockRatio m * ((m : ℝ)+1) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmass) (fixedBlockRatio_nonneg m)
    _ = _ := by
      unfold fixedBlockRatio
      field_simp
      ring

end GenLimit.DenseGeneration.Randomized
