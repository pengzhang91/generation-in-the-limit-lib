import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting

/-!
# Paper 34 proofs: the random-parity adversary of Corollary 24 e

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, p. 16.

For `r ≠ 0` the target is `L_r = {x : ⟨x, r⟩ = 1}`, the parity
`xorOn (ones r) · ≠ false`. The adversary lists `S_1(r) ⊆ ⋯ ⊆ S_n(r) = L_r`,
where `S_k(r)` are the words of `L_r` that vanish from bit `k` on (0-based),
stage by stage in a fixed order. The output at round 0 and at the end of
stage `k` depends only on `r_0, …, r_{k-1}`.

Counting over all `r ∈ {0,1}ⁿ` (the paper's expectation, with the round-0
recount of the statement table):
* round 0 is a mistake for at least `2^(n-1) - 1` nonzero `r` (PE2);
* for `1 ≤ k < n`, stage `k` is a genuine round when `r_{<k} ≠ 0`, and it is a
  mistake for at least half of those `r` (PE1): if the output has a 1 at some
  bit `j ≥ k`, flipping `r_j` pairs the `r` with `⟨output, r⟩ = 0` and `= 1`;
  otherwise the output is either seen or outside `L_r`.
The total is at least `(n - 1) 2^(n-1)`, so some `r ≠ 0` gives at least
`(n - 1)/2` mistakes.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded GenLimit.PolynomialTimeMistakeBounded.Results

variable {n : ℕ}

/-- PE0. For `r ≠ 0` the language `{x : ⟨x, r⟩ = 1}` is a parity of the family. -/
theorem parityTarget_mem {r : Word n} (hr : r ≠ fun _ => false) :
    {y : Word n | xorOn (ones r) y = true} ∈ parityFamily n := by
  refine ⟨ones r, false, ?_, ?_⟩
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hr
    funext j
    by_contra hj
    have hmem : j ∈ ones r := by simpa [ones] using hj
    rw [h] at hmem
    simp at hmem
  · ext y
    simp [parityLanguage]

/-- Flip bit `j` of a word. -/
def flipBit (j : Fin n) (r : Word n) : Word n := Function.update r j (!r j)

theorem flipBit_flipBit (j : Fin n) (r : Word n) : flipBit j (flipBit j r) = r := by
  funext i
  by_cases h : i = j
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem flipBit_apply_of_ne {j i : Fin n} (h : i ≠ j) (r : Word n) : flipBit j r i = r i := by
  simp [flipBit, h]

theorem toVec_flipBit (j : Fin n) (r : Word n) :
    toVec (flipBit j r) = toVec r + Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    cases hr : r i <;> simp [flipBit, toVec, hr]
    all_goals decide
  · simp [flipBit, toVec, h, Pi.single_apply]

theorem xorOn_ones_eq_true_iff (r y : Word n) :
    xorOn (ones r) y = true ↔ toVec r ⬝ᵥ toVec y = 1 := by
  rw [xorOn_eq_true_iff]
  have : ∑ j ∈ ones r, toVec y j = toVec r ⬝ᵥ toVec y := by
    unfold ones
    rw [Finset.sum_filter, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    cases hr : r j <;> simp [toVec, hr]
  rw [this]

theorem xorOn_ones_flipBit (j : Fin n) (r y : Word n) (hy : y j = true) :
    xorOn (ones (flipBit j r)) y = !xorOn (ones r) y := by
  have h : toVec r ⬝ᵥ toVec y + 1 = toVec (flipBit j r) ⬝ᵥ toVec y := by
    rw [toVec_flipBit, add_dotProduct]
    congr 1
    simp [dotProduct_single, toVec, hy]
  have hx := xorOn_ones_eq_true_iff r y
  have hx' := xorOn_ones_eq_true_iff (flipBit j r) y
  rcases zmod2_cases (toVec r ⬝ᵥ toVec y) with h0 | h0
  · have h1 : toVec (flipBit j r) ⬝ᵥ toVec y = 1 := by rw [← h, h0]; simp
    have e1 : xorOn (ones r) y = false := by
      by_contra hne
      have := hx.1 (by simpa using hne)
      rw [h0] at this; exact absurd this (by decide)
    have e2 : xorOn (ones (flipBit j r)) y = true := hx'.2 h1
    rw [e1, e2]; rfl
  · have h1 : toVec (flipBit j r) ⬝ᵥ toVec y = 0 := by rw [← h, h0]; decide
    have e1 : xorOn (ones r) y = true := hx.2 h0
    have e2 : xorOn (ones (flipBit j r)) y = false := by
      by_contra hne
      have := hx'.1 (by simpa using hne)
      rw [h1] at this; exact absurd this (by decide)
    rw [e1, e2]; rfl

theorem card_word : Fintype.card (Word n) = 2 ^ n := by
  simp [Word, Fintype.card_fun]

/-- PE1. Stage `k` (`1 ≤ k < n`): for an output `o r` that depends only on
`r_0, …, r_{k-1}`, at least half of the `r` with `r_{<k} ≠ 0` make it a mistake
(it is not an unseen word of `L_r`, i.e. not in `L_r` with a 1 at some bit
`≥ k`). -/
theorem card_stage_mistake_ge {k : ℕ} (hk : k < n) (o : Word n → Word n)
    (hdep : ∀ r r' : Word n, (∀ j : Fin n, (j : ℕ) < k → r j = r' j) → o r = o r') :
    2 ^ n ≤ 2 * (Finset.univ.filter fun r : Word n =>
        (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
          ¬ (xorOn (ones r) (o r) = true ∧ ∃ j : Fin n, k ≤ (j : ℕ) ∧ o r j = true)).card +
      2 ^ (n - k) := by
  classical
  set Zs := Finset.univ.filter fun r : Word n => ∃ j : Fin n, (j : ℕ) < k ∧ r j = true with hZs
  set Zc := Finset.univ.filter fun r : Word n => ¬ ∃ j : Fin n, (j : ℕ) < k ∧ r j = true with hZc
  have hsum : Zs.card + Zc.card = 2 ^ n := by
    rw [hZs, hZc, Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ), Finset.card_univ, card_word]
  have hZc_le : Zc.card ≤ 2 ^ (n - k) := by
    have : Zc.card ≤ (Finset.univ : Finset (Fin (n - k) → Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun r (i : Fin (n - k)) => r ⟨k + i, by omega⟩)
      · intro r _; simp
      · intro a ha b hb hab
        simp only [hZc, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, not_exists,
          not_and] at ha hb
        funext j
        by_cases hj : (j : ℕ) < k
        · have h1 : a j = false := by simpa using ha j hj
          have h2 : b j = false := by simpa using hb j hj
          rw [h1, h2]
        · have := congrFun hab ⟨(j : ℕ) - k, by omega⟩
          have e : (⟨k + ((j : ℕ) - k), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
          simpa [e] using this
    simpa using this
  -- the choice of the flipped bit
  let jc0 : Word n → Fin n := fun u =>
    if h : ∃ j : Fin n, k ≤ (j : ℕ) ∧ u j = true then Classical.choose h else ⟨k, hk⟩
  have hjc0 : ∀ u : Word n, (∃ j : Fin n, k ≤ (j : ℕ) ∧ u j = true) →
      k ≤ (jc0 u : ℕ) ∧ u (jc0 u) = true := by
    intro u h
    simp only [jc0, dif_pos h]
    exact Classical.choose_spec h
  set A := Finset.univ.filter fun r : Word n => ∃ j : Fin n, k ≤ (j : ℕ) ∧ o r j = true with hA
  set M := Finset.univ.filter fun r : Word n =>
      (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
        ¬ (xorOn (ones r) (o r) = true ∧ ∃ j : Fin n, k ≤ (j : ℕ) ∧ o r j = true) with hM
  have hflip_dep : ∀ (r : Word n) (j : Fin n), k ≤ (j : ℕ) → o (flipBit j r) = o r := by
    intro r j hj
    apply hdep
    intro i hi
    exact flipBit_apply_of_ne (by intro h; subst h; omega) r
  -- M splits
  have hMA : (Zs.filter fun r => r ∈ A ∧ ¬ xorOn (ones r) (o r) = true).card ≤ M.card := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, hZs, hA, hM, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, fun h => hr.2.2 h.1⟩
  have hMN : (Zs.filter fun r => r ∉ A).card ≤ M.card := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, hZs, hA, hM, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, fun h => hr.2 h.2⟩
  -- the flipped half
  have hflip : (Zs.filter fun r => r ∈ A ∧ xorOn (ones r) (o r) = true).card ≤
      (Zs.filter fun r => r ∈ A ∧ ¬ xorOn (ones r) (o r) = true).card := by
    apply Finset.card_le_card_of_injOn (fun r => flipBit (jc0 (o r)) r)
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_filter, hZs, hA, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hr ⊢
      obtain ⟨hz, ha, hx⟩ := hr
      obtain ⟨hj1, hj2⟩ := hjc0 (o r) ha
      have hod := hflip_dep r (jc0 (o r)) hj1
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨i, hi, hri⟩ := hz
        refine ⟨i, hi, ?_⟩
        rw [flipBit_apply_of_ne (by intro h; subst h; omega) r]; exact hri
      · rw [hod]; exact ha
      · rw [hod, xorOn_ones_flipBit _ r _ hj2, hx]; simp
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_filter, hZs, hA, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at ha hb
      obtain ⟨hj1, hj2⟩ := hjc0 (o a) ha.2.1
      obtain ⟨hj1', hj2'⟩ := hjc0 (o b) hb.2.1
      have e1 := hflip_dep a (jc0 (o a)) hj1
      have e2 := hflip_dep b (jc0 (o b)) hj1'
      have hoo : o a = o b := by
        rw [← e1, ← e2]; exact congrArg o hab
      have hjj : jc0 (o a) = jc0 (o b) := by rw [hoo]
      have hab' : flipBit (jc0 (o a)) a = flipBit (jc0 (o b)) b := hab
      rw [hjj] at hab'
      have := congrArg (flipBit (jc0 (o b))) hab'
      rwa [flipBit_flipBit, flipBit_flipBit] at this
  have hZsplit : Zs.card = (Zs.filter fun r => r ∈ A ∧ xorOn (ones r) (o r) = true).card +
      (Zs.filter fun r => r ∈ A ∧ ¬ xorOn (ones r) (o r) = true).card +
      (Zs.filter fun r => r ∉ A).card := by
    have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := Zs) (fun r => r ∈ A)
    have h2 := Finset.filter_card_add_filter_neg_card_eq_card
      (s := Zs.filter fun r => r ∈ A) (fun r => xorOn (ones r) (o r) = true)
    have e1 : (Zs.filter fun r => r ∈ A).filter (fun r => xorOn (ones r) (o r) = true) =
        Zs.filter fun r => r ∈ A ∧ xorOn (ones r) (o r) = true := by
      ext r; simp only [Finset.mem_filter]; tauto
    have e2 : (Zs.filter fun r => r ∈ A).filter (fun r => ¬ xorOn (ones r) (o r) = true) =
        Zs.filter fun r => r ∈ A ∧ ¬ xorOn (ones r) (o r) = true := by
      ext r; simp only [Finset.mem_filter]; tauto
    rw [e1, e2] at h2
    omega
  have hMsplit : (Zs.filter fun r => r ∈ A ∧ ¬ xorOn (ones r) (o r) = true).card +
      (Zs.filter fun r => r ∉ A).card ≤ M.card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro r hr
      simp only [Finset.mem_union, Finset.mem_filter, hZs, hA, hM, Finset.mem_univ, true_and] at hr ⊢
      rcases hr with ⟨hz, ha, hx⟩ | ⟨hz, ha⟩
      · exact ⟨hz, fun h => hx h.1⟩
      · exact ⟨hz, fun h => ha h.2⟩
    · rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2 h1.2.1
  omega

/-- PE2. Round 0: a fixed word `w` is outside `L_r` for at least `2^(n-1) - 1`
nonzero `r`. -/
theorem card_round_zero_mistake_ge (w : Word n) :
    2 ^ n ≤ 2 * (Finset.univ.filter fun r : Word n =>
        r ≠ (fun _ => false) ∧ xorOn (ones r) w ≠ true).card + 2 := by
  classical
  set E := Finset.univ.filter fun r : Word n => ¬ xorOn (ones r) w = true with hE
  set O := Finset.univ.filter fun r : Word n => xorOn (ones r) w = true with hO
  have hsum : E.card + O.card = 2 ^ n := by
    rw [hE, hO, add_comm, Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ), Finset.card_univ, card_word]
  have hOE : O.card ≤ E.card := by
    by_cases hw : ∃ j, w j = true
    · obtain ⟨j, hj⟩ := hw
      apply Finset.card_le_card_of_injOn (flipBit j)
      · intro r hr
        simp only [hO, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr
        simp only [hE, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        rw [xorOn_ones_flipBit j r w hj, hr]; simp
      · intro a _ b _ h
        have := congrArg (flipBit j) h
        rwa [flipBit_flipBit, flipBit_flipBit] at this
    · push_neg at hw
      have : O = ∅ := by
        rw [hO, Finset.filter_eq_empty_iff]
        intro r _ h
        have h2 := (xorOn_ones_eq_true_iff r w).1 h
        have : toVec r ⬝ᵥ toVec w = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          simp [toVec, hw i]
        rw [this] at h2
        exact absurd h2 (by decide)
      rw [this]; simp
  have hsub : E ⊆ insert (fun _ => false) (Finset.univ.filter fun r : Word n =>
      r ≠ (fun _ => false) ∧ xorOn (ones r) w ≠ true) := by
    intro r hr
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases h0 : r = fun _ => false
    · exact Or.inl h0
    · right
      simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨Finset.mem_univ _, h0, hr⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

/-- PE3. The staged play for one `r ≠ 0`. Against a fixed generator, with `w₀`
the output at round 0 and `o k r` the output at the end of stage `k` (a function
of `r_{<k}`), the staged listing of `L_r` has at least as many mistakes as
round 0 plus the stages `1 ≤ k < n` with `r_{<k} ≠ 0` whose output is not an
unseen word of `L_r`. -/
theorem parity_staged_play (G : Generic.Generator (Word n)) :
    ∃ (w₀ : Word n) (o : ℕ → Word n → Word n),
      (∀ k (r r' : Word n), (∀ j : Fin n, (j : ℕ) < k → r j = r' j) → o k r = o k r') ∧
      ∀ r : Word n, r ≠ (fun _ => false) →
        ∃ x m, ListsExactly x {y : Word n | xorOn (ones r) y = true} m ∧
          (if xorOn (ones r) w₀ = true then 0 else 1) +
              ((Finset.Ioo 0 n).filter fun k =>
                (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
                  ¬ (xorOn (ones r) (o k r) = true ∧
                    ∃ j : Fin n, k ≤ (j : ℕ) ∧ o k r j = true)).card ≤
            mistakes G {y : Word n | xorOn (ones r) y = true} x m := by
  sorry

/-- PE4. Corollary 24 e: summing PE3 over `r ≠ 0` and using PE1, PE2 gives a
total of at least `(n - 1) 2^(n-1)` mistakes over the `2ⁿ - 1` nonzero `r`, so
some `r` has at least `(n - 1)/2`. -/
theorem corollary_24_e_proof (hn : 1 ≤ n) (G : Generic.Generator (Word n)) :
    ∃ L ∈ parityFamily n, ∃ x m, ListsExactly x L m ∧ n ≤ 2 * mistakes G L x m + 1 := by
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
