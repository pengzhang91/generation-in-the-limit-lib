import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting
import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Staged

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
  GenLimit.Support.StagedHistories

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

open Classical in
/-- `S_k(r)`: the words of `L_r` that vanish from bit `k` on. -/
noncomputable def parityS (r : Word n) (k : ℕ) : Finset (Word n) :=
  Finset.univ.filter fun y => xorOn (ones r) y = true ∧ ∀ j : Fin n, k ≤ (j : ℕ) → y j = false

theorem mem_parityS_iff (r : Word n) (k : ℕ) (y : Word n) :
    y ∈ parityS r k ↔ xorOn (ones r) y = true ∧ ∀ j : Fin n, k ≤ (j : ℕ) → y j = false := by
  classical
  simp [parityS]

theorem parityS_mono (r : Word n) : Monotone (parityS r) := by
  intro k k' hkk' y hy
  rw [mem_parityS_iff] at hy ⊢
  exact ⟨hy.1, fun j hj => hy.2 j (by omega)⟩

theorem parityS_n (r : Word n) (y : Word n) : y ∈ parityS r n ↔ xorOn (ones r) y = true := by
  rw [mem_parityS_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd j.2 (by omega)⟩⟩

theorem parityS_congr {r r' : Word n} {k : ℕ} (h : ∀ j : Fin n, (j : ℕ) < k → r j = r' j)
    {j : ℕ} (hj : j ≤ k) : parityS r j = parityS r' j := by
  ext y
  rw [mem_parityS_iff, mem_parityS_iff]
  have hx : (∀ i : Fin n, j ≤ (i : ℕ) → y i = false) → (xorOn (ones r) y = true ↔ xorOn (ones r') y = true) := by
    intro hy
    rw [xorOn_ones_eq_true_iff, xorOn_ones_eq_true_iff]
    have : toVec r ⬝ᵥ toVec y = toVec r' ⬝ᵥ toVec y := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i : ℕ) < j
      · rw [show toVec r i = toVec r' i by simp only [toVec, h i (by omega)]]
      · simp [toVec, hy i (by omega)]
    rw [this]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(hx h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(hx h2).2 h1, h2⟩

/-- A word supported on one bit of a seen-position `j₀` is in `S_k` when `r j₀ = 1`. -/
theorem single_mem_parityS {r : Word n} {k : ℕ} {j0 : Fin n} (hj0 : (j0 : ℕ) < k) (hr : r j0 = true) :
    (fun i => decide (i = j0)) ∈ parityS r k := by
  rw [mem_parityS_iff]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [xorOn_ones_eq_true_iff]
    have : toVec (fun i : Fin n => decide (i = j0)) = Pi.single j0 1 := by
      funext i
      by_cases h : i = j0
      · subst h; simp [toVec]
      · simp [toVec, h, Pi.single_apply]
    rw [this, dotProduct_single]
    simp [toVec, hr]
  · have : j ≠ j0 := by intro h; subst h; omega
    simp [this]

theorem parityS_nonempty {r : Word n} {k : ℕ} (hr : ∃ j : Fin n, (j : ℕ) < k ∧ r j = true) :
    (parityS r k).Nonempty := by
  obtain ⟨j0, hj0, hr⟩ := hr
  exact ⟨_, single_mem_parityS hj0 hr⟩

theorem parityS_ssubset {r : Word n} {k : ℕ} (hk : k < n) (hr : ∃ j : Fin n, (j : ℕ) < k ∧ r j = true) :
    parityS r k ⊂ parityS r (k + 1) := by
  refine ⟨parityS_mono r (Nat.le_succ k), ?_⟩
  intro hsub
  obtain ⟨j0, hj0, hr0⟩ := hr
  let kf : Fin n := ⟨k, hk⟩
  have hne : kf ≠ j0 := by intro h; have := congrArg Fin.val h; simp [kf] at this; omega
  -- a word of S_{k+1} with a one at bit k
  have hy : (fun i => decide (i = kf ∨ (r kf = false ∧ i = j0))) ∈ parityS r (k + 1) := by
    rw [mem_parityS_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [xorOn_ones_eq_true_iff]
      have : toVec (fun i : Fin n => decide (i = kf ∨ (r kf = false ∧ i = j0))) =
          Pi.single kf 1 + (if r kf = false then Pi.single j0 1 else 0) := by
        funext i
        cases hrk : r kf
        · by_cases h1 : i = kf
          · have h2 : i ≠ j0 := fun h => hne (h1.symm.trans h)
            simp [toVec, hrk, Pi.single_apply, h1, h2, hne]
          · by_cases h2 : i = j0
            · simp [toVec, hrk, Pi.single_apply, h1, h2, hne.symm]
            · simp [toVec, hrk, Pi.single_apply, h1, h2]
        · by_cases h1 : i = kf
          · simp [toVec, hrk, Pi.single_apply, h1]
          · simp [toVec, hrk, Pi.single_apply, h1]
      rw [this]
      cases hrk : r kf
      · simp [dotProduct_add, dotProduct_single, toVec, hrk, hr0]
        try decide
      · simp [dotProduct_add, dotProduct_single, toVec, hrk]
    · have h1 : j ≠ kf := by intro h; subst h; simp [kf] at hj
      have h2 : j ≠ j0 := by intro h; subst h; omega
      simp [h1, h2]
  have := hsub hy
  rw [mem_parityS_iff] at this
  have := this.2 kf (le_refl _)
  simp at this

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
  classical
  let d : Word n := fun _ => false
  let o : ℕ → Word n → Word n := fun k r =>
    G (stagedList (parityS r) k).length
      (fun i : Fin (stagedList (parityS r) k).length => historyThenFallback (stagedList (parityS r) k) d i)
  let w₀ : Word n := G 0 (fun i : Fin 0 => Fin.elim0 i)
  refine ⟨w₀, o, ?_, ?_⟩
  · intro k r r' h
    have hS : stagedList (parityS r) k = stagedList (parityS r') k :=
      stagedList_congr fun j hj => parityS_congr h hj
    show G (stagedList (parityS r) k).length _ = G (stagedList (parityS r') k).length _
    rw [hS]
  · intro r hr0
    have hmono := parityS_mono r
    obtain ⟨hnodup, hmemS⟩ := stagedList_nodup_mem hmono n
    set S := stagedList (parityS r) n with hSdef
    let x : Generic.Stream (Word n) := historyThenFallback S d
    have hLeq : {y : Word n | xorOn (ones r) y = true} = {a | a ∈ S} := by
      ext y; simp only [Set.mem_setOf_eq]; rw [hmemS, parityS_n]
    have hlist : ListsExactly x {y : Word n | xorOn (ones r) y = true} S.length := by
      rw [hLeq]; exact historyThenFallback_listsExactly hnodup d
    refine ⟨x, S.length, hlist, ?_⟩
    have hrj : ∃ j : Fin n, r j = true := by
      by_contra h
      push_neg at h
      apply hr0
      funext j
      simpa using h j
    obtain ⟨jr, hjr⟩ := hrj
    let ρ : ℕ → ℕ := fun k => (stagedList (parityS r) k).length
    have hρ : ∀ k, ρ k = (parityS r k).card := fun k => length_stagedList hmono k
    have hρlt : ∀ k k', k < k' → k' ≤ n → (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) → ρ k < ρ k' := by
      intro k k' hkk' hk' hex
      rw [hρ, hρ]
      have h1 := Finset.card_lt_card (parityS_ssubset (r := r) (by omega) hex)
      have h2 := Finset.card_le_card (parityS_mono r (show k + 1 ≤ k' by omega))
      omega
    have hρpos : ∀ k, (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) → 1 ≤ ρ k := by
      intro k hex
      rw [hρ]
      exact Finset.card_pos.2 (parityS_nonempty hex)
    have hSlen : S.length = ρ n := rfl
    have hm0 : 0 < S.length := by
      rw [hSlen]
      exact hρpos n ⟨jr, jr.2, hjr⟩
    set K := (Finset.Ioo 0 n).filter fun k =>
      (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
        ¬ (xorOn (ones r) (o k r) = true ∧ ∃ j : Fin n, k ≤ (j : ℕ) ∧ o k r j = true) with hK
    have hKmem : ∀ k ∈ K, 0 < k ∧ k < n ∧ (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
        ¬ (xorOn (ones r) (o k r) = true ∧ ∃ j : Fin n, k ≤ (j : ℕ) ∧ o k r j = true) := by
      intro k hk
      rw [hK, Finset.mem_filter, Finset.mem_Ioo] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2.1, hk.2.2⟩
    have hbad : ∀ k ∈ K, ¬ Generic.CorrectAt G {y : Word n | xorOn (ones r) y = true} x (ρ k) := by
      intro k hk ⟨hc1, hc2⟩
      obtain ⟨hk0, hkn, hkex, hkc⟩ := hKmem k hk
      have hprefix : stagedList (parityS r) k <+: S := stagedList_prefix (parityS r) (show k ≤ n by omega)
      have hsample : sample x (ρ k) = parityS r k := by
        have := sample_historyThenFallback_prefix hprefix d
        show sample (historyThenFallback S d) (stagedList (parityS r) k).length = parityS r k
        rw [this]
        ext a
        rw [List.mem_toFinset]
        exact (stagedList_nodup_mem hmono k).2 a
      have hout : output G x (ρ k) = o k r := by
        show G (stagedList (parityS r) k).length
            (fun j : Fin (stagedList (parityS r) k).length => historyThenFallback S d j) =
          G (stagedList (parityS r) k).length
            (fun j : Fin (stagedList (parityS r) k).length => historyThenFallback (stagedList (parityS r) k) d j)
        congr 1
        funext j
        exact historyThenFallback_prefix_eq hprefix (List.prefix_refl _) d d j j.2
      rw [hout] at hc1 hc2
      rw [hsample] at hc2
      apply hkc
      refine ⟨hc1, ?_⟩
      by_contra hno
      push_neg at hno
      apply hc2
      rw [mem_parityS_iff]
      exact ⟨hc1, fun j hj => by simpa using hno j hj⟩
    have hinj : Set.InjOn ρ ↑K := by
      intro k hk k' hk' h
      obtain ⟨-, hkn, hkex, -⟩ := hKmem k hk
      obtain ⟨-, hkn', hkex', -⟩ := hKmem k' hk'
      rcases lt_trichotomy k k' with hlt | heq | hgt
      · have := hρlt k k' hlt (by omega) hkex; omega
      · exact heq
      · have := hρlt k' k hgt (by omega) hkex'; omega
    have hKlt : ∀ k ∈ K, ρ k < S.length := by
      intro k hk
      obtain ⟨-, hkn, hkex, -⟩ := hKmem k hk
      exact hρlt k n hkn le_rfl hkex
    by_cases hw : xorOn (ones r) w₀ = true
    · rw [if_pos hw, zero_add]
      calc K.card = (K.image ρ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((K.image ρ).filter fun t =>
              ¬ Generic.CorrectAt G {y : Word n | xorOn (ones r) y = true} x t).card := by
            apply Finset.card_le_card
            intro t ht
            refine Finset.mem_filter.2 ⟨ht, ?_⟩
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
            exact hbad k hk
        _ ≤ _ := by
            apply card_filter_le_mistakes
            intro t ht
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
            exact hKlt k hk
    · rw [if_neg hw]
      have h0 : ¬ Generic.CorrectAt G {y : Word n | xorOn (ones r) y = true} x 0 := by
        intro hc
        have hc1 := hc.1
        have hout0 : output G x 0 = w₀ := by
          show G 0 (fun i : Fin 0 => x i) = G 0 (fun i : Fin 0 => Fin.elim0 i)
          congr 1
          funext i
          exact i.elim0
        rw [hout0] at hc1
        exact hw hc1
      have hnot : 0 ∉ K.image ρ := by
        intro h
        obtain ⟨k, hk, hk0⟩ := Finset.mem_image.1 h
        obtain ⟨-, -, hkex, -⟩ := hKmem k hk
        have := hρpos k hkex
        omega
      calc 1 + K.card = (insert 0 (K.image ρ)).card := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]; ring
        _ ≤ ((insert 0 (K.image ρ)).filter fun t =>
              ¬ Generic.CorrectAt G {y : Word n | xorOn (ones r) y = true} x t).card := by
            apply Finset.card_le_card
            intro t ht
            refine Finset.mem_filter.2 ⟨ht, ?_⟩
            rcases Finset.mem_insert.1 ht with rfl | ht
            · exact h0
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
              exact hbad k hk
        _ ≤ _ := by
            apply card_filter_le_mistakes
            intro t ht
            rcases Finset.mem_insert.1 ht with rfl | ht
            · exact hm0
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
              exact hKlt k hk

/-- PE4. Corollary 24 e: summing PE3 over `r ≠ 0` and using PE1, PE2 gives a
total of at least `(n - 1) 2^(n-1)` mistakes over the `2ⁿ - 1` nonzero `r`, so
some `r` has at least `(n - 1)/2`. -/
theorem corollary_24_e_proof (hn : 1 ≤ n) (G : Generic.Generator (Word n)) :
    ∃ L ∈ parityFamily n, ∃ x m, ListsExactly x L m ∧ n ≤ 2 * mistakes G L x m + 1 := by
  classical
  obtain ⟨w₀, o, hodep, hplay⟩ := parity_staged_play G
  by_contra hcon
  push_neg at hcon
  set W := Finset.univ.filter fun r : Word n => r ≠ fun _ => false with hW
  let cond : ℕ → Word n → Prop := fun k r =>
    (∃ j : Fin n, (j : ℕ) < k ∧ r j = true) ∧
      ¬ (xorOn (ones r) (o k r) = true ∧ ∃ j : Fin n, k ≤ (j : ℕ) ∧ o k r j = true)
  let a : Word n → ℕ := fun r => if xorOn (ones r) w₀ = true then 0 else 1
  let b : Word n → ℕ := fun r => ((Finset.Ioo 0 n).filter fun k => cond k r).card
  have hper : ∀ r ∈ W, 2 * (a r + b r) + 2 ≤ n := by
    intro r hr
    have hr0 : r ≠ fun _ => false := (Finset.mem_filter.1 hr).2
    obtain ⟨x, m, hx, hle⟩ := hplay r hr0
    have h1 := hcon _ (parityTarget_mem hr0) x m hx
    have hle' : a r + b r ≤ mistakes G {y : Word n | xorOn (ones r) y = true} x m := hle
    omega
  have hWcard : W.card + 1 = 2 ^ n := by
    have h1 : W = Finset.univ.erase (fun _ => false) := by
      ext r; simp [hW]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_word]
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  -- round zero
  have hSA : 2 ^ n ≤ 2 * ∑ r ∈ W, a r + 2 := by
    have h1 := card_round_zero_mistake_ge w₀
    have h2 : ∑ r ∈ W, a r = (Finset.univ.filter fun r : Word n =>
        r ≠ (fun _ => false) ∧ xorOn (ones r) w₀ ≠ true).card := by
      have : (Finset.univ.filter fun r : Word n => r ≠ (fun _ => false) ∧ xorOn (ones r) w₀ ≠ true) =
          W.filter fun r => ¬ xorOn (ones r) w₀ = true := by
        ext r; simp [hW]
      rw [this, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro r _
      simp only [a]
      split_ifs <;> simp_all
    rw [h2]; exact h1
  have hgeom : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Ioo 0 m, 2 ^ (m - k) + 2 = 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have e1 : Finset.Ioo 0 (m + 1) = Finset.Ico 1 (m + 1) := by ext k; simp; omega
      have e2 : Finset.Ioo 0 m = Finset.Ico 1 m := by ext k; simp; omega
      rw [e1, Finset.sum_Ico_succ_top (by omega)]
      rw [e2] at ih
      have : ∑ k ∈ Finset.Ico 1 m, 2 ^ (m + 1 - k) = 2 * ∑ k ∈ Finset.Ico 1 m, 2 ^ (m - k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
        ring
      rw [this, pow_succ]
      simp
      omega
  have hSB : (n - 1) * 2 ^ n ≤ 2 * ∑ r ∈ W, b r + ∑ k ∈ Finset.Ioo 0 n, 2 ^ (n - k) := by
    have h1 : ∑ r ∈ W, b r =
        ∑ k ∈ Finset.Ioo 0 n, (Finset.univ.filter fun r : Word n => cond k r).card := by
      calc ∑ r ∈ W, b r = ∑ r ∈ W, ∑ k ∈ Finset.Ioo 0 n, (if cond k r then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro r _
            simp only [b]
            rw [Finset.card_filter]
        _ = ∑ k ∈ Finset.Ioo 0 n, ∑ r ∈ W, (if cond k r then 1 else 0) := Finset.sum_comm
        _ = ∑ k ∈ Finset.Ioo 0 n, (W.filter fun r => cond k r).card := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.card_filter]
        _ = _ := by
            apply Finset.sum_congr rfl
            intro k _
            congr 1
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hW]
            constructor
            · exact fun h => h.2
            · intro h
              refine ⟨?_, h⟩
              intro hr
              obtain ⟨j, -, hj⟩ := h.1
              rw [hr] at hj
              simp at hj
    have h2 : ∀ k ∈ Finset.Ioo 0 n, 2 ^ n ≤
        2 * (Finset.univ.filter fun r : Word n => cond k r).card + 2 ^ (n - k) := by
      intro k hk
      rw [Finset.mem_Ioo] at hk
      exact card_stage_mistake_ge hk.2 (o k) (hodep k)
    calc (n - 1) * 2 ^ n = ∑ _k ∈ Finset.Ioo 0 n, 2 ^ n := by simp [Nat.card_Ioo]
      _ ≤ ∑ k ∈ Finset.Ioo 0 n,
          (2 * (Finset.univ.filter fun r : Word n => cond k r).card + 2 ^ (n - k)) :=
          Finset.sum_le_sum h2
      _ = _ := by rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ r ∈ W, (2 * (a r + b r) + 2) ≤ ∑ _r ∈ W, n := Finset.sum_le_sum hper
  have h4 : 2 * ∑ r ∈ W, a r + 2 * ∑ r ∈ W, b r + 2 * W.card ≤ n * W.card := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h3
    rw [mul_comm n]
    linarith
  have hfinal : ∀ (n T Wc SA SB Gs : ℕ), 1 ≤ n → T = Wc + 1 → 2 ≤ T → T ≤ 2 * SA + 2 →
      (n - 1) * T ≤ 2 * SB + Gs → Gs + 2 = T → 2 * SA + 2 * SB + 2 * Wc ≤ n * Wc → False := by
    intro n T Wc SA SB Gs hn hT hT2 hA hB hG hs
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    subst hT
    simp only [Nat.add_sub_cancel] at hB
    nlinarith
  have hT2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact hfinal n (2 ^ n) W.card (∑ r ∈ W, a r) (∑ r ∈ W, b r) (∑ k ∈ Finset.Ioo 0 n, 2 ^ (n - k))
    hn hWcard.symm hT2 hSA hSB (hgeom n hn) h4