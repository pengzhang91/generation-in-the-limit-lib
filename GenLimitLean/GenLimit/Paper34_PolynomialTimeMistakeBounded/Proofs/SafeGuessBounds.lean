import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Supporting
import GenLimit.Support.CountingEstimates
import GenLimit.Support.StagedHistories

/-!
# Paper 34 proofs: mistake bounds of the safe-guess rule (Propositions 7–10)

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, pp. 6–7.

A safe-guess generator errs only at exhausted rounds, where the core of the seen
words has no unseen word (`versionSpaceGuess_mistakes_le_exhausted`). At an
exhausted round `i < m` the next listed word lies outside the core, so a rank
of the seen words that grows whenever a word outside the core is added grows
strictly. The generic bound (SG1): round 0 plus at most `R` exhausted rounds
afterwards, for a rank bounded by `R` inside every language of the family.

The four ranks, one per family:
* Proposition 7: the number of positions where the seen words disagree (`≤ n`);
* Proposition 8: the dimension of their affine span over `𝔽₂` (`≤ n - 1`);
* Proposition 9: the number of occupied weight levels minus one (`≤ n`);
* Proposition 10: `(2n)²` minus the number of 2-clauses true on all seen words
  (`≤ 4n²`).
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded GenLimit.PolynomialTimeMistakeBounded.Results

universe u

variable {α : Type u} {n : ℕ}

/-- SG1. The generic rank bound for safe-guess generators. -/
theorem versionSpaceGuess_mistakes_le_of_rank [DecidableEq α] {F : Generic.LanguageClass α}
    {G : Generic.Generator α} (hG : VersionSpaceGuess F G) (r : Finset α → ℕ) (R : ℕ)
    (hmono : ∀ L ∈ F, ∀ S T : Finset α, S.Nonempty → S ⊆ T → (↑T : Set α) ⊆ L → r S ≤ r T)
    (hstrict : ∀ L ∈ F, ∀ (S : Finset α) (y : α), S.Nonempty → (↑S : Set α) ⊆ L → y ∈ L →
      y ∉ commonCore F S → r S < r (insert y S))
    (hbound : ∀ L ∈ F, ∀ S : Finset α, S.Nonempty → (↑S : Set α) ⊆ L → r S ≤ R) :
    MistakeBoundedOn G F (R + 1) := by
  classical
  intro L hL x m hx
  refine (Results.versionSpaceGuess_mistakes_le_exhausted hG hL hx).trans ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let E : ℕ → Prop := fun i => commonCore F (sample x i) ⊆ ↑(sample x i)
  show ((Finset.range m).filter E).card ≤ R + 1
  have hne : ∀ i, 1 ≤ i → (sample x i).Nonempty := by
    intro i hi
    refine ⟨x 0, ?_⟩
    rw [mem_sample_iff]
    exact ⟨0, hi, rfl⟩
  have hsub : (Finset.range m).filter E ⊆ insert 0 ((Finset.Ico 1 m).filter E) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    by_cases h0 : i = 0
    · simp [h0]
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hi.1⟩, hi.2⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h13 := Support.CountingEstimates.card_filter_add_le_of_rank E (fun i => r (sample x i)) (a := 1) (b := m) hm
    (fun i h1 h2 => hmono L hL _ _ (hne i h1) (sample_mono (Nat.le_succ i))
      (listsExactly_sample_subset hx (by omega)))
    (fun i h1 h2 hE => by
      have hxi := listsExactly_mem hx h2
      have hxs := listsExactly_not_mem_sample hx h2
      have := hstrict L hL (sample x i) (x i) (hne i h1) (listsExactly_sample_subset hx h2.le)
        hxi (fun hc => hxs (Finset.mem_coe.1 (hE hc)))
      show r (sample x i) < r (sample x (i + 1))
      rw [Support.StagedHistories.sample_succ_eq_insert]
      exact this)
  beta_reduce at h13
  have hb := hbound L hL (sample x m) (hne m hm) (listsExactly_sample_subset hx le_rfl)
  omega

/-! ## Proposition 7: conjunctions of literals -/

/-- The positions where the seen words do not all agree (the complement of the
paper's set `P`). -/
def splitPositions (S : Finset (Word n)) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ s ∈ S, ∃ s' ∈ S, s j ≠ s' j

/-- CJ1. More seen words disagree in more positions. -/
theorem splitPositions_mono {S T : Finset (Word n)} (h : S ⊆ T) :
    splitPositions S ⊆ splitPositions T := by
  intro j hj
  simp only [splitPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨s, hs, s', hs', hne⟩ := hj
  exact ⟨s, h hs, s', h hs', hne⟩

/-- CJ2. Adding a word outside the subcube spanned by nonempty seen words splits
a new position (uses `commonCore_conjunctionFamily`). -/
theorem card_splitPositions_lt_insert {S : Finset (Word n)} {y : Word n} (hS : S.Nonempty)
    (hy : y ∉ commonCore (conjunctionFamily n) S) :
    (splitPositions S).card < (splitPositions (insert y S)).card := by
  rw [commonCore_conjunctionFamily] at hy
  simp only [Set.mem_setOf_eq, not_forall] at hy
  obtain ⟨j, b, hall, hyj⟩ := hy
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (splitPositions_mono (Finset.subset_insert y S))]
  obtain ⟨s, hs⟩ := hS
  refine ⟨j, ?_, ?_⟩
  · simp only [splitPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, Finset.mem_insert_self y S, s, Finset.mem_insert_of_mem hs,
      by rw [hall s hs]; exact hyj⟩
  · simp only [splitPositions, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro t ht t' ht' hne
    exact hne (by rw [hall t ht, hall t' ht'])

/-- CJ3. At most `n` positions. -/
theorem card_splitPositions_le (S : Finset (Word n)) : (splitPositions S).card ≤ n := by
  simpa using Finset.card_le_univ (splitPositions S)

/-! ## Proposition 9: symmetric functions -/

/-- The number of occupied weight levels minus one. -/
def levelRank (S : Finset (Word n)) : ℕ := (S.image weight).card - 1

/-- SY1. More seen words occupy more levels. -/
theorem levelRank_mono {S T : Finset (Word n)} (h : S ⊆ T) : levelRank S ≤ levelRank T := by
  unfold levelRank
  have := Finset.card_le_card (Finset.image_subset_image (f := weight) h)
  omega

/-- SY2. Adding a word outside the occupied levels of nonempty seen words opens
a new level (uses `commonCore_symmetricFamily`). -/
theorem levelRank_lt_insert {S : Finset (Word n)} {y : Word n} (hS : S.Nonempty)
    (hy : y ∉ commonCore (symmetricFamily n) S) : levelRank S < levelRank (insert y S) := by
  rw [commonCore_symmetricFamily] at hy
  simp only [Set.mem_setOf_eq, not_exists, not_and] at hy
  unfold levelRank
  rw [Finset.image_insert, Finset.card_insert_of_notMem]
  · have : 0 < (S.image weight).card := Finset.card_pos.2 (hS.image _)
    omega
  · intro hmem
    obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp hmem
    exact hy s hs hsw

/-- SY3. There are `n + 1` levels. -/
theorem levelRank_le (S : Finset (Word n)) : levelRank S ≤ n := by
  unfold levelRank
  have hsub : S.image weight ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have : weight x ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    omega
  have := Finset.card_le_card hsub
  simp only [Finset.card_range] at this
  omega

/-! ## Proposition 10: 2-CNFs -/

open Classical in
/-- The 2-clauses true on every seen word (the clauses of the paper's `ϕᵢ`). -/
noncomputable def consistentClauses (S : Finset (Word n)) : Finset (Clause2 n) :=
  Finset.univ.filter fun c : Clause2 n => ∀ s ∈ S, c.Holds s

/-- `(2n)²` minus the number of clauses of `ϕᵢ`. -/
noncomputable def clauseRank (S : Finset (Word n)) : ℕ :=
  (2 * n) ^ 2 - (consistentClauses S).card

/-- TC1. More seen words leave fewer clauses. -/
theorem clauseRank_mono {S T : Finset (Word n)} (h : S ⊆ T) : clauseRank S ≤ clauseRank T := by
  unfold clauseRank
  have : (consistentClauses T).card ≤ (consistentClauses S).card := by
    apply Finset.card_le_card
    intro c hc
    simp only [consistentClauses, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact fun s hs => hc s (h hs)
  omega

/-- TC2. Adding a word that falsifies `ϕᵢ` removes a clause (uses
`commonCore_twoCNFFamily`). -/
theorem clauseRank_lt_insert {S : Finset (Word n)} {y : Word n}
    (hy : y ∉ commonCore (twoCNFFamily n) S) : clauseRank S < clauseRank (insert y S) := by
  unfold clauseRank
  rw [commonCore_twoCNFFamily] at hy
  simp only [twoCNFLanguage, Set.mem_setOf_eq, not_forall] at hy
  obtain ⟨c, hc, hcy⟩ := hy
  have hsub : consistentClauses (insert y S) ⊂ consistentClauses S := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨c, hc, ?_⟩
      simp only [consistentClauses, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, forall_eq_or_imp]
      exact fun h => hcy h.1
    · intro d hd
      simp only [consistentClauses, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, forall_eq_or_imp] at hd ⊢
      exact hd.2
  have h1 := Finset.card_lt_card hsub
  have h2 : (consistentClauses S).card ≤ (2 * n) ^ 2 := by
    rw [← card_clause2]
    exact Finset.card_le_univ _
  omega

/-- TC3. The rank is at most `4n²`. -/
theorem clauseRank_le (S : Finset (Word n)) : clauseRank S ≤ 4 * n ^ 2 := by
  unfold clauseRank
  have : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
  omega

end GenLimit.PolynomialTimeMistakeBounded.Proofs
