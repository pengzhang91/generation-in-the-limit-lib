import GenLimit.Paper34_PolynomialTimeMistakeBounded.Examples

/-!
# Paper 34 proofs: elementary facts about plays

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, Definition 5.

Facts about finite listings (`ListsExactly`) and the mistake count used by
every bound of the paper: the listed words lie in the language, the seen words
of a play, the mistake count as a filtered count, its dependence on a prefix
only, and extension of a listing of a sublanguage. The paper-independent facts
first proved here now live in `GenLimit.Support.StagedHistories`
(`sample_succ_eq_insert`) and `GenLimit.Support.CountingEstimates`
(`card_filter_add_le_of_rank`).
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u}

/-! ## Listings -/

/-- P1. A listed word lies in the language. -/
theorem listsExactly_mem {x : Generic.Stream α} {L : Generic.Language α} {m i : ℕ}
    (hx : ListsExactly x L m) (hi : i < m) : x i ∈ L := by
  rw [← hx.2]
  exact ⟨i, hi, rfl⟩

/-- P2. The words seen before round `i ≤ m` lie in the language. -/
theorem listsExactly_sample_subset {x : Generic.Stream α} {L : Generic.Language α} {m i : ℕ}
    (hx : ListsExactly x L m) (hi : i ≤ m) : (↑(sample x i) : Set α) ⊆ L := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := mem_sample_iff.mp (Finset.mem_coe.mp hy)
  exact listsExactly_mem hx (by omega)

/-- P3. The word listed at round `i < m` has not been seen before. -/
theorem listsExactly_not_mem_sample {x : Generic.Stream α} {L : Generic.Language α} {m i : ℕ}
    (hx : ListsExactly x L m) (hi : i < m) : x i ∉ sample x i := by
  intro h
  obtain ⟨j, hj, hji⟩ := mem_sample_iff.mp h
  have := hx.1 (Set.mem_Iio.2 (show j < m by omega)) (Set.mem_Iio.2 hi) hji
  omega

/-- P4. After the last round every word of the language has been seen. -/
theorem listsExactly_sample_eq {x : Generic.Stream α} {L : Generic.Language α} {m : ℕ}
    (hx : ListsExactly x L m) : (↑(sample x m) : Set α) = L := by
  rw [← hx.2]
  ext y
  simp only [Finset.mem_coe, mem_sample_iff, Set.mem_image, Set.mem_Iio]

/-- P6. Every finite language has a listing (over a nonempty type). -/
theorem exists_listsExactly [Nonempty α] {L : Generic.Language α} (hL : L.Finite) :
    ∃ x : Generic.Stream α, ListsExactly x L L.ncard := by
  classical
  let e := hL.toFinset.equivFin
  have hk : L.ncard = hL.toFinset.card := Set.ncard_eq_toFinset_card L hL
  refine ⟨fun i => if h : i < hL.toFinset.card then ((e.symm ⟨i, h⟩ : hL.toFinset) : α)
    else Classical.arbitrary α, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a < hL.toFinset.card := by simpa [hk] using ha
    have hb' : b < hL.toFinset.card := by simpa [hk] using hb
    simp only [dif_pos ha', dif_pos hb'] at hab
    have := e.symm.injective (Subtype.ext hab)
    simpa using this
  · ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < hL.toFinset.card := by simpa [hk] using hi
      simp only [dif_pos hi']
      exact (Set.Finite.mem_toFinset hL).1 (e.symm ⟨i, hi'⟩).2
    · intro hy
      have hy' : y ∈ hL.toFinset := (Set.Finite.mem_toFinset hL).2 hy
      refine ⟨(e ⟨y, hy'⟩ : ℕ), ?_, ?_⟩
      · rw [Set.mem_Iio, hk]; exact (e ⟨y, hy'⟩).2
      · have h2 : (e ⟨y, hy'⟩ : ℕ) < hL.toFinset.card := (e ⟨y, hy'⟩).2
        simp only [dif_pos h2]
        simp

/-- P7. Over a finite type, a listing of `A ⊆ B` extends to a listing of `B` that
agrees with it on the first `m` rounds (the step of Lemma 13 that the paper
leaves implicit). -/
theorem exists_listsExactly_extend [Finite α] {x : Generic.Stream α} {A B : Generic.Language α}
    {m : ℕ} (hx : ListsExactly x A m) (hAB : A ⊆ B) :
    ∃ x' : Generic.Stream α, (∀ i < m, x' i = x i) ∧ ListsExactly x' B B.ncard := by
  classical
  haveI : Nonempty α := ⟨x 0⟩
  obtain ⟨y, hy⟩ := exists_listsExactly (L := B \ A) (Set.toFinite _)
  have hmA : m = A.ncard := by
    rw [← hx.2, Set.ncard_image_of_injOn hx.1]; rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  refine ⟨fun i => if i < m then x i else y (i - m), fun i hi => by simp [hi], ?_, ?_⟩
  · have hcard : B.ncard = m + (B \ A).ncard := by
      rw [hmA, ← Set.ncard_union_eq (Set.disjoint_sdiff_right) (Set.toFinite _) (Set.toFinite _),
        Set.union_diff_cancel hAB]
    rw [hcard]
    intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    by_cases h1 : a < m <;> by_cases h2 : b < m
    · simp only [if_pos h1, if_pos h2] at hab
      exact hx.1 (Set.mem_Iio.2 h1) (Set.mem_Iio.2 h2) hab
    · simp only [if_pos h1, if_neg h2] at hab
      exfalso
      have h3 : y (b - m) ∈ B \ A := by
        rw [← hy.2]; exact ⟨b - m, by simp; omega, rfl⟩
      apply h3.2
      rw [← hab, ← hx.2]; exact ⟨a, h1, rfl⟩
    · simp only [if_neg h1, if_pos h2] at hab
      exfalso
      have h3 : y (a - m) ∈ B \ A := by
        rw [← hy.2]; exact ⟨a - m, by simp; omega, rfl⟩
      apply h3.2
      rw [hab, ← hx.2]; exact ⟨b, h2, rfl⟩
    · simp only [if_neg h1, if_neg h2] at hab
      have := hy.1 (Set.mem_Iio.2 (show a - m < (B \ A).ncard by omega))
        (Set.mem_Iio.2 (show b - m < (B \ A).ncard by omega)) hab
      omega
  · have hcard : B.ncard = m + (B \ A).ncard := by
      rw [hmA, ← Set.ncard_union_eq (Set.disjoint_sdiff_right) (Set.toFinite _) (Set.toFinite _),
        Set.union_diff_cancel hAB]
    rw [hcard]
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [Set.mem_Iio] at hi
      by_cases h1 : i < m
      · simp only [if_pos h1]
        exact hAB (by rw [← hx.2]; exact ⟨i, h1, rfl⟩)
      · simp only [if_neg h1]
        have : y (i - m) ∈ B \ A := by
          rw [← hy.2]; exact ⟨i - m, by simp; omega, rfl⟩
        exact this.1
    · intro hz
      by_cases hzA : z ∈ A
      · rw [← hx.2] at hzA
        obtain ⟨i, hi, rfl⟩ := hzA
        exact ⟨i, by simp at hi ⊢; omega, by simp [show i < m from hi]⟩
      · have : z ∈ B \ A := ⟨hz, hzA⟩
        rw [← hy.2] at this
        obtain ⟨i, hi, rfl⟩ := this
        simp only [Set.mem_Iio] at hi
        exact ⟨m + i, by simp; omega, by simp⟩

/-! ## The mistake count -/

open Classical in
/-- P8. The mistake count is the number of rounds `i < m` that are not correct. -/
theorem mistakes_eq_card (G : Generic.Generator α) (L : Generic.Language α)
    (x : Generic.Stream α) (m : ℕ) :
    mistakes G L x m = ((Finset.range m).filter fun i => ¬ Generic.CorrectAt G L x i).card := by
  unfold mistakes MistakeBounded.mistakeCount mistakeTrace
  congr 1
  ext i
  simp

/-- P9. The mistake count grows with the horizon. -/
theorem mistakes_mono (G : Generic.Generator α) (L : Generic.Language α) (x : Generic.Stream α)
    {k k' : ℕ} (h : k ≤ k') : mistakes G L x k ≤ mistakes G L x k' :=
  MistakeBounded.mistakeCount_mono _ h

/-- P10. If every round outside `P` is correct, the mistakes are at most the
number of rounds in `P`. -/
theorem mistakes_le_card_filter {G : Generic.Generator α} {L : Generic.Language α}
    {x : Generic.Stream α} {m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ i < m, ¬ P i → Generic.CorrectAt G L x i) :
    mistakes G L x m ≤ ((Finset.range m).filter P).card := by
  classical
  rw [mistakes_eq_card]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1, by_contra fun hP => hi.2 (h i hi.1 hP)⟩

/-- P11. Wrong rounds inside the play bound the mistake count from below. -/
theorem card_filter_le_mistakes {G : Generic.Generator α} {L : Generic.Language α}
    {x : Generic.Stream α} {m : ℕ} (R : Finset ℕ) (hR : ∀ i ∈ R, i < m)
    [DecidablePred fun i => ¬ Generic.CorrectAt G L x i] :
    (R.filter fun i => ¬ Generic.CorrectAt G L x i).card ≤ mistakes G L x m := by
  classical
  rw [mistakes_eq_card]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hR i hi.1, hi.2⟩

/-- P12. The mistakes of the first `m` rounds depend only on the first `m`
listed words. -/
theorem mistakes_congr_prefix (G : Generic.Generator α) (L : Generic.Language α)
    {x x' : Generic.Stream α} {m : ℕ} (h : ∀ i < m, x' i = x i) :
    mistakes G L x' m = mistakes G L x m := by
  classical
  rw [mistakes_eq_card, mistakes_eq_card]
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  have hout : output G x' i = output G x i := by
    unfold output
    congr 1
    funext j
    exact h j (by omega)
  have hs : sample x' i = sample x i := sample_eq_of_eq_on_prefix fun j hj => h j (by omega)
  simp only [Generic.CorrectAt, hout, hs]

end GenLimit.PolynomialTimeMistakeBounded.Proofs
