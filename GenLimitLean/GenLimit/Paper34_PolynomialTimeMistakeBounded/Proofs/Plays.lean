import GenLimit.Paper34_PolynomialTimeMistakeBounded.Examples

/-!
# Paper 34 proofs: elementary facts about plays

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, Definition 5.

Facts about finite listings (`ListsExactly`) and the mistake count used by
every bound of the paper: the listed words lie in the language, the seen words
of a play, the mistake count as a filtered count, its dependence on a prefix
only, extension of a listing of a sublanguage, and a counting lemma for a rank
that strictly grows at selected rounds.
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

/-- P5. One more round adds the listed word to the seen words. -/
theorem sample_succ_eq_insert [DecidableEq α] (x : Generic.Stream α) (i : ℕ) :
    sample x (i + 1) = insert (x i) (sample x i) := by
  ext y
  simp only [Finset.mem_insert, mem_sample_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inr ⟨j, hj, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self i, rfl⟩
    · exact ⟨j, by omega, rfl⟩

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

/-! ## Counting rounds where a rank grows -/

/-- P13. If a rank `r` never decreases on `[a, b)` and strictly increases at the
rounds of `E`, then the number of such rounds plus `r a` is at most `r b`. -/
theorem card_filter_add_le_of_rank (E : ℕ → Prop) [DecidablePred E] (r : ℕ → ℕ) {a b : ℕ}
    (hab : a ≤ b) (hmono : ∀ i, a ≤ i → i < b → r i ≤ r (i + 1))
    (hstrict : ∀ i, a ≤ i → i < b → E i → r i < r (i + 1)) :
    ((Finset.Ico a b).filter E).card + r a ≤ r b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      have ih' := ih (fun i h1 h2 => hmono i h1 (by omega)) (fun i h1 h2 => hstrict i h1 (by omega))
      rw [show Finset.Ico a (b + 1) = insert b (Finset.Ico a b) from
        (Finset.insert_Ico_right_eq_Ico_succ hab).symm]
      by_cases hE : E b
      · rw [Finset.filter_insert, if_pos hE, Finset.card_insert_of_notMem (by simp)]
        have := hstrict b hab (by omega) hE
        omega
      · rw [Finset.filter_insert, if_neg hE]
        have := hmono b hab (by omega)
        omega

end GenLimit.PolynomialTimeMistakeBounded.Proofs
