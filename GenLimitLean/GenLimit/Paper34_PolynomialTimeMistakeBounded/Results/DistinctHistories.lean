import GenLimit.Paper34_PolynomialTimeMistakeBounded.Results.Overview

/-!
# Paper 34: supporting lemmas adopted from the step-5 audit

New declarations only; the frozen `Results.Overview` statements are unchanged.

* Rules on histories of distinct words suffice. The Overview statements
  require the safe-guess rule (and `MinCountRule`) on every history. Only
  histories of distinct words occur in a play, and a generator that follows the
  rule on those has the same bound (`bound_of_rule_on_injective_histories`,
  `proposition_7_on_plays`, ..., `theorem_11_on_plays`). This justifies the
  "harmless strengthening" in the PaperMap.
* Propositions 7 and 9 with the paper's bound `n`, not only `n + 1`
  (`proposition_7_sharp`, `proposition_9_sharp`).
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Results

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u
variable {α : Type u}

/-! ## 1. The rule only matters on histories of distinct words -/

/-- If some bound holds for every generator that follows the safe-guess rule on
all histories, it holds for every generator that follows it on histories of
distinct words. -/
theorem bound_of_rule_on_injective_histories [Nonempty α] {F : LanguageClass α} {e : ℕ}
    (hbound : ∀ G : Generator α, VersionSpaceGuess F G → MistakeBoundedOn G F e)
    (G : Generator α)
    (hG : ∀ t (xs : Fin t → α), Function.Injective xs →
      (∃ y ∈ commonCore F (sequenceSample xs), y ∉ sequenceSample xs) →
        G t xs ∈ commonCore F (sequenceSample xs) ∧ G t xs ∉ sequenceSample xs) :
    MistakeBoundedOn G F e := by
  classical
  obtain ⟨G0, hG0⟩ := exists_versionSpaceGuess F
  let G' : Generator α := fun t xs => if Function.Injective xs then G t xs else G0 t xs
  have hG' : VersionSpaceGuess F G' := by
    intro t xs h
    by_cases hi : Function.Injective xs
    · simp only [G', if_pos hi]; exact hG t xs hi h
    · simp only [G', if_neg hi]; exact hG0 t xs h
  intro L hL x m hx
  have heq : mistakes G' L x m = mistakes G L x m := by
    rw [Proofs.mistakes_eq_card, Proofs.mistakes_eq_card]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    have hinj : Function.Injective (fun j : Fin i => x j) := by
      intro a b hab
      exact Fin.ext (hx.1 (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) hab)
    have hout : output G' x i = output G x i := by
      simp only [output, G', if_pos hinj]
    simp only [CorrectAt, hout]
  rw [← heq]
  exact hbound G' hG' L hL x m hx

/-- Proposition 7 for generators that follow the rule only on plays. -/
theorem proposition_7_on_plays (n : ℕ) (G : Generator (Word n))
    (hG : ∀ t (xs : Fin t → Word n), Function.Injective xs →
      (∃ y ∈ commonCore (conjunctionFamily n) (sequenceSample xs), y ∉ sequenceSample xs) →
        G t xs ∈ commonCore (conjunctionFamily n) (sequenceSample xs) ∧ G t xs ∉ sequenceSample xs) :
    MistakeBoundedOn G (conjunctionFamily n) (n + 1) :=
  bound_of_rule_on_injective_histories (proposition_7 n).2 G hG

/-- Proposition 8 for generators that follow the rule only on plays. -/
theorem proposition_8_on_plays (n : ℕ) (G : Generator (Word n))
    (hG : ∀ t (xs : Fin t → Word n), Function.Injective xs →
      (∃ y ∈ commonCore (parityFamily n) (sequenceSample xs), y ∉ sequenceSample xs) →
        G t xs ∈ commonCore (parityFamily n) (sequenceSample xs) ∧ G t xs ∉ sequenceSample xs) :
    MistakeBoundedOn G (parityFamily n) n :=
  bound_of_rule_on_injective_histories (proposition_8 n).2 G hG

/-- Proposition 9 for generators that follow the rule only on plays. -/
theorem proposition_9_on_plays (n : ℕ) (G : Generator (Word n))
    (hG : ∀ t (xs : Fin t → Word n), Function.Injective xs →
      (∃ y ∈ commonCore (symmetricFamily n) (sequenceSample xs), y ∉ sequenceSample xs) →
        G t xs ∈ commonCore (symmetricFamily n) (sequenceSample xs) ∧ G t xs ∉ sequenceSample xs) :
    MistakeBoundedOn G (symmetricFamily n) (n + 1) :=
  bound_of_rule_on_injective_histories (proposition_9 n).2 G hG

/-- Proposition 10 for generators that follow the rule only on plays. -/
theorem proposition_10_on_plays (n : ℕ) (G : Generator (Word n))
    (hG : ∀ t (xs : Fin t → Word n), Function.Injective xs →
      (∃ y ∈ commonCore (twoCNFFamily n) (sequenceSample xs), y ∉ sequenceSample xs) →
        G t xs ∈ commonCore (twoCNFFamily n) (sequenceSample xs) ∧ G t xs ∉ sequenceSample xs) :
    MistakeBoundedOn G (twoCNFFamily n) (4 * n ^ 2 + 1) :=
  bound_of_rule_on_injective_histories (proposition_10 n).2 G hG

/-! ## 8. Proposition 9: the printed bound `n` holds -/

open Classical in
/-- Every safe-guess generator makes at most `n` mistakes on symmetric functions
(the paper's proof says "at most n"; `proposition_9` states `n + 1`). Round 0
can only be a mistake when the target misses a weight level, and then at most
`n` levels are ever occupied. -/
theorem proposition_9_sharp (n : ℕ) (G : Generator (Word n))
    (hG : VersionSpaceGuess (symmetricFamily n) G) :
    MistakeBoundedOn G (symmetricFamily n) n := by
  intro L hL x m hx
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := mistakes_le G L x 0
    omega
  let E : ℕ → Prop := fun i => commonCore (symmetricFamily n) (sample x i) ⊆ ↑(sample x i)
  let P : ℕ → Prop := fun i => E i ∧ (i = 0 → L ≠ Set.univ)
  have hcorr : ∀ i < m, ¬ P i → CorrectAt G L x i := by
    intro i hi hP
    by_cases hE : E i
    · have h0 : i = 0 ∧ L = Set.univ := by
        by_contra hc
        exact hP ⟨hE, fun hi0 hLu => hc ⟨hi0, hLu⟩⟩
      obtain ⟨rfl, rfl⟩ := h0
      refine ⟨Set.mem_univ _, ?_⟩
      simp [sample]
    · refine versionSpaceGuess_correctAt hG hL (Proofs.listsExactly_sample_subset hx hi.le) ?_
      by_contra hfree
      push_neg at hfree
      exact hE fun y hy => Finset.mem_coe.2 (hfree y hy)
  refine (Proofs.mistakes_le_card_filter P hcorr).trans ?_
  have hne : ∀ i, 1 ≤ i → (sample x i).Nonempty := fun i hi =>
    ⟨x 0, mem_sample_iff.2 ⟨0, hi, rfl⟩⟩
  have hrank := GenLimit.Support.CountingEstimates.card_filter_add_le_of_rank E
    (fun i => Proofs.levelRank (sample x i)) (a := 1) (b := m) hm
    (fun i _ _ => Proofs.levelRank_mono (sample_mono (Nat.le_succ i)))
    (fun i h1 h2 hEi => by
      have hxs := Proofs.listsExactly_not_mem_sample hx h2
      have := Proofs.levelRank_lt_insert (hne i h1) (y := x i)
        (fun hc => hxs (Finset.mem_coe.1 (hEi hc)))
      show _ < Proofs.levelRank (sample x (i + 1))
      rw [GenLimit.Support.StagedHistories.sample_succ_eq_insert]
      exact this)
  beta_reduce at hrank
  by_cases hLu : L = Set.univ
  · have hsub : (Finset.range m).filter P ⊆ (Finset.Ico 1 m).filter E := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, P] at hi ⊢
      refine ⟨⟨?_, hi.1⟩, hi.2.1⟩
      by_contra h0
      exact hi.2.2 (by omega) hLu
    have h1 := Finset.card_le_card hsub
    have h2 := Proofs.levelRank_le (n := n) (sample x m)
    omega
  · have hsub : (Finset.range m).filter P ⊆ insert 0 ((Finset.Ico 1 m).filter E) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, P] at hi
      by_cases h0 : i = 0
      · simp [h0]
      · apply Finset.mem_insert_of_mem
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, hi.1⟩, hi.2.1⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    obtain ⟨y, hy⟩ : ∃ y, y ∉ L := by
      by_contra h
      push_neg at h
      exact hLu (Set.eq_univ_of_forall h)
    have hsm : (↑(sample x m) : Set (Word n)) = L := Proofs.listsExactly_sample_eq hx
    have himg : (sample x m).image weight ⊆ (Finset.range (n + 1)).erase (weight y) := by
      intro k hk
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hk
      have hsL : s ∈ L := by rw [← hsm]; exact hs
      refine Finset.mem_erase.2 ⟨fun hsy => hy ?_, ?_⟩
      · obtain ⟨σ, rfl⟩ := Proofs.exists_perm_of_weight_eq hsy
        exact (hL σ s).2 hsL
      · rw [Finset.mem_range]
        have : weight s ≤ n := (Finset.card_filter_le _ _).trans (by simp)
        omega
    have hwy : weight y ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have : weight y ≤ n := (Finset.card_filter_le _ _).trans (by simp)
      omega
    have hcard := Finset.card_le_card himg
    rw [Finset.card_erase_of_mem hwy, Finset.card_range] at hcard
    have hpos : 0 < ((sample x m).image weight).card :=
      Finset.card_pos.2 ((hne m hm).image _)
    have hlr : Proofs.levelRank (sample x m) + 1 ≤ n := by
      unfold Proofs.levelRank
      omega
    omega

open Classical in
/-- Proposition 7 likewise: every safe-guess generator makes at most `n` mistakes
on conjunctions of literals (`proposition_7` states `n + 1`). -/
theorem proposition_7_sharp (n : ℕ) (G : Generator (Word n))
    (hG : VersionSpaceGuess (conjunctionFamily n) G) :
    MistakeBoundedOn G (conjunctionFamily n) n := by
  intro L hL x m hx
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := mistakes_le G L x 0
    omega
  let E : ℕ → Prop := fun i => commonCore (conjunctionFamily n) (sample x i) ⊆ ↑(sample x i)
  let P : ℕ → Prop := fun i => E i ∧ (i = 0 → L ≠ Set.univ)
  have hcorr : ∀ i < m, ¬ P i → CorrectAt G L x i := by
    intro i hi hP
    by_cases hE : E i
    · have h0 : i = 0 ∧ L = Set.univ := by
        by_contra hc
        exact hP ⟨hE, fun hi0 hLu => hc ⟨hi0, hLu⟩⟩
      obtain ⟨rfl, rfl⟩ := h0
      refine ⟨Set.mem_univ _, ?_⟩
      simp [sample]
    · refine versionSpaceGuess_correctAt hG hL (Proofs.listsExactly_sample_subset hx hi.le) ?_
      by_contra hfree
      push_neg at hfree
      exact hE fun y hy => Finset.mem_coe.2 (hfree y hy)
  refine (Proofs.mistakes_le_card_filter P hcorr).trans ?_
  have hne : ∀ i, 1 ≤ i → (sample x i).Nonempty := fun i hi =>
    ⟨x 0, mem_sample_iff.2 ⟨0, hi, rfl⟩⟩
  have hrank := GenLimit.Support.CountingEstimates.card_filter_add_le_of_rank E
    (fun i => (Proofs.splitPositions (sample x i)).card) (a := 1) (b := m) hm
    (fun i _ _ => Finset.card_le_card (Proofs.splitPositions_mono (sample_mono (Nat.le_succ i))))
    (fun i h1 h2 hEi => by
      have hxs := Proofs.listsExactly_not_mem_sample hx h2
      have := Proofs.card_splitPositions_lt_insert (hne i h1) (y := x i)
        (fun hc => hxs (Finset.mem_coe.1 (hEi hc)))
      show _ < (Proofs.splitPositions (sample x (i + 1))).card
      rw [GenLimit.Support.StagedHistories.sample_succ_eq_insert]
      exact this)
  beta_reduce at hrank
  by_cases hLu : L = Set.univ
  · have hsub : (Finset.range m).filter P ⊆ (Finset.Ico 1 m).filter E := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, P] at hi ⊢
      refine ⟨⟨?_, hi.1⟩, hi.2.1⟩
      by_contra h0
      exact hi.2.2 (by omega) hLu
    have h1 := Finset.card_le_card hsub
    have h2 := Proofs.card_splitPositions_le (n := n) (sample x m)
    omega
  · have hsub : (Finset.range m).filter P ⊆ insert 0 ((Finset.Ico 1 m).filter E) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, P] at hi
      by_cases h0 : i = 0
      · simp [h0]
      · apply Finset.mem_insert_of_mem
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, hi.1⟩, hi.2.1⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    obtain ⟨ρ, rfl⟩ := hL
    -- some position is fixed, otherwise the subcube is everything
    obtain ⟨j, b, hjb⟩ : ∃ j b, ρ j = some b := by
      by_contra h
      push_neg at h
      apply hLu
      ext y
      simp only [subcube, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro j b hb
      exact absurd hb (h j b)
    have hsm : (↑(sample x m) : Set (Word n)) = subcube ρ := Proofs.listsExactly_sample_eq hx
    have hsplit : Proofs.splitPositions (sample x m) ⊆ Finset.univ.erase j := by
      intro k hk
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      simp only [Proofs.splitPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨s, hs, s', hs', hne'⟩ := hk
      have hs1 : s ∈ subcube ρ := by rw [← hsm]; exact hs
      have hs2 : s' ∈ subcube ρ := by rw [← hsm]; exact hs'
      exact hne' ((hs1 k b hjb).trans (hs2 k b hjb).symm)
    have hcard := Finset.card_le_card hsplit
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact j.elim0)
    omega

/-! ## 9. Theorem 11: the rule only matters on histories of distinct words -/

section MinCountPatch

variable {n : ℕ}

open Classical in
/-- `G` on histories of distinct words; the rule of Theorem 11 (with counters of
the patched generator itself) on all other histories. -/
noncomputable def patchGen (G : Generator (Word n)) : ∀ t : ℕ, (Fin t → Word n) → Word n
  | t, h =>
    if Function.Injective h then G t h else
    if _h1 : ∃ s ∈ sequenceSample h, ∃ y, s ≤ y ∧ y ∉ sequenceSample h then
      Classical.epsilon fun y => y ∉ sequenceSample h ∧ ∃ s ∈ sequenceSample h, s ≤ y
    else if _h2 : UpClosedSample (sequenceSample h) ∧ ∃ y, y ∉ sequenceSample h then
      Classical.epsilon fun w =>
        Maximal (fun y => y ∉ sequenceSample h) w ∧
          ∀ w', Maximal (fun y => y ∉ sequenceSample h) w' →
            (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  patchGen G j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w).card ≤
              (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  patchGen G j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w').card
    else fun _ => false
termination_by t => t
decreasing_by all_goals exact Fin.is_lt _

open Classical in
theorem patchGen_unfold (G : Generator (Word n)) (t : ℕ) (h : Fin t → Word n) :
    patchGen G t h =
    if Function.Injective h then G t h else
    if _h1 : ∃ s ∈ sequenceSample h, ∃ y, s ≤ y ∧ y ∉ sequenceSample h then
      Classical.epsilon fun y => y ∉ sequenceSample h ∧ ∃ s ∈ sequenceSample h, s ≤ y
    else if _h2 : UpClosedSample (sequenceSample h) ∧ ∃ y, y ∉ sequenceSample h then
      Classical.epsilon fun w =>
        Maximal (fun y => y ∉ sequenceSample h) w ∧
          ∀ w', Maximal (fun y => y ∉ sequenceSample h) w' →
            (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  patchGen G j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w).card ≤
              (Finset.univ.filter fun j : Fin t =>
                UpClosedSample (sequenceSample (fun i : Fin j.1 => h (Fin.castLE j.2.le i))) ∧
                  patchGen G j.1 (fun i : Fin j.1 => h (Fin.castLE j.2.le i)) = w').card
    else fun _ => false := by
  rw [patchGen]

open Classical in
theorem patchGen_cnt (G : Generator (Word n)) (x : Stream (Word n)) (t : ℕ) (w : Word n) :
    (Finset.univ.filter fun j : Fin t =>
        UpClosedSample (sequenceSample (fun i : Fin j.1 => (fun i : Fin t => x i) (Fin.castLE j.2.le i))) ∧
          patchGen G j.1 (fun i : Fin j.1 => (fun i : Fin t => x i) (Fin.castLE j.2.le i)) = w).card
      = crucialUses (patchGen G) x t w := by
  unfold crucialUses
  change (Finset.univ.filter fun j : Fin t =>
      UpClosedSample (sequenceSample (fun i : Fin j.1 => x i)) ∧
        patchGen G j.1 (fun i : Fin j.1 => x i) = w).card = _
  apply Finset.card_bij (fun j _ => j.1)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    rw [sequenceSample_prefix] at hj
    exact ⟨j.2, hj⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sequenceSample_prefix]
    exact hj.2

/-- The rule of Theorem 11 at one moment of one stream. -/
def MinCountRuleAt (G : Generator (Word n)) (x : Stream (Word n)) (t : ℕ) : Prop :=
    ((∃ s ∈ sample x t, ∃ y, s ≤ y ∧ y ∉ sample x t) →
        output G x t ∉ sample x t ∧ ∃ s ∈ sample x t, s ≤ output G x t) ∧
    (UpClosedSample (sample x t) → (∃ y, y ∉ sample x t) →
        Maximal (fun y => y ∉ sample x t) (output G x t) ∧
        ∀ w, Maximal (fun y => y ∉ sample x t) w →
          crucialUses G x t (output G x t) ≤ crucialUses G x t w)

theorem minCountRule_iff (G : Generator (Word n)) :
    MinCountRule G ↔ ∀ x t, MinCountRuleAt G x t := Iff.rfl

theorem injective_prefix {x : Stream (Word n)} {t : ℕ} (hx : Set.InjOn x (Set.Iio t))
    {j : ℕ} (hj : j ≤ t) : Function.Injective (fun i : Fin j => x i) := by
  intro a b hab
  exact Fin.ext (hx (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) hab)

/-- The patched generator follows the rule of Theorem 11 on every history,
provided `G` follows it on histories of distinct words. -/
theorem patchGen_rule (G : Generator (Word n))
    (hG : ∀ x t, Set.InjOn x (Set.Iio t) → MinCountRuleAt G x t) :
    MinCountRule (patchGen G) := by
  classical
  intro x t
  by_cases hinj : Set.InjOn x (Set.Iio t)
  · have hout : ∀ j, j ≤ t → output (patchGen G) x j = output G x j := by
      intro j hj
      show patchGen G j _ = _
      rw [patchGen_unfold, if_pos (injective_prefix hinj hj)]
      rfl
    have hcu : ∀ w, crucialUses (patchGen G) x t w = crucialUses G x t w := by
      intro w
      unfold crucialUses
      congr 1
      apply Finset.filter_congr
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hout j hj.le]
    have h := hG x t hinj
    unfold MinCountRuleAt at h
    rw [hout t le_rfl]
    simp only [hcu]
    exact h
  · have hni : ¬ Function.Injective (fun i : Fin t => x i) := by
      intro hi
      apply hinj
      intro a ha b hb hab
      exact congrArg Fin.val (hi (a₁ := ⟨a, Set.mem_Iio.1 ha⟩) (a₂ := ⟨b, Set.mem_Iio.1 hb⟩) hab)
    have hout : output (patchGen G) x t = patchGen G t (fun i : Fin t => x i) := rfl
    have hS : sequenceSample (fun i : Fin t => x i) = sample x t := sequenceSample_prefix x t
    have hu := patchGen_unfold G t (fun i : Fin t => x i)
    rw [if_neg hni, hS] at hu
    constructor
    · rintro ⟨s, hs, y, hsy, hy⟩
      have h1 : ∃ s ∈ sample x t, ∃ y, s ≤ y ∧ y ∉ sample x t := ⟨s, hs, y, hsy, hy⟩
      rw [hout, hu, dif_pos h1]
      exact Classical.epsilon_spec (p := fun y => y ∉ sample x t ∧ ∃ s ∈ sample x t, s ≤ y)
        ⟨y, hy, s, hs, hsy⟩
    · rintro hup ⟨y, hy⟩
      have h1 : ¬ ∃ s ∈ sample x t, ∃ y, s ≤ y ∧ y ∉ sample x t := by
        rintro ⟨s, hs, y', hsy, hy'⟩
        exact hy' (hup hsy hs)
      have h2 : UpClosedSample (sample x t) ∧ ∃ y, y ∉ sample x t := ⟨hup, y, hy⟩
      have hex : ∃ w, Maximal (fun y => y ∉ sample x t) w ∧
          ∀ w', Maximal (fun y => y ∉ sample x t) w' →
            crucialUses (patchGen G) x t w ≤ crucialUses (patchGen G) x t w' := by
        obtain ⟨b, -, hb⟩ := (Set.toFinite {y : Word n | y ∉ sample x t}).exists_le_maximal
          (a := y) hy
        have hne : (Finset.univ.filter fun w : Word n =>
            Maximal (fun y => y ∉ sample x t) w).Nonempty :=
          ⟨b, by simpa using hb⟩
        obtain ⟨w, hw, hmin⟩ :=
          Finset.exists_min_image _ (fun w => crucialUses (patchGen G) x t w) hne
        refine ⟨w, by simpa using hw, fun w' hw' => hmin w' (by simpa using hw')⟩
      rw [hout, hu, dif_neg h1, dif_pos h2]
      simp only [← patchGen_cnt] at hex
      have hspec := Classical.epsilon_spec hex
      exact ⟨hspec.1, fun w' hw' =>
        (le_of_eq (patchGen_cnt G x t _).symm).trans
          ((hspec.2 w' hw').trans (le_of_eq (patchGen_cnt G x t w')))⟩

/-- Theorem 11's bound for every generator that follows the rule only on
histories of distinct words (the only ones that occur in a play). -/
theorem theorem_11_on_plays (q : ℕ) (G : Generator (Word n))
    (hG : ∀ x t, Set.InjOn x (Set.Iio t) → MinCountRuleAt G x t) :
    MistakeBoundedOn G (monotoneFamily n q) (q * (n + 1)) := by
  classical
  intro L hL x m hx
  have hb := theorem_11.2 n q (patchGen G) (patchGen_rule G hG) L hL x m hx
  have heq : mistakes (patchGen G) L x m = mistakes G L x m := by
    rw [Proofs.mistakes_eq_card, Proofs.mistakes_eq_card]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    have hout : output (patchGen G) x i = output G x i := by
      show patchGen G i _ = _
      rw [patchGen_unfold, if_pos (injective_prefix hx.1 hi.le)]
      rfl
    simp only [CorrectAt, hout]
  rwa [heq] at hb

end MinCountPatch

end GenLimit.PolynomialTimeMistakeBounded.Results
