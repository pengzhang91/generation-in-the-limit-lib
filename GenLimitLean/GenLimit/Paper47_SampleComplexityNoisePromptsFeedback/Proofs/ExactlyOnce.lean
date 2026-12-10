import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Feedback

/-!
# Paper 47 proofs: Theorem 6 (one unconstrained symbol, feedback lower bound)

Blueprint ids E1–E8 (added in step 3). `Lᵢ` is the language of
`exactlyOnceExcept n i`: every symbol other than `i` occurs exactly once.
Two distinct `Lᵢ` meet exactly in the permutations of the alphabet, so a
query outside the permutations can rule out at most one language. With
`f < n - 1` queries at least two languages stay consistent with the
answers "a permutation or not", and one of them misses the output.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {n : ℕ}

/-- E1: membership in `Lᵢ`. -/
theorem mem_exactlyOnceExcept (i : Fin n) (w : List (Fin n)) :
    w ∈ (exactlyOnceExcept n i).language ↔ ∀ j, j ≠ i → w.count j = 1 := by
  simp only [LTT.Profile.language, exactlyOnceExcept, Set.mem_setOf_eq, List.nil_prefix,
    List.nil_suffix, true_and, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, forall_exists_index, and_imp]
  constructor
  · intro h j hj
    have := h _ j hj rfl
    simpa [LTT.Comparison.test, LTT.occurrences_singleton] using this
  · rintro h c j hj rfl
    simpa [LTT.Comparison.test, LTT.occurrences_singleton] using h j hj

/-- E2: the permutations of the alphabet are the words using every symbol once. -/
theorem perm_finRange_iff (w : List (Fin n)) :
    w.Perm (List.finRange n) ↔ ∀ j, w.count j = 1 := by
  rw [List.perm_iff_count]
  refine forall_congr' fun j => ?_
  rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j)]

/-- E3: a permutation lies in every `Lᵢ`. -/
theorem mem_exactlyOnceExcept_of_perm {w : List (Fin n)} (hw : w.Perm (List.finRange n))
    (i : Fin n) : w ∈ (exactlyOnceExcept n i).language :=
  (mem_exactlyOnceExcept i w).mpr fun j _ => (perm_finRange_iff w).mp hw j

/-- E4: a word in two distinct `Lᵢ` is a permutation. -/
theorem perm_of_mem_two {w : List (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (hi : w ∈ (exactlyOnceExcept n i).language) (hj : w ∈ (exactlyOnceExcept n j).language) :
    w.Perm (List.finRange n) := by
  rw [perm_finRange_iff]
  intro k
  by_cases hk : k = i
  · subst hk
    exact (mem_exactlyOnceExcept j w).mp hj k hij
  · exact (mem_exactlyOnceExcept i w).mp hi k hk

/-- E5: the languages `Lᵢ` are pairwise distinct. -/
theorem exactlyOnceExcept_injective :
    Function.Injective fun i : Fin n => (exactlyOnceExcept n i).language := by
  intro i j hij
  by_contra hne
  have hmem : (i :: List.finRange n) ∈ (exactlyOnceExcept n i).language := by
    rw [mem_exactlyOnceExcept]
    intro k hk
    rw [List.count_cons, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange k)]
    simp [Ne.symm hk]
  have hmem' : (i :: List.finRange n) ∈ (exactlyOnceExcept n j).language := by
    simp only at hij
    rw [← hij]
    exact hmem
  have := (mem_exactlyOnceExcept j _).mp hmem' i hne
  rw [List.count_cons, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]
    at this
  simp at this

/-- E6: each `Lᵢ` is infinite. -/
theorem exactlyOnceExcept_infinite (i : Fin n) : (exactlyOnceExcept n i).language.Infinite := by
  let g : ℕ → List (Fin n) := fun k => List.replicate k i ++ List.finRange n
  have hg : Function.Injective g := by
    intro a b h
    have := congrArg List.length h
    simpa [g] using this
  apply (Set.infinite_range_of_injective hg).mono
  rintro _ ⟨k, rfl⟩
  rw [mem_exactlyOnceExcept]
  intro j hj
  simp only [g, List.count_append, List.count_replicate,
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange j)]
  simp [Ne.symm hj]

theorem two_pow_le_factorial' {m : ℕ} (hm : 4 ≤ m) : 2 ^ m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ, Nat.factorial_succ, mul_comm (m + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- E7: Theorem 6's adversary. Against any feedback generator with fewer
than `n - 1` queries, the permutations (at least `2ⁿ` of them) are observed
first and some language consistent with the answers misses the output. -/
theorem not_feedbackMGeneratable_exactlyOnce (hn : 4 ≤ n) (f : ℕ) (hf : f + 1 < n) :
    ¬ FeedbackMGeneratable (exactlyOnceExceptClass n : Set (Set (List (Fin n)))) f (2 ^ n) := by
  rintro ⟨G, hG⟩
  set L : Fin n → Set (List (Fin n)) := fun i => (exactlyOnceExcept n i).language with hL
  set perms : List (List (Fin n)) := (List.finRange n).permutations with hperms
  set Pm : Set (List (Fin n)) := {w | w.Perm (List.finRange n)} with hPm
  have hmemP : ∀ x, x ∈ perms ↔ x ∈ Pm := fun x => List.mem_permutations
  have hpermsL : ∀ i, ∀ x ∈ perms, x ∈ L i := fun i x hx =>
    mem_exactlyOnceExcept_of_perm ((hmemP x).mp hx) i
  have hstream : ∀ i, ∃ stream : Generic.Stream (List (Fin n)), Generic.Presents stream (L i) ∧
      (fun j : Fin perms.length => stream j) = perms.get ∧
        ∀ x, x ∈ Generic.sample stream perms.length ↔ x ∈ perms := fun i =>
    exists_presents_list perms (hpermsL i)
      ⟨_, hpermsL i _ (List.mem_permutations.mpr (List.Perm.refl _))⟩
  choose st hst using hstream
  have hpre : ∀ i i' : Fin n, ∀ j, j < perms.length → st i j = st i' j := by
    intro i i' j hj
    have h1 := congrFun (hst i).2.1 ⟨j, hj⟩
    have h2 := congrFun (hst i').2.1 ⟨j, hj⟩
    simp only at h1 h2
    rw [h1, h2]
  let i₀ : Fin n := ⟨0, by omega⟩
  set T := perms.length with hT
  set tr := transcript G f Pm (st i₀) T with htrdef
  let Bad : Finset (Fin n) :=
    Finset.univ.filter fun i => ∃ r ∈ tr, r.query ∈ L i ∧ r.query ∉ Pm
  have hBad : Bad.card ≤ f := by
    have hsub : Bad ⊆ tr.toFinset.biUnion
        (fun r => Finset.univ.filter fun i => r.query ∈ L i ∧ r.query ∉ Pm) := by
      intro i hi
      obtain ⟨-, r, hr, h1, h2⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
    have hone : ∀ r ∈ tr.toFinset,
        (Finset.univ.filter fun i => r.query ∈ L i ∧ r.query ∉ Pm).card ≤ 1 := by
      intro r _
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨-, ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨-, hb1, -⟩ := Finset.mem_filter.mp hb
      by_contra hab
      exact ha2 (perm_of_mem_two hab ha1 hb1)
    calc Bad.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ tr.toFinset, (Finset.univ.filter fun i => r.query ∈ L i ∧ r.query ∉ Pm).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ tr.toFinset, 1 := Finset.sum_le_sum hone
      _ = tr.toFinset.card := by simp
      _ ≤ tr.length := List.toFinset_card_le tr
      _ ≤ f := transcript_length_le' G f Pm (st i₀) T
  have htr : ∀ i, i ∉ Bad → transcript G f (L i) (st i) T = tr := by
    intro i hi
    apply transcript_congr G f T (fun j hj => hpre i i₀ j hj)
    intro r hr
    constructor
    · intro hp
      exact mem_exactlyOnceExcept_of_perm hp i
    · intro hm
      by_contra hnp
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hm, hnp⟩)
  have hgood : 1 < (Finset.univ \ Bad).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgood
  rw [Finset.mem_sdiff] at hi₁ hi₂
  set y := G.output T (fun j => st i₀ j) tr with hy
  have hsamcard : ∀ i, 2 ^ n ≤ (Generic.sample (st i) T).card := by
    intro i
    have heq : Generic.sample (st i) T = perms.toFinset := by
      ext x
      rw [(hst i).2.2, List.mem_toFinset]
    rw [heq, List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)),
      List.length_permutations, List.length_finRange]
    exact two_pow_le_factorial' hn
  have key : ∀ i, i ∉ Bad → (y ∈ L i → y ∈ Pm) → False := by
    intro i hi hyP
    obtain ⟨t₀, ht₀, hc⟩ := Generic.exists_sample_card_eq_of_le (hsamcard i)
    have hmemC : L i ∈ (exactlyOnceExceptClass n : Set (Set (List (Fin n)))) := by
      simp only [exactlyOnceExceptClass, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact ⟨i, rfl⟩
    have hout := hG (L i) hmemC (st i) (hst i).1 t₀ hc T ht₀
    have hy' : feedbackOutput G f (L i) (st i) T = y := by
      simp only [feedbackOutput, htr i hi, hy]
      congr 1
      funext j
      exact hpre i i₀ j j.isLt
    rw [hy'] at hout
    apply hout.2
    rw [(hst i).2.2, hmemP]
    exact hyP hout.1
  by_cases h1 : y ∈ L i₁ → y ∈ Pm
  · exact key i₁ hi₁.2 h1
  · apply key i₂ hi₂.2
    intro hy2
    push_neg at h1
    exact perm_of_mem_two hne h1.1 hy2

/-! ## Theorem 9's printed profiles -/

/-- PP1: membership in a parity profile. -/
theorem mem_parityProfile (b : Bool) (w : List (Fin n)) :
    w ∈ (parityProfile n b).language ↔ ∀ i : Fin n,
      (((i.val + 1) % 2 = 1) = (b = true) → w.count i ≤ 1) ∧
        (¬ (((i.val + 1) % 2 = 1) = (b = true)) → 1 ≤ w.count i) := by
  simp only [LTT.Profile.language, parityProfile, Set.mem_setOf_eq, List.nil_prefix,
    List.nil_suffix, true_and, List.mem_map, List.mem_finRange, forall_exists_index]
  constructor
  · intro h i
    have := h _ i rfl
    by_cases hc : ((i.val + 1) % 2 = 1) = (b = true)
    · simp only [hc, if_true, LTT.Comparison.test, LTT.occurrences_singleton] at this
      exact ⟨fun _ => this, fun h' => absurd hc h'⟩
    · simp only [hc, if_false, LTT.Comparison.test, LTT.occurrences_singleton] at this
      exact ⟨fun h' => absurd h' hc, fun _ => this⟩
  · rintro h c i rfl
    by_cases hc : ((i.val + 1) % 2 = 1) = (b = true)
    · simp only [hc, if_true, LTT.Comparison.test, LTT.occurrences_singleton]
      exact (h i).1 hc
    · simp only [hc, if_false, LTT.Comparison.test, LTT.occurrences_singleton]
      exact (h i).2 hc

/-- PP2: the two parity profiles meet exactly in the permutations. -/
theorem mem_parityProfile_inter (w : List (Fin n)) :
    w ∈ (parityProfile n true).language ∩ (parityProfile n false).language ↔
      w.Perm (List.finRange n) := by
  rw [Set.mem_inter_iff, mem_parityProfile, mem_parityProfile, perm_finRange_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hc : (i.val + 1) % 2 = 1
    · have a := (h1 i).1 (by simp [hc])
      have b := (h2 i).2 (by simp [hc])
      omega
    · have a := (h1 i).2 (by simp [hc])
      have b := (h2 i).1 (by simp [hc])
      omega
  · intro h
    exact ⟨fun i => ⟨fun _ => (h i).le, fun _ => (h i).ge⟩,
      fun i => ⟨fun _ => (h i).le, fun _ => (h i).ge⟩⟩

/-- PP3: each parity profile has size `7(n+1)`. -/
theorem parityProfile_size (b : Bool) : (parityProfile n b).size = 7 * (n + 1) := by
  have hrule : ∀ i : Fin n, (fun c : LTT.Constraint (Fin n) => 5 + c.word.length + c.bound)
      (if ((i.val + 1) % 2 = 1) = (b = true) then ⟨[i], .le, 1⟩ else ⟨[i], .ge, 1⟩) = 7 := by
    intro i
    split_ifs <;> rfl
  simp only [LTT.Profile.size, parityProfile, List.length_nil, List.map_map,
    Function.comp_def]
  rw [List.map_congr_left (fun i _ => hrule i)]
  simp
  ring

/-- PP4: each parity profile defines an infinite language. -/
theorem parityProfile_infinite (hn : 2 ≤ n) (b : Bool) :
    (parityProfile n b).language.Infinite := by
  let j : Fin n := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj : ¬ (((j.val + 1) % 2 = 1) = (b = true)) := by
    cases b <;> simp [j]
  let g : ℕ → List (Fin n) := fun k => List.finRange n ++ List.replicate k j
  have hg : Function.Injective g := by
    intro a c h
    simpa [g] using congrArg List.length h
  apply (Set.infinite_range_of_injective hg).mono
  rintro _ ⟨k, rfl⟩
  rw [mem_parityProfile]
  intro i
  have hcount : (g k).count i = 1 + if i = j then k else 0 := by
    simp only [g, List.count_append, List.count_replicate,
      List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  rw [hcount]
  by_cases hij : i = j
  · subst hij
    exact ⟨fun h => absurd h hj, fun _ => by omega⟩
  · simp only [hij, if_false]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

/-- PP5: there are `n!` permutations of the alphabet. -/
theorem perm_set_ncard : {w : List (Fin n) | w.Perm (List.finRange n)}.ncard = n.factorial := by
  have : {w : List (Fin n) | w.Perm (List.finRange n)} =
      ↑((List.finRange n).permutations.toFinset) := by
    ext w
    simp [List.mem_permutations]
  rw [this, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)),
    List.length_permutations, List.length_finRange]

end GenLimit.SampleComplexityNPF.Proofs
