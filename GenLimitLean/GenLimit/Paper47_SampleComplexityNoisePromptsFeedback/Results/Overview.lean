import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Results.Supporting

/-!
# Paper 47: main results

Butoi and Cotterell, *On the Sample Complexity of Language Generation in
the Limit with Noise, Prompts, and Feedback*, arXiv:2611.39753v1.
Page numbers are PDF pages of v1. Results stated twice in the paper (in the
body and again in an appendix) are stated once.

Proofs are pending for most statements; the build log lists them.
Conventions are in `Definitions`; the paper-to-Lean table is
`p47/01_statement_table.md` in the queue folder.
-/

namespace GenLimit.SampleComplexityNPF.Results

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

/-! ## Section 5 and Appendix C: partially-ordered languages, no noise -/

/-- Theorem 2 (p. 6, proof p. 14): a finite collection of infinite PO
languages over an alphabet with at least two letters, each recognized by a
PONFA with at most `s` states, is `|Σ|^{|C|(s-1)+1}`-generatable. -/
theorem theorem_2 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hpo : ∀ L ∈ F, POAtMost s L) :
    MGeneratable (F : Set (Set (List σ))) (Fintype.card σ ^ (F.card * (s - 1) + 1)) := by
  apply recipe hσ
  intro S hS _ hfin
  exact Proofs.po_finite_intersection_short F s hpo S hS hfin

/-- Theorem 7 (p. 14): for every `s ≥ 2` there are two distinct infinite PO
languages over a binary alphabet, each recognized by a PONFA with `s`
states, that are not `(C(2s, s) - 1)`-generatable. -/
theorem theorem_7 (s : ℕ) (hs : 2 ≤ s) :
    ∃ L₁ L₂ : Set (List Bool), L₁.Infinite ∧ L₂.Infinite ∧ L₁ ≠ L₂ ∧
      POWith s L₁ ∧ POWith s L₂ ∧ ¬ MGeneratable {L₁, L₂} (Nat.choose (2 * s) s - 1) := by
  obtain ⟨hw, hfin, hcard⟩ := theorem_7_witness s hs
  refine ⟨countAtMost true s, countAtMost false s, (hw true).2.2, (hw false).2.2, ?_,
    ⟨countNFA true s, (hw true).1, (hw true).2.1⟩, ⟨countNFA false s, (hw false).1, (hw false).2.1⟩,
    pair_obstruction hfin hcard.ge⟩
  intro heq
  have h1 : List.replicate s false ∈ countAtMost true s := by
    simp [countAtMost, List.count_replicate]
  rw [heq] at h1
  simp [countAtMost] at h1
  omega

/-! ## Section 6 and Appendix D: noise -/

section Noise

variable {α : Type*}

/-- Proposition 2 (p. 7, proof p. 15): a finite collection of infinite
languages is not uniformly `m`-generatable at noise level `k` iff some set
`S` of `m` distinct strings has a nonempty noisy consistent family
`C(S, k)` whose noisy closure is finite with at least `m - k|C|` elements. -/
theorem proposition_2 [Countable α] [Nonempty α] (F : Finset (Set α))
    (hF : ∀ L ∈ F, L.Infinite) (k m : ℕ) :
    ¬ NoisyMGeneratable (F : Set (Set α)) k m ↔
      ∃ S : Finset α, S.card = m ∧
        (NoisyExamples.noisyVersionSpace (F : Set (Set α)) S k).Nonempty ∧
        (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).Finite ∧
        m ≤ (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).ncard + k * F.card := by
  constructor
  · intro hnot
    by_contra hno
    push_neg at hno
    apply hnot
    apply Proofs.noisyMGeneratable_of_core_infinite
    intro S' hS' hV'
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨S, hSS', hSc⟩ := Finset.exists_subset_card_eq hS'
    have hV : (NoisyExamples.noisyVersionSpace (F : Set (Set α)) S k).Nonempty :=
      hV'.mono (Proofs.noisyVersionSpace_anti hSS' k)
    have hcfin : (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).Finite :=
      hfin.subset (Proofs.noisyCommonCore_mono hSS' k)
    have h4 := Proofs.card_le_card_filter_noisyCommonCore F S k
    have hcard : (S.filter (· ∈ NoisyExamples.noisyCommonCore (F : Set (Set α)) S k)).card ≤
        (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun x hx => (Finset.mem_filter.mp hx).2) hcfin
    have := hno S hSc hV hcfin
    omega
  · rintro ⟨S, hSc, hV, hfin, -⟩
    rw [← hSc]
    exact Proofs.not_noisyMGeneratable_of_witness (fun L hL => hF L hL) k S hV hfin

/-- Theorem 3 (p. 7, proof p. 15): a finite collection of infinite languages
that is `b`-generatable is `(b + k|C|)`-generatable at noise level `k`. -/
theorem theorem_3 [Nonempty α] (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite)
    {b : ℕ} (hb : MGeneratable (F : Set (Set α)) b) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set α)) k (b + k * F.card) := by
  apply Proofs.noisyMGeneratable_of_core_infinite
  intro S hS hV
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have h4 := Proofs.card_le_card_filter_noisyCommonCore F S k
  have hcard : (S.filter (· ∈ NoisyExamples.noisyCommonCore (F : Set (Set α)) S k)).card ≤
      (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => (Finset.mem_filter.mp hx).2) hfin
  have hb' : b ≤ (NoisyExamples.noisyCommonCore (F : Set (Set α)) S k).ncard := by omega
  exact intersection_obstruction (H := (F : Set (Set α))) (fun L hL => hL.1) hV hfin hb' hb

/-- Corollary 2 (p. 15): every finite collection of infinite languages is
uniformly `m`-generatable at noise level `k` for some `m`, for every `k`. -/
theorem corollary_2 [Nonempty α] (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (k : ℕ) :
    ∃ m, NoisyMGeneratable (F : Set (Set α)) k m := by
  obtain ⟨b, hb⟩ := Proofs.exists_mGeneratable_of_finset F
  exact ⟨_, theorem_3 F hF hb k⟩

end Noise

/-- Corollary 3 (p. 16): for every noise level `k`, no algorithm (partial
recursive function on pairs of grammar descriptions) outputs, for every two
grammars generating infinite languages, a threshold at which the pair is
uniformly generatable at noise level `k`. -/
theorem corollary_3 (k : ℕ) :
    ¬ ∃ A : CFG.Description × CFG.Description →. ℕ, Partrec A ∧
      ∀ g h : CFG.Description, (CFG.language g).Infinite → (CFG.language h).Infinite →
        ∃ m ∈ A (g, h), NoisyMGeneratable {CFG.language g, CFG.language h} k m := by
  rintro ⟨A, hA, hgood⟩
  apply ComplexityBarriers.Results.theorem_3_1
  refine ⟨A, hA, fun g h hg hh => ?_⟩
  obtain ⟨m, hm, hgen⟩ := hgood g h hg hh
  refine ⟨m, hm, noisyMGeneratable_toMGeneratable ?_ hgen⟩
  intro L hL
  rcases hL with rfl | rfl
  · exact hg
  · exact hh

/-- Corollary 4 (p. 16): NFAs with at most `s` states give the noisy bound
`|Σ|^{s^{|C|}} + k|C|`. -/
theorem corollary_4 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hnfa : ∀ L ∈ F, Automata.NFAAtMost s L) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set (List σ))) k
      (Fintype.card σ ^ (s ^ F.card) + k * F.card) := by
  exact theorem_3 F hinf (Automata.regular_upper hσ F s hnfa) k

/-- Theorem 8 (pp. 16–17): there is `c` such that for all `k` and all
`ℓ, n ≥ 1` some collection of `2^ℓ` infinite binary regular languages, each
accepted by a DFA with at most `c·ℓ·n` states, is not
`(2^{n^{|C|}} + k|C|)`-generatable at noise level `k`. -/
theorem theorem_8 :
    ∃ c : ℕ, ∀ k ℓ n : ℕ, 0 < ℓ → 0 < n → ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧ (∀ L ∈ F, L.Infinite ∧ Blocks.DFAAtMost (c * ℓ * n) L) ∧
        ¬ NoisyMGeneratable (F : Set (Set (List Bool))) k (2 ^ (n ^ F.card) + k * F.card) := by
  refine ⟨13, fun k ℓ n hl hn => ⟨Blocks.family ℓ n, Blocks.family_card ℓ n, ?_, ?_⟩⟩
  · intro L hL
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨Blocks.family_infinite hl n d, Blocks.binary_dfa hl hn d⟩
  · refine noisy_obstruction _ ?_ ?_ _ k (Proofs.family_inter_finite n ℓ)
      (Proofs.family_inter_ncard n ℓ) ?_
    · intro L hL
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hL
      exact Blocks.family_infinite hl n d
    · rw [← Finset.card_pos, Blocks.family_card]
      positivity
    · intro L hL
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hL
      rw [(Proofs.family_private_infinite d).encard_eq]
      exact le_top

/-- Corollary 5 (p. 17): LTT languages of size at most `s` (P16's total
size) give the noisy bound `|Σ|^{3s|C|((s|C|)²+1)²} + k|C|`. -/
theorem corollary_5 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hltt : ∀ L ∈ F, LTT.LTTAtMost s L) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set (List σ))) k
      (Fintype.card σ ^ (3 * (s * F.card) * ((s * F.card) ^ 2 + 1) ^ 2) + k * F.card) := by
  exact theorem_3 F hinf (LTT.profile_upper hσ F s hltt) k

/-- Theorem 9 (p. 17): for every `n ≥ 4` two distinct infinite languages over
an `n`-letter alphabet, each defined by a profile of size at most `7(n+1)`,
are not `(2ⁿ + 2k)`-generatable at noise level `k`, for every `k` (one pair
for all `k`). -/
theorem theorem_9 (n : ℕ) (hn : 4 ≤ n) :
    ∃ P Q : LTT.Profile (Fin n), P.size ≤ 7 * (n + 1) ∧ Q.size ≤ 7 * (n + 1) ∧
      P.language.Infinite ∧ Q.language.Infinite ∧ P.language ≠ Q.language ∧
      ∀ k, ¬ NoisyMGeneratable {P.language, Q.language} k (2 ^ n + 2 * k) := by
  obtain ⟨P, Q, hP, hQ, hPi, hQi, hne, hnot⟩ := LTT.profile_lower n hn
  obtain ⟨hfin, hcard⟩ := Proofs.pair_inter_of_not_mGeneratable hPi hQi hnot
  exact ⟨P, Q, hP, hQ, hPi, hQi, hne, fun k => pair_noisy_obstruction hPi hQi hfin hcard k⟩

/-- Corollary 6 (p. 18): PONFAs with at most `s` states give the noisy bound
`|Σ|^{|C|(s-1)+1} + k|C|`. -/
theorem corollary_6 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hpo : ∀ L ∈ F, POAtMost s L) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set (List σ))) k
      (Fintype.card σ ^ (F.card * (s - 1) + 1) + k * F.card) := by
  exact theorem_3 F hinf (theorem_2 hσ F s hinf hpo) k

/-- Theorem 10 (p. 18): for every `s ≥ 2` two distinct infinite binary PO
languages, each recognized by a PONFA with `s` states, are not
`(C(2s, s) - 1 + 2k)`-generatable at noise level `k`, for every `k` (one
pair for all `k`). -/
theorem theorem_10 (s : ℕ) (hs : 2 ≤ s) :
    ∃ L₁ L₂ : Set (List Bool), L₁.Infinite ∧ L₂.Infinite ∧ L₁ ≠ L₂ ∧
      POWith s L₁ ∧ POWith s L₂ ∧
      ∀ k, ¬ NoisyMGeneratable {L₁, L₂} k (Nat.choose (2 * s) s - 1 + 2 * k) := by
  obtain ⟨hw, hfin, hcard⟩ := theorem_7_witness s hs
  refine ⟨countAtMost true s, countAtMost false s, (hw true).2.2, (hw false).2.2, ?_,
    ⟨countNFA true s, (hw true).1, (hw true).2.1⟩, ⟨countNFA false s, (hw false).1, (hw false).2.1⟩,
    fun k => pair_noisy_obstruction (hw true).2.2 (hw false).2.2 hfin hcard.ge k⟩
  intro heq
  have h1 : List.replicate s false ∈ countAtMost true s := by
    simp [countAtMost, List.count_replicate]
  rw [heq] at h1
  simp [countAtMost] at h1
  omega

/-! ## Section 7 and Appendix E: prompts -/

section Prompts

variable {σ : Type*}

/-- Theorem 11 (pp. 18–19): a collection of infinite languages is prompted
uniformly generatable iff its prompted closure dimension is finite. -/
theorem theorem_11 [Countable σ] (C : Set (Set (List σ))) (P : Set (List σ))
    (hC : Generic.UUS C) :
    PromptedUniformlyGeneratable C P ↔ promptedClosureDimension C P < ⊤ := by
  have hne : ∀ L ∈ C, L.Nonempty := fun L hL => (hC L hL).nonempty
  constructor
  · rintro ⟨m, G, hG⟩
    refine lt_of_le_of_lt (b := (m : ℕ∞)) ?_ (ENat.coe_lt_top m)
    unfold promptedClosureDimension
    refine iSup₂_le fun p hp => ?_
    unfold promptedClosureDimensionAt
    refine iSup₂_le fun d hd => ?_
    obtain ⟨K, hK, stream, hs, t, ht, hcore⟩ := hd
    by_contra hlt
    have : m < d := by
      have : (m : ℕ∞) < d := lt_of_not_ge hlt
      exact_mod_cast this
    exact Proofs.not_promptedCore_subset_of_generator hne hG hp hK hs (by omega) hcore
  · intro hlt
    set D := (promptedClosureDimension C P).toNat with hD
    have hDeq : promptedClosureDimension C P = D := (ENat.coe_toNat hlt.ne).symm
    refine ⟨D + 1, Proofs.promptedMGeneratable_of_core_not_subset C P (D + 1) (by omega) ?_⟩
    intro p hp K hK stream hs t ht hcore
    have hw : IsPromptedClosureWitness C p (D + 1) := ⟨K, hK, stream, hs, t, ht, hcore⟩
    have hle : ((D + 1 : ℕ) : ℕ∞) ≤ promptedClosureDimension C P := by
      unfold promptedClosureDimension
      refine le_iSup₂_of_le p hp ?_
      unfold promptedClosureDimensionAt
      exact le_iSup₂_of_le (D + 1) hw le_rfl
    rw [hDeq] at hle
    have : D + 1 ≤ D := by exact_mod_cast hle
    omega

/-- Corollary 1 (p. 8, proof p. 19): for a finite prompt domain, every finite
collection of infinite languages satisfying Assumption 1 is prompted
uniformly generatable. -/
theorem corollary_1 (F : Finset (Set (List σ))) (P : Set (List σ)) (hP : P.Finite)
    (hF : ∀ L ∈ F, L.Infinite) (hA : PromptRobust (F : Set (Set (List σ))) P) :
    PromptedUniformlyGeneratable (F : Set (Set (List σ))) P := by
  have hex : ∀ p ∈ P, ∃ b, MGeneratable (quotientClass (F : Set (Set (List σ))) p) b := by
    intro p _
    rw [Proofs.quotientClass_coe_finset]
    exact Proofs.exists_mGeneratable_of_finset _
  choose! b hb using hex
  refine ⟨hP.toFinset.sup b, Proofs.promptedMGeneratable_of_quotient _ _ _ fun p hp => ?_⟩
  exact Proofs.mGeneratable_mono (Finset.le_sup (hP.mem_toFinset.mpr hp)) (hb p hp)

/-- Proposition 3 (p. 8, proof pp. 19–20): a finite collection satisfying
Assumption 1 is not `m`-prompted uniformly generatable iff for some prompt
`p ∈ P` some nonempty subcollection has a finite intersection of quotients
`⋂_{L ∈ S} L^p` with at least `m` strings. -/
theorem proposition_3 [Countable σ] (F : Finset (Set (List σ))) (P : Set (List σ))
    (hA : PromptRobust (F : Set (Set (List σ))) P) (m : ℕ) :
    ¬ PromptedMGeneratable (F : Set (Set (List σ))) P m ↔
      ∃ p ∈ P, ∃ S ⊆ (F : Set (Set (List σ))), S.Nonempty ∧
        (Support.classIntersection (quotientClass S p)).Finite ∧
        m ≤ (Support.classIntersection (quotientClass S p)).ncard := by
  constructor
  · intro hnot
    by_contra hno
    push_neg at hno
    apply hnot
    apply Proofs.promptedMGeneratable_of_quotient
    intro p hp
    apply mGeneratable_of_small_intersections
    intro S'' hS'' hne'' hfin''
    let S : Set (Set (List σ)) :=
      {L | L ∈ (F : Set (Set (List σ))) ∧ quotient L p ∈ S''}
    have hq : quotientClass S p = S'' := by
      ext L'
      constructor
      · rintro ⟨L, ⟨_, hL⟩, rfl⟩
        exact hL
      · intro hL'
        obtain ⟨L, hLF, rfl⟩ := hS'' hL'
        exact ⟨L, ⟨hLF, hL'⟩, rfl⟩
    have hSne : S.Nonempty := by
      obtain ⟨L', hL'⟩ := hne''
      obtain ⟨L, hLF, rfl⟩ := hS'' hL'
      exact ⟨L, hLF, hL'⟩
    have := hno p hp S (fun L hL => hL.1) hSne (hq ▸ hfin'')
    rwa [hq] at this
  · rintro ⟨p, hp, S, hSF, hSne, hfin, hm⟩ hgen
    have hgenq := Proofs.mGeneratable_quotientClass_of_prompted hgen hp
      (fun L hL => (hA L hL p hp).nonempty)
    exact intersection_obstruction (Set.image_mono hSF) (hSne.image _) hfin hm hgenq

/-- Theorem 4 (p. 8, proof p. 20): if for every prompt `p ∈ P` the quotient
collection `{L^p : L ∈ C}` is `m`-generatable, then `C` is `m`-prompted
uniformly generatable. The paper takes `m = sup_p B({L^p : L ∈ C})`. -/
theorem theorem_4 (F : Finset (Set (List σ))) (P : Set (List σ))
    (hF : ∀ L ∈ F, L.Infinite) (hA : PromptRobust (F : Set (Set (List σ))) P) (m : ℕ)
    (hm : ∀ p ∈ P, MGeneratable (quotientClass (F : Set (Set (List σ))) p) m) :
    PromptedMGeneratable (F : Set (Set (List σ))) P m := by
  exact Proofs.promptedMGeneratable_of_quotient _ _ _ hm

end Prompts

/-- Corollary 7 (p. 21): NFAs with at most `s` states give the prompted
bound `|Σ|^{s^{|C|}}`, for any prompt domain. -/
theorem corollary_7 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (P : Set (List σ)) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hA : PromptRobust (F : Set (Set (List σ))) P) (hnfa : ∀ L ∈ F, Automata.NFAAtMost s L) :
    PromptedMGeneratable (F : Set (Set (List σ))) P (Fintype.card σ ^ (s ^ F.card)) := by
  apply Proofs.promptedMGeneratable_of_quotient
  intro p _
  rw [Proofs.quotientClass_coe_finset]
  set F' := F.image fun L => quotient L p
  have hF'card : F'.card ≤ F.card := Finset.card_image_le
  have hnfa' : ∀ L ∈ F', Automata.NFAAtMost s L := by
    intro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL
    exact nfaAtMost_quotient (hnfa L₀ hL₀) p
  apply Proofs.mGeneratable_mono _ (Automata.regular_upper hσ F' s hnfa')
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rcases F.eq_empty_or_nonempty with hF | ⟨L₀, hL₀⟩
    · subst hF
      simp [F']
    · exfalso
      obtain ⟨q, hq, M, hM⟩ := hnfa L₀ hL₀
      have hq0 : q = 0 := by omega
      subst hq0
      apply hinf L₀ hL₀
      rw [← hM]
      apply Set.finite_empty.subset
      intro w hw
      obtain ⟨S, _, _⟩ := NFA.mem_accepts.mp hw
      exact Fin.elim0 S
  · exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hs hF'card)

/-- Corollary 8 (p. 21): LTT languages of size at most `s` give the prompted
bound `|Σ|^{3r(r²+1)²}` with `r = 2s|C|`, for any prompt domain. -/
theorem corollary_8 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (P : Set (List σ)) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hA : PromptRobust (F : Set (Set (List σ))) P) (hltt : ∀ L ∈ F, LTT.LTTAtMost s L) :
    PromptedMGeneratable (F : Set (Set (List σ))) P
      (Fintype.card σ ^ (3 * (2 * s * F.card) * ((2 * s * F.card) ^ 2 + 1) ^ 2)) := by
  apply Proofs.promptedMGeneratable_of_quotient
  intro p _
  exact Proofs.quotientClass_ltt_mGeneratable hσ F s hltt p

/-- Corollary 9 (p. 21): for every prompt `p`, no algorithm outputs, for every
two grammars generating infinite languages that satisfy Assumption 1 for
`P = {p}`, a threshold at which the pair is prompted uniformly generatable. -/
theorem corollary_9 (p : List ℕ) :
    ¬ ∃ A : CFG.Description × CFG.Description →. ℕ, Partrec A ∧
      ∀ g h : CFG.Description, (CFG.language g).Infinite → (CFG.language h).Infinite →
        PromptRobust {CFG.language g, CFG.language h} {p} →
          ∃ m ∈ A (g, h), PromptedMGeneratable {CFG.language g, CFG.language h} {p} m := by
  rintro ⟨A, hA, hgood⟩
  apply ComplexityBarriers.Results.theorem_3_1
  refine ⟨fun x => A (Proofs.prefixDescription p x.1, Proofs.prefixDescription p x.2), ?_,
    fun g h hg hh => ?_⟩
  · have hpre : Computable (Proofs.prefixDescription p) :=
      (Proofs.prefixDescription_primrec p).to_comp
    exact hA.comp ((hpre.comp Computable.fst).pair (hpre.comp Computable.snd))
  · have hg' := Proofs.language_prefixDescription p g
    have hh' := Proofs.language_prefixDescription p h
    have hinj : Function.Injective (p ++ · : List ℕ → List ℕ) :=
      fun a b hab => List.append_cancel_left hab
    have hrob : PromptRobust {CFG.language (Proofs.prefixDescription p g),
        CFG.language (Proofs.prefixDescription p h)} {p} := by
      intro L hL p' hp'
      rw [Set.mem_singleton_iff.mp hp']
      rcases hL with rfl | rfl
      · rw [hg', Proofs.quotient_prefix_image]
        exact hg
      · rw [hh', Proofs.quotient_prefix_image]
        exact hh
    obtain ⟨m, hm, hgen⟩ := hgood _ _
      (by rw [hg']; exact (Set.infinite_image_iff hinj.injOn).mpr hg)
      (by rw [hh']; exact (Set.infinite_image_iff hinj.injOn).mpr hh) hrob
    refine ⟨m, hm, ?_⟩
    have hUUS : Generic.UUS ({CFG.language g, CFG.language h} : Set (Set (List ℕ))) := by
      intro L hL
      rcases hL with rfl | rfl
      · exact hg
      · exact hh
    have heq : ({(p ++ ·) '' CFG.language g, (p ++ ·) '' CFG.language h} :
        Set (Set (List ℕ))) =
        (fun L => (p ++ ·) '' L) '' {CFG.language g, CFG.language h} :=
      (Set.image_pair _ _ _).symm
    rw [hg', hh', heq] at hgen
    exact (promptedMGeneratable_prefix_iff hUUS p m).mp hgen

/-- Corollary 10 (p. 21): PONFAs with at most `s` states give the prompted
bound `|Σ|^{|C|(s-1)+1}`, for any prompt domain. -/
theorem corollary_10 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (P : Set (List σ)) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hA : PromptRobust (F : Set (Set (List σ))) P) (hpo : ∀ L ∈ F, POAtMost s L) :
    PromptedMGeneratable (F : Set (Set (List σ))) P (Fintype.card σ ^ (F.card * (s - 1) + 1)) := by
  apply Proofs.promptedMGeneratable_of_quotient
  intro p hp
  rw [Proofs.quotientClass_coe_finset]
  set F' := F.image fun L => quotient L p
  have hF'card : F'.card ≤ F.card := Finset.card_image_le
  have hpo' : ∀ L ∈ F', POAtMost s L := by
    intro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL
    exact poAtMost_quotient (hpo L₀ hL₀) p
  have hinf' : ∀ L ∈ F', L.Infinite := by
    intro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL
    exact hA L₀ hL₀ p hp
  apply Proofs.mGeneratable_mono _ (theorem_2 hσ F' s hinf' hpo')
  exact Nat.pow_le_pow_right (by omega) (by
    have := Nat.mul_le_mul_right (s - 1) hF'card
    omega)

/-! ## Section 8 and Appendix F: feedback -/

section Feedback

variable {α : Type*}

/-- Theorem 12 (p. 22): a collection of infinite languages is uniformly
generatable with `f` feedback queries iff `FC(C, f)` is finite. -/
theorem theorem_12 [Countable α] [Nonempty α] (C : Generic.LanguageClass α)
    (hC : Generic.UUS C) (f : ℕ) :
    FeedbackUniformlyGeneratable C f ↔ feedbackClosureDimension C f < ⊤ := by
  have hne : ∀ L ∈ C, L.Nonempty := fun L hL => (hC L hL).nonempty
  constructor
  · rintro ⟨m, G, hG⟩
    refine lt_of_le_of_lt (b := (m : ℕ∞)) ?_ (ENat.coe_lt_top m)
    unfold feedbackClosureDimension
    refine iSup₂_le fun d hd => ?_
    obtain ⟨K, hK, stream, hs, t, ht, hcore⟩ := hd G
    by_contra hlt
    have : m < d := by
      have : (m : ℕ∞) < d := lt_of_not_ge hlt
      exact_mod_cast this
    exact Proofs.not_core_subset_of_generator hne hG hK hs (by omega) hcore
  · intro hlt
    set D := (feedbackClosureDimension C f).toNat with hD
    have hDeq : feedbackClosureDimension C f = D := (ENat.coe_toNat hlt.ne).symm
    have hnot : ¬ IsFeedbackClosureWitness C f (D + 1) := by
      intro hw
      have : ((D + 1 : ℕ) : ℕ∞) ≤ feedbackClosureDimension C f := by
        unfold feedbackClosureDimension
        exact le_iSup₂_of_le (D + 1) hw le_rfl
      rw [hDeq] at this
      have : D + 1 ≤ D := by exact_mod_cast this
      omega
    simp only [IsFeedbackClosureWitness, not_forall, not_exists, not_and] at hnot
    obtain ⟨G, hG⟩ := hnot
    refine ⟨D + 1, Proofs.feedbackMGeneratable_of_core_not_subset C f (D + 1) G ?_⟩
    intro K hK stream hs t ht hcore
    exact hG K hK stream hs t ht hcore

/-- Proposition 5 (p. 22): every finite collection of infinite languages is
uniformly generatable with `f` feedback queries, for every `f`. -/
theorem proposition_5 [Nonempty α] (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (f : ℕ) :
    FeedbackUniformlyGeneratable (F : Set (Set α)) f := by
  obtain ⟨b, hb⟩ := Proofs.exists_mGeneratable_of_finset F
  exact ⟨b, mGeneratable_toFeedback hb f⟩

/-- Proposition 4 (p. 9, proof pp. 22–23): a finite collection of infinite
languages is not `m`-generatable with `f` feedback queries iff against every
generator there are a target, an enumeration and a time with at least `m`
distinct strings at which the feedback closure (with the queries asked up to
and including that time) is finite, has at least `m` strings and contains
only observed strings. -/
theorem proposition_4 [Countable α] [Nonempty α] (F : Finset (Set α))
    (hF : ∀ L ∈ F, L.Infinite) (f m : ℕ) :
    ¬ FeedbackMGeneratable (F : Set (Set α)) f m ↔
      ∀ G : FeedbackGenerator α, ∃ K ∈ (F : Set (Set α)), ∃ stream : Generic.Stream α,
        Generic.Presents stream K ∧ ∃ t, m ≤ (Generic.sample stream t).card ∧
          (feedbackClosureCore (F : Set (Set α)) (Generic.sample stream t)
            (transcript G f K stream t)).Finite ∧
          m ≤ (feedbackClosureCore (F : Set (Set α)) (Generic.sample stream t)
            (transcript G f K stream t)).ncard ∧
          feedbackClosureCore (F : Set (Set α)) (Generic.sample stream t)
            (transcript G f K stream t) ⊆ ↑(Generic.sample stream t) := by
  have hne : ∀ L ∈ (F : Set (Set α)), L.Nonempty := fun L hL => (hF L hL).nonempty
  constructor
  · intro hnot G
    by_contra hcon
    apply hnot
    apply Proofs.feedbackMGeneratable_of_core_not_subset _ f m G
    intro K hK stream hs t ht hcore
    apply hcon
    have hsub : (Generic.sample stream t : Set α) ⊆ feedbackClosureCore (F : Set (Set α))
        (Generic.sample stream t) (transcript G f K stream t) :=
      CharikarPabbaraju.sample_subset_feedbackCommonCore _ _ _ _
    have heq := Set.Subset.antisymm hcore hsub
    refine ⟨K, hK, stream, hs, t, ht, ?_, ?_, hcore⟩
    · rw [heq]
      exact Finset.finite_toSet _
    · rw [heq, Set.ncard_coe_finset]
      exact ht
  · rintro h ⟨G, hG⟩
    obtain ⟨K, hK, stream, hs, t, ht, -, -, hcore⟩ := h G
    exact Proofs.not_core_subset_of_generator hne hG hK hs ht hcore

/-- Theorem 5 (p. 9, proof p. 23): if every subcollection with `|C| - f`
languages is `B(C')`-generatable, then `C` is
`max {B(C') : C' ⊆ C, |C'| = |C| - f}`-generatable with `f` feedback queries. -/
theorem theorem_5 (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (f : ℕ)
    (B : Finset (Set α) → ℕ)
    (hB : ∀ C' ⊆ F, C'.card = F.card - f → MGeneratable (C' : Set (Set α)) (B C')) :
    FeedbackMGeneratable (F : Set (Set α)) f
      ((F.powerset.filter fun C' => C'.card = F.card - f).sup B) := by
  haveI : Nonempty α := by
    rcases F.eq_empty_or_nonempty with rfl | ⟨L, hL⟩
    · obtain ⟨G, -⟩ := hB ∅ (Finset.empty_subset _) (by simp)
      exact ⟨G ∅⟩
    · exact ⟨(hF L hL).nonempty.some⟩
  apply Proofs.feedbackMGeneratable_of_subfamilies F hF f
  intro C' hC' hcard
  exact Proofs.mGeneratable_mono
    (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC', hcard⟩))
    (hB C' hC' hcard)

end Feedback

/-- Theorem 6 (p. 10, proof p. 25): for every `n ≥ 4` some collection of `n`
infinite LTT languages over an `n`-letter alphabet, each defined by one
profile, is not `2ⁿ`-generatable with `f` feedback queries for every
`f < |C| - 1`. -/
theorem theorem_6 (n : ℕ) (hn : 4 ≤ n) :
    ∃ F : Finset (Set (List (Fin n))), F.card = n ∧
      (∀ L ∈ F, L.Infinite ∧ ∃ P : LTT.Profile (Fin n), P.language = L) ∧
      ∀ f, f + 1 < F.card →
        ¬ FeedbackMGeneratable (F : Set (Set (List (Fin n)))) f (2 ^ n) := by
  obtain ⟨hcard, hinf, -, -⟩ := theorem_6_witness n hn
  refine ⟨exactlyOnceExceptClass n, hcard, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨hinf i, _, rfl⟩
  · intro f hf
    rw [hcard] at hf
    exact Proofs.not_feedbackMGeneratable_exactlyOnce hn f hf

/-- Theorem 13 (pp. 23–24): no algorithm outputs, for every finite list of
grammars generating infinite languages and every budget `f`, a threshold at
which the collection is generatable with `f` feedback queries.

Note (Level 1, 9 Dec 2026): as printed, with `f` part of the input, this
already follows from P16's `theorem_3_1` at `f = 0` (budget `0` is P16's
noiseless threshold). The content of the printed proof is the fixed-budget
statement `theorem_13_budget_one` below. -/
theorem theorem_13 :
    ¬ ∃ A : List CFG.Description × ℕ →. ℕ, Partrec A ∧
      ∀ (gs : List CFG.Description) (f : ℕ), (∀ g ∈ gs, (CFG.language g).Infinite) →
        ∃ m ∈ A (gs, f), FeedbackMGeneratable {L | ∃ g ∈ gs, L = CFG.language g} f m := by
  rintro ⟨A, hA, hgood⟩
  apply ComplexityBarriers.Results.theorem_3_1
  refine ⟨fun x => A ([x.1, x.2], 0), ?_, fun g h hg hh => ?_⟩
  · exact hA.comp ((Computable.list_cons.comp Computable.fst
      (Computable.list_cons.comp Computable.snd (Computable.const []))).pair
        (Computable.const 0))
  · have hall : ∀ g' ∈ [g, h], (CFG.language g').Infinite := by
      intro g' hg'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · exact hg
      · exact hh
    obtain ⟨m, hm, hgen⟩ := hgood [g, h] 0 hall
    have hset : {L | ∃ g' ∈ [g, h], L = CFG.language g'} =
        ({CFG.language g, CFG.language h} : Set (Set (List ℕ))) := by
      ext L
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g', rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨g, Or.inl rfl, rfl⟩
        · exact ⟨h, Or.inr rfl, rfl⟩
    rw [hset] at hgen
    refine ⟨m, hm, (feedbackMGeneratable_zero_iff ?_ m).mp hgen⟩
    intro L hL
    rcases hL with rfl | rfl
    · exact hg
    · exact hh

/-- Theorem 13 (p. 23), what the printed proof establishes: already for the
fixed budget `f = 1` no partial recursive procedure returns a valid
threshold for every finite list of grammars generating infinite languages.
Added as a second main result at the Level-1 check (9 Dec 2026); the
statement is unchanged from the step-1 supporting statement. -/
theorem theorem_13_budget_one :
    ¬ ∃ A : List CFG.Description →. ℕ, Partrec A ∧
      ∀ gs : List CFG.Description, (∀ g ∈ gs, (CFG.language g).Infinite) →
        ∃ m ∈ A gs, FeedbackMGeneratable {L | ∃ g ∈ gs, L = CFG.language g} 1 m := by
  rintro ⟨A, hA, hgood⟩
  apply ComplexityBarriers.Results.theorem_3_1
  refine ⟨fun x => A (Proofs.threeDesc x.1 x.2), hA.comp Proofs.threeDesc_primrec.to_comp,
    fun g h hg hh => ?_⟩
  obtain ⟨m, hm, hgen⟩ := hgood _ (Proofs.threeDesc_infinite hg hh)
  refine ⟨m, hm, ComplexityBarriers.mGeneratable_of_small_intersections ?_⟩
  intro S hS hSne hSfin
  have hAS : ∀ L ∈ S, L = CFG.language g ∨ L = CFG.language h := fun L hL => by
    simpa using hS hL
  by_cases hgS : CFG.language g ∈ S
  · by_cases hhS : CFG.language h ∈ S
    · have hci : Support.classIntersection S = CFG.language g ∩ CFG.language h := by
        ext x
        constructor
        · intro hx
          exact ⟨hx _ hgS, hx _ hhS⟩
        · rintro ⟨h1, h2⟩ L hL
          rcases hAS L hL with rfl | rfl
          · exact h1
          · exact h2
      rw [hci] at hSfin ⊢
      by_contra hle
      push_neg at hle
      exact Proofs.not_feedbackMGeneratable_threeDesc hg hh hSfin
        (feedbackMGeneratable_mono hle hgen)
    · exfalso
      apply hg
      refine hSfin.subset fun x hx L hL => ?_
      rcases hAS L hL with rfl | rfl
      · exact hx
      · exact absurd hL hhS
  · exfalso
    obtain ⟨L, hL⟩ := hSne
    rcases hAS L hL with rfl | rfl
    · exact hgS hL
    · apply hh
      refine hSfin.subset fun x hx L' hL' => ?_
      rcases hAS L' hL' with rfl | rfl
      · exact absurd hL' hgS
      · exact hx

/-- Theorem 14 (p. 24): NFAs with at most `s` states and `f < |C| - 1` give the
feedback bound `|Σ|^{s^{|C|-f}}`. -/
theorem theorem_14 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s f : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hnfa : ∀ L ∈ F, Automata.NFAAtMost s L) (hf : f + 1 < F.card) :
    FeedbackMGeneratable (F : Set (Set (List σ))) f (Fintype.card σ ^ (s ^ (F.card - f))) := by
  have key := theorem_5 F hinf f (fun _ => Fintype.card σ ^ (s ^ (F.card - f)))
    (fun C' hC' hcard => by
      have := Automata.regular_upper hσ C' s (fun L hL => hnfa L (hC' hL))
      rwa [hcard] at this)
  exact feedbackMGeneratable_mono (Finset.sup_le fun _ _ => le_rfl) key

/-- Theorem 15 (p. 25): LTT languages of size at most `s` and `f < |C| - 1`
give the feedback bound `|Σ|^{3r(r²+1)²}` with `r = s(|C| - f)`. -/
theorem theorem_15 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s f : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hltt : ∀ L ∈ F, LTT.LTTAtMost s L) (hf : f + 1 < F.card) :
    FeedbackMGeneratable (F : Set (Set (List σ))) f
      (Fintype.card σ ^
        (3 * (s * (F.card - f)) * ((s * (F.card - f)) ^ 2 + 1) ^ 2)) := by
  have key := theorem_5 F hinf f
    (fun _ => Fintype.card σ ^ (3 * (s * (F.card - f)) * ((s * (F.card - f)) ^ 2 + 1) ^ 2))
    (fun C' hC' hcard => by
      have := LTT.profile_upper hσ C' s (fun L hL => hltt L (hC' hL))
      rwa [hcard] at this)
  exact feedbackMGeneratable_mono (Finset.sup_le fun _ _ => le_rfl) key

/-- Theorem 16 (p. 25): PONFAs with at most `s` states and `f < |C| - 1` give
the feedback bound `|Σ|^{(|C|-f)(s-1)+1}`. -/
theorem theorem_16 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s f : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hpo : ∀ L ∈ F, POAtMost s L) (hf : f + 1 < F.card) :
    FeedbackMGeneratable (F : Set (Set (List σ))) f
      (Fintype.card σ ^ ((F.card - f) * (s - 1) + 1)) := by
  have key := theorem_5 F hinf f (fun _ => Fintype.card σ ^ ((F.card - f) * (s - 1) + 1))
    (fun C' hC' hcard => by
      have := theorem_2 hσ C' s (fun L hL => hinf L (hC' hL)) (fun L hL => hpo L (hC' hL))
      rwa [hcard] at this)
  exact feedbackMGeneratable_mono (Finset.sup_le fun _ _ => le_rfl) key

end GenLimit.SampleComplexityNPF.Results
