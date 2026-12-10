import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Bridges
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.LTTQuotientFinite

/-!
# Paper 47: cited results, examples, witnesses and proof ingredients

* Cited background, proved here by reuse: Theorem 1 (Li, Raman, Tewari; P02),
  Proposition 1 (Arenas et al. Proposition 2.3; P16), and the remark that
  finite collections have finite closure dimension (Core).
* Section 4's recipe, steps (iii)–(iv).
* Examples 1–3.
* The concrete witnesses of Theorems 6, 7 and 9, and the four-language
  construction of Theorem 13 (its adversary argument). The stronger
  fixed-budget statement the printed proof establishes,
  `theorem_13_budget_one`, is a main result in `Results.Overview`.
* Generic obstructions used by Theorems 8–10 and Corollary 3, threshold
  monotonicity, the left-quotient constructions of Appendix E.1, the
  prefix reduction of Corollary 9, and the facts about `FC(C, f)` used in
  the proof of Proposition 5.

Lemma 1 (Arenas et al. Lemma 3.2: from a Turing machine halting in exactly
`t` steps, two grammars whose intersection has exactly `2^t` words) is not
stated: P16 proves its consequence, P16 `theorem_3_1`, by a different
reduction, and the results of this paper that cite Lemma 1 (Corollaries 3
and 9, Theorem 13) are stated directly in `Results.Overview`.
-/

namespace GenLimit.SampleComplexityNPF.Results

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

/-! ## Cited background -/

/-- Theorem 1 (p. 5; Li, Raman, Tewari): finite closure dimension implies
uniform generatability. P02's Theorem 3.3 (sufficiency). -/
theorem theorem_1 {α : Type*} [Nonempty α] [Countable α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) (h : Generic.HasFiniteClosureDimension C) :
    Generic.UniformlyGeneratable C :=
  LiRamanTewari.finite_closure_dimension_implies_uniform hC h

/-- Section 3 (p. 5): every finite collection has finite closure dimension. -/
theorem finite_collection_closure_dimension {α : Type*} {C : Generic.LanguageClass α}
    (hC : C.Finite) : Generic.HasFiniteClosureDimension C :=
  Generic.finite_language_class_has_finite_closure_dimension hC

/-- Proposition 1 (p. 5; Arenas et al. Proposition 2.3): `C` is not
`m`-generatable iff some nonempty subcollection has a finite intersection
with at least `m` elements. P16's `not_mGeneratable_iff`. -/
theorem proposition_1 {α : Type*} [Nonempty α] (C : Generic.LanguageClass α) (m : ℕ) :
    ¬ MGeneratable C m ↔
      ∃ S ⊆ C, S.Nonempty ∧ (Support.classIntersection S).Finite ∧
        m ≤ (Support.classIntersection S).ncard :=
  not_mGeneratable_iff C m

/-! ## Section 4: the recipe -/

/-- Section 4 (p. 5), steps (iii)–(iv): if every finite intersection of a
nonempty subcollection contains only strings of length at most `ℓ`, then it
has fewer than `|Σ|^{ℓ+1}` strings and `C` is `|Σ|^{ℓ+1}`-generatable; this
number is the paper's `B(C)`. -/
theorem recipe {σ : Type*} [Fintype σ] (hσ : 2 ≤ Fintype.card σ) (C : Set (Set (List σ)))
    (ℓ : ℕ)
    (h : ∀ S ⊆ C, S.Nonempty → (Support.classIntersection S).Finite →
      ∀ w ∈ Support.classIntersection S, w.length ≤ ℓ) :
    MGeneratable C (Fintype.card σ ^ (ℓ + 1)) := by
  apply mGeneratable_of_small_intersections
  intro S hS hne hfin
  exact ncard_lt_of_length_lt hσ fun w hw => Nat.lt_succ_of_le (h S hS hne hfin w hw)

/-! ## Threshold monotonicity -/

section Monotone

variable {α : Type*}

/-- A larger threshold is easier at a fixed noise level (used in
Corollary 3's proof). -/
theorem noisyMGeneratable_mono {C : Generic.LanguageClass α} {k m m' : ℕ} (hm : m ≤ m')
    (h : NoisyMGeneratable C k m) : NoisyMGeneratable C k m' := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL stream hs t ht s hts => ?_⟩
  obtain ⟨r, hr, hrc⟩ := Generic.exists_sample_card_eq_of_le (stream := stream) (t := t)
    (k := m) (by rw [ht]; exact hm)
  exact hG L hL stream hs r hrc s (hr.trans hts)

/-- A larger threshold is easier for prompted generation. -/
theorem promptedMGeneratable_mono {σ : Type*} {C : Set (Set (List σ))} {P : Set (List σ)}
    {m m' : ℕ} (hm : m ≤ m') (h : PromptedMGeneratable C P m) :
    PromptedMGeneratable C P m' := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun p hp K hK stream hs t ht s hts => ?_⟩
  obtain ⟨r, hr, hrc⟩ := Proofs.exists_observedContinuations_card_eq_of_le (stream := stream)
    (p := p) (t := t) (k := m) (by rw [ht]; exact hm)
  exact hG p hp K hK stream hs r hrc s (hr.trans hts)

/-- A larger threshold is easier with feedback. -/
theorem feedbackMGeneratable_mono {C : Generic.LanguageClass α} {f m m' : ℕ} (hm : m ≤ m')
    (h : FeedbackMGeneratable C f m) : FeedbackMGeneratable C f m' := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun L hL stream hs t ht s hts => ?_⟩
  obtain ⟨r, hr, hrc⟩ := Generic.exists_sample_card_eq_of_le (stream := stream) (t := t)
    (k := m) (by rw [ht]; exact hm)
  exact hG L hL stream hs r hrc s (hr.trans hts)

end Monotone

/-! ## Noisy obstructions (proof pattern of Theorems 8–10 and Corollary 3) -/

section NoisyObstruction

variable {α : Type*}

/-- Theorems 8–10 (pp. 16–18), proof pattern: if the whole collection has a
finite intersection with at least `N` strings, and for each `L ∈ F` there
are at least `k` strings outside `L` but inside every other language, then
`F` is not `(N + k|F|)`-generatable at noise level `k`. -/
theorem noisy_obstruction [Countable α] (F : Finset (Set α))
    (hF : Generic.UUS (F : Set (Set α))) (hne : F.Nonempty) (N k : ℕ)
    (hfin : (Support.classIntersection (F : Set (Set α))).Finite)
    (hN : N ≤ (Support.classIntersection (F : Set (Set α))).ncard)
    (hnoise : ∀ L ∈ F, (k : ℕ∞) ≤ {x | x ∉ L ∧ ∀ L' ∈ F, L' ≠ L → x ∈ L'}.encard) :
    ¬ NoisyMGeneratable (F : Set (Set α)) k (N + k * F.card) := by
  set I := Support.classIntersection (F : Set (Set α)) with hIdef
  obtain ⟨I0, hI0sub, hI0card⟩ : ∃ I0 : Finset α, I0 ⊆ hfin.toFinset ∧ I0.card = N :=
    Finset.exists_subset_card_eq (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hN)
  have hI0 : ∀ x ∈ I0, ∀ L ∈ F, x ∈ L := fun x hx L hL =>
    (hfin.mem_toFinset.mp (hI0sub hx)) L hL
  have hpriv : ∀ L ∈ F, ∃ T : Finset α,
      (∀ x ∈ T, x ∉ L ∧ ∀ L' ∈ F, L' ≠ L → x ∈ L') ∧ T.card = k := by
    intro L hL
    obtain ⟨t, hts, htk⟩ := Set.exists_subset_encard_eq (hnoise L hL)
    have htfin : t.Finite := Set.finite_of_encard_eq_coe htk
    refine ⟨htfin.toFinset, fun x hx => hts (htfin.mem_toFinset.mp hx), ?_⟩
    rw [htfin.encard_eq_coe_toFinset_card] at htk
    exact_mod_cast htk
  choose! T hT using hpriv
  set S : Finset α := I0 ∪ F.biUnion T with hSdef
  have hdisj1 : Disjoint I0 (F.biUnion T) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨L, hL, hxT⟩ := Finset.mem_biUnion.mp hx'
    exact ((hT L hL).1 x hxT).1 (hI0 x hx L hL)
  have hdisj2 : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact ((hT L' hL').1 x hx').1 (((hT L hL).1 x hx).2 L' hL' (Ne.symm hne))
  have hcard : S.card = N + k * F.card := by
    rw [hSdef, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2, hI0card,
      Finset.sum_congr rfl (fun L hL => (hT L hL).2), Finset.sum_const, smul_eq_mul, mul_comm]
  have hV : ∀ L ∈ F, L ∈ NoisyExamples.noisyVersionSpace (F : Set (Set α)) S k := by
    intro L hL
    refine ⟨hL, ?_⟩
    simp only [NoisyExamples.positivePart]
    have hsub : S.filter (· ∉ L) ⊆ T L := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxS, hxL⟩ := hx
      rcases Finset.mem_union.mp hxS with h | h
      · exact absurd (hI0 x h L hL) hxL
      · obtain ⟨L', hL', hxT⟩ := Finset.mem_biUnion.mp h
        by_cases hLL : L' = L
        · rw [← hLL]
          exact hxT
        · exact absurd (((hT L' hL').1 x hxT).2 L hL (Ne.symm hLL)) hxL
    have a1 := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun x => x ∈ L)
    have a2 := Finset.card_le_card hsub
    rw [(hT L hL).2] at a2
    omega
  have hcore : NoisyExamples.noisyCommonCore (F : Set (Set α)) S k ⊆ I :=
    fun x hx L hL => hx L (hV L hL)
  have key := Proofs.not_noisyMGeneratable_of_witness hF k S
    ⟨_, hV _ hne.choose_spec⟩ (hfin.subset hcore)
  rwa [hcard] at key

/-- Theorems 9–10 and Corollary 3 (pp. 16–18), proof pattern: two infinite
languages with a finite intersection of at least `N` strings are not
`(N + 2k)`-generatable at noise level `k`. -/
theorem pair_noisy_obstruction [Countable α] {L₁ L₂ : Set α} (h₁ : L₁.Infinite)
    (h₂ : L₂.Infinite) (hfin : (L₁ ∩ L₂).Finite) {N : ℕ} (hN : N ≤ (L₁ ∩ L₂).ncard)
    (k : ℕ) : ¬ NoisyMGeneratable {L₁, L₂} k (N + 2 * k) := by
  have hne : L₁ ≠ L₂ := by
    rintro rfl
    exact h₁ (by simpa using hfin)
  have hFc : ({L₁, L₂} : Finset (Set α)).card = 2 := Finset.card_pair hne
  have hcoe : (({L₁, L₂} : Finset (Set α)) : Set (Set α)) = {L₁, L₂} := by simp
  have hI : Support.classIntersection (({L₁, L₂} : Finset (Set α)) : Set (Set α)) = L₁ ∩ L₂ := by
    ext x
    simp [Support.classIntersection]
  have hUUS : Generic.UUS (({L₁, L₂} : Finset (Set α)) : Set (Set α)) := by
    intro L hL
    rw [hcoe] at hL
    rcases hL with rfl | rfl
    · exact h₁
    · exact h₂
  have key := noisy_obstruction {L₁, L₂} hUUS ⟨L₁, by simp⟩ N k (hI ▸ hfin) (hI ▸ hN) ?_
  · rwa [hcoe, hFc, mul_comm] at key
  · intro L hL
    rw [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · have hinf : (L₂ \ (L ∩ L₂)).Infinite := h₂.diff hfin
      have hsub : L₂ \ (L ∩ L₂) ⊆ {x | x ∉ L ∧ ∀ L' ∈ ({L, L₂} : Finset (Set α)), L' ≠ L → x ∈ L'} := by
        rintro x ⟨hx2, hx⟩
        refine ⟨fun hx1 => hx ⟨hx1, hx2⟩, fun L' hL' hne' => ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hL'
        rcases hL' with rfl | rfl
        · exact absurd rfl hne'
        · exact hx2
      rw [(hinf.mono hsub).encard_eq]
      exact le_top
    · have hinf : (L₁ \ (L₁ ∩ L)).Infinite := h₁.diff hfin
      have hsub : L₁ \ (L₁ ∩ L) ⊆ {x | x ∉ L ∧ ∀ L' ∈ ({L₁, L} : Finset (Set α)), L' ≠ L → x ∈ L'} := by
        rintro x ⟨hx1, hx⟩
        refine ⟨fun hx2 => hx ⟨hx1, hx2⟩, fun L' hL' hne' => ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hL'
        rcases hL' with rfl | rfl
        · exact hx1
        · exact absurd rfl hne'
      rw [(hinf.mono hsub).encard_eq]
      exact le_top

end NoisyObstruction

/-! ## Examples -/

/-- Example 1 (p. 13): the grammar `S → ε | aSb` generates `{aⁿbⁿ}`
(`a = 0`, `b = 1`). -/
theorem example_1 :
    CFG.language anbnGrammar = {w | ∃ n, w = List.replicate n 0 ++ List.replicate n 1} := by
  have hback : ∀ n, CFG.Reads (CFG.grammar anbnGrammar) [.nonterminal (0 : ℕ)]
      (List.replicate n 0 ++ List.replicate n 1) := by
    intro n
    induction n with
    | zero =>
      apply (CFG.expand_iff anbnGrammar 0 [] _).mpr
      exact ⟨[], by simp [anbnGrammar], .empty⟩
    | succ n ih =>
      apply (CFG.expand_iff anbnGrammar 0 [] _).mpr
      refine ⟨[.inl 0, .inr 0, .inl 1], by simp [anbnGrammar], ?_⟩
      simp only [List.map_cons, List.map_nil, CFG.symbol, List.append_nil]
      have : List.replicate (n + 1) 0 ++ List.replicate (n + 1) 1 =
          0 :: ((List.replicate n 0 ++ List.replicate n 1) ++ [1]) := by
        rw [show List.replicate (n + 1) 1 = List.replicate n 1 ++ [1] from
          List.replicate_succ' .., List.replicate_succ]
        simp
      rw [this]
      exact .letter 0 (CFG.Reads.append ih (.letter 1 .empty))
  have hfwd : ∀ N w, w.length ≤ N →
      CFG.Reads (CFG.grammar anbnGrammar) [.nonterminal (0 : ℕ)] w →
        ∃ n, w = List.replicate n 0 ++ List.replicate n 1 := by
    intro N
    induction N with
    | zero =>
      intro w hw _
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨0, by simp [this]⟩
    | succ N ih =>
      intro w hw h
      obtain ⟨rhs, hrhs, hr⟩ := (CFG.expand_iff anbnGrammar 0 [] w).mp h
      simp only [anbnGrammar, List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil,
        or_false] at hrhs
      rcases hrhs with rfl | rfl
      · rw [List.map_nil, List.nil_append, CFG.empty_iff] at hr
        exact ⟨0, by simp [hr]⟩
      · simp only [List.map_cons, List.map_nil, CFG.symbol, List.append_nil] at hr
        obtain ⟨v, rfl, hv⟩ := (CFG.letter_iff _ _ _).mp hr
        have hv2 : CFG.Reads (CFG.grammar anbnGrammar)
            ([.nonterminal (0 : ℕ)] ++ [.terminal 1]) v := hv
        obtain ⟨u, v', rfl, hu, hv'⟩ := CFG.Reads.split hv2
        obtain ⟨x, rfl, hx⟩ := (CFG.letter_iff _ _ _).mp hv'
        rw [CFG.empty_iff] at hx
        subst hx
        obtain ⟨n, rfl⟩ := ih u (by simp only [List.length_cons, List.length_append] at hw; omega) hu
        refine ⟨n + 1, ?_⟩
        rw [show List.replicate (n + 1) 1 = List.replicate n 1 ++ [1] from
          List.replicate_succ' .., List.replicate_succ]
        simp
  ext w
  rw [CFG.mem_language]
  exact ⟨fun h => hfwd _ w le_rfl h, fun ⟨n, hn⟩ => hn ▸ hback n⟩

/-- Example 2 (p. 15): with `x ∈ L₁ ∩ L₂ ∩ L₃`, `y ∈ L₁ ∩ L₂ ∖ L₃` and
`z ∈ L₂ ∩ L₃ ∖ L₁`, all three languages are consistent with `{x, y, z}` at
noise level `1`, and the noisy closure is `L₁ ∩ L₂ ∩ L₃`. -/
theorem example_2 {α : Type*} {L₁ L₂ L₃ : Set α} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ L₁ ∧ x ∈ L₂ ∧ x ∈ L₃) (hy : y ∈ L₁ ∧ y ∈ L₂ ∧ y ∉ L₃)
    (hz : z ∉ L₁ ∧ z ∈ L₂ ∧ z ∈ L₃) :
    NoisyExamples.noisyVersionSpace {L₁, L₂, L₃} {x, y, z} 1 = {L₁, L₂, L₃} ∧
      NoisyExamples.noisyCommonCore {L₁, L₂, L₃} {x, y, z} 1 = L₁ ∩ L₂ ∩ L₃ := by
  classical
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hcard : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hpos : ∀ L : Set α, (x ∈ L → y ∈ L → z ∉ L → 2 ≤ (NoisyExamples.positivePart {x, y, z} L).card) ∧
      (x ∈ L → y ∉ L → z ∈ L → 2 ≤ (NoisyExamples.positivePart {x, y, z} L).card) ∧
      (x ∈ L → y ∈ L → z ∈ L → 2 ≤ (NoisyExamples.positivePart {x, y, z} L).card) := by
    intro L
    have key : ∀ a b, a ∈ L → b ∈ L → a ≠ b → a ∈ ({x, y, z} : Finset α) →
        b ∈ ({x, y, z} : Finset α) → 2 ≤ (NoisyExamples.positivePart {x, y, z} L).card := by
      intro a b ha hb hab ha' hb'
      have hsub : ({a, b} : Finset α) ⊆ NoisyExamples.positivePart {x, y, z} L := by
        intro c hc
        unfold NoisyExamples.positivePart
        rw [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · convert Finset.mem_filter.mpr ⟨ha', ha⟩
        · convert Finset.mem_filter.mpr ⟨hb', hb⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hab] at this
    refine ⟨fun h1 h2 _ => key x y h1 h2 hxy (by simp) (by simp),
      fun h1 _ h3 => key x z h1 h3 hxz (by simp) (by simp),
      fun h1 h2 _ => key x y h1 h2 hxy (by simp) (by simp)⟩
  have hV : NoisyExamples.noisyVersionSpace {L₁, L₂, L₃} {x, y, z} 1 = {L₁, L₂, L₃} := by
    ext L
    simp only [NoisyExamples.noisyVersionSpace, Set.mem_setOf_eq, hcard]
    constructor
    · exact fun h => h.1
    · intro hL
      refine ⟨hL, ?_⟩
      rcases hL with rfl | rfl | rfl
      · have := (hpos L).1 hx1 hy1 hz1; omega
      · have := (hpos L).2.2 hx2 hy2 hz2; omega
      · have := (hpos L).2.1 hx3 hy3 hz3; omega
  refine ⟨hV, ?_⟩
  ext w
  simp only [NoisyExamples.noisyCommonCore, hV, Set.mem_setOf_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨⟨h L₁ (Or.inl rfl), h L₂ (Or.inr (Or.inl rfl))⟩, h L₃ (Or.inr (Or.inr rfl))⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ L (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3

/-- Example 3 (p. 19): with the infinite prompt domain `{1ⁿ# : n ≥ 1}`, the
two infinite languages `L₁, L₂` satisfy Assumption 1, have
`L₁^{pₙ} ∩ L₂^{pₙ} = Aₙ` of size `n`, and are not prompted uniformly
generatable. -/
theorem example_3 :
    exampleThreePrompts.Infinite ∧
      (exampleThreeLanguage 0).Infinite ∧ (exampleThreeLanguage 1).Infinite ∧
      PromptRobust {exampleThreeLanguage 0, exampleThreeLanguage 1} exampleThreePrompts ∧
      (∀ n, 1 ≤ n →
        quotient (exampleThreeLanguage 0) (exampleThreePrompt n) ∩
            quotient (exampleThreeLanguage 1) (exampleThreePrompt n) = exampleThreeBlock n ∧
          (exampleThreeBlock n).ncard = n) ∧
      ¬ PromptedUniformlyGeneratable {exampleThreeLanguage 0, exampleThreeLanguage 1}
        exampleThreePrompts :=
  Proofs.exampleThree_all

/-! ## Concrete witnesses -/

/-- Theorem 7 (p. 16), the construction: for `s ≥ 2` the two counting
automata are partially ordered with `s` states and recognize
`{w : #_a(w) ≤ s-1}` and `{w : #_b(w) ≤ s-1}`; both languages are infinite
and their intersection is finite with `C(2s, s) - 1` words. -/
theorem theorem_7_witness (s : ℕ) (hs : 2 ≤ s) :
    (∀ b : Bool, IsPartiallyOrdered (countNFA b s) ∧
      (countNFA b s).accepts = countAtMost b s ∧ (countAtMost b s).Infinite) ∧
    (countAtMost true s ∩ countAtMost false s).Finite ∧
    (countAtMost true s ∩ countAtMost false s).ncard = Nat.choose (2 * s) s - 1 := by
  exact ⟨fun b => ⟨Proofs.countNFA_isPartiallyOrdered' b s, Proofs.countNFA_accepts b s (by omega),
    Proofs.countAtMost_infinite' b s⟩, Proofs.countAtMost_inter_finite s,
    Proofs.countAtMost_inter_ncard s (by omega)⟩

/-- Theorem 6 (p. 25), the construction: the `n` profiles
`(ε, ε, {(j, = 1) : j ≠ i})` define `n` distinct infinite languages; any
two or more of them intersect in the permutations of the alphabet; and
every string lies in all of them, in at most one of them, or in none. -/
theorem theorem_6_witness (n : ℕ) (hn : 4 ≤ n) :
    (exactlyOnceExceptClass n).card = n ∧
      (∀ i, ((exactlyOnceExcept n i).language).Infinite) ∧
      (∀ S ⊆ (exactlyOnceExceptClass n : Set (Set (List (Fin n)))), 2 ≤ S.ncard →
        Support.classIntersection S = {w | w.Perm (List.finRange n)}) ∧
      (∀ x : List (Fin n), (∀ i, x ∈ (exactlyOnceExcept n i).language) ∨
        ∀ i j, x ∈ (exactlyOnceExcept n i).language →
          x ∈ (exactlyOnceExcept n j).language → i = j) := by
  have hmem : ∀ L ∈ (exactlyOnceExceptClass n : Set (Set (List (Fin n)))),
      ∃ i, (exactlyOnceExcept n i).language = L := by
    intro L hL
    simpa [exactlyOnceExceptClass] using hL
  refine ⟨?_, fun i => Proofs.exactlyOnceExcept_infinite i, ?_, ?_⟩
  · rw [exactlyOnceExceptClass, Finset.card_image_of_injective _
      Proofs.exactlyOnceExcept_injective, Finset.card_univ, Fintype.card_fin]
  · intro S hS h2
    have hSfin : S.Finite := (Finset.finite_toSet _).subset hS
    obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := (Set.one_lt_ncard hSfin).mp (by omega)
    obtain ⟨i, rfl⟩ := hmem L₁ (hS hL₁)
    obtain ⟨j, rfl⟩ := hmem L₂ (hS hL₂)
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    ext w
    simp only [Support.classIntersection, Set.mem_setOf_eq]
    constructor
    · intro hw
      exact Proofs.perm_of_mem_two hij (hw _ hL₁) (hw _ hL₂)
    · intro hw L hL
      obtain ⟨k, rfl⟩ := hmem L (hS hL)
      exact Proofs.mem_exactlyOnceExcept_of_perm hw k
  · intro x
    by_cases h : ∃ i j, i ≠ j ∧ x ∈ (exactlyOnceExcept n i).language ∧
        x ∈ (exactlyOnceExcept n j).language
    · obtain ⟨i, j, hij, hi, hj⟩ := h
      left
      intro k
      exact Proofs.mem_exactlyOnceExcept_of_perm (Proofs.perm_of_mem_two hij hi hj) k
    · right
      intro i j hi hj
      by_contra hij
      exact h ⟨i, j, hij, hi, hj⟩

/-- Theorem 9 (p. 17), the printed construction: the profiles `P₁, P₂` of
equations (10)–(11) have size at most `7(n+1)` in P16's size measure,
define infinite languages, and intersect in the `n!` permutations. -/
theorem theorem_9_paper_profiles (n : ℕ) (hn : 4 ≤ n) :
    (parityProfile n true).size ≤ 7 * (n + 1) ∧ (parityProfile n false).size ≤ 7 * (n + 1) ∧
      (parityProfile n true).language.Infinite ∧ (parityProfile n false).language.Infinite ∧
      (parityProfile n true).language ∩ (parityProfile n false).language =
        {w | w.Perm (List.finRange n)} ∧
      ((parityProfile n true).language ∩ (parityProfile n false).language).ncard =
        n.factorial := by
  have heq : (parityProfile n true).language ∩ (parityProfile n false).language =
      {w | w.Perm (List.finRange n)} := by
    ext w
    exact Proofs.mem_parityProfile_inter w
  refine ⟨(Proofs.parityProfile_size true).le, (Proofs.parityProfile_size false).le,
    Proofs.parityProfile_infinite (by omega) true, Proofs.parityProfile_infinite (by omega) false,
    heq, ?_⟩
  rw [heq]
  exact Support.ncard_perm_finRange n

/-! ## Appendix E.1: left quotients -/

/-- Appendix E.1 (p. 20), regular languages: shifting the initial states
gives an NFA for `L^p` with the same states. -/
theorem nfaAtMost_quotient {σ : Type*} {s : ℕ} {L : Set (List σ)}
    (h : Automata.NFAAtMost s L) (p : List σ) : Automata.NFAAtMost s (quotient L p) := by
  obtain ⟨q, hq, M, hM⟩ := h
  refine ⟨q, hq, ⟨M.step, M.evalFrom M.start p, M.accept⟩, ?_⟩
  ext w
  rw [← hM]
  change (∃ S ∈ M.accept, S ∈ List.foldl M.stepSet (List.foldl M.stepSet M.start p) w) ↔
    (∃ S ∈ M.accept, S ∈ List.foldl M.stepSet M.start (p ++ w))
  rw [List.foldl_append]

/-- Appendix E.1 (p. 20), PO languages: the shifted automaton is still
partially ordered. -/
theorem poAtMost_quotient {σ : Type*} {s : ℕ} {L : Set (List σ)}
    (h : POAtMost s L) (p : List σ) : POAtMost s (quotient L p) := by
  obtain ⟨q, hq, M, hPO, hM⟩ := h
  refine ⟨q, hq, ⟨M.step, M.evalFrom M.start p, M.accept⟩, ?_, ?_⟩
  · exact hPO
  · ext w
    rw [← hM]
    change (∃ S ∈ M.accept, S ∈ List.foldl M.stepSet (List.foldl M.stepSet M.start p) w) ↔
      (∃ S ∈ M.accept, S ∈ List.foldl M.stepSet M.start (p ++ w))
    rw [List.foldl_append]

/-- Appendix E.1 (p. 20), LTT languages, over a finite alphabet (as in the
paper): the quotient of a profile language by `p` is a finite union of
profile languages of size less than twice the original, together with
strings shorter than the original size. Over an infinite alphabet the
statement fails (`Proofs.lttProfile_quotient_false`, `σ = ℕ`). -/
theorem lttProfile_quotient {σ : Type*} [Fintype σ] (P : LTT.Profile σ) (p : List σ) :
    ∃ Qs : List (LTT.Profile σ), (∀ Q ∈ Qs, Q.size < 2 * P.size) ∧
      ∃ E : Set (List σ), (∀ w ∈ E, w.length < P.size) ∧
        quotient P.language p = {w | ∃ Q ∈ Qs, w ∈ Q.language} ∪ E :=
  Proofs.lttProfile_quotient_of_fintype P p

/-- Corollary 9 (p. 21), the reduction: prefixing every language with `p`
turns `m`-generatability into `m`-prompted uniform generatability for the
single prompt `p`, and back. -/
theorem promptedMGeneratable_prefix_iff {σ : Type*} [Countable σ] {C : Set (Set (List σ))}
    (hC : Generic.UUS C) (p : List σ) (m : ℕ) :
    PromptedMGeneratable ((fun L => (p ++ ·) '' L) '' C) {p} m ↔ MGeneratable C m := by
  have hq := Proofs.quotientClass_prefix_image C p
  constructor
  · intro h
    have := Proofs.mGeneratable_quotientClass_of_prompted h (Set.mem_singleton p) ?_
    · rwa [hq] at this
    · rintro _ ⟨L, hL, rfl⟩
      rw [Proofs.quotient_prefix_image]
      exact (hC L hL).nonempty
  · intro h
    apply Proofs.promptedMGeneratable_of_quotient
    intro p' hp'
    rw [Set.mem_singleton_iff.mp hp', hq]
    exact h

/-! ## The feedback closure dimension (proof of Proposition 5) -/

section FeedbackDimension

variable {α : Type*}

/-- Proposition 5's proof (p. 22): more queries can only lower `FC(C, f)`. -/
theorem feedbackClosureDimension_antitone (C : Generic.LanguageClass α) {f f' : ℕ}
    (h : f ≤ f') : feedbackClosureDimension C f' ≤ feedbackClosureDimension C f := by
  unfold feedbackClosureDimension
  refine iSup₂_le fun d hd => ?_
  refine le_iSup₂_of_le d ?_ le_rfl
  intro G
  obtain ⟨G', hG'⟩ := Proofs.exists_truncated_feedbackGenerator G h
  obtain ⟨K, hK, stream, hs, t, ht, hcore⟩ := hd G'
  refine ⟨K, hK, stream, hs, t, ht, ?_⟩
  rw [← (hG' K stream t).1]
  exact hcore

/-- Proposition 5's proof (p. 22): `FC(C, 0)` is the closure dimension
`C(C)` of Definition 6 (finite case). The domain must be nonempty: over an
empty type no feedback generator exists, so `FC(∅, 0) = ⊤`. -/
theorem feedbackClosureDimension_zero [Countable α] [Nonempty α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) {d : ℕ} (hd : Generic.HasClosureDimension C d) :
    feedbackClosureDimension C 0 = d := by
  obtain ⟨hat, hex⟩ := hd
  apply le_antisymm
  · unfold feedbackClosureDimension
    refine iSup₂_le fun d' hd' => ?_
    obtain ⟨S, hS, hV, hcore⟩ := Proofs.exists_sample_of_isFeedbackClosureWitness_zero hd'
    by_contra hlt
    have hlt' : d < S.card := by
      have : (d : ℕ∞) < d' := lt_of_not_ge hlt
      have : d < d' := by exact_mod_cast this
      omega
    exact hat S hlt' hV (S.finite_toSet.subset hcore)
  · rcases hex with rfl | ⟨S, rfl, hS⟩
    · exact zero_le _
    · unfold feedbackClosureDimension
      exact le_iSup₂_of_le S.card
        (Proofs.isFeedbackClosureWitness_zero_of_closureWitness hC hS) le_rfl

/-- Proposition 5's proof (p. 22): `FC(C, 0)` is the closure dimension
`C(C)` of Definition 6 (infinite case). -/
theorem feedbackClosureDimension_zero_eq_top [Countable α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) (hd : Generic.HasInfiniteClosureDimension C) :
    feedbackClosureDimension C 0 = ⊤ := by
  unfold feedbackClosureDimension
  refine ENat.eq_top_iff_forall_ge.mpr fun d => ?_
  obtain ⟨S, hS, hW⟩ := hd d
  exact le_iSup₂_of_le S.card (Proofs.isFeedbackClosureWitness_zero_of_closureWitness hC hW)
    (by exact_mod_cast hS)

end FeedbackDimension

/-! ## Theorem 13: the printed construction -/

section FourLanguages

variable {τ : Type*}

/-- Theorem 13 (p. 24), the construction: for infinite `A`, `B` with finite
`H = A ∩ B`, the four languages are infinite, any two distinct ones have a
finite intersection, the intersection of all four is
`D = {x$xᴿ$x$xᴿ : x ∈ H}` with `|D| = |H|`, and every string lies in at
least two of them or lies outside at least two of them. -/
theorem fourLanguages_facts {A B : Set (List τ)} (hA : A.Infinite) (hB : B.Infinite)
    (hfin : (A ∩ B).Finite) :
    (fourLanguages A B).ncard = 4 ∧
      (∀ L ∈ fourLanguages A B, L.Infinite) ∧
      (∀ L ∈ fourLanguages A B, ∀ L' ∈ fourLanguages A B, L ≠ L' → (L ∩ L').Finite) ∧
      Support.classIntersection (fourLanguages A B) = fourLanguageDiagonal A B ∧
      (fourLanguageDiagonal A B).ncard = (A ∩ B).ncard ∧
      ∀ x, 2 ≤ {L | L ∈ fourLanguages A B ∧ x ∈ L}.ncard ∨
        2 ≤ {L | L ∈ fourLanguages A B ∧ x ∉ L}.ncard :=
  Proofs.fourLanguages_facts' hA hB hfin

/-- Theorem 13 (p. 24), the adversary: the four languages are not
`|A ∩ B|`-generatable with one feedback query. -/
theorem theorem_13_adversary [Countable τ] {A B : Set (List τ)} (hA : A.Infinite)
    (hB : B.Infinite) (hfin : (A ∩ B).Finite) :
    ¬ FeedbackMGeneratable (fourLanguages A B) 1 (A ∩ B).ncard :=
  Proofs.not_feedbackMGeneratable_four hA hB hfin

end FourLanguages

end GenLimit.SampleComplexityNPF.Results
