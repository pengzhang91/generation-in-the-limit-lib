import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Bridges

/-!
# Paper 47: cited results, examples, witnesses and proof ingredients

* Cited background, proved here by reuse: Theorem 1 (Li, Raman, Tewari; P02),
  Proposition 1 (Arenas et al. Proposition 2.3; P16), and the remark that
  finite collections have finite closure dimension (Core).
* Section 4's recipe, steps (iii)–(iv).
* Examples 1–3.
* The concrete witnesses of Theorems 6, 7 and 9, and the four-language
  construction of Theorem 13 (its adversary argument and the stronger
  fixed-budget statement the printed proof establishes).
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
  sorry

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
  sorry

/-- Theorems 9–10 and Corollary 3 (pp. 16–18), proof pattern: two infinite
languages with a finite intersection of at least `N` strings are not
`(N + 2k)`-generatable at noise level `k`. -/
theorem pair_noisy_obstruction [Countable α] {L₁ L₂ : Set α} (h₁ : L₁.Infinite)
    (h₂ : L₂.Infinite) (hfin : (L₁ ∩ L₂).Finite) {N : ℕ} (hN : N ≤ (L₁ ∩ L₂).ncard)
    (k : ℕ) : ¬ NoisyMGeneratable {L₁, L₂} k (N + 2 * k) := by
  sorry

end NoisyObstruction

/-! ## Examples -/

/-- Example 1 (p. 13): the grammar `S → ε | aSb` generates `{aⁿbⁿ}`
(`a = 0`, `b = 1`). -/
theorem example_1 :
    CFG.language anbnGrammar = {w | ∃ n, w = List.replicate n 0 ++ List.replicate n 1} := by
  sorry

/-- Example 2 (p. 15): with `x ∈ L₁ ∩ L₂ ∩ L₃`, `y ∈ L₁ ∩ L₂ ∖ L₃` and
`z ∈ L₂ ∩ L₃ ∖ L₁`, all three languages are consistent with `{x, y, z}` at
noise level `1`, and the noisy closure is `L₁ ∩ L₂ ∩ L₃`. -/
theorem example_2 {α : Type*} {L₁ L₂ L₃ : Set α} {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ L₁ ∧ x ∈ L₂ ∧ x ∈ L₃) (hy : y ∈ L₁ ∧ y ∈ L₂ ∧ y ∉ L₃)
    (hz : z ∉ L₁ ∧ z ∈ L₂ ∧ z ∈ L₃) :
    NoisyExamples.noisyVersionSpace {L₁, L₂, L₃} {x, y, z} 1 = {L₁, L₂, L₃} ∧
      NoisyExamples.noisyCommonCore {L₁, L₂, L₃} {x, y, z} 1 = L₁ ∩ L₂ ∩ L₃ := by
  sorry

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
        exampleThreePrompts := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ## Appendix E.1: left quotients -/

/-- Appendix E.1 (p. 20), regular languages: shifting the initial states
gives an NFA for `L^p` with the same states. -/
theorem nfaAtMost_quotient {σ : Type*} {s : ℕ} {L : Set (List σ)}
    (h : Automata.NFAAtMost s L) (p : List σ) : Automata.NFAAtMost s (quotient L p) := by
  sorry

/-- Appendix E.1 (p. 20), PO languages: the shifted automaton is still
partially ordered. -/
theorem poAtMost_quotient {σ : Type*} {s : ℕ} {L : Set (List σ)}
    (h : POAtMost s L) (p : List σ) : POAtMost s (quotient L p) := by
  sorry

/-- Appendix E.1 (p. 20), LTT languages: the quotient of a profile language
by `p` is a finite union of profile languages of size less than twice the
original, together with strings shorter than the original size. -/
theorem lttProfile_quotient {σ : Type*} (P : LTT.Profile σ) (p : List σ) :
    ∃ Qs : List (LTT.Profile σ), (∀ Q ∈ Qs, Q.size < 2 * P.size) ∧
      ∃ E : Set (List σ), (∀ w ∈ E, w.length < P.size) ∧
        quotient P.language p = {w | ∃ Q ∈ Qs, w ∈ Q.language} ∪ E := by
  sorry

/-- Corollary 9 (p. 21), the reduction: prefixing every language with `p`
turns `m`-generatability into `m`-prompted uniform generatability for the
single prompt `p`, and back. -/
theorem promptedMGeneratable_prefix_iff {σ : Type*} [Countable σ] {C : Set (Set (List σ))}
    (hC : Generic.UUS C) (p : List σ) (m : ℕ) :
    PromptedMGeneratable ((fun L => (p ++ ·) '' L) '' C) {p} m ↔ MGeneratable C m := by
  sorry

/-! ## The feedback closure dimension (proof of Proposition 5) -/

section FeedbackDimension

variable {α : Type*}

/-- Proposition 5's proof (p. 22): more queries can only lower `FC(C, f)`. -/
theorem feedbackClosureDimension_antitone (C : Generic.LanguageClass α) {f f' : ℕ}
    (h : f ≤ f') : feedbackClosureDimension C f' ≤ feedbackClosureDimension C f := by
  sorry

/-- Proposition 5's proof (p. 22): `FC(C, 0)` is the closure dimension
`C(C)` of Definition 6 (finite case). The domain must be nonempty: over an
empty type no feedback generator exists, so `FC(∅, 0) = ⊤`. -/
theorem feedbackClosureDimension_zero [Countable α] [Nonempty α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) {d : ℕ} (hd : Generic.HasClosureDimension C d) :
    feedbackClosureDimension C 0 = d := by
  sorry

/-- Proposition 5's proof (p. 22): `FC(C, 0)` is the closure dimension
`C(C)` of Definition 6 (infinite case). -/
theorem feedbackClosureDimension_zero_eq_top [Countable α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) (hd : Generic.HasInfiniteClosureDimension C) :
    feedbackClosureDimension C 0 = ⊤ := by
  sorry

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
        2 ≤ {L | L ∈ fourLanguages A B ∧ x ∉ L}.ncard := by
  sorry

/-- Theorem 13 (p. 24), the adversary: the four languages are not
`|A ∩ B|`-generatable with one feedback query. -/
theorem theorem_13_adversary [Countable τ] {A B : Set (List τ)} (hA : A.Infinite)
    (hB : B.Infinite) (hfin : (A ∩ B).Finite) :
    ¬ FeedbackMGeneratable (fourLanguages A B) 1 (A ∩ B).ncard := by
  sorry

end FourLanguages

/-- Theorem 13 (p. 23), what the printed proof establishes: already for the
fixed budget `f = 1` no partial recursive procedure returns a valid
threshold for every finite list of grammars generating infinite languages. -/
theorem theorem_13_budget_one :
    ¬ ∃ A : List CFG.Description →. ℕ, Partrec A ∧
      ∀ gs : List CFG.Description, (∀ g ∈ gs, (CFG.language g).Infinite) →
        ∃ m ∈ A gs, FeedbackMGeneratable {L | ∃ g ∈ gs, L = CFG.language g} 1 m := by
  sorry

end GenLimit.SampleComplexityNPF.Results
