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
  sorry

/-- Theorem 7 (p. 14): for every `s ≥ 2` there are two distinct infinite PO
languages over a binary alphabet, each recognized by a PONFA with `s`
states, that are not `(C(2s, s) - 1)`-generatable. -/
theorem theorem_7 (s : ℕ) (hs : 2 ≤ s) :
    ∃ L₁ L₂ : Set (List Bool), L₁.Infinite ∧ L₂.Infinite ∧ L₁ ≠ L₂ ∧
      POWith s L₁ ∧ POWith s L₂ ∧ ¬ MGeneratable {L₁, L₂} (Nat.choose (2 * s) s - 1) := by
  sorry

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
  sorry

/-- Theorem 3 (p. 7, proof p. 15): a finite collection of infinite languages
that is `b`-generatable is `(b + k|C|)`-generatable at noise level `k`. -/
theorem theorem_3 [Nonempty α] (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite)
    {b : ℕ} (hb : MGeneratable (F : Set (Set α)) b) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set α)) k (b + k * F.card) := by
  sorry

/-- Corollary 2 (p. 15): every finite collection of infinite languages is
uniformly `m`-generatable at noise level `k` for some `m`, for every `k`. -/
theorem corollary_2 [Nonempty α] (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (k : ℕ) :
    ∃ m, NoisyMGeneratable (F : Set (Set α)) k m := by
  sorry

end Noise

/-- Corollary 3 (p. 16): for every noise level `k`, no algorithm (partial
recursive function on pairs of grammar descriptions) outputs, for every two
grammars generating infinite languages, a threshold at which the pair is
uniformly generatable at noise level `k`. -/
theorem corollary_3 (k : ℕ) :
    ¬ ∃ A : CFG.Description × CFG.Description →. ℕ, Partrec A ∧
      ∀ g h : CFG.Description, (CFG.language g).Infinite → (CFG.language h).Infinite →
        ∃ m ∈ A (g, h), NoisyMGeneratable {CFG.language g, CFG.language h} k m := by
  sorry

/-- Corollary 4 (p. 16): NFAs with at most `s` states give the noisy bound
`|Σ|^{s^{|C|}} + k|C|`. -/
theorem corollary_4 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hnfa : ∀ L ∈ F, Automata.NFAAtMost s L) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set (List σ))) k
      (Fintype.card σ ^ (s ^ F.card) + k * F.card) := by
  sorry

/-- Theorem 8 (pp. 16–17): there is `c` such that for all `k` and all
`ℓ, n ≥ 1` some collection of `2^ℓ` infinite binary regular languages, each
accepted by a DFA with at most `c·ℓ·n` states, is not
`(2^{n^{|C|}} + k|C|)`-generatable at noise level `k`. -/
theorem theorem_8 :
    ∃ c : ℕ, ∀ k ℓ n : ℕ, 0 < ℓ → 0 < n → ∃ F : Finset (Set (List Bool)),
      F.card = 2 ^ ℓ ∧ (∀ L ∈ F, L.Infinite ∧ Blocks.DFAAtMost (c * ℓ * n) L) ∧
        ¬ NoisyMGeneratable (F : Set (Set (List Bool))) k (2 ^ (n ^ F.card) + k * F.card) := by
  sorry

/-- Corollary 5 (p. 17): LTT languages of size at most `s` (P16's total
size) give the noisy bound `|Σ|^{3s|C|((s|C|)²+1)²} + k|C|`. -/
theorem corollary_5 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hltt : ∀ L ∈ F, LTT.LTTAtMost s L) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set (List σ))) k
      (Fintype.card σ ^ (3 * (s * F.card) * ((s * F.card) ^ 2 + 1) ^ 2) + k * F.card) := by
  sorry

/-- Theorem 9 (p. 17): for every `n ≥ 4` two distinct infinite languages over
an `n`-letter alphabet, each defined by a profile of size at most `7(n+1)`,
are not `(2ⁿ + 2k)`-generatable at noise level `k`, for every `k` (one pair
for all `k`). -/
theorem theorem_9 (n : ℕ) (hn : 4 ≤ n) :
    ∃ P Q : LTT.Profile (Fin n), P.size ≤ 7 * (n + 1) ∧ Q.size ≤ 7 * (n + 1) ∧
      P.language.Infinite ∧ Q.language.Infinite ∧ P.language ≠ Q.language ∧
      ∀ k, ¬ NoisyMGeneratable {P.language, Q.language} k (2 ^ n + 2 * k) := by
  sorry

/-- Corollary 6 (p. 18): PONFAs with at most `s` states give the noisy bound
`|Σ|^{|C|(s-1)+1} + k|C|`. -/
theorem corollary_6 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hpo : ∀ L ∈ F, POAtMost s L) (k : ℕ) :
    NoisyMGeneratable (F : Set (Set (List σ))) k
      (Fintype.card σ ^ (F.card * (s - 1) + 1) + k * F.card) := by
  sorry

/-- Theorem 10 (p. 18): for every `s ≥ 2` two distinct infinite binary PO
languages, each recognized by a PONFA with `s` states, are not
`(C(2s, s) - 1 + 2k)`-generatable at noise level `k`, for every `k` (one
pair for all `k`). -/
theorem theorem_10 (s : ℕ) (hs : 2 ≤ s) :
    ∃ L₁ L₂ : Set (List Bool), L₁.Infinite ∧ L₂.Infinite ∧ L₁ ≠ L₂ ∧
      POWith s L₁ ∧ POWith s L₂ ∧
      ∀ k, ¬ NoisyMGeneratable {L₁, L₂} k (Nat.choose (2 * s) s - 1 + 2 * k) := by
  sorry

/-! ## Section 7 and Appendix E: prompts -/

section Prompts

variable {σ : Type*}

/-- Theorem 11 (pp. 18–19): a collection of infinite languages is prompted
uniformly generatable iff its prompted closure dimension is finite. -/
theorem theorem_11 [Countable σ] (C : Set (Set (List σ))) (P : Set (List σ))
    (hC : Generic.UUS C) :
    PromptedUniformlyGeneratable C P ↔ promptedClosureDimension C P < ⊤ := by
  sorry

/-- Corollary 1 (p. 8, proof p. 19): for a finite prompt domain, every finite
collection of infinite languages satisfying Assumption 1 is prompted
uniformly generatable. -/
theorem corollary_1 (F : Finset (Set (List σ))) (P : Set (List σ)) (hP : P.Finite)
    (hF : ∀ L ∈ F, L.Infinite) (hA : PromptRobust (F : Set (Set (List σ))) P) :
    PromptedUniformlyGeneratable (F : Set (Set (List σ))) P := by
  sorry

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
  sorry

/-- Theorem 4 (p. 8, proof p. 20): if for every prompt `p ∈ P` the quotient
collection `{L^p : L ∈ C}` is `m`-generatable, then `C` is `m`-prompted
uniformly generatable. The paper takes `m = sup_p B({L^p : L ∈ C})`. -/
theorem theorem_4 (F : Finset (Set (List σ))) (P : Set (List σ))
    (hF : ∀ L ∈ F, L.Infinite) (hA : PromptRobust (F : Set (Set (List σ))) P) (m : ℕ)
    (hm : ∀ p ∈ P, MGeneratable (quotientClass (F : Set (Set (List σ))) p) m) :
    PromptedMGeneratable (F : Set (Set (List σ))) P m := by
  sorry

end Prompts

/-- Corollary 7 (p. 21): NFAs with at most `s` states give the prompted
bound `|Σ|^{s^{|C|}}`, for any prompt domain. -/
theorem corollary_7 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (P : Set (List σ)) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hA : PromptRobust (F : Set (Set (List σ))) P) (hnfa : ∀ L ∈ F, Automata.NFAAtMost s L) :
    PromptedMGeneratable (F : Set (Set (List σ))) P (Fintype.card σ ^ (s ^ F.card)) := by
  sorry

/-- Corollary 8 (p. 21): LTT languages of size at most `s` give the prompted
bound `|Σ|^{3r(r²+1)²}` with `r = 2s|C|`, for any prompt domain. -/
theorem corollary_8 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (P : Set (List σ)) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hA : PromptRobust (F : Set (Set (List σ))) P) (hltt : ∀ L ∈ F, LTT.LTTAtMost s L) :
    PromptedMGeneratable (F : Set (Set (List σ))) P
      (Fintype.card σ ^ (3 * (2 * s * F.card) * ((2 * s * F.card) ^ 2 + 1) ^ 2)) := by
  sorry

/-- Corollary 9 (p. 21): for every prompt `p`, no algorithm outputs, for every
two grammars generating infinite languages that satisfy Assumption 1 for
`P = {p}`, a threshold at which the pair is prompted uniformly generatable. -/
theorem corollary_9 (p : List ℕ) :
    ¬ ∃ A : CFG.Description × CFG.Description →. ℕ, Partrec A ∧
      ∀ g h : CFG.Description, (CFG.language g).Infinite → (CFG.language h).Infinite →
        PromptRobust {CFG.language g, CFG.language h} {p} →
          ∃ m ∈ A (g, h), PromptedMGeneratable {CFG.language g, CFG.language h} {p} m := by
  sorry

/-- Corollary 10 (p. 21): PONFAs with at most `s` states give the prompted
bound `|Σ|^{|C|(s-1)+1}`, for any prompt domain. -/
theorem corollary_10 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (P : Set (List σ)) (s : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hA : PromptRobust (F : Set (Set (List σ))) P) (hpo : ∀ L ∈ F, POAtMost s L) :
    PromptedMGeneratable (F : Set (Set (List σ))) P (Fintype.card σ ^ (F.card * (s - 1) + 1)) := by
  sorry

/-! ## Section 8 and Appendix F: feedback -/

section Feedback

variable {α : Type*}

/-- Theorem 12 (p. 22): a collection of infinite languages is uniformly
generatable with `f` feedback queries iff `FC(C, f)` is finite. -/
theorem theorem_12 [Countable α] [Nonempty α] (C : Generic.LanguageClass α)
    (hC : Generic.UUS C) (f : ℕ) :
    FeedbackUniformlyGeneratable C f ↔ feedbackClosureDimension C f < ⊤ := by
  sorry

/-- Proposition 5 (p. 22): every finite collection of infinite languages is
uniformly generatable with `f` feedback queries, for every `f`. -/
theorem proposition_5 [Nonempty α] (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (f : ℕ) :
    FeedbackUniformlyGeneratable (F : Set (Set α)) f := by
  sorry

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
  sorry

/-- Theorem 5 (p. 9, proof p. 23): if every subcollection with `|C| - f`
languages is `B(C')`-generatable, then `C` is
`max {B(C') : C' ⊆ C, |C'| = |C| - f}`-generatable with `f` feedback queries. -/
theorem theorem_5 (F : Finset (Set α)) (hF : ∀ L ∈ F, L.Infinite) (f : ℕ)
    (B : Finset (Set α) → ℕ)
    (hB : ∀ C' ⊆ F, C'.card = F.card - f → MGeneratable (C' : Set (Set α)) (B C')) :
    FeedbackMGeneratable (F : Set (Set α)) f
      ((F.powerset.filter fun C' => C'.card = F.card - f).sup B) := by
  sorry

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
  sorry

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
  sorry

/-- Theorem 13 (p. 23), what the printed proof establishes: already for the
fixed budget `f = 1` no partial recursive procedure returns a valid
threshold for every finite list of grammars generating infinite languages.
Added as a second main result at the Level-1 check (9 Dec 2026); the
statement is unchanged from the step-1 supporting statement. -/
theorem theorem_13_budget_one :
    ¬ ∃ A : List CFG.Description →. ℕ, Partrec A ∧
      ∀ gs : List CFG.Description, (∀ g ∈ gs, (CFG.language g).Infinite) →
        ∃ m ∈ A gs, FeedbackMGeneratable {L | ∃ g ∈ gs, L = CFG.language g} 1 m := by
  sorry

/-- Theorem 14 (p. 24): NFAs with at most `s` states and `f < |C| - 1` give the
feedback bound `|Σ|^{s^{|C|-f}}`. -/
theorem theorem_14 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s f : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hnfa : ∀ L ∈ F, Automata.NFAAtMost s L) (hf : f + 1 < F.card) :
    FeedbackMGeneratable (F : Set (Set (List σ))) f (Fintype.card σ ^ (s ^ (F.card - f))) := by
  sorry

/-- Theorem 15 (p. 25): LTT languages of size at most `s` and `f < |C| - 1`
give the feedback bound `|Σ|^{3r(r²+1)²}` with `r = s(|C| - f)`. -/
theorem theorem_15 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s f : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hltt : ∀ L ∈ F, LTT.LTTAtMost s L) (hf : f + 1 < F.card) :
    FeedbackMGeneratable (F : Set (Set (List σ))) f
      (Fintype.card σ ^
        (3 * (s * (F.card - f)) * ((s * (F.card - f)) ^ 2 + 1) ^ 2)) := by
  sorry

/-- Theorem 16 (p. 25): PONFAs with at most `s` states and `f < |C| - 1` give
the feedback bound `|Σ|^{(|C|-f)(s-1)+1}`. -/
theorem theorem_16 {σ : Type} [Fintype σ] (hσ : 2 ≤ Fintype.card σ)
    (F : Finset (Set (List σ))) (s f : ℕ) (hinf : ∀ L ∈ F, L.Infinite)
    (hpo : ∀ L ∈ F, POAtMost s L) (hf : f + 1 < F.card) :
    FeedbackMGeneratable (F : Set (Set (List σ))) f
      (Fintype.card σ ^ ((F.card - f) * (s - 1) + 1)) := by
  sorry

end GenLimit.SampleComplexityNPF.Results
