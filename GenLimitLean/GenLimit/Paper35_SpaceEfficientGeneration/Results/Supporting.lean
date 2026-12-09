import GenLimit.Paper35_SpaceEfficientGeneration.Examples
import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Rank
import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.LowerMain
import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.UpperMain
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Space-efficient generation: supporting results

* Elementary facts about the objectives and the class `C_{s,k}`
  (count of automata, p. 5; finiteness tests, p. 9; products, Appendix B).
* Observation 5, Proposition 6 (as correctness of Algorithm 1 plus the
  recursion-depth bound of the Savitch-style search), Proposition 7,
  Proposition 8 and the two remarks on `≺₁` (p. 8), Lemma 9.
* Lemma 11 (the `INDEX_n` lower bound, proved here), the facts about the
  reduction languages used in Lemma 12, the relaxed form of Lemma 12
  (Appendix D), and Lemma 12 as printed together with its refutation.
* The unary-alphabet identifier and the full-breadth variant (pp. 10, 24).
-/

namespace GenLimit.SpaceEfficientGeneration.Results

open GenLimit.SpaceEfficientGeneration
open scoped symmDiff

universe u v w

/-! ## Objectives -/

section Objectives

variable {σ : Type u} {Mem : Type v}

/-- Footnote 5: the hallucination-free objective implies the relaxed
symmetric-difference objective with the same gap. -/
theorem generatesWithSymmDiff_of_generatesWithGap (A : StreamingLearner σ Mem)
    {C : Set (Set (List σ))} {Δ : ℕ} (h : A.GeneratesWithGap C Δ) :
    A.GeneratesWithSymmDiff C Δ := by
  intro K hK stream hP
  obtain ⟨T, hT⟩ := h K hK stream hP
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨hsub, hgap⟩ := hT t ht
  have hEq : A.hypLang stream t ∆ K = K \ A.hypLang stream t := by
    rw [Set.symmDiff_def, Set.diff_eq_empty.mpr hsub, Set.empty_union]
  rw [hEq]
  exact hgap

/-- Identification in the limit is generation with gap `0`. -/
theorem generatesWithGap_zero_of_identifies (A : StreamingLearner σ Mem)
    {C : Set (Set (List σ))} (h : A.IdentifiesInLimit C) : A.GeneratesWithGap C 0 := by
  intro K hK stream hP
  obtain ⟨T, hT⟩ := h K hK stream hP
  refine ⟨T, fun t ht => ?_⟩
  rw [hT t ht, Set.diff_self, Set.encard_empty]
  exact ⟨le_rfl, le_rfl⟩

/-- The number of strings of length at most `n` over an alphabet of size `k`
is `1 + k + ⋯ + kⁿ`. -/
theorem encard_shortStrings (σ : Type u) [Fintype σ] (n : ℕ) :
    (shortStrings σ n).encard =
      ((∑ i ∈ Finset.range (n + 1), Fintype.card σ ^ i : ℕ) : ℕ∞) :=
  Proofs.encard_shortStrings σ n

/-- For `k ≥ 2`, `1 + k + ⋯ + kⁿ ≤ 2 kⁿ`; with `n = 2s - 2` this is the
`O(k^{2s-2})` of Theorem 3. -/
theorem geom_sum_le_two_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ 2 * k ^ n :=
  Proofs.geom_sum_le_two_mul hk n

/-- Omitting only strings of length at most `n` gives the gap
`1 + k + ⋯ + kⁿ`. -/
theorem generatesWithGap_of_omittingOnlyShort [Fintype σ] (A : StreamingLearner σ Mem)
    {C : Set (Set (List σ))} {n : ℕ} (h : A.GeneratesOmittingOnlyShort C n) :
    A.GeneratesWithGap C (∑ i ∈ Finset.range (n + 1), Fintype.card σ ^ i) :=
  Proofs.generatesWithGap_of_omittingOnlyShort A h

end Objectives

/-! ## The class `C_{s,k}` and automata facts -/

section Automata

variable {σ : Type u}

theorem dfaClass_mono {s s' : ℕ} (h : s ≤ s') : dfaClass σ s ⊆ dfaClass σ s' := by
  rintro L ⟨n, hn, M, hM⟩
  exact ⟨n, hn.trans h, M, hM⟩

/-- `C_{1,k} = {∅, Σ*}`: a one-state automaton accepts nothing or
everything. -/
theorem dfaClass_one (σ : Type u) :
    dfaClass σ 1 = {∅, Set.univ} := by
  ext L
  simp only [dfaClass, DFAAtMost, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, M, rfl⟩
    interval_cases n
    · exact M.start.elim0
    · by_cases h0 : (0 : Fin 1) ∈ M.accept
      · right
        ext x
        have hx : M.eval x = 0 := Fin.eq_zero _
        simp [hx, h0]
      · left
        ext x
        have hx : M.eval x = 0 := Fin.eq_zero _
        simp [hx, h0]
  · rintro (rfl | rfl)
    · exact ⟨1, le_rfl, (oneStateDFA σ false).dfa, by
        ext x; simp [oneStateDFA]⟩
    · exact ⟨1, le_rfl, (oneStateDFA σ true).dfa, by
        ext x; simp [oneStateDFA]⟩

/-- p. 5: `C_{s,k}` is finite, with at most `2^s · s^{ks}` languages (every
automaton with at most `s` states is padded to exactly `s` states with start
state `0`). -/
theorem dfaClass_finite_card (σ : Type u) [Fintype σ] [DecidableEq σ] (s : ℕ) :
    (dfaClass σ s).Finite ∧ (dfaClass σ s).ncard ≤ 2 ^ s * s ^ (Fintype.card σ * s) :=
  Proofs.dfaClass_finite_card σ s

/-- Appendix B: the language of the product automaton. -/
theorem langOf_productDFA {Q₁ : Type v} {Q₂ : Type w} (C : DFA σ Q₁) (D : DFA σ Q₂)
    (rule : Prop → Prop → Prop) :
    langOf (productDFA C D rule) = {x | rule (x ∈ langOf C) (x ∈ langOf D)} :=
  Proofs.langOf_productDFA C D rule

/-- p. 9: over a finite alphabet, a DFA language is infinite iff it contains a
string at least as long as the number of states. -/
theorem dfa_language_infinite_iff [Finite σ] {Q : Type v} [Fintype Q] (M : DFA σ Q) :
    (langOf M).Infinite ↔ ∃ x ∈ langOf M, Fintype.card Q ≤ x.length :=
  Proofs.dfa_language_infinite_iff M

end Automata

/-! ## Observation 5 and Proposition 6 -/

section Rank

variable {β : Type u}

/-- Observation 5 (p. 6): if `a' ≺ a` then `rank(a) ≥ rank(a') + 1`. -/
theorem observation_5 (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) {a a' : β}
    (ha' : a' ∈ S) (h : r a' a) : rank r S a' + 1 ≤ rank r S a :=
  Proofs.observation_5 r S ha' h

/-- Proposition 6, correctness of `path` (Algorithm 1): for `ℓ ≥ 1`,
`path(C, D, ℓ)` holds iff there is a chain `C ≺ B₁ ≺ ⋯ ≺ B_{ℓ-1} ≺ D` with
all `Bᵢ ∈ S`. -/
theorem proposition_6_path (r : β → β → Prop) [DecidableRel r] (S : List β) (C D : β)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    pathCheck r S C D ℓ = true ↔
      ∃ l : List β, l.length + 1 = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (C :: (l ++ [D])) :=
  Proofs.proposition_6_path r S C D hℓ

/-- Proposition 6, correctness of `computeRank`: it returns the rank (2). -/
theorem proposition_6_computeRank [DecidableEq β] (r : β → β → Prop) [DecidableRel r]
    [IsStrictOrder β r] (S : List β) (hS : S.Nodup) {D : β} (hD : D ∈ S) :
    computeRank r S D = rank r S.toFinset D :=
  Proofs.proposition_6_computeRank r S hS hD

/-- Proposition 6, correctness of `rankIteration`: it lists every element of
`S` once, in a topological order of `≺`. -/
theorem proposition_6_rankListing (r : β → β → Prop) [DecidableRel r] [IsStrictOrder β r]
    (S : List β) (hS : S.Nodup) :
    (rankListing r S).Perm S ∧
      ∀ i j : Fin (rankListing r S).length,
        r ((rankListing r S).get i) ((rankListing r S).get j) → i < j :=
  Proofs.proposition_6_rankListing r S hS

/-- Proposition 6, the space accounting (cost model): a `path` query with `ℓ`
steps keeps at most `⌈log₂ ℓ⌉ + 1` frames alive at once, since the second
recursive call reuses the space of the first. Each frame stores `C`, `D` and
`ℓ`, i.e. `poly(s, k)` bits when `ℓ ≤ N`. -/
theorem proposition_6_frames (ℓ : ℕ) : pathFrames ℓ ≤ Nat.clog 2 ℓ + 1 :=
  Proofs.proposition_6_frames ℓ

end Rank

/-! ## Proposition 7 -/

section Orders

/-- Footnote 9: `≺₁` is a strict partial order. -/
theorem prec1_isStrictOrder (α : Type u) : IsStrictOrder (Set α) Prec1 where
  irrefl a h := (ssubset_irrefl a) h
  trans _ _ _ hab hbc := ssubset_trans hab hbc

/-- Proposition 7 (pp. 8, 20): `≺₂` is a strict partial order (on arbitrary
sets, not only regular languages). -/
theorem proposition_7 (α : Type u) : IsStrictOrder (Set α) Prec2 :=
  Proofs.prec2_isStrictOrder α

/-- Any finite family can be relisted in a topological order of a strict
order (the existence used in Sections 3 and 3.3). -/
theorem exists_topological_relabeling {α : Type u} {N : ℕ} (r : Set α → Set α → Prop)
    [IsStrictOrder (Set α) r] (raw : Fin (N + 1) → Set α) :
    ∃ e : Equiv.Perm (Fin (N + 1)), IsTopologicallySorted r (raw ∘ e) :=
  Proofs.exists_topological_relabeling r raw

end Orders

/-! ## Proposition 8 and the remarks on `≺₁` -/

section Traversal

open GenLimit.BoundedMemory

variable {α : Type u} {N : ℕ}

/-- Proposition 8 (p. 9): `SpaceEfficientTraversal(≺₂)` (P31's last-guess
learner on a `≺₂`-sorted list, starting at index `0`) converges to an index
`f` with `|L_f △ K| < ∞`; if every string of `K` occurs infinitely often in
the stream, the limit language is `K`. The memory claim is
`traversalLearner_card` together with Proposition 6. -/
theorem proposition_8 (langs : Fin (N + 1) → Set α)
    (hsorted : IsTopologicallySorted Prec2 langs) (target : Fin (N + 1)) (stream : ℕ → α)
    (hP : Generic.Presents stream (langs target)) :
    (∃ T f, ∀ t, T ≤ t →
        incrementalRun (orderedIncrementalLearner langs) 0 stream t = f ∧
          (langs f ∆ langs target).Finite) ∧
      ((∀ x ∈ langs target, {t | stream t = x}.Infinite) →
        ∃ T, ∀ t, T ≤ t →
          langs (incrementalRun (orderedIncrementalLearner langs) 0 stream t) = langs target) :=
  Proofs.proposition_8 langs hsorted target stream hP

/-- p. 8: with `≺₁`, the traversal identifies the target when every string of
the target occurs infinitely often. -/
theorem prec1_traversal_identifies_of_infinitely_often (langs : Fin (N + 1) → Set α)
    (hsorted : IsTopologicallySorted Prec1 langs) (target : Fin (N + 1)) (stream : ℕ → α)
    (hP : Generic.Presents stream (langs target))
    (hinf : ∀ x ∈ langs target, {t | stream t = x}.Infinite) :
    ∃ T, ∀ t, T ≤ t →
      langs (incrementalRun (orderedIncrementalLearner langs) 0 stream t) = langs target :=
  Proofs.prec1_traversal_identifies_of_infinitely_often langs hsorted target stream hP hinf

/-- p. 8: with `≺₁`, the traversal can converge to a hypothesis with
infinitely many strings outside the target. -/
theorem prec1_traversal_can_hallucinate :
    ∃ (langs : Fin 3 → Set ℕ) (target : Fin 3) (stream : ℕ → ℕ),
      IsTopologicallySorted Prec1 langs ∧ Generic.Presents stream (langs target) ∧
        ∃ T f, ∀ t, T ≤ t →
          incrementalRun (orderedIncrementalLearner langs) 0 stream t = f ∧
            (langs f \ langs target).Infinite :=
  Proofs.prec1_traversal_can_hallucinate

/-- The persistent memory of the streaming traversal: one index and one state
of the current automaton. -/
theorem traversalLearner_card {σ : Type u} (dfas : Fin (N + 1) → FinDFA σ) :
    Fintype.card (Σ i : Fin (N + 1), Fin (dfas i).size) = ∑ i, (dfas i).size := by
  simp [Fintype.card_sigma]

end Traversal

/-! ## Lemma 9 -/

section LemmaNine

variable {σ : Type u}

/-- Lemma 9 (pp. 10, 21), after Gawrychowski–Jeż–Maletti 2011, Lemma 5: if
two DFAs with at most `s` states have a finite symmetric difference, no string
of length at least `2s - 1` lies in it. -/
theorem lemma_9 {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁) (B : DFA σ Q₂)
    {s : ℕ} (hA : Fintype.card Q₁ ≤ s) (hB : Fintype.card Q₂ ≤ s)
    (hfin : (langOf A ∆ langOf B).Finite) (x : List σ) (hx : 2 * s - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B :=
  Proofs.lemma_9 A B hA hB hfin x hx

/-- The bound the proof of Lemma 9 actually gives: `|Q_A| + |Q_B| - 1`. -/
theorem lemma_9_sharp {Q₁ Q₂ : Type v} [Fintype Q₁] [Fintype Q₂] (A : DFA σ Q₁)
    (B : DFA σ Q₂) (hfin : (langOf A ∆ langOf B).Finite) (x : List σ)
    (hx : Fintype.card Q₁ + Fintype.card Q₂ - 1 ≤ x.length) :
    x ∉ langOf A ∆ langOf B :=
  Proofs.lemma_9_sharp A B hfin x hx

end LemmaNine

/-! ## Lemma 11: the `INDEX_n` lower bound (Kushilevitz 1997) -/

section Index

/-- Lemma 11 (p. 11, proof p. 24), counting form: a correct deterministic
one-way protocol for `INDEX_n` over `[k]` has at least `kⁿ` messages. -/
theorem lemma_11 {n k : ℕ} {Msg : Type v} [Fintype Msg] (P : IndexProtocol n k Msg)
    (hP : P.Correct) : k ^ n ≤ Fintype.card Msg :=
  Proofs.index_card_le P hP

/-- Lemma 11, bit form: a protocol whose messages fit in `c` bits needs
`c ≥ n log₂ k`. -/
theorem lemma_11_bits {n k c : ℕ} (hk : 0 < k) {Msg : Type v} [Fintype Msg]
    (P : IndexProtocol n k Msg) (hP : P.Correct) (hc : Fintype.card Msg ≤ 2 ^ c) :
    (n : ℝ) * Real.logb 2 k ≤ c := by
  have hpow : (k : ℝ) ^ n ≤ (2 : ℝ) ^ c := by
    exact_mod_cast (lemma_11 P hP).trans hc
  have hkpos : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hkpos hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  exact hlog

end Index

/-! ## The reduction languages of Lemma 12 -/

section Reduction

variable (κ : ℕ) [NeZero κ]

theorem enc_length (p j : ℕ) : (enc κ p j).length = p :=
  Proofs.enc_length κ p j

/-- Distinct numbers below `κ^p` have distinct encodings. -/
theorem enc_injective {p j j' : ℕ} (hj : j < κ ^ p) (hj' : j' < κ ^ p)
    (h : enc κ p j = enc κ p j') : j = j' :=
  Proofs.enc_injective κ hj hj' h

/-- Every block has exactly `κ^ℓ` strings. -/
theorem blockLanguage_encard (p ℓ j : ℕ) :
    (blockLanguage κ p ℓ j).encard = ((κ ^ ℓ : ℕ) : ℕ∞) :=
  Proofs.blockLanguage_encard κ p ℓ j

/-- A block is recognized by a DFA with `p + ℓ + 3` states (positions
`0, …, p + ℓ + 1` and a dead state). The paper says `p + ℓ + 2` (p. 12). -/
theorem blockLanguage_mem_dfaClass (hκ : 1 < κ) (p ℓ j : ℕ) :
    blockLanguage κ p ℓ j ∈ dfaClass (Fin κ) (p + ℓ + 3) :=
  Proofs.blockLanguage_mem_dfaClass κ hκ p ℓ j

/-- p. 12 and Figure 1: `Base(i, q)` is recognized by a DFA with at most
`2p + ℓ + 5` states. -/
theorem baseLanguage_mem_dfaClass (hκ : 1 < κ) (p ℓ i q : ℕ) :
    baseLanguage κ p ℓ i q ∈ dfaClass (Fin κ) (2 * p + ℓ + 5) :=
  Proofs.baseLanguage_mem_dfaClass κ hκ p ℓ i q

/-- Appendix D: for `q ≠ q'` the targets `Base(i, q)` and `Base(i, q')` differ
exactly on the two blocks, `2κ^ℓ` strings. -/
theorem baseLanguage_symmDiff_encard (hκ : 1 < κ) {n p ℓ i q q' : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ κ ^ (p - 1)) (hi : i < n) (hq : q < κ) (hq' : q' < κ) (hne : q ≠ q') :
    (baseLanguage κ p ℓ i q ∆ baseLanguage κ p ℓ i q').encard = ((2 * κ ^ ℓ : ℕ) : ℕ∞) :=
  Proofs.baseLanguage_symmDiff_encard κ hκ hp hnp hi hq hq' hne

end Reduction

/-! ## Lemma 12: the relaxed form and the printed form -/

section LemmaTwelve

/-- Appendix D, relaxed objective: Lemma 12 (integer form, as in
`Results.lemma_12`) for learners that only guarantee `|L(A(t)) △ K| ≤ Δ`. -/
theorem lemma_12_symmDiff (σ : Type u) [Fintype σ] [DecidableEq σ]
    (hk : 2 ≤ Fintype.card σ) {n p ℓ s m : ℕ} (hp : 1 ≤ p)
    (hnp : n ≤ Fintype.card σ ^ (p - 1)) (hs : 2 * p + ℓ + 5 ≤ s)
    (hm : 2 ^ m < Fintype.card σ ^ n) {Mem : Type v} [Fintype Mem]
    (A : StreamingLearner σ Mem) (hA : A.UsesAtMostBits m) {Δ : ℕ}
    (hgen : A.GeneratesWithSymmDiff (dfaClass σ s) Δ) :
    Fintype.card σ ^ ℓ ≤ Δ :=
  Proofs.lemma_12_symmDiff σ hk hp hnp hs hm A hA hgen

/-- Lemma 12 exactly as printed (p. 11): every learner with `m` bits has gap at
least `k^{s - 2 log_k((m+1)/log₂ k) - 3}`, with no condition on `m` or `s`. -/
def Lemma12AsPrinted : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ], 2 ≤ Fintype.card σ →
    ∀ (s m : ℕ) (Mem : Type) [Fintype Mem] (A : StreamingLearner σ Mem),
      A.UsesAtMostBits m → ∀ Δ : ℕ, A.GeneratesWithGap (dfaClass σ s) Δ →
        (Fintype.card σ : ℝ) ^ ((s : ℝ) -
          2 * Real.logb (Fintype.card σ) ((m + 1 : ℝ) / Real.logb 2 (Fintype.card σ)) - 3) ≤ Δ

/-- The one-state learner that always outputs `Σ*` identifies `C_{1,k}`. -/
theorem constLearner_univ_identifies (σ : Type u) :
    (constLearner (oneStateDFA σ true)).IdentifiesInLimit (dfaClass σ 1) := by
  intro K hK stream hP
  rw [dfaClass_one] at hK
  rcases hK with rfl | rfl
  · exfalso
    have h0 : stream 0 ∈ Set.range stream := ⟨0, rfl⟩
    rw [hP] at h0
    exact h0
  · refine ⟨0, fun t _ => ?_⟩
    ext x
    simp [StreamingLearner.hypLang, StreamingLearner.hypothesisAt, constLearner, FinDFA.lang,
      oneStateDFA]

/-- Lemma 12 as printed is false: at `s = 1` the constant learner above has
gap `0` while the printed bound is a positive real number. The proof of
Lemma 12 needs `ℓ = s - 2p - 5 ≥ 0`; `Results.lemma_12` states it with that
hypothesis. -/
theorem lemma_12_as_printed_false : ¬ Lemma12AsPrinted := by
  intro h
  have hgen := generatesWithGap_zero_of_identifies _ (constLearner_univ_identifies Bool)
  have hbits : (constLearner (oneStateDFA Bool true)).UsesAtMostBits 0 := by
    simp [StreamingLearner.UsesAtMostBits]
  have hle := h Bool (by simp) 1 0 Unit (constLearner (oneStateDFA Bool true)) hbits 0 hgen
  refine absurd hle (not_le.mpr ?_)
  rw [Nat.cast_zero]
  exact Real.rpow_pos_of_pos (by simp) _

end LemmaTwelve

/-! ## The unary identifier and the full-breadth variant -/

section Variants

/-- p. 24: over a unary alphabet the traversal plus the set of short inputs
identifies `C_{s,1}` with `poly(s)` bits. -/
theorem unary_identification :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], Fintype.card σ = 1 →
      ∀ s : ℕ, 1 ≤ s →
        ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
          A.UsesAtMostBits (c * s ^ c) ∧ A.IdentifiesInLimit (dfaClass σ s) :=
  Proofs.unary_identification

/-- p. 10: outputting `L(A_{i(t)}) ∪ {w : |w| ≤ 2s - 2}` gives full breadth with
hallucinations only among strings of length at most `2s - 2`, in `poly(s, k)`
bits. -/
theorem full_breadth_variant :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          A.CoversWithShortHallucinations (dfaClass σ s) (2 * s - 2) :=
  Proofs.full_breadth_variant

end Variants

end GenLimit.SpaceEfficientGeneration.Results
