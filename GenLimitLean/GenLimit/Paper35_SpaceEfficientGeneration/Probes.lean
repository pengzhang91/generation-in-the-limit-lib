import GenLimit.Paper35_SpaceEfficientGeneration.Bridges

/-!
# Space-efficient generation: non-vacuity probes

Small facts, proved outright, checking that the definitions are neither
vacuous nor trivially satisfied:
* the one-state learner that outputs `Σ*` uses `0` bits and identifies
  `C_{1,k}` (`Results.constLearner_univ_identifies`), while the one that
  outputs `∅` is hallucination-free but has an infinite gap, so the gap
  condition has content (the remark on p. 4 about index-based generation);
* `≺₁ ⊆ ≺₂`, and `≺₂` is strictly larger;
* the trivial `INDEX_n` protocol shows that Lemma 11 is tight;
* the encoding `enc_k`, the length-threshold automaton, `path` and the
  frame count of Algorithm 1 on small inputs;
* the hypotheses of `Results.lemma_12` can be met with `ℓ ≥ 1`.
-/

namespace GenLimit.SpaceEfficientGeneration.Probes

open GenLimit.SpaceEfficientGeneration GenLimit.SpaceEfficientGeneration.Results

universe u

/-! ## Learners and the gap condition -/

theorem constLearner_usesZeroBits {σ : Type u} (H : FinDFA σ) :
    (constLearner H).UsesAtMostBits 0 := by
  simp [StreamingLearner.UsesAtMostBits]

theorem oneStateDFA_true_lang (σ : Type u) : (oneStateDFA σ true).lang = Set.univ := by
  ext x
  simp [FinDFA.lang, oneStateDFA]

theorem oneStateDFA_false_lang (σ : Type u) : (oneStateDFA σ false).lang = ∅ := by
  ext x
  simp [FinDFA.lang, oneStateDFA]

/-- The learner that always outputs `∅` never hallucinates. -/
theorem emptyLearner_hallucinationFree {σ : Type u} (K : Set (List σ)) (stream : ℕ → List σ)
    (t : ℕ) : (constLearner (oneStateDFA σ false)).hypLang stream t ⊆ K := by
  intro x hx
  simp [StreamingLearner.hypLang, StreamingLearner.hypothesisAt, constLearner,
    oneStateDFA_false_lang] at hx

/-- ... but it does not generate `C_{1,2}` with gap `0` (its gap on `Σ*` is
infinite). -/
theorem emptyLearner_not_generatesWithGap :
    ¬ (constLearner (oneStateDFA Bool false)).GeneratesWithGap (dfaClass Bool 1) 0 := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (List Bool)
  have hP : Generic.Presents f Set.univ := Set.range_eq_univ.mpr hf
  have hK : (Set.univ : Set (List Bool)) ∈ dfaClass Bool 1 := by
    rw [dfaClass_one]
    exact Or.inr rfl
  obtain ⟨T, hT⟩ := h _ hK _ hP
  have hgap := (hT T le_rfl).2
  have hempty : (constLearner (oneStateDFA Bool false)).hypLang
      f T = ∅ := by
    simp [StreamingLearner.hypLang, StreamingLearner.hypothesisAt, constLearner,
      oneStateDFA_false_lang]
  rw [hempty, Set.diff_empty, Set.encard_eq_top_iff.mpr Set.infinite_univ] at hgap
  simp at hgap

/-! ## The orders -/

/-- `≺₁ ⊆ ≺₂`: strict inclusion gives `0 = |A \ B| < |B \ A|`. -/
theorem prec2_of_prec1 {α : Type u} {A B : Set α} (h : Prec1 A B) : Prec2 A B := by
  have h0 : A \ B = ∅ := Set.diff_eq_empty.mpr h.1
  obtain ⟨x, hxB, hxA⟩ := Set.exists_of_ssubset h
  refine ⟨by rw [h0]; exact Set.finite_empty, ?_⟩
  rw [h0, Set.encard_empty, pos_iff_ne_zero, Ne, Set.encard_eq_zero]
  exact Set.nonempty_iff_ne_empty.mp ⟨x, hxB, hxA⟩

/-- `≺₂` is strictly larger than `≺₁`: `{0} ≺₂ {1, 2}` although the two sets
are incomparable for inclusion. -/
theorem prec2_not_prec1 : Prec2 ({0} : Set ℕ) {1, 2} ∧ ¬ Prec1 ({0} : Set ℕ) {1, 2} := by
  have h1 : ({0} : Set ℕ) \ {1, 2} = {0} := by
    ext x
    simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_insert_iff]
    omega
  have h2 : ({1, 2} : Set ℕ) \ {0} = {1, 2} := by
    ext x
    simp only [Set.mem_diff, Set.mem_singleton_iff, Set.mem_insert_iff]
    omega
  refine ⟨⟨by rw [h1]; exact Set.finite_singleton 0, ?_⟩, ?_⟩
  · rw [h1, h2, Set.encard_singleton, Set.encard_pair (by norm_num)]
    norm_num
  · intro h
    have := h.1 (Set.mem_singleton 0)
    simp at this

/-! ## Lemma 11 is tight -/

/-- Alice sends her whole input: `kⁿ` messages suffice. -/
def trivialIndexProtocol (n k : ℕ) : IndexProtocol n k (Fin n → Fin k) where
  alice x := x
  bob i x := x i

theorem trivialIndexProtocol_correct (n k : ℕ) : (trivialIndexProtocol n k).Correct :=
  fun _ _ => rfl

theorem trivialIndexProtocol_card (n k : ℕ) :
    Fintype.card (Fin n → Fin k) = k ^ n := by
  simp

/-! ## Small computations -/

/-- `enc₂(5)` with three digits is `101`. -/
theorem enc_two_three_five : enc 2 3 5 = [1, 0, 1] := by
  decide

/-- `map(i, q) = i·k + q`: with `k = 3`, `map(1, 2) = 5`. -/
theorem indexMap_example : indexMap 3 1 2 = 5 := rfl

/-- The length-threshold automaton with threshold `2` accepts `[true, false]`
and rejects `[true]`. -/
theorem lengthAtLeastDFA_example :
    [true, false] ∈ (lengthAtLeastDFA Bool 2).lang ∧
      [true] ∉ (lengthAtLeastDFA Bool 2).lang := by
  refine ⟨rfl, ?_⟩
  intro h
  have h' : ((lengthAtLeastDFA Bool 2).dfa.eval [true]).val = 2 := h
  exact absurd h' (by decide)

/-- `path` finds the chain `0 < 1 < 2` with two steps. -/
theorem pathCheck_example : pathCheck (· < ·) [0, 1, 2] 0 2 2 = true := by
  simp [pathCheck]

/-- Four steps keep three frames alive, matching `⌈log₂ 4⌉ + 1`. -/
theorem pathFrames_four : pathFrames 4 = 3 := by
  simp [pathFrames]

/-- The hypotheses of `Results.lemma_12` can be met with `ℓ = 1`: `k = 2`,
`n = p = 1`, `s = 8`, `m = 0`. -/
theorem lemma_12_hypotheses_satisfiable :
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 ^ (1 - 1) ∧ 2 * 1 + 1 + 5 ≤ (8 : ℕ) ∧ 2 ^ 0 < 2 ^ 1 := by
  decide

end GenLimit.SpaceEfficientGeneration.Probes
