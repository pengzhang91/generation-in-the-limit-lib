import GenLimit.Paper46_PACLearningToSample.Results.Supporting

/-!
# Paper 46: bridges to the library

* Definition 2 (mistake bound) gives P02's `OnlineLearnable` on the induced
  language class (constant regret).
* Definitions 10 and 11 restricted to one concept are Definitions 3 and 4.
* The language of a concept is P02/Core's `posSet` as a finset.
* Freshness (the generation link of Remark 1): a law within `ε` of `U⁺_{L*}`
  outputs an element of `L*` outside the training set `S` with probability at
  least `1 − ε − |S|/|L*|`; this is the per-step quantity of generation in
  the limit [KM24] for samplers.
-/

namespace GenLimit.PACLearningToSample.Bridges

open GenLimit.DiscreteIID GenLimit.PACLearningToSample GenLimit.PACLearningToSample.Results
open scoped ENNReal NNReal

universe u

variable {α : Type u}

/-- The language of a concept as a set is `posSet`. -/
theorem coe_lang [Fintype α] (f : Concept α) : (↑(lang f) : Set α) = posSet f := by
  ext x
  simp [lang, posSet]

/-- A finite mistake bound (Definition 2) gives P02's online learnability of
the induced language class, with constant regret `R ≡ M`. -/
theorem onlineLearnable_of_hasMistakeBound (A : LiRamanTewari.OnlinePredictor α)
    (C : Set (Concept α)) (M : ℕ) (h : HasMistakeBound A C M) :
    LiRamanTewari.OnlineLearnable (inducedClass C) := by
  refine ⟨A, fun _ => M, fun k => ⟨k * M, fun t ht => ht⟩, ?_⟩
  rintro K ⟨f, hf, rfl⟩ xs hxs
  exact h f hf xs hxs

/-- The intersection of the single concept `f` is its language. -/
theorem interLang_singleton [Fintype α] (f : Concept α) : interLang [f] = lang f := by
  ext x
  simp [interLang, lang]

/-- Definition 10 for intersections of at most `K ≥ 1` concepts gives
Definition 3. -/
theorem isApproxCounter_of_intersections [Fintype α] (C : Set (Concept α)) (K : ℕ) (hK : 1 ≤ K)
    (count : List (Concept α) → ℝ → ℝ → PMF ℝ)
    (h : IsApproxCounterForIntersections C K count) :
    IsApproxCounter C (fun f => count [f]) := by
  intro f hf ε δ hε hδ
  have := h [f] (List.cons_ne_nil _ _) (by simpa using hK) (by simpa using hf) ε δ hε hδ
  rwa [interLang_singleton] at this

/-- Definition 11 for intersections of at most `K ≥ 1` concepts gives
Definition 4. -/
theorem isApproxGenerator_of_intersections [Fintype α] (C : Set (Concept α)) (K : ℕ)
    (hK : 1 ≤ K) (gen : List (Concept α) → ℝ → PMF (Option α))
    (h : IsApproxGeneratorForIntersections C K gen) :
    IsApproxGenerator C (fun f => gen [f]) := by
  intro f hf hne δ hδ
  have := h [f] (List.cons_ne_nil _ _) (by simpa using hK) (by simpa using hf)
    (by rwa [interLang_singleton]) δ hδ
  rwa [interLang_singleton] at this

/-- Freshness: a law within `ε` of `U⁺_L` outputs an element of `L` outside the
sample `S ⊆ L` with probability at least `1 − ε − |S|/|L|` (Remark 1: the
memorizer has `ε = 1 − |S|/|L|` and freshness `0`). -/
theorem fresh_probability_ge [DecidableEq α] [Inhabited α] (μ : PMF α) (L S : Finset α)
    (hL : L.Nonempty) (hS : S ⊆ L) (ε : ℝ) (hμ : tvDist μ (uniformOn L) ≤ ε) :
    1 - ε - (S.card : ℝ) / L.card ≤ probability μ ↑(L \ S) :=
  Proofs.fresh_probability_ge' μ L S hL hS ε hμ

end GenLimit.PACLearningToSample.Bridges
