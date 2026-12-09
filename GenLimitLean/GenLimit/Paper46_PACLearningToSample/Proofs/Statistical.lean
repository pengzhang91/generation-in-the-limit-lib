import GenLimit.Paper46_PACLearningToSample.Proofs.Samples

/-!
# P46 proofs: Theorem 5.1 and Appendix B (blueprint ST1–ST9)

The learner is the consistent concept with the smallest language, sampled
with finitely many seeds (`learner51`). `EpsNetBound` has the same body as
`Results.EpsNetTheorem` (stated later, in `Results.Supporting`), so the
results there apply these lemmas to their hypothesis directly.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

universe u

variable {α : Type u}

/-- ST1 (`vcDim_missed_le`). -/
theorem vcDim_missed_le' [Fintype α] [DecidableEq α] (C : Set (Concept α)) (P : Finset α) :
    (((Set.toFinite C).toFinset.image lang).image fun Q => P \ Q).vcDim ≤ vcDimC C := by
  sorry

/-- ST2 (`exists_sampler_tvDist_le`). -/
theorem exists_sampler_tvDist_le' [Inhabited α] (s : Finset α) (hs : s.Nonempty) (η : ℝ)
    (hη : 0 < η) : ∃ G : Sampler α, tvDist G.law (uniformOn s) ≤ η := by
  sorry

/-- A concept of `C` positive on every point of `S` with the smallest language
(the constant-false concept if there is none). -/
def minConsistent [Fintype α] (C : Set (Concept α)) (S : List α) : Concept α :=
  open Classical in
  if h : ∃ c ∈ C, ∀ x ∈ S, c x = true then
    Function.argminOn (fun c : Concept α => (lang c).card) {c | c ∈ C ∧ ∀ x ∈ S, c x = true} h
  else fun _ => false

/-- ST3: the minimal consistent concept is consistent, lies in `C` and has the
smallest language among consistent concepts of `C`. -/
theorem minConsistent_spec [Fintype α] (C : Set (Concept α)) (S : List α)
    (h : ∃ c ∈ C, ∀ x ∈ S, c x = true) :
    minConsistent C S ∈ C ∧ (∀ x ∈ S, minConsistent C S x = true) ∧
      ∀ c ∈ C, (∀ x ∈ S, c x = true) → (lang (minConsistent C S)).card ≤ (lang c).card := by
  sorry

/-- ST4: if every consistent concept misses mass at most `ε'` of `U⁺_L`, the
minimal consistent concept is `ε'`-close to `U⁺_L`. -/
theorem tvDist_minConsistent_le [Fintype α] [DecidableEq α] [Inhabited α]
    (C : Set (Concept α)) (f : Concept α) (hf : f ∈ C) (hne : (lang f).Nonempty)
    (S : List α) (hS : S ≠ []) (hSf : ∀ x ∈ S, f x = true) (ε' : ℝ)
    (hmiss : ∀ c ∈ C, (∀ x ∈ S, c x = true) →
      probability (uniformOn (lang f)) ↑(lang f \ lang c) ≤ ε') :
    tvDist (uniformOn (lang (minConsistent C S))) (uniformOn (lang f)) ≤ ε' := by
  sorry

/-- The learner of Appendix B: a sampler within `ε/2` of the uniform law on the
minimal consistent concept. -/
def learner51 [Fintype α] [Inhabited α] (C : Set (Concept α)) (ε : ℝ) (S : List α) : Sampler α :=
  if h : (lang (minConsistent C S)).Nonempty ∧ 0 < ε then
    Classical.choose (exists_sampler_tvDist_le' _ h.1 (ε / 2) (by linarith [h.2]))
  else ⟨0, fun _ => default⟩

/-- ST5. -/
theorem learner51_tvDist [Fintype α] [Inhabited α] (C : Set (Concept α)) (ε : ℝ) (hε : 0 < ε)
    (S : List α) (h : (lang (minConsistent C S)).Nonempty) :
    tvDist (learner51 C ε S).law (uniformOn (lang (minConsistent C S))) ≤ ε / 2 := by
  sorry

/-- The ε-net theorem, with the body of `Results.EpsNetTheorem`. -/
def EpsNetBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β] [DecidableEq β] (D : PMF β)
    (R : Finset (Finset β)) (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ N : ℕ,
      c * ((R.vcDim : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) / ε ≤ N →
        probability (samples D N) {S | ∃ t ∈ R, ε ≤ probability D ↑t ∧ ∀ x ∈ S, x ∉ t} ≤ δ

/-- ST6 (`theorem_5_1_general`). -/
theorem theorem_5_1_general' (hnet : EpsNetBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : Set (Concept (Word n))),
      ∃ A : ℝ → List (Word n) → Sampler (Word n),
        ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∀ N : ℕ,
          c * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + Real.log (1 / δ)) / ε ≤ N →
            ∀ f ∈ C, (lang f).Nonempty →
              1 - δ ≤ probability (samples (uniformOn (lang f)) N)
                {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} := by
  sorry

/-- ST7 (`theorem_5_1`). -/
theorem theorem_5_1' (hnet : EpsNetBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (C : Set (Concept (Word n))),
      ∃ A : ℝ → List (Word n) → Sampler (Word n),
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ,
          c * ((vcDimC C : ℝ) * (Real.log (1 / ε) + 1) + 1) / ε ≤ N →
            ∀ f ∈ C, (lang f).Nonempty →
              (99 / 100 : ℝ) ≤ probability (samples (uniformOn (lang f)) N)
                {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} := by
  sorry

/-- ST8 (`theorem_5_1_finite`). -/
theorem theorem_5_1_finite' {n : ℕ} (C : Set (Concept (Word n))) :
    ∃ A : ℝ → List (Word n) → Sampler (Word n),
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ, (2 / ε) * Real.log (100 * C.ncard) ≤ N →
        ∀ f ∈ C, (lang f).Nonempty →
          (99 / 100 : ℝ) ≤ probability (samples (uniformOn (lang f)) N)
            {S | tvDist (A ε S).law (uniformOn (lang f)) ≤ ε} := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
