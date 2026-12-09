import GenLimit.Paper46_PACLearningToSample.Proofs.Uniform

/-!
# P46 proofs: Algorithm 2 as printed fails (blueprint PC1–PC6)

The instance of `algorithm2_printed_counterexample`: `n = 1`,
`C = {x ↦ x₁, x ↦ −1}`, target `x ↦ x₁`, exact oracles with the ERM tie broken
towards `x ↦ x₁`, `ε = 99/100`, `δ = 1/2`, `α̂ = 1/2`.
-/

namespace GenLimit.PACLearningToSample.Proofs

open GenLimit.DiscreteIID GenLimit.PACLearningToSample
open scoped ENNReal NNReal

noncomputable section

/-- The target `x ↦ x₁`. -/
def pcTarget : Concept (Word 1) := fun x => x 0

/-- The all-negative concept `x ↦ −1`. -/
def pcFalse : Concept (Word 1) := fun _ => false

/-- The class `{x ↦ x₁, x ↦ −1}`. -/
def pcClass : Set (Concept (Word 1)) := {pcTarget, pcFalse}

/-- Exact oracles; ERM breaks ties towards the target. -/
def pcOracles : DensifierOracles (Word 1) where
  erm S := if empiricalError pcTarget S ≤ empiricalError pcFalse S then pcTarget else pcFalse
  gen fs _ := (uniformOn (interLang fs)).map some
  count fs _ _ := PMF.pure (mass (interLang fs))

/-- PC1. -/
theorem pc_ncard : pcClass.ncard = 2 := by
  sorry

/-- PC2. -/
theorem pc_NPlus : alg2NPlus 1 2 (99 / 100) (1 / 2) = 6 := by
  sorry

/-- PC3. -/
theorem pc_NMinus : alg2NMinus 1 2 (1 / 2) = 7 := by
  sorry

/-- PC4: the oracles meet Definitions 9–11 (for intersections of up to two
concepts). -/
theorem pc_oracles_spec :
    IsERMOracle pcClass pcOracles.erm ∧ IsApproxGeneratorForIntersections pcClass 2 pcOracles.gen ∧
      IsApproxCounterForIntersections pcClass 2 pcOracles.count := by
  sorry

/-- PC5: every output of the printed algorithm on this instance has an empty
intersection. -/
theorem pc_output_empty (hs : List (Concept (Word 1)))
    (h : hs ∈ (algorithm2Printed pcOracles default (uniformOn (lang pcTarget)) 1 pcClass.ncard
      (99 / 100) (1 / 2) (1 / 2)).support) : interLang hs = ∅ := by
  sorry

/-- PC6 (`algorithm2_printed_counterexample`). -/
theorem algorithm2_printed_counterexample' :
    ∃ (C : Set (Concept (Word 1))) (O : DensifierOracles (Word 1)) (f : Concept (Word 1))
      (ε δ αhat : ℝ),
      IsERMOracle C O.erm ∧ IsApproxGeneratorForIntersections C 2 O.gen ∧
      IsApproxCounterForIntersections C 2 O.count ∧ f ∈ C ∧ (lang f).Nonempty ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧
      mass (lang f) ≤ αhat ∧ αhat ≤ (1 + ε) * mass (lang f) ∧
      probability (algorithm2Printed O default (uniformOn (lang f)) 1 C.ncard ε δ αhat)
        {hs | 1 - ε ≤ probability (uniformOn (lang f)) ↑(interLang hs)} < 1 - δ := by
  sorry

end

end GenLimit.PACLearningToSample.Proofs
