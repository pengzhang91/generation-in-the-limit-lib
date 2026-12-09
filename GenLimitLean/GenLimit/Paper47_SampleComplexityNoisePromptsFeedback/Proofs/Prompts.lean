import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: prompts (Section 7, Appendix E)

Blueprint ids P1–P9.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {σ : Type*}

/-- P1: `w` is an observed continuation of `p` iff `p ++ w` was observed. -/
theorem mem_observedContinuations {S : Finset (List σ)} {p w : List σ} :
    w ∈ observedContinuations S p ↔ p ++ w ∈ S := by
  sorry

/-- P2: observed continuations are monotone in the sample. -/
theorem observedContinuations_mono {S S' : Finset (List σ)} (h : S ⊆ S') (p : List σ) :
    observedContinuations S p ⊆ observedContinuations S' p := by
  sorry

/-- P3: one more observation adds at most one continuation. -/
theorem observedContinuations_insert_card_le (S : Finset (List σ)) (x p : List σ) :
    (observedContinuations (insert x S) p).card ≤ (observedContinuations S p).card + 1 := by
  sorry

/-- P4: the number of observed continuations passes through every value. -/
theorem exists_observedContinuations_card_eq_of_le {stream : Generic.Stream (List σ)} {p : List σ}
    {t k : ℕ} (hk : k ≤ (observedContinuations (Generic.sample stream t) p).card) :
    ∃ r ≤ t, (observedContinuations (Generic.sample stream r) p).card = k := by
  sorry

/-- P5: observed continuations of a stream inside `K` lie in `K^p`. -/
theorem observedContinuations_subset_quotient {stream : Generic.Stream (List σ)} {K : Set (List σ)}
    (hK : Generic.StreamIn stream K) (p : List σ) (t : ℕ) :
    (↑(observedContinuations (Generic.sample stream t) p) : Set (List σ)) ⊆ quotient K p := by
  sorry

/-- P6: thresholds for every quotient collection give a prompted threshold
(Theorem 4 without its unused hypotheses). -/
theorem promptedMGeneratable_of_quotient (C : Set (Set (List σ))) (P : Set (List σ)) (m : ℕ)
    (hm : ∀ p ∈ P, MGeneratable (quotientClass C p) m) : PromptedMGeneratable C P m := by
  sorry

/-- P7: a prompted threshold is a threshold for each quotient collection. -/
theorem mGeneratable_quotientClass_of_prompted [Countable σ] {C : Set (Set (List σ))}
    {P : Set (List σ)} {m : ℕ} (h : PromptedMGeneratable C P m) {p : List σ} (hp : p ∈ P)
    (hne : ∀ L ∈ C, (quotient L p).Nonempty) : MGeneratable (quotientClass C p) m := by
  sorry

/-- P8: the quotient collection of a finite collection is the image finset. -/
theorem quotientClass_coe_finset (F : Finset (Set (List σ))) (p : List σ) :
    quotientClass (F : Set (Set (List σ))) p = ↑(F.image fun L => quotient L p) := by
  sorry

/-- P9: prefixing with `p` and then taking the quotient by `p` is the identity. -/
theorem quotientClass_prefix_image (C : Set (Set (List σ))) (p : List σ) :
    quotientClass ((fun L => (p ++ ·) '' L) '' C) p = C := by
  sorry

end GenLimit.SampleComplexityNPF.Proofs
