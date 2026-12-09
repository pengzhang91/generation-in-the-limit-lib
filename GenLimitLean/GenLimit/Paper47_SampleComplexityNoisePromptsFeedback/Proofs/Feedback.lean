import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: feedback (Section 8, Appendix F)

Blueprint ids F1–F4.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {α : Type*}

/-- F1: with budget `0` nothing is ever asked. -/
theorem transcript_budget_zero (G : FeedbackGenerator α) (L : Set α) (stream : Generic.Stream α)
    (t : ℕ) : transcript G 0 L stream t = [] := by
  sorry

/-- F2: a generator that never asks has an empty transcript. -/
theorem transcript_of_never_asks (G : FeedbackGenerator α)
    (hG : ∀ t xs tr, G.query t xs tr = none) (f : ℕ) (L : Set α) (stream : Generic.Stream α)
    (t : ℕ) : transcript G f L stream t = [] := by
  sorry

/-- F3: truncating a generator at `f` queries and running it under a larger
budget `f'` reproduces its budget-`f` run. -/
theorem exists_truncated_feedbackGenerator (G : FeedbackGenerator α) {f f' : ℕ}
    (h : f ≤ f') :
    ∃ G' : FeedbackGenerator α, ∀ L stream t,
      transcript G' f' L stream t = transcript G f L stream t ∧
        feedbackOutput G' f' L stream t = feedbackOutput G f L stream t := by
  sorry

/-- F4: the separating-query strategy (proof of Theorem 5). If every
subcollection with `|F| - f` languages has threshold `m`, then `f`
queries at time `0` reduce to such a subcollection. -/
theorem feedbackMGeneratable_of_subfamilies [Nonempty α] (F : Finset (Set α))
    (hF : ∀ L ∈ F, L.Infinite) (f m : ℕ)
    (hsub : ∀ C' ⊆ F, C'.card = F.card - f → MGeneratable (C' : Set (Set α)) m) :
    FeedbackMGeneratable (F : Set (Set α)) f m := by
  sorry

end GenLimit.SampleComplexityNPF.Proofs
