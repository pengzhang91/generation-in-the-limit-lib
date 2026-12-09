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
  induction t with
  | zero => simp [transcript, queryPhase]
  | succ t ih => simp [transcript, ih, queryPhase]

/-- F2: a generator that never asks has an empty transcript. -/
theorem transcript_of_never_asks (G : FeedbackGenerator α)
    (hG : ∀ t xs tr, G.query t xs tr = none) (f : ℕ) (L : Set α) (stream : Generic.Stream α)
    (t : ℕ) : transcript G f L stream t = [] := by
  have hq : ∀ t (xs : Fin t → α) n tr, queryPhase G L t xs n tr = tr := by
    intro t xs n tr
    cases n with
    | zero => rfl
    | succ n => simp [queryPhase, hG]
  induction t with
  | zero => simp [transcript, hq]
  | succ t ih => simp [transcript, hq, ih]

/-- The query phase adds at most its budget (copy of the `Probes` fact). -/
theorem queryPhase_length_le' (G : FeedbackGenerator α) (L : Set α) (t : ℕ) (xs : Fin t → α) :
    ∀ (n : ℕ) (tr : List (QueryRecord α)), (queryPhase G L t xs n tr).length ≤ tr.length + n
  | 0, tr => by simp [queryPhase]
  | n + 1, tr => by
    unfold queryPhase
    cases G.query t xs tr with
    | none => simp
    | some q =>
      have := queryPhase_length_le' G L t xs n
        (tr ++ [⟨t, q, NoiseLossFeedback.membershipAnswer L q⟩])
      simp only [List.length_append, List.length_singleton] at this
      simp only
      omega

/-- At most `f` queries are answered (copy of the `Probes` fact). -/
theorem transcript_length_le' (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (stream : Generic.Stream α) : ∀ t, (transcript G f L stream t).length ≤ f
  | 0 => by
    have := queryPhase_length_le' G L 0 (fun i => stream i) f []
    simpa [transcript] using this
  | t + 1 => by
    have ih := transcript_length_le' G f L stream t
    have := queryPhase_length_le' G L (t + 1) (fun i => stream i)
      (f - (transcript G f L stream t).length) (transcript G f L stream t)
    simp only [transcript]
    omega

/-- F3: truncating a generator at `f` queries and running it under a larger
budget `f'` reproduces its budget-`f` run. -/
theorem exists_truncated_feedbackGenerator (G : FeedbackGenerator α) {f f' : ℕ}
    (h : f ≤ f') :
    ∃ G' : FeedbackGenerator α, ∀ L stream t,
      transcript G' f' L stream t = transcript G f L stream t ∧
        feedbackOutput G' f' L stream t = feedbackOutput G f L stream t := by
  let G' : FeedbackGenerator α :=
    ⟨fun t xs tr => if tr.length < f then G.query t xs tr else none, G.output⟩
  have hphase : ∀ (L : Set α) t (xs : Fin t → α) (k : ℕ) (tr : List (QueryRecord α))
      (n' : ℕ), tr.length + k = f → k ≤ n' →
      queryPhase G' L t xs n' tr = queryPhase G L t xs k tr := by
    intro L t xs k
    induction k with
    | zero =>
      intro tr n' hk _
      cases n' with
      | zero => rfl
      | succ n' =>
        have : ¬ tr.length < f := by omega
        simp [queryPhase, G', this]
    | succ k ih =>
      intro tr n' hk hn'
      obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
      have hlt : tr.length < f := by omega
      simp only [queryPhase, G', hlt, if_true]
      cases G.query t xs tr with
      | none => rfl
      | some q => exact ih _ m (by simp; omega) (by omega)
  refine ⟨G', fun L stream t => ?_⟩
  have htr : transcript G' f' L stream t = transcript G f L stream t := by
    induction t with
    | zero => exact hphase L 0 _ f [] f' (by simp) h
    | succ t ih =>
      simp only [transcript]
      rw [ih]
      have := transcript_length_le' G f L stream t
      exact hphase L (t + 1) _ _ _ _ (by omega) (by omega)
  refine ⟨htr, ?_⟩
  simp only [feedbackOutput, htr]
  rfl

/-- F4: the separating-query strategy (proof of Theorem 5). If every
subcollection with `|F| - f` languages has threshold `m`, then `f`
queries at time `0` reduce to such a subcollection. -/
theorem feedbackMGeneratable_of_subfamilies [Nonempty α] (F : Finset (Set α))
    (hF : ∀ L ∈ F, L.Infinite) (f m : ℕ)
    (hsub : ∀ C' ⊆ F, C'.card = F.card - f → MGeneratable (C' : Set (Set α)) m) :
    FeedbackMGeneratable (F : Set (Set α)) f m := by
  sorry

end GenLimit.SampleComplexityNPF.Proofs
