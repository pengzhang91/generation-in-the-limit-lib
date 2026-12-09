import GenLimit.Paper44_StableCertifiableGeneration.Proofs.QueryFeedback
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges
import GenLimit.Paper27_FeedbackQueriesAndMistakes.Results.Overview

/-!
# Bridge from Paper 44 query feedback to Paper 27 feedback queries

Paper 44's stable and limit generation with membership queries are characterized by
the countable inner cover condition, which is the same condition that characterizes
Paper 27's source-timed set generation with one membership query per round.  The
Paper 27 separation of countable inner covers from ordinary generation in the limit
therefore transfers to a separation between query generation and generation without
queries in Paper 44's formulation.
-/

namespace GenLimit.Bridge.StableCertifiableGeneration

open GenLimit.StableCertifiableGeneration

/-- There is a class of infinite languages over the countable infinite universe
`ℕ ⊕ (ℕ × ℕ)` that is stably (hence also limit) generatable with queries in
Paper 44's sense but not limit generatable without queries. -/
theorem exists_queryGeneratable_not_limitGeneratable :
    ∃ K : Set (Set GenLimit.LiRamanTewari.CountableUnionUniverse),
      Generic.UUS K ∧ StablyGeneratableWithQueries K ∧ LimitGeneratableWithQueries K ∧
        ¬ LimitGeneratable K := by
  obtain ⟨K, hK, hcov, hnl⟩ := GenLimit.FeedbackQueries.theorem_A_11
  have h := stableQ_iff_limitQ_iff_innerCover hK
  refine ⟨K, hK, h.1.2 ?_, h.2.2 hcov, ?_⟩
  · exact h.2.2 hcov
  · intro hl
    exact hnl ((limitGeneratable_iff_generatableInLimit_proof hK).1 hl)

/-- For classes of infinite languages over a countable infinite universe, Paper 44's
stable generation with queries is equivalent to Paper 27's source-timed set
generation with queries. -/
theorem stablyGeneratableWithQueries_iff_sourceSetQueryGeneratable
    {X : Type*} [Countable X] [Infinite X] {H : Set (Set X)} (hH : Generic.UUS H) :
    StablyGeneratableWithQueries H ↔ GenLimit.FeedbackQueries.SourceSetQueryGeneratable H :=
  ((stableQ_iff_limitQ_iff_innerCover hH).1.trans
    (stableQ_iff_limitQ_iff_innerCover hH).2).trans
    (GenLimit.FeedbackQueries.Results.theorem_3_4 H hH).symm

end GenLimit.Bridge.StableCertifiableGeneration
