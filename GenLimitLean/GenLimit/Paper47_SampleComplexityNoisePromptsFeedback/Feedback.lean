import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Definitions
import GenLimit.Paper12_NoiseLossAndFeedback.FiniteFeedback
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.FeedbackExample

/-!
# Section 8 and Appendix F: uniform generation with a finite query budget

Definition 16 lets the generator, at each time step and before its output,
ask any number of adaptive membership queries about the target, with at
most `f` queries over the whole run. Bai, Panigrahi and Zhang (P12) allow at
most one query per round; the paper follows them only in the total budget.

**Budget-enforced semantics.** A `FeedbackGenerator` proposes its next query
(or `none`) from the history. Under budget `f` the run stops asking as soon
as `f` queries have been answered (`transcript_length_le` in `Probes`). A
generator that by itself never exceeds `f` queries runs unchanged, and every
truncated run is the run of such a generator, so "for every generator that
asks at most `f` queries" is "for every `FeedbackGenerator` run under
budget `f`".

A transcript entry records the round, the query and the truthful answer
(`NoiseLossFeedback.membershipAnswer`, shared with P12). Recording the
round adds no power: a deterministic generator can recompute it.

Definition 10's consistent family `C(S, Q)` is P04's
`CharikarPabbaraju.feedbackVersionSpace C S yes no` with the positively and
negatively answered queries of the transcript.
-/

namespace GenLimit.SampleComplexityNPF

open GenLimit.Generic

variable {α : Type*}

/-- One answered membership query: the round in which it was asked, the
queried string and the target's answer. -/
structure QueryRecord (α : Type*) where
  /-- The time step (Lean time) of the query. -/
  round : ℕ
  /-- The queried string. -/
  query : α
  /-- Whether the queried string is in the target. -/
  answer : Bool

/-- Definition 16 (p. 21): a deterministic feedback generator. At Lean time
`t` it sees the first `t` observations and all earlier answered queries;
`query` proposes the next query of the current round (or stops with
`none`), and `output` gives the round's output after the queries. -/
structure FeedbackGenerator (α : Type*) where
  /-- Next query of the current round, or `none` to stop asking. -/
  query : (t : ℕ) → (Fin t → α) → List (QueryRecord α) → Option α
  /-- The output of the round. -/
  output : (t : ℕ) → (Fin t → α) → List (QueryRecord α) → α

/-- The query phase of round `t` with `n` remaining queries: ask, receive
the truthful answer for target `L`, and repeat until the generator stops or
the remaining budget is exhausted. -/
noncomputable def queryPhase (G : FeedbackGenerator α) (L : Set α) (t : ℕ)
    (xs : Fin t → α) : ℕ → List (QueryRecord α) → List (QueryRecord α)
  | 0, tr => tr
  | n + 1, tr =>
    match G.query t xs tr with
    | none => tr
    | some q => queryPhase G L t xs n
        (tr ++ [⟨t, q, NoiseLossFeedback.membershipAnswer L q⟩])

/-- All queries and answers up to and including the query phase of round
`t`, for target `L`, enumeration `stream` and total budget `f`. -/
noncomputable def transcript (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (stream : Generic.Stream α) : ℕ → List (QueryRecord α)
  | 0 => queryPhase G L 0 (fun i => stream i) f []
  | t + 1 =>
    let tr := transcript G f L stream t
    queryPhase G L (t + 1) (fun i => stream i) (f - tr.length) tr

/-- The output of round `t` (after its query phase). -/
noncomputable def feedbackOutput (G : FeedbackGenerator α) (f : ℕ) (L : Set α)
    (stream : Generic.Stream α) (t : ℕ) : α :=
  G.output t (fun i => stream i) (transcript G f L stream t)

/-- The queries answered "yes" in a transcript. -/
noncomputable def positiveQueries (tr : List (QueryRecord α)) : Finset α := by
  classical
  exact ((tr.filter fun r => r.answer).map fun r => r.query).toFinset

/-- The queries answered "no" in a transcript. -/
noncomputable def negativeQueries (tr : List (QueryRecord α)) : Finset α := by
  classical
  exact ((tr.filter fun r => !r.answer).map fun r => r.query).toFinset

/-- Definition 10 (p. 9): `C(S, Q)`, the languages of `C` containing the
observed set `S` and agreeing with every recorded answer. -/
def feedbackConsistent (C : Generic.LanguageClass α) (S : Finset α)
    (tr : List (QueryRecord α)) : Set (Generic.Language α) :=
  CharikarPabbaraju.feedbackVersionSpace C S (positiveQueries tr) (negativeQueries tr)

/-- Definition 10 (p. 9): the intersection of `C(S, Q)`. -/
def feedbackClosureCore (C : Generic.LanguageClass α) (S : Finset α)
    (tr : List (QueryRecord α)) : Set α :=
  CharikarPabbaraju.feedbackCommonCore C S (positiveQueries tr) (negativeQueries tr)

/-- Definition 10 (p. 9): the feedback-augmented closure `⟨S, Q⟩_C`, with
`none` for `⊥`. -/
noncomputable def feedbackClosure (C : Generic.LanguageClass α) (S : Finset α)
    (tr : List (QueryRecord α)) : Option (Set α) := by
  classical
  exact if (feedbackConsistent C S tr).Nonempty then
    some (feedbackClosureCore C S tr) else none

/-- Definition 16 (p. 21) at a fixed generator: under budget `f`, on every
enumeration of every target `L ∈ C`, once `m` distinct strings have been
observed every later output is a fresh string of `L`. -/
def IsFeedbackUniformGeneratorAt (G : FeedbackGenerator α) (f : ℕ)
    (C : Generic.LanguageClass α) (m : ℕ) : Prop :=
  ∀ L, L ∈ C → ∀ stream : Generic.Stream α, Generic.Presents stream L →
    ∀ t, (Generic.sample stream t).card = m → ∀ s, t ≤ s →
      feedbackOutput G f L stream s ∈ L ∧
        feedbackOutput G f L stream s ∉ Generic.sample stream s

/-- Definition 16 (p. 21): `C` is uniformly `m`-generatable with `f`
feedback queries. -/
def FeedbackMGeneratable (C : Generic.LanguageClass α) (f m : ℕ) : Prop :=
  ∃ G : FeedbackGenerator α, IsFeedbackUniformGeneratorAt G f C m

/-- Definition 16 (p. 21): `C` is uniformly generatable with `f` feedback
queries. -/
def FeedbackUniformlyGeneratable (C : Generic.LanguageClass α) (f : ℕ) : Prop :=
  ∃ m : ℕ, FeedbackMGeneratable C f m

/-- Definition 17 (p. 22): `d` is admissible for `FC(C, f)`: against every
generator with budget `f` there is a target, an enumeration and a time with
at least `d` distinct observations at which the feedback closure (with the
queries asked up to and including that time) contains only observed
strings. -/
def IsFeedbackClosureWitness (C : Generic.LanguageClass α) (f d : ℕ) : Prop :=
  ∀ G : FeedbackGenerator α, ∃ K ∈ C, ∃ stream : Generic.Stream α,
    Generic.Presents stream K ∧ ∃ t, d ≤ (Generic.sample stream t).card ∧
      feedbackClosureCore C (Generic.sample stream t) (transcript G f K stream t) ⊆
        ↑(Generic.sample stream t)

/-- Definition 17 (p. 22): the feedback-augmented closure dimension
`FC(C, f)`, a supremum in `ℕ∞` (`0` when no `d` is admissible). -/
noncomputable def feedbackClosureDimension (C : Generic.LanguageClass α) (f : ℕ) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : IsFeedbackClosureWitness C f d), (d : ℕ∞)

end GenLimit.SampleComplexityNPF
