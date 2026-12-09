import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Examples
import GenLimit.Paper19_EffectOfNoise.Definitions
import GenLimit.Paper01_LanguageGeneration.Prompted.Strings
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Noise
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Prompts
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Feedback
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.PartialOrder
import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Witnesses

/-!
# Bridges to the library's noiseless, noisy, prompted and feedback notions

* **P16** (Arenas, Barceló, Cofré, Kozachinskiy). Noise level `0`, budget
  `0` and the single empty prompt all reduce to P16's `MGeneratable`;
  noisy thresholds are noiseless thresholds; a noiseless generator is a
  feedback generator that never asks.
* **P06** (Raman–Raman). Definition 8 is reused verbatim. Definition 13
  requires the noisy stream to cover the target; P06's `HasNoiseAtMost`
  does not. For collections of infinite languages over a countable domain
  the two fixed-level requirements coincide.
* **P19** (Li–Zhang). P19's fixed-level uniform generation uses injective
  streams, distinct-value noise and a time threshold; the existence of a
  threshold is the same in both models.
* **P12** (Bai–Panigrahi–Zhang). P12's feedback generators ask at most one
  query per round; `ofOneQueryPerRound` runs one inside this paper's model
  with identical outputs (shifted by P12's inclusive time).
* **P04** (Charikar–Pabbaraju). Definition 10 is P04's `feedbackVersionSpace`;
  with no queries it is Core's `versionSpace`.
* **P01** (Kleinberg–Mullainathan). Assumption 1 is P01's prompt robustness
  over a finite alphabet.
-/

namespace GenLimit.SampleComplexityNPF

open GenLimit.Generic GenLimit.ComplexityBarriers

/-! ## P16: the noiseless threshold -/

section P16

variable {α : Type*}

/-- A threshold that works at noise level `k` works without noise. -/
theorem noisyMGeneratable_toMGeneratable [Countable α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) {k m : ℕ} (h : NoisyMGeneratable C k m) :
    MGeneratable C m := by
  sorry

/-- Noise level `0` is P16's noiseless threshold. -/
theorem noisyMGeneratable_zero_iff [Countable α] [Nonempty α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) (m : ℕ) :
    NoisyMGeneratable C 0 m ↔ MGeneratable C m := by
  sorry

/-- A noiseless generator is a feedback generator that never asks. -/
theorem mGeneratable_toFeedback {C : Generic.LanguageClass α} {m : ℕ}
    (h : MGeneratable C m) (f : ℕ) : FeedbackMGeneratable C f m := by
  sorry

/-- Budget `0` is P16's noiseless threshold. -/
theorem feedbackMGeneratable_zero_iff [Countable α] [Nonempty α] {C : Generic.LanguageClass α}
    (hC : Generic.UUS C) (m : ℕ) :
    FeedbackMGeneratable C 0 m ↔ MGeneratable C m := by
  sorry

/-- The single empty prompt is P16's noiseless threshold. -/
theorem promptedMGeneratable_nil_iff {σ : Type*} [Countable σ] {C : Set (Set (List σ))}
    (hC : Generic.UUS C) (m : ℕ) :
    PromptedMGeneratable C {[]} m ↔ MGeneratable C m := by
  sorry

end P16

/-! ## P06: occurrence-counted noise without the covering requirement -/

section P06

variable {α : Type*}

/-- For infinite languages over a countable domain, requiring the noisy
stream to cover the target (Definition 13) or not (P06's `HasNoiseAtMost`)
gives the same fixed-level generators. -/
theorem isNoisyUniformGeneratorAt_iff_hasNoiseAtMost [Countable α]
    {C : Generic.LanguageClass α} (hC : Generic.UUS C) (G : Generic.Generator α) (k m : ℕ) :
    IsNoisyUniformGeneratorAt G C k m ↔
      ∀ L, L ∈ C → ∀ stream : Generic.Stream α, NoisyExamples.HasNoiseAtMost stream L k →
        ∀ t, (Generic.sample stream t).card = m →
          ∀ s, t ≤ s → Generic.CorrectAt G L stream s := by
  sorry

/-- P06's uniform noise-dependent generation (one generator, a threshold
for each noise level) gives uniform generation at every fixed level. -/
theorem noisyUniformlyGeneratable_of_uniformNoiseDependent {C : Generic.LanguageClass α}
    (h : NoisyExamples.UniformNoiseDependentGeneratable C) (k : ℕ) :
    NoisyUniformlyGeneratable C k := by
  obtain ⟨gen, hgen⟩ := h
  obtain ⟨d, hd⟩ := hgen k
  exact ⟨d, gen, fun L hL stream hs t ht s hts => hd L hL stream ⟨hs.1, hs.2.1⟩ t ht s hts⟩

end P06

/-! ## P19: injective streams and distinct-value noise -/

/-- For collections of infinite languages, uniform generation at a fixed
noise level exists in this paper's model (repetitions, occurrence-counted
noise, distinct-count threshold) iff it exists in P19's model (injective
streams, distinct-value noise, time threshold). -/
theorem noisyUniformlyGeneratable_iff_uniformGeneratableAtNoiseLevel {α : Type*}
    {C : Generic.LanguageClass α} (hC : Generic.UUS C) (k : ℕ) :
    NoisyUniformlyGeneratable C k ↔ QuantifyingNoise.UniformGeneratableAtNoiseLevel C k := by
  sorry

/-! ## P12: one query per round -/

section P12

variable {α : Type*}

/-- The answer recorded for round `r`, if any. -/
def roundResponse (tr : List (QueryRecord α)) (r : ℕ) : Option Bool :=
  (tr.find? fun e => e.round == r).map QueryRecord.answer

/-- Run a P12 feedback generator (at most one query per round, inclusive
time) in this paper's model: P12's round `t` is Lean round `t + 1`; Lean
round `0` (empty history) asks nothing and outputs a default value. -/
def ofOneQueryPerRound [Inhabited α] (g : NoiseLossFeedback.FeedbackGenerator α) :
    FeedbackGenerator α where
  query t xs tr :=
    match t, xs with
    | 0, _ => none
    | t' + 1, xs =>
      if tr.any (fun e => e.round == t' + 1) then none
      else g.query t' xs (fun i => roundResponse tr (i.val + 1))
  output t xs tr :=
    match t, xs with
    | 0, _ => default
    | t' + 1, xs => g.output t' xs (fun i => roundResponse tr (i.val + 1))

/-- Under P12's budget, the embedded generator reproduces P12's outputs. -/
theorem ofOneQueryPerRound_output [Inhabited α] (g : NoiseLossFeedback.FeedbackGenerator α)
    (f : ℕ) (hg : NoiseLossFeedback.HasAtMostQueries g f) (L : Set α)
    (stream : Generic.Stream α) (t : ℕ) :
    feedbackOutput (ofOneQueryPerRound g) f L stream (t + 1) =
      NoiseLossFeedback.actualFeedbackOutput g L stream t := by
  sorry

end P12

/-! ## P04 and Core: the feedback-augmented consistent family -/

/-- With no queries, Definition 10's family is Core's version space. -/
theorem feedbackConsistent_nil {α : Type*} (C : Generic.LanguageClass α) (S : Finset α) :
    feedbackConsistent C S [] = Generic.versionSpace C S := by
  ext L
  simp [feedbackConsistent, CharikarPabbaraju.feedbackVersionSpace, positiveQueries,
    negativeQueries, Generic.versionSpace]

/-! ## P01: prompt robustness -/

/-- Over a finite alphabet, Assumption 1 for one prompt is P01's prompt
robustness (arbitrarily long continuations in every language). -/
theorem robustPrompt_iff_promptRobust {σ : Type*} [Finite σ]
    (O : KM.Transport.IndexedOracleFamily (List σ)) (p : List σ) :
    KM.Prompted.RobustPrompt O p ↔ PromptRobust (Set.range O.language) {p} := by
  sorry

end GenLimit.SampleComplexityNPF
