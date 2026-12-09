import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Definitions
import GenLimit.Paper06_NoisyExamples.Definitions

/-!
# Section 6 and Appendix D: uniform generation at a fixed noise level

Definition 8 (noisy consistency and noisy closure) is Raman–Raman's and is
reused from P06: `NoisyExamples.noisyVersionSpace C S k` is
`C(S, k) = {L ∈ C : |S ∩ L| ≥ |S| - k}` for the set `S` of distinct observed
strings, `NoisyExamples.noisyCommonCore C S k` is the intersection of that
family, and `NoisyExamples.noisyClosure` returns `none` for the paper's `⊥`.

Definition 13 counts noise by occurrences: the enumeration covers the
target and at most `k` positions lie outside it. This is Core's
`OccurrenceContaminatedPresentationAtMost`. The generator may depend on `k`
(the paper follows Li and Zhang here).
-/

namespace GenLimit.SampleComplexityNPF

open GenLimit.Generic

variable {α : Type*}

/-- Definition 13 (p. 14) at a fixed generator: on every enumeration of a
target `L ∈ C` with at most `k` noisy positions, once `m` distinct strings
have been observed, every later output is a fresh string of `L`. -/
def IsNoisyUniformGeneratorAt
    (G : Generic.Generator α) (C : Generic.LanguageClass α) (k m : ℕ) : Prop :=
  ∀ L, L ∈ C → ∀ stream : Generic.Stream α,
    Generic.OccurrenceContaminatedPresentationAtMost stream L k →
      ∀ t, (Generic.sample stream t).card = m →
        ∀ s, t ≤ s → Generic.CorrectAt G L stream s

/-- Definition 13 (p. 14): `C` is uniformly `m`-generatable at noise level `k`. -/
def NoisyMGeneratable (C : Generic.LanguageClass α) (k m : ℕ) : Prop :=
  ∃ G : Generic.Generator α, IsNoisyUniformGeneratorAt G C k m

/-- `C` is uniformly generatable at noise level `k` for some threshold. -/
def NoisyUniformlyGeneratable (C : Generic.LanguageClass α) (k : ℕ) : Prop :=
  ∃ m : ℕ, NoisyMGeneratable C k m

end GenLimit.SampleComplexityNPF
