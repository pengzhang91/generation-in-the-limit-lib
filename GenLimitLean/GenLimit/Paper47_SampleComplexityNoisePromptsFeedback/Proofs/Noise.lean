import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Proofs.Common

/-!
# Paper 47 proofs: noise (Section 6, Appendix D)

Blueprint ids N1–N6.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic GenLimit.ComplexityBarriers GenLimit.SampleComplexityNPF
open scoped Classical

variable {α : Type*}

/-- N1: a presentation with at most `k` noisy positions shows at most `k`
distinct strings outside the target. -/
theorem card_filter_not_mem_le {stream : Generic.Stream α} {L : Set α} {k : ℕ}
    (h : Generic.OccurrenceContaminatedPresentationAtMost stream L k) (t : ℕ) :
    ((Generic.sample stream t).filter (· ∉ L)).card ≤ k := by
  sorry

/-- N2: the target stays in the noisy consistent family. -/
theorem mem_noisyVersionSpace_of_presentation {C : Generic.LanguageClass α} {K : Set α} (hK : K ∈ C)
    {stream : Generic.Stream α} {k : ℕ} (h : Generic.OccurrenceContaminatedPresentationAtMost stream K k)
    (t : ℕ) : K ∈ NoisyExamples.noisyVersionSpace C (Generic.sample stream t) k := by
  sorry

/-- N3: more data can only shrink the noisy consistent family. -/
theorem noisyVersionSpace_anti {C : Generic.LanguageClass α} {S S' : Finset α} (hS : S ⊆ S')
    (k : ℕ) :
    NoisyExamples.noisyVersionSpace C S' k ⊆ NoisyExamples.noisyVersionSpace C S k := by
  sorry

/-- N3': hence the noisy closure can only grow. -/
theorem noisyCommonCore_mono {C : Generic.LanguageClass α} {S S' : Finset α} (hS : S ⊆ S')
    (k : ℕ) :
    NoisyExamples.noisyCommonCore C S k ⊆ NoisyExamples.noisyCommonCore C S' k := by
  sorry

/-- N4: at most `k|F|` observed strings fall outside the noisy closure. -/
theorem card_le_card_filter_noisyCommonCore (F : Finset (Set α)) (S : Finset α) (k : ℕ) :
    S.card ≤
      (S.filter (· ∈ NoisyExamples.noisyCommonCore (F : Set (Set α)) S k)).card +
        k * F.card := by
  sorry

/-- N5: if every large enough sample with a nonempty noisy family has an
infinite noisy closure, outputting a fresh closure element works. -/
theorem noisyMGeneratable_of_core_infinite [Nonempty α] (C : Generic.LanguageClass α) (k m : ℕ)
    (h : ∀ S : Finset α, m ≤ S.card → (NoisyExamples.noisyVersionSpace C S k).Nonempty →
      (NoisyExamples.noisyCommonCore C S k).Infinite) :
    NoisyMGeneratable C k m := by
  sorry

/-- N6: the noisy adversary. A sample with a nonempty noisy family and a
finite noisy closure defeats every generator at its own size. -/
theorem not_noisyMGeneratable_of_witness [Countable α] {C : Generic.LanguageClass α} (hC : Generic.UUS C)
    (k : ℕ) (S : Finset α) (hV : (NoisyExamples.noisyVersionSpace C S k).Nonempty)
    (hfin : (NoisyExamples.noisyCommonCore C S k).Finite) :
    ¬ NoisyMGeneratable C k S.card := by
  sorry

end GenLimit.SampleComplexityNPF.Proofs
