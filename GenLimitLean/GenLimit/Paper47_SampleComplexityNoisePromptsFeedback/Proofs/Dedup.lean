import GenLimit.Paper47_SampleComplexityNoisePromptsFeedback.Noise
import GenLimit.Paper19_EffectOfNoise.Definitions
import GenLimit.Paper12_NoiseLossAndFeedback.Repetitions

/-!
# Paper 47 proofs: removing repetitions from a noisy presentation

Blueprint ids DD4 and DD8, for the bridge to P19. A stream with infinite
range is turned into an injective one by keeping the first occurrence of
each value, and a P19 generator is run on the de-duplicated history. Both
constructions are P12's (Bai, Panigrahi and Zhang, Appendix A): the stream
is `NoiseLossFeedback.firstOccurrenceStream`, the generator is
`NoiseLossFeedback.repetitionAdapter`, and
`NoiseLossFeedback.repetitionAdapter_correctAt_firstOccurrenceStream_iff`
says that the adapter is correct exactly when the original generator is
correct on the first-occurrence stream at the matching time.
-/

namespace GenLimit.SampleComplexityNPF.Proofs

open GenLimit.Generic

variable {α : Type*}

/-- DD4: de-duplication turns occurrence-counted noise into value noise. -/
theorem dedup_enumeration {stream : ℕ → α} (hinf : (Set.range stream).Infinite)
    {L : Set α} {k : ℕ} (h : Generic.OccurrenceContaminatedPresentationAtMost stream L k) :
    QuantifyingNoise.EnumerationWithNoiseAtMost
      (NoiseLossFeedback.firstOccurrenceStream stream) L k := by
  have hfresh := NoiseLossFeedback.firstOccurrenceTimes_infinite hinf
  have hrange := NoiseLossFeedback.firstOccurrenceStream_range hfresh
  refine ⟨NoiseLossFeedback.firstOccurrenceStream_injective hfresh, hrange.symm ▸ h.2.2, ?_⟩
  unfold Generic.ValuesOutsideAtMost
  rw [Generic.setDifferenceAtMost_iff_finite_ncard_le, hrange,
    Generic.valuesOutside_eq_image_violationIndices]
  exact ⟨h.1.image _, (Set.ncard_image_le h.1).trans h.2.1⟩

/-- DD8: the two models of uniform generation at a fixed noise level agree
on collections of infinite languages. -/
theorem noisy_iff_atNoiseLevel {C : Generic.LanguageClass α} (hC : Generic.UUS C) (k : ℕ) :
    NoisyUniformlyGeneratable C k ↔ QuantifyingNoise.UniformGeneratableAtNoiseLevel C k := by
  constructor
  · rintro ⟨m, G, hG⟩
    refine ⟨G, m, fun L hL stream hs t ht => ?_⟩
    obtain ⟨hinj, hcov, hval⟩ := hs
    have hviol := (Generic.valuesOutsideAtMost_iff_violationsAtMost_of_injective hinj k).mp hval
    have hocc : Generic.OccurrenceContaminatedPresentationAtMost stream L k :=
      ⟨hviol.1, hviol.2, hcov⟩
    exact QuantifyingNoise.correctAt_iff_generic.mpr
      (hG L hL stream hocc m (Generic.sample_card_of_injective stream hinj m) (t + 1) (by omega))
  · rintro ⟨gen, T, hgen⟩
    refine ⟨T + 1, NoiseLossFeedback.repetitionAdapter gen,
      fun L hL stream hs t ht s hts => ?_⟩
    have hinf : (Set.range stream).Infinite := (hC L hL).mono hs.2.2
    have hcard : T + 1 ≤ (Generic.sample stream s).card := by
      rw [← ht]
      exact Finset.card_le_card (Generic.sample_mono hts)
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by
      rcases s with _ | s
      · simp [Generic.sample] at hcard
      · omega⟩
    have hcount : T + 1 ≤ NoiseLossFeedback.firstOccurrenceCount stream (s' + 1) := by
      rw [NoiseLossFeedback.firstOccurrenceCount_eq_sample_card]
      exact hcard
    have hc := hgen L hL (NoiseLossFeedback.firstOccurrenceStream stream)
      (dedup_enumeration hinf hs) (NoiseLossFeedback.firstOccurrenceCount stream (s' + 1) - 1)
      (by omega)
    exact (NoiseLossFeedback.correctAt_iff_generic_succ _ L stream s').mp
      ((NoiseLossFeedback.repetitionAdapter_correctAt_firstOccurrenceStream_iff stream s').mpr hc)

end GenLimit.SampleComplexityNPF.Proofs
