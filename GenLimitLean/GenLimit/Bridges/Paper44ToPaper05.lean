import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Separations
import GenLimit.Paper05_HallucinationsBreadthAndStability.SharedSupport

/-!
# Bridge from Paper 44 to Kalavasis--Mehrotra--Velegkas on stability

Paper 05 shows that the co-singleton family has no stable generator with
sample-allowing infinite coverage.  Paper 44 proves that this class is not
stably generatable, and its frozen bridge identifies stable generatability of
`Set.range F` with Paper 05's stable, sample-allowing generators.  These theorems
record that the two routes give the same non-stability statement, which is the second conjunct of Paper 05's
`theorem_8_7_sampleAllowing`.
-/

namespace GenLimit.Bridge.StableCertifiableGeneration

open GenLimit.StableCertifiableGeneration

/-- The Charikar--Pabbaraju co-singleton family has the co-singleton class as its
range. -/
theorem range_coSingletonNatFamily_eq_class :
    Set.range GenLimit.CharikarPabbaraju.coSingletonNatFamily =
      GenLimit.CharikarPabbaraju.coSingletonNatClass :=
  GenLimit.CharikarPabbaraju.range_coSingletonNatFamily

/-- Paper 05's sample-allowing non-stability statement for the co-singleton family,
derived from Paper 44's `coSingletonNatClass_not_stable` and the frozen bridge
`stablyGeneratable_range_iff_p05_proof`. -/
theorem coSingleton_not_p05_stable_sampleAllowing :
    ¬ ∃ G, GenLimit.BreadthCharacterizations.IsStableGenerator G
        GenLimit.CharikarPabbaraju.coSingletonNatFamily ∧
      GenLimit.BreadthCharacterizations.SampleAllowingInfiniteCoverage G
        GenLimit.CharikarPabbaraju.coSingletonNatFamily := by
  intro h
  have hinf := GenLimit.CharikarPabbaraju.coSingletonNatFamily_infinite
  have hst := (stablyGeneratable_range_iff_p05_proof hinf).2 h
  rw [range_coSingletonNatFamily_eq_class] at hst
  exact coSingletonNatClass_not_stable hst

end GenLimit.Bridge.StableCertifiableGeneration
