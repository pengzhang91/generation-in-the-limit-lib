import GenLimit.Paper44_StableCertifiableGeneration.Proofs.LimitBridges
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Separations
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.Definitions
import GenLimit.Paper04_ExploringFacetsOfLanguageGeneration.BreadthClaim52

/-!
# Bridge from Paper 44 to Charikar--Pabbaraju

Paper 44's uniform generatability of a class is compared with the source-facing
Definition 3 of Charikar and Pabbaraju for indexed families of infinite languages,
and Paper 44's separation of limit generation from stable generation is recorded
for the Charikar--Pabbaraju co-singleton class.
-/

namespace GenLimit.Bridge.StableCertifiableGeneration

open GenLimit.StableCertifiableGeneration

/-- For a family of infinite languages over a countably infinite universe, Paper 44's
uniform generatability of `Set.range C` coincides with Charikar--Pabbaraju's
uniform generatability of the indexed family `C`. -/
theorem uniformlyGeneratable_range_iff_charikarPabbaraju
    {α : Type*} [Countable α] [Infinite α] {C : Generic.LanguageFamily α}
    (hC : ∀ i, (C i).Infinite) :
    UniformlyGeneratable (Set.range C) ↔
      GenLimit.CharikarPabbaraju.UniformlyGeneratable C := by
  have hUUS : Generic.UUS (Set.range C) := by
    rintro L ⟨i, rfl⟩
    exact hC i
  rw [uniformlyGeneratable_iff_generic_proof hUUS,
    GenLimit.CharikarPabbaraju.uniformlyGeneratable_iff_generic
      (fun i => (hC i).nonempty)]

/-- The Charikar--Pabbaraju co-singleton class is generatable in the limit, has
generation teaching dimension at most one, yet is not stably generatable and has
infinite stable generation teaching dimension. -/
theorem coSingletonNatClass_limit_not_stable :
    LimitGeneratable GenLimit.CharikarPabbaraju.coSingletonNatClass ∧
      ¬ StablyGeneratable GenLimit.CharikarPabbaraju.coSingletonNatClass ∧
      GTD GenLimit.CharikarPabbaraju.coSingletonNatClass ≤ 1 ∧
      SGTD GenLimit.CharikarPabbaraju.coSingletonNatClass = ⊤ :=
  ⟨coSingletonNatClass_limit, coSingletonNatClass_not_stable,
    coSingletonNatClass_gtd_le_one, coSingletonNatClass_sgtd_eq_top⟩

end GenLimit.Bridge.StableCertifiableGeneration
