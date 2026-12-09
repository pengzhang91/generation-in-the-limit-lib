import GenLimit.Paper44_StableCertifiableGeneration.TeachingDimensions
import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Basic
import GenLimit.Support.ENatInfimum

/-!
# Unfolding the teaching dimensions

The dimensions of Section 5 are infima and suprema in `ℕ∞`. Since `ℕ∞` is
well-ordered, every infimum over a nonempty family is attained. The lemmas
below turn bounds `dim ≤ m` with `m : ℕ` into the existence of witnesses.
-/

namespace GenLimit.StableCertifiableGeneration

universe u

variable {X : Type u}

export GenLimit.Support (iInf_le_coe_iff enat_eq_top_iff_forall_not_le)

/-- An infimum of cardinalities of finite sets satisfying `P` is at most `m`
iff some such set has at most `m` elements. -/
theorem iInf_card_le_iff (P : Finset X → Prop) (m : ℕ) :
    (⨅ (T : Finset X) (_ : P T), (T.card : ℕ∞)) ≤ m ↔ ∃ T, P T ∧ T.card ≤ m := by
  simp only [iInf_le_coe_iff, Nat.cast_le]
  exact ⟨fun ⟨T, hP, h⟩ => ⟨T, hP, h⟩, fun ⟨T, hP, h⟩ => ⟨T, hP, h⟩⟩

theorem assignmentSize_le_iff (H : Set (Set X)) (T : Set X → Finset X) (m : ℕ) :
    assignmentSize H T ≤ m ↔ ∀ L ∈ H, (T L).card ≤ m := by
  simp only [assignmentSize, iSup_le_iff, Nat.cast_le]

theorem GTDWith_le_iff (H : Set (Set X)) (G : Generator X) (m : ℕ) :
    GTDWith H G ≤ m ↔ ∀ K ∈ H, ∃ T, IsGenerationTeachingSet G K T ∧ T.card ≤ m := by
  simp only [GTDWith, iSup_le_iff, iInf_card_le_iff]

theorem SGTDWith_le_iff (H : Set (Set X)) (G : Generator X) (m : ℕ) :
    SGTDWith H G ≤ m ↔
      ∀ K ∈ H, ∃ T, IsStableGenerationTeachingSet G K T ∧ T.card ≤ m := by
  simp only [SGTDWith, iSup_le_iff, iInf_card_le_iff]

theorem CGTD_le_iff (H : Set (Set X)) (m : ℕ) :
    CGTD H ≤ m ↔ ∀ K ∈ H, ∃ T, IsCertifiableTeachingSet H K T ∧ T.card ≤ m := by
  simp only [CGTD, iSup_le_iff, iInf_card_le_iff]

theorem GTD_le_iff (H : Set (Set X)) (m : ℕ) :
    GTD H ≤ m ↔ ∃ G : Generator X, GTDWith H G ≤ m :=
  iInf_le_coe_iff _ m

theorem SGTD_le_iff (H : Set (Set X)) (m : ℕ) :
    SGTD H ≤ m ↔ ∃ G : Generator X, SGTDWith H G ≤ m :=
  iInf_le_coe_iff _ m

theorem SNCPlus_le_iff (H : Set (Set X)) (m : ℕ) :
    SNCPlus H ≤ m ↔
      ∃ T, IsStableWitnessAssignment H T ∧ ∀ L ∈ H, (T L).card ≤ m := by
  simp only [SNCPlus, iInf_le_coe_iff, assignmentSize_le_iff]
  exact ⟨fun ⟨T, hT, h⟩ => ⟨T, hT, h⟩, fun ⟨T, hT, h⟩ => ⟨T, hT, h⟩⟩

theorem ITD_le_iff (H : Set (Set X)) (m : ℕ) :
    ITD H ≤ m ↔ ∃ T, IsTellTaleAssignment H T ∧ ∀ L ∈ H, (T L).card ≤ m := by
  simp only [ITD, iInf_le_coe_iff, assignmentSize_le_iff]
  exact ⟨fun ⟨T, hT, h⟩ => ⟨T, hT, h⟩, fun ⟨T, hT, h⟩ => ⟨T, hT, h⟩⟩

theorem NCTDPlus_le_iff (H : Set (Set X)) (m : ℕ) :
    NCTDPlus H ≤ m ↔ ∃ T, IsNonClashingAssignment H T ∧ ∀ L ∈ H, (T L).card ≤ m := by
  simp only [NCTDPlus, iInf_le_coe_iff, assignmentSize_le_iff]
  exact ⟨fun ⟨T, hT, h⟩ => ⟨T, hT, h⟩, fun ⟨T, hT, h⟩ => ⟨T, hT, h⟩⟩

end GenLimit.StableCertifiableGeneration
