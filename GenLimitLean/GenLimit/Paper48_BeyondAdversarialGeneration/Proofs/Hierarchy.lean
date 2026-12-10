import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.NeutralUnion
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.AdversarialNR
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Transport
import GenLimit.Paper10_UnionClosednessOfLanguageGeneration.Results.Overview
import GenLimit.Bridges.Paper01ToPaper02

/-!
# Beyond adversarial generation: Theorem 3.8

P10's union of a non-uniformly generatable and a uniformly generatable class
on `ℤ` is not adversarially generatable even with repetition, while each part
is adversarially, hence (Theorem 3.9) adversarially without repetition, hence
neutrally without repetition generatable for every ordering; Corollary 3.7
closes the union. Renaming `ℤ ≃ ℕ` moves the witness to `ℕ`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results GenLimit.Support

/-- The two P10 classes are adversarially generatable with repetition. -/
theorem p10_parts_adversarial :
    AdversariallyGeneratable .R UnionClosedness.theorem43SecondClass ∧
      AdversariallyGeneratable .R UnionClosedness.theorem43FirstClass := by
  obtain ⟨_, hN, _, hU, _⟩ := UnionClosedness.theorem_3_2_witness_standard
  obtain ⟨hUN, hUU⟩ := UnionClosedness.theorem_3_2_witness_uus
  have hconv : ∀ {C : Generic.LanguageClass ℤ}, Generic.GeneratableInLimit C →
      AdversariallyGeneratable .R C := by
    intro C hC
    obtain ⟨G, hG⟩ := hC
    have hP := UnionClosedness.isLimitGeneratorOnInjectivePresentations_of_isLimitGenerator hG
    exact ⟨G, fun L hL x hx => hP L hL x hx.1 hx.2⟩
  exact ⟨hconv (Generic.nonuniform_implies_limit hUN hN),
    hconv (Generic.uniform_implies_limit hUU hU)⟩

/-- The P10 union is neutrally generatable without repetition for every ordering. -/
theorem p10_union_neutral (ord : GlobalOrder ℤ) :
    NeutrallyGeneratable .NR ord
      (UnionClosedness.theorem43SecondClass ∪ UnionClosedness.theorem43FirstClass) := by
  obtain ⟨h₁, h₂⟩ := p10_parts_adversarial
  have n₁ := neutrallyGeneratable_of_adversarially .NR ord ((theorem_3_9_proof _).mpr h₁)
  have n₂ := neutrallyGeneratable_of_adversarially .NR ord ((theorem_3_9_proof _).mpr h₂)
  let F : ℕ → Generic.LanguageClass ℤ := fun i =>
    if i = 0 then UnionClosedness.theorem43SecondClass else UnionClosedness.theorem43FirstClass
  have hU : UnionClosedness.theorem43SecondClass ∪ UnionClosedness.theorem43FirstClass =
      ⋃ i, F i := by
    ext L
    simp only [Set.mem_union, Set.mem_iUnion, F]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact Or.inl hi
      · exact Or.inr hi
  rw [hU]
  refine corollary_3_7_proof ord F fun i => ?_
  by_cases hi : i = 0
  · simp only [F, if_pos hi]
    exact n₁
  · simp only [F, if_neg hi]
    exact n₂

/-- HI1: Theorem 3.8 (statement of `Results.theorem_3_8`). -/
theorem theorem_3_8_proof :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧
      (∀ ord : GlobalOrder ℕ, NeutrallyGeneratable .NR ord C) ∧
      ¬ AdversariallyGeneratable .R C := by
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let D := UnionClosedness.theorem43SecondClass ∪ UnionClosedness.theorem43FirstClass
  obtain ⟨hUN, hUU⟩ := UnionClosedness.theorem_3_2_witness_uus
  refine ⟨renameLanguageClass e D, ?_, fun ord => ?_, fun h => ?_⟩
  · exact (renameLanguageClass_uus_iff e D).mpr fun L hL => hL.elim (hUN L) (hUU L)
  · exact (neutrallyGeneratable_rename_iff e .NR ord D).mpr (p10_union_neutral _)
  · obtain ⟨G, hG⟩ := (adversariallyGeneratable_rename_iff e .R D).mp h
    exact UnionClosedness.theorem_3_2_witness_standard.2.2.2.2
      ⟨G, fun L hL x hinj hP => hG L hL x ⟨hinj, hP⟩⟩

end GenLimit.BeyondAdversarialGeneration.Proofs
