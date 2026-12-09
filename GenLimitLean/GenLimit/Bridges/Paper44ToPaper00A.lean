import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Identification
import GenLimit.Paper00A_PositiveDataInference.Results.Overview

/-!
# Bridge from Paper 44 identification to Angluin's semantic characterization

Paper 44 phrases Angluin's theorem for a class `H : Set (Set X)` through tell-tale
assignments `T : Set X → Finset X`, whereas Paper 0A works with an indexed family
`C : ℕ → Set α` and Condition 2.  These theorems compare the two formulations:
the existence of a Paper 44 tell-tale assignment for `Set.range C` is equivalent to
Condition 2 for `C`, and for families of infinite languages identifiability of
`Set.range C` is equivalent to Angluin's semantic inferrability of `C`.
-/

namespace GenLimit.Bridge.StableCertifiableGeneration

open GenLimit.StableCertifiableGeneration

/-- Paper 44 tell-tale assignments for the range of an indexed family exist exactly
when Angluin's Condition 2 holds for the family. -/
theorem exists_tellTaleAssignment_range_iff_conditionTwo
    {α : Type*} (C : Generic.LanguageFamily α) :
    (∃ T : Set α → Finset α, IsTellTaleAssignment (Set.range C) T) ↔
      GenLimit.Angluin.ConditionTwo C := by
  classical
  constructor
  · rintro ⟨T, hT⟩ i
    obtain ⟨h1, h2⟩ := hT (C i) ⟨i, rfl⟩
    refine ⟨T (C i), h1, fun j hj hji => ?_⟩
    have := h2 (C j) ⟨j, rfl⟩ hj hji
    exact this ▸ Set.Subset.rfl
  · intro h
    choose Tt hTt using h
    refine ⟨fun L => if hL : ∃ i, C i = L then Tt hL.choose else ∅, ?_⟩
    rintro L ⟨i, rfl⟩
    have hex : ∃ k, C k = C i := ⟨i, rfl⟩
    simp only [hex, dite_true]
    set k := hex.choose with hk
    have hCk : C k = C i := hex.choose_spec
    obtain ⟨h1, h2⟩ := hTt k
    rw [hCk] at h1
    refine ⟨h1, ?_⟩
    rintro K ⟨j, rfl⟩ hTj hji
    have hTj' : (↑(Tt k) : Set α) ⊆ C j := hTj
    have := h2 j hTj' (hCk ▸ hji)
    exact Set.Subset.antisymm hji (hCk ▸ this)

/-- For a countable universe and a family of infinite languages, Paper 44's
identifiability in the limit of `Set.range C` is equivalent to Angluin's semantic
inferrability of `C`. -/
theorem identifiableInLimit_range_iff_semanticallyInferrable
    {α : Type*} [Countable α] {C : Generic.LanguageFamily α}
    (hC : ∀ i, (C i).Infinite) :
    IdentifiableInLimit (Set.range C) ↔ GenLimit.Angluin.SemanticallyInferrable C := by
  haveI : Nonempty α := (hC 0).nonempty.to_type
  have hUUS : Generic.UUS (Set.range C) := by
    rintro L ⟨i, rfl⟩
    exact hC i
  have hcount : (Set.range C).Countable := Set.countable_range C
  rw [(identifiable_iff_tellTale_iff_nonClashing hUUS hcount).1,
    exists_tellTaleAssignment_range_iff_conditionTwo,
    GenLimit.Angluin.Results.semantic_characterization]

end GenLimit.Bridge.StableCertifiableGeneration
