import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching

/-!
# Proposition C.1: the odd-tail collection

`L_{i,j} = {2k − 1 : 1 ≤ k < i} ∪ {2, 4, …, 2j} ∪ {2k − 1 : k ≥ j}` for
`1 ≤ i < j`. The singleton `{2j}` is a stable non-clashing witness, so
`SNC⁺ ≤ 1`; the common intersection of the collection is finite, so
`SNC⁺ ≥ 1`; and no finite set has an infinite common core, so `CGTD = ∞`.
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

theorem oddTailClass_countable : oddTailClass.Countable := by
  sorry

theorem oddTailClass_uus : Generic.UUS oddTailClass := by
  sorry

/-- The largest even element of `L_{i,j}` is `2j`, so `j` is determined by the
language. -/
theorem oddTailLanguage_index_eq {i j i' j' : ℕ} (hij : 1 ≤ i ∧ i < j)
    (hij' : 1 ≤ i' ∧ i' < j') (h : oddTailLanguage i j = oddTailLanguage i' j') : j = j' := by
  sorry

theorem oddTailClass_sncPlus_le_one : SNCPlus oddTailClass ≤ 1 := by
  sorry

theorem oddTailClass_core_finite : (Generic.subclassCore oddTailClass).Finite := by
  sorry

theorem oddTailClass_one_le_sncPlus : 1 ≤ SNCPlus oddTailClass := by
  sorry

theorem oddTailClass_cgtd_eq_top : CGTD oddTailClass = ⊤ := by
  sorry

end GenLimit.StableCertifiableGeneration
