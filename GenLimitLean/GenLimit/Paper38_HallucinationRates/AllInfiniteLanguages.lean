import GenLimit.Paper38_HallucinationRates.Renaming
import GenLimit.Paper10_UnionClosednessOfLanguageGeneration.DeterministicDiagonal

/-!
# Theorem 1.3: all infinite languages

The entire adversarial construction is reused from P10 Proposition A.1.
It already proves the stronger, pointwise failure needed for rate one.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic GenLimit.UnionClosedness

theorem exists_always_wrong_enumeration (G : FreshGenerator ℕ) :
    ∃ K : Set ℕ, K.Infinite ∧ ∃ x, Enumeration x K ∧
      ∀ n, prediction G x n ∉ K := by
  refine ⟨Set.range (deterministicDiagonalStream G.run),
    deterministicDiagonalTarget_infinite G.run,
    deterministicDiagonalStream G.run, ⟨deterministicDiagonalStream_injective G.run, rfl⟩, ?_⟩
  intro n hn
  exact deterministicDiagonal_not_correct G.run (Nat.succ_pos n)
    ⟨hn, prediction_fresh G _ n⟩

/-- Theorem 1.3, including all real bounds strictly below one. -/
theorem theorem_1_3 (β : ℝ) (hβ : β < 1) :
    ¬RateGeneratable allInfiniteNatLanguages β := by
  rintro ⟨G, hG⟩
  obtain ⟨K, hK, x, hx, hwrong⟩ := exists_always_wrong_enumeration G
  have hb := hG K hK x hx
  rw [hallucinationRate_eq_one_of_always_wrong G K x hwrong] at hb
  exact (not_le_of_gt hβ) hb

/-- The stronger adversarial clause on every countably infinite universe. -/
theorem exists_always_wrong_enumeration_countable {α : Type*} [Countable α] [Infinite α]
    (G : FreshGenerator α) :
    ∃ K : Set α, K.Infinite ∧ ∃ x, Enumeration x K ∧ ∀ n, prediction G x n ∉ K := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ α))
  obtain ⟨K, hK, x, hx, hwrong⟩ := exists_always_wrong_enumeration (renameFreshGenerator e.symm G)
  refine ⟨Support.renameLanguage e K, hK.image e.injective.injOn,
    Support.renameStream e x, enumeration_rename e hx, ?_⟩
  intro n
  have h := hwrong n
  simpa only [← Support.mem_renameLanguage_iff e K,
    ← prediction_rename e (renameFreshGenerator e.symm G) x, renameFreshGenerator_apply_symm] using h

/-- Theorem 1.3, with both its rate and pointwise conclusions. -/
theorem theorem_1_3_countable {α : Type*} [Countable α] [Infinite α] :
    (∀ β : ℝ, β < 1 → ¬RateGeneratable {K : Set α | K.Infinite} β) ∧
      ∀ G : FreshGenerator α, ∃ K : Set α, K.Infinite ∧
        ∃ x, Enumeration x K ∧ ∀ n, prediction G x n ∉ K := by
  refine ⟨?_, exists_always_wrong_enumeration_countable⟩
  intro β hβ
  rintro ⟨G, hG⟩
  obtain ⟨K, hK, x, hx, hwrong⟩ := exists_always_wrong_enumeration_countable G
  have hb := hG K hK x hx
  rw [hallucinationRate_eq_one_of_always_wrong G K x hwrong] at hb
  exact (not_le_of_gt hβ) hb

end GenLimit.HallucinationRates
