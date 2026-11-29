import GenLimit.Paper38_HallucinationRates.BlockLowerBound
import GenLimit.Paper38_HallucinationRates.Renaming
import Mathlib.Data.Nat.Pairing

/-!
# Theorems 1.1 and 1.2

The witnesses use independent blocks in the countably infinite universe
`ℕ × ℕ × ℕ`. A concrete bijection with `ℕ` is included below. The block
budgets are `max 1 ⌈β(i+1)⌉`: their fractions converge to `β`, the generator
achieves rate `β` on every injective enumeration, and the adaptive adversary
forces at least this rate. At `β = 0`, one wrong round per stage still rules
out finite-error generation.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Generic

/-- The witness universe is countably infinite, with an explicit coding. -/
def blockWordEquivNat : BlockWord ≃ ℕ :=
  (Equiv.prodCongr (Equiv.refl ℕ) Nat.pairEquiv).trans Nat.pairEquiv

/-- Theorem 1.1: zero asymptotic hallucination rate strictly extends
finite-error generation. -/
theorem theorem_1_1_blocks :
    ∃ C : LanguageClass BlockWord, (∀ K ∈ C, K.Infinite) ∧
      RateGeneratable C 0 ∧ ¬FiniteErrorGeneratable C := by
  refine ⟨blockClass (rateBudget 0 (by norm_num)), ?_,
    rateBudget_generatable 0 (by norm_num) (by norm_num), blockClass_not_finiteError _⟩
  exact fun _ hK => blockClass_infinite _ hK

/-- Theorem 1.2: a strict hierarchy at every positive rate, including one. -/
theorem theorem_1_2_blocks (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C : LanguageClass BlockWord, (∀ K ∈ C, K.Infinite) ∧
      RateGeneratable C β ∧ ∀ β' : ℝ, β' < β → ¬RateGeneratable C β' := by
  exact ⟨blockClass (rateBudget β hβ₁), fun _ hK => blockClass_infinite _ hK,
    rateBudget_generatable β hβ₀.le hβ₁, rateBudget_not_lower β hβ₁⟩

/-- Theorem 1.1 on any countably infinite universe. -/
theorem theorem_1_1 {α : Type*} [Countable α] [Infinite α] :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      RateGeneratable C 0 ∧ ¬FiniteErrorGeneratable C := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (BlockWord ≃ α))
  obtain ⟨C, hInf, hRate, hFinite⟩ := theorem_1_1_blocks
  refine ⟨Support.renameLanguageClass e C, ?_, rateGeneratable_rename e hRate, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (hInf L hL).image e.injective.injOn
  · exact fun h => hFinite ((finiteErrorGeneratable_rename_iff e C).mp h)

/-- Theorem 1.2 on any countably infinite universe. -/
theorem theorem_1_2 {α : Type*} [Countable α] [Infinite α]
    (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C : LanguageClass α, (∀ K ∈ C, K.Infinite) ∧
      RateGeneratable C β ∧ ∀ β' : ℝ, β' < β → ¬RateGeneratable C β' := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (BlockWord ≃ α))
  obtain ⟨C, hInf, hRate, hLower⟩ := theorem_1_2_blocks β hβ₀ hβ₁
  refine ⟨Support.renameLanguageClass e C, ?_, rateGeneratable_rename e hRate, ?_⟩
  · rintro K ⟨L, hL, rfl⟩
    exact (hInf L hL).image e.injective.injOn
  · intro β' hβ' h
    exact hLower β' hβ' ((rateGeneratable_rename_iff e C β').mp h)

end GenLimit.HallucinationRates
