import GenLimit.Paper44_StableCertifiableGeneration.Proofs.Teaching

/-!
# Theorem 5.8: the two-block collections

`L_n = {X} ∪ {A ∪ F : F ⊆ B, |F| ≤ n − 1} ∪ {B ∪ F : F ⊆ A, |F| ≤ n − 1}` on
`X = A ⊔ B`. The sets `{a₀, …, a_{n−1}}` and `{b₀, …, b_{n−1}}` certify every
target, so `CGTD ≤ n`. Every `T` with `|T| ≤ n − 1` has common core `T`
(equation (6)), which forces `SGTD ≥ n`.
-/

namespace GenLimit.StableCertifiableGeneration

open Examples

theorem twoBlockClass_countable (n : ℕ) : (twoBlockClass n).Countable := by
  sorry

theorem twoBlockClass_uus (n : ℕ) : Generic.UUS (twoBlockClass n) := by
  sorry

/-- Equation (6): a set of at most `n − 1` points is its own common core. -/
theorem twoBlockClass_commonCore_small {n : ℕ} (hn : 1 ≤ n) (T : Finset (ℕ ⊕ ℕ))
    (hT : T.card ≤ n - 1) : Generic.commonCore (twoBlockClass n) T = ↑T := by
  sorry

theorem twoBlockClass_cgtd_le (n : ℕ) (hn : 1 ≤ n) : CGTD (twoBlockClass n) ≤ n := by
  sorry

theorem twoBlockClass_le_sgtd (n : ℕ) (hn : 1 ≤ n) : (n : ℕ∞) ≤ SGTD (twoBlockClass n) := by
  sorry

theorem twoBlockClass_dimensions (n : ℕ) (hn : 1 ≤ n) :
    SGTD (twoBlockClass n) = n ∧ SNCPlus (twoBlockClass n) = n ∧
      CGTD (twoBlockClass n) = n := by
  have h1 := sgtd_le_sncPlus (twoBlockClass n)
  have h2 := sncPlus_le_cgtd (twoBlockClass n)
  have h3 := twoBlockClass_cgtd_le n hn
  have h4 := twoBlockClass_le_sgtd n hn
  refine ⟨le_antisymm (h1.trans (h2.trans h3)) h4,
    le_antisymm (h2.trans h3) (h4.trans h1), le_antisymm h3 (h4.trans (h1.trans h2))⟩

end GenLimit.StableCertifiableGeneration
