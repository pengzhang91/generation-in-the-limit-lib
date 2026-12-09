import GenLimit.Paper48_BeyondAdversarialGeneration.Examples
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Transport
import GenLimit.Support.FreeSets

/-!
# Beyond adversarial generation: the block construction (Theorems 4.1, 4.2, B.2)

* Any two strings at different positions of a block enumeration share at most
  one integer (equation (8)); in particular block enumerations are injective.
* Equation (9) comes from Lemma 3.3 (`Support.exists_infinite_closedOff`)
  applied to the finitely many overlap patterns of `k - 1` input sets.
* A block enumeration can be built inside any infinite set of integers.
* Upper bound: output the columns `T₁, T₂, …` from time `k` on.
* Lower bound: on a language built inside the set `M` of (9), a correct output
  at time `k - 1` would be a `k`-set covered by `k - 1` inputs, each meeting it
  in at most one point.
* Theorem 4.2 is the tagged union; Theorem B.2 follows from Theorem 4.1 by
  renaming `Finset ℕ ≃ ℕ`.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.Support

/-- BL1: strings at different positions of a block enumeration share at most
one integer. -/
theorem blockEnumeration_inter_card_le_one {k : ℕ} (hk : 2 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) {m m' : ℕ} (h : m ≠ m') : (x m ∩ x m').card ≤ 1 := by
  sorry

/-- BL2: block enumerations are injective. -/
theorem blockEnumeration_injective {k : ℕ} (hk : 2 ≤ k) {x : ℕ → Finset ℕ}
    (hx : IsBlockEnumeration k x) : Function.Injective x := by
  sorry

/-- BL3: equation (8) (statement of `Results.theorem_4_1_eq8`). -/
theorem theorem_4_1_eq8_proof (k : ℕ) (hk : 2 ≤ k) :
    ∀ L ∈ blockClass k, ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1 := by
  sorry

/-- BL4: equation (9) (statement of `Results.theorem_4_1_eq9`). -/
theorem theorem_4_1_eq9_proof (k : ℕ) (hk : 2 ≤ k) (H : Generic.Generator (Finset ℕ)) :
    ∃ M : Set ℕ, M.Infinite ∧
      ∀ A : Fin (k - 1) → Finset ℕ, Function.Injective A →
        (∀ i, (A i).card = k ∧ (↑(A i) : Set ℕ) ⊆ M) → (H (k - 1) A).card = k →
          (↑(H (k - 1) A) : Set ℕ) ∩ M ⊆ ⋃ i, (↑(A i) : Set ℕ) := by
  sorry

/-- BL5: a block enumeration whose strings use only integers of a given
infinite set. -/
theorem exists_blockEnumeration_in (k : ℕ) (hk : 2 ≤ k) {M : Set ℕ} (hM : M.Infinite) :
    ∃ x, IsBlockEnumeration k x ∧ ∀ m, (↑(x m) : Set ℕ) ⊆ M := by
  sorry

/-- BL6: the upper bound of Theorem 4.1. -/
theorem blockClass_activelyKGeneratable_NR (k : ℕ) (hk : 2 ≤ k) :
    ActivelyKGeneratable .NR k (blockClass k) := by
  sorry

/-- BL7: the lower bound of Theorem 4.1. -/
theorem blockClass_not_activelyKGeneratable_R (k : ℕ) (hk : 2 ≤ k) :
    ¬ ActivelyKGeneratable .R (k - 1) (blockClass k) := by
  sorry

/-- BL8: Theorem 4.1's witness (statement of `Results.theorem_4_1_witness`). -/
theorem theorem_4_1_witness_proof (k : ℕ) (hk : 2 ≤ k) :
    Generic.UUS (blockClass k) ∧ (blockClass k).Nonempty ∧
      ActivelyKGeneratable .NR k (blockClass k) ∧
      ¬ ActivelyKGeneratable .R (k - 1) (blockClass k) := by
  sorry

/-- BL9: Theorem 4.2's witness (statement of `Results.theorem_4_2_witness`). -/
theorem theorem_4_2_witness_proof :
    Generic.UUS taggedBlockClass ∧ ActivelyGeneratable .NR taggedBlockClass ∧
      ∀ k, ¬ ActivelyKGeneratable .R k taggedBlockClass := by
  sorry

/-- BL10: Theorem B.2 (statement of `Results.theorem_B_2`). -/
theorem theorem_B_2_proof : ∀ k, ¬ ActivelyKGeneratable .R k allInfinite := by
  sorry

/-- BL11: Theorem 4.1 (statement of `Results.theorem_4_1`). -/
theorem theorem_4_1_proof (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ C.Nonempty ∧
      ActivelyKGeneratable .NR k C ∧ ¬ ActivelyKGeneratable .R (k - 1) C := by
  sorry

/-- BL12: Theorem 4.2 (statement of `Results.theorem_4_2`). -/
theorem theorem_4_2_proof :
    ∃ C : Generic.LanguageClass ℕ, Generic.UUS C ∧ ActivelyGeneratable .NR C ∧
      ∀ k, ¬ ActivelyKGeneratable .R k C := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
