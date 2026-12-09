import GenLimit.Paper35_SpaceEfficientGeneration.Proofs.Upper

/-!
# P35 proofs: the upper-bound statements

Blueprint ids `M1`–`M5`: the exact statements of `Results.theorem_3`,
`Results.theorem_10`, `Results.exponential_space_identification`,
`Results.unary_identification` and `Results.full_breadth_variant`, assembled
from `Upper`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration

universe u

/-- The traversal memory count in bits: `4 (s (k+1))^4`. -/
theorem traversal_card_bits (σ : Type u) [Fintype σ] (s : ℕ) {Mem : Type} [Fintype Mem]
    (h : Fintype.card Mem ≤ Nat.card (DFA σ (Fin s)) * s) :
    Fintype.card Mem ≤ 2 ^ (4 * (s * (Fintype.card σ + 1)) ^ 4) :=
  h.trans ((Nat.mul_le_mul_right s
    (GenLimit.Support.FiniteDFAs.card_dfa_fin_le (σ := σ) s)).trans (traversal_bits _ s))

/-- The identifier memory count in bits: `(k+1)^{8s}` for `k ≥ 1`. -/
theorem identification_card_bits (σ : Type u) [Fintype σ] (s : ℕ) (hk : 1 ≤ Fintype.card σ)
    (hs : 1 ≤ s) {Mem : Type} [Fintype Mem]
    (h : Fintype.card Mem ≤ Nat.card (DFA σ (Fin s)) * s *
      (2 ^ (∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) *
        ((∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) + 1))) :
    Fintype.card Mem ≤ 2 ^ ((Fintype.card σ + 1) ^ (8 * s)) := by
  refine h.trans (le_trans ?_ (identification_bits _ s hk hs))
  gcongr
  exact GenLimit.Support.FiniteDFAs.card_dfa_fin_le (σ := σ) s

/-- The unary identifier memory count in bits: `9 s^9`. -/
theorem unary_card_bits (σ : Type u) [Fintype σ] (s : ℕ) (hk : Fintype.card σ = 1)
    (hs : 1 ≤ s) {Mem : Type} [Fintype Mem]
    (h : Fintype.card Mem ≤ Nat.card (DFA σ (Fin s)) * s *
      (2 ^ (∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) *
        ((∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) + 1))) :
    Fintype.card Mem ≤ 2 ^ (9 * s ^ 9) := by
  refine h.trans (le_trans ?_ (unary_bits s hs))
  have hc := GenLimit.Support.FiniteDFAs.card_dfa_fin_le (σ := σ) s
  rw [hk] at hc ⊢
  gcongr

/-- Identification gives every generation gap. -/
theorem generatesWithGap_of_identifies {σ : Type u} {Mem : Type} (A : StreamingLearner σ Mem)
    {C : Set (Set (List σ))} (h : A.IdentifiesInLimit C) (Δ : ℕ) : A.GeneratesWithGap C Δ := by
  intro K hK stream hP
  obtain ⟨T, hT⟩ := h K hK stream hP
  exact ⟨T, fun t ht => by rw [hT t ht]; simp⟩

/-- M2. Theorem 10. -/
theorem theorem_10 :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          (∀ m, (A.hypothesis m).size ≤ 2 * s ^ 2) ∧
          A.GeneratesOmittingOnlyShort (dfaClass σ s) (2 * s - 2) ∧
          A.GeneratesWithGap (dfaClass σ s)
            (∑ i ∈ Finset.range (2 * s - 1), Fintype.card σ ^ i) := by
  refine ⟨4, fun σ _ _ _ s hs => ?_⟩
  obtain ⟨Mem, inst, A, hcard, hsize, hgen⟩ := theorem10_core σ s hs
  refine ⟨Mem, inst, A, traversal_card_bits σ s hcard, hsize, hgen, ?_⟩
  have h := generatesWithGap_of_omittingOnlyShort A hgen
  rwa [show 2 * s - 2 + 1 = 2 * s - 1 by omega] at h

/-- M4. The unary identifier (p. 24). -/
theorem unary_identification :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ], Fintype.card σ = 1 →
      ∀ s : ℕ, 1 ≤ s →
        ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
          A.UsesAtMostBits (c * s ^ c) ∧ A.IdentifiesInLimit (dfaClass σ s) := by
  refine ⟨9, fun σ _ _ hk s hs => ?_⟩
  obtain ⟨Mem, inst, A, hcard, hid⟩ := identification_core σ s hs
  exact ⟨Mem, inst, A, unary_card_bits σ s hk hs hcard, hid⟩

/-- M1. Theorem 3. -/
theorem theorem_3 :
    ∃ c C : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          A.GeneratesWithGap (dfaClass σ s) (C * Fintype.card σ ^ (2 * s - 2)) := by
  refine ⟨9, 2, fun σ _ _ _ s hs => ?_⟩
  have hk1 : 1 ≤ Fintype.card σ := Fintype.card_pos
  have hx : 1 ≤ s * (Fintype.card σ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  by_cases hk : Fintype.card σ = 1
  · obtain ⟨Mem, inst, A, hcard, hid⟩ := identification_core σ s hs
    refine ⟨Mem, inst, A, ?_, generatesWithGap_of_identifies A hid _⟩
    refine (unary_card_bits σ s hk hs hcard).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : s ≤ s * (Fintype.card σ + 1) := Nat.le_mul_of_pos_right s (by omega)
    exact Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left this 9)
  · obtain ⟨Mem, inst, A, hcard, -, hgen⟩ := theorem10_core σ s hs
    refine ⟨Mem, inst, A, ?_, ?_⟩
    · refine (traversal_card_bits σ s hcard).trans (Nat.pow_le_pow_right (by norm_num) ?_)
      have := Nat.pow_le_pow_right hx (show 4 ≤ 9 by norm_num)
      omega
    · refine generatesWithGap_mono A (generatesWithGap_of_omittingOnlyShort A hgen) ?_
      exact geom_sum_le_two_mul (by omega) (2 * s - 2)

/-- M3. Exponential-space identification. -/
theorem exponential_space_identification :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits ((Fintype.card σ + 1) ^ (c * s)) ∧
          A.IdentifiesInLimit (dfaClass σ s) := by
  refine ⟨8, fun σ _ _ _ s hs => ?_⟩
  obtain ⟨Mem, inst, A, hcard, hid⟩ := identification_core σ s hs
  exact ⟨Mem, inst, A, identification_card_bits σ s Fintype.card_pos hs hcard, hid⟩

/-- M5. The full-breadth variant (p. 10). -/
theorem full_breadth_variant :
    ∃ c : ℕ, ∀ (σ : Type u) [Fintype σ] [DecidableEq σ] [Nonempty σ] (s : ℕ), 1 ≤ s →
      ∃ (Mem : Type) (_ : Fintype Mem) (A : StreamingLearner σ Mem),
        A.UsesAtMostBits (c * (s * (Fintype.card σ + 1)) ^ c) ∧
          A.CoversWithShortHallucinations (dfaClass σ s) (2 * s - 2) := by
  refine ⟨4, fun σ _ _ _ s hs => ?_⟩
  obtain ⟨Mem, inst, A, hcard, hcov⟩ := fullBreadth_core σ s hs
  exact ⟨Mem, inst, A, traversal_card_bits σ s hcard, hcov⟩

end GenLimit.SpaceEfficientGeneration.Proofs
