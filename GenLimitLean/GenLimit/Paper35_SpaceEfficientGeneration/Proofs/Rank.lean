import GenLimit.Paper35_SpaceEfficientGeneration.Definitions
import Mathlib.Data.Nat.Log

/-!
# P35 proofs: rank, Observation 5 and Proposition 6 (Algorithm 1)

Blueprint ids `R1`–`R7`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration

universe u

variable {β : Type u}

/-- R1. The chains that define `rank` have length less than `|S|`, so the
supremum in (2) is attained. -/
theorem rank_set_bddAbove (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) (a : β) :
    BddAbove {ℓ | ∃ l : List β, l.length = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (l ++ [a])} := by
  sorry

/-- R2. `rank` is attained by a chain. -/
theorem exists_chain_rank (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) (a : β) :
    ∃ l : List β, l.length = rank r S a ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (l ++ [a]) := by
  sorry

/-- R3. Observation 5 (p. 6). -/
theorem observation_5 (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) {a a' : β}
    (ha' : a' ∈ S) (h : r a' a) : rank r S a' + 1 ≤ rank r S a := by
  sorry

/-- R4. Proposition 6, correctness of `path`. -/
theorem proposition_6_path (r : β → β → Prop) [DecidableRel r] (S : List β) (C D : β)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    pathCheck r S C D ℓ = true ↔
      ∃ l : List β, l.length + 1 = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (C :: (l ++ [D])) := by
  sorry

/-- R5. Proposition 6, correctness of `computeRank`. -/
theorem proposition_6_computeRank [DecidableEq β] (r : β → β → Prop) [DecidableRel r]
    [IsStrictOrder β r] (S : List β) (hS : S.Nodup) {D : β} (hD : D ∈ S) :
    computeRank r S D = rank r S.toFinset D := by
  sorry

/-- R6. Proposition 6, correctness of `rankIteration`. -/
theorem proposition_6_rankListing (r : β → β → Prop) [DecidableRel r] [IsStrictOrder β r]
    (S : List β) (hS : S.Nodup) :
    (rankListing r S).Perm S ∧
      ∀ i j : Fin (rankListing r S).length,
        r ((rankListing r S).get i) ((rankListing r S).get j) → i < j := by
  sorry

/-- R7. Proposition 6, the recursion-depth bound. -/
theorem proposition_6_frames (ℓ : ℕ) : pathFrames ℓ ≤ Nat.clog 2 ℓ + 1 := by
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
