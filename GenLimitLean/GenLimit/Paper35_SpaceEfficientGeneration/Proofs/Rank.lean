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

/-- A chain `l ++ [a]` through `S` for a strict order has `|l| ≤ |S|`. -/
theorem chain_length_le (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) (a : β)
    {l : List β} (hS : ∀ x ∈ l, x ∈ S) (hc : List.IsChain r (l ++ [a])) : l.length ≤ S.card := by
  classical
  have hp : List.Pairwise r l := (List.pairwise_append.mp (List.isChain_iff_pairwise.mp hc)).1
  have hnd : l.Nodup := by
    refine hp.imp ?_
    intro x y h e
    subst e
    exact irrefl x h
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card fun x hx => hS x (List.mem_toFinset.mp hx)

/-- R1. The chains that define `rank` have length less than `|S|`, so the
supremum in (2) is attained. -/
theorem rank_set_bddAbove (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) (a : β) :
    BddAbove {ℓ | ∃ l : List β, l.length = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (l ++ [a])} := by
  refine ⟨S.card, ?_⟩
  rintro _ ⟨l, rfl, hS, hc⟩
  exact chain_length_le r S a hS hc

/-- R2. `rank` is attained by a chain. -/
theorem exists_chain_rank (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) (a : β) :
    ∃ l : List β, l.length = rank r S a ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (l ++ [a]) := by
  have hne : Set.Nonempty
      {ℓ | ∃ l : List β, l.length = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (l ++ [a])} :=
    ⟨0, [], rfl, by simp, by simp⟩
  exact Nat.sSup_mem hne (rank_set_bddAbove r S a)

/-- R3. Observation 5 (p. 6). -/
theorem observation_5 (r : β → β → Prop) [IsStrictOrder β r] (S : Finset β) {a a' : β}
    (ha' : a' ∈ S) (h : r a' a) : rank r S a' + 1 ≤ rank r S a := by
  obtain ⟨l, hl, hS, hc⟩ := exists_chain_rank r S a'
  refine le_csSup (rank_set_bddAbove r S a) ⟨l ++ [a'], by simp [hl], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hS x hx
    · rw [List.mem_singleton.mp hx]; exact ha'
  · rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons]
    exact ⟨hc, h, List.isChain_singleton a⟩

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
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    rw [pathFrames]
    split_ifs with h
    · omega
    · have h2 : 2 ≤ ℓ := by omega
      have hc := Nat.clog_of_two_le (b := 2) (by norm_num) h2
      have e : (ℓ + 2 - 1) / 2 = (ℓ + 1) / 2 := by omega
      rw [e] at hc
      have h1 := ih ((ℓ + 1) / 2) (by omega)
      have h3 := ih (ℓ - (ℓ + 1) / 2) (by omega)
      have hm := Nat.clog_mono_right 2 (show ℓ - (ℓ + 1) / 2 ≤ (ℓ + 1) / 2 by omega)
      have hmax : max (pathFrames ((ℓ + 1) / 2)) (pathFrames (ℓ - (ℓ + 1) / 2)) ≤
          Nat.clog 2 ((ℓ + 1) / 2) + 1 := max_le h1 (h3.trans (by omega))
      omega

end GenLimit.SpaceEfficientGeneration.Proofs
