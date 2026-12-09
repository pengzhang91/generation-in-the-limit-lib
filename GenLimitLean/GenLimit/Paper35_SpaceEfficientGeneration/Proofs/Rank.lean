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

/-- A chain of `ℓ` steps from `C` to `D` through `S`. -/
def PathIn (r : β → β → Prop) (S : List β) (C D : β) (ℓ : ℕ) : Prop :=
  ∃ l : List β, l.length + 1 = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (C :: (l ++ [D]))

theorem pathIn_one (r : β → β → Prop) (S : List β) (C D : β) : PathIn r S C D 1 ↔ r C D := by
  constructor
  · rintro ⟨l, hl, -, hc⟩
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact List.isChain_pair.mp hc
  · intro h
    exact ⟨[], rfl, by simp, List.isChain_pair.mpr h⟩

/-- Splitting a chain at its `a`-th step. -/
theorem pathIn_add (r : β → β → Prop) (S : List β) (C D : β) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) : PathIn r S C D (a + b) ↔ ∃ B ∈ S, PathIn r S C B a ∧ PathIn r S B D b := by
  have hc' : ∀ (l : List β) {B : β} {m n : List β}, l = m ++ B :: n →
      List.IsChain r (C :: (l ++ [D])) → List.IsChain r ((C :: m) ++ B :: (n ++ [D])) := by
    intro l B m n h hc
    rw [h] at hc
    simpa using hc
  constructor
  · rintro ⟨l, hl, hS, hc⟩
    have hlt : a - 1 < l.length := by omega
    have hsplit : l = l.take (a - 1) ++ l[a - 1] :: l.drop a := by
      have h1 := List.drop_eq_getElem_cons hlt
      rw [show a - 1 + 1 = a by omega] at h1
      rw [← h1, List.take_append_drop]
    refine ⟨l[a - 1], hS _ (List.getElem_mem hlt), ⟨l.take (a - 1), ?_, ?_, ?_⟩,
      ⟨l.drop a, ?_, ?_, ?_⟩⟩
    · simp only [List.length_take]; omega
    · intro x hx; exact hS x (List.mem_of_mem_take hx)
    · exact ((List.isChain_split (l₁ := C :: l.take (a - 1)) (c := l[a - 1])
        (l₂ := l.drop a ++ [D])).mp (hc' l hsplit hc)).1
    · simp only [List.length_drop]; omega
    · intro x hx; exact hS x (List.mem_of_mem_drop hx)
    · exact ((List.isChain_split (l₁ := C :: l.take (a - 1)) (c := l[a - 1])
        (l₂ := l.drop a ++ [D])).mp (hc' l hsplit hc)).2
  · rintro ⟨B, hB, ⟨l₁, hl₁, hS₁, hc₁⟩, ⟨l₂, hl₂, hS₂, hc₂⟩⟩
    refine ⟨l₁ ++ B :: l₂, by simp; omega, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hS₁ x hx
      · exact hB
      · exact hS₂ x hx
    · have := (List.isChain_split (l₁ := C :: l₁) (c := B) (l₂ := l₂ ++ [D])).mpr
        ⟨by simpa using hc₁, hc₂⟩
      simpa using this

/-- Correctness of `pathCheck`, by strong induction on the number of steps. -/
theorem pathCheck_iff (r : β → β → Prop) [DecidableRel r] (S : List β) :
    ∀ ℓ, 1 ≤ ℓ → ∀ C D : β, (pathCheck r S C D ℓ = true ↔ PathIn r S C D ℓ) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ C D
    rw [pathCheck]
    rw [dif_neg (by omega)]
    by_cases h1 : ℓ = 1
    · subst h1
      rw [dif_pos rfl, pathIn_one, decide_eq_true_iff]
    · rw [dif_neg h1]
      have ha : 1 ≤ (ℓ + 1) / 2 := by omega
      have hb : 1 ≤ ℓ - (ℓ + 1) / 2 := by omega
      have hsum : ℓ = (ℓ + 1) / 2 + (ℓ - (ℓ + 1) / 2) := by omega
      conv_rhs => rw [hsum]
      rw [pathIn_add r S C D ha hb, List.any_eq_true]
      constructor
      · rintro ⟨B, hB, h⟩
        rw [Bool.and_eq_true] at h
        exact ⟨B, hB, (ih _ (by omega) ha C B).mp h.1, (ih _ (by omega) hb B D).mp h.2⟩
      · rintro ⟨B, hB, h₁, h₂⟩
        exact ⟨B, hB, by
          rw [Bool.and_eq_true]
          exact ⟨(ih _ (by omega) ha C B).mpr h₁, (ih _ (by omega) hb B D).mpr h₂⟩⟩

/-- R4. Proposition 6, correctness of `path`. -/
theorem proposition_6_path (r : β → β → Prop) [DecidableRel r] (S : List β) (C D : β)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    pathCheck r S C D ℓ = true ↔
      ∃ l : List β, l.length + 1 = ℓ ∧ (∀ x ∈ l, x ∈ S) ∧ List.IsChain r (C :: (l ++ [D])) := by
  exact pathCheck_iff r S ℓ hℓ C D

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
