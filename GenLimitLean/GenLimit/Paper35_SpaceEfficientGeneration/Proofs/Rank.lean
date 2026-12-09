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

theorem foldr_max_ge {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_mem (L : List ℕ) : L.foldr max 0 = 0 ∨ L.foldr max 0 ∈ L := by
  induction L with
  | nil => left; rfl
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases le_total a (L.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases ih with h' | h'
      · left; exact h'
      · right; exact List.mem_cons_of_mem a h'
    · rw [max_eq_left h]
      right
      exact List.mem_cons.mpr (Or.inl rfl)

/-- R5. Proposition 6, correctness of `computeRank`. -/
theorem proposition_6_computeRank [DecidableEq β] (r : β → β → Prop) [DecidableRel r]
    [IsStrictOrder β r] (S : List β) (hS : S.Nodup) {D : β} (hD : D ∈ S) :
    computeRank r S D = rank r S.toFinset D := by
  classical
  let F := (List.range S.length).filter (fun ℓ => S.any fun B => pathCheck r S B D ℓ)
  let Rset := {ℓ | ∃ l : List β, l.length = ℓ ∧ (∀ x ∈ l, x ∈ S.toFinset) ∧
    List.IsChain r (l ++ [D])}
  show F.foldr max 0 = sSup Rset
  have hmemF : ∀ ℓ, ℓ ∈ F ↔ ℓ < S.length ∧ ∃ B ∈ S, pathCheck r S B D ℓ = true := by
    intro ℓ
    simp only [F, List.mem_filter, List.mem_range, List.any_eq_true]
  have hlen : ∀ l : List β, (∀ x ∈ l, x ∈ S.toFinset) → List.IsChain r (l ++ [D]) →
      l.length < S.length := by
    intro l hS' hc
    have hp := List.isChain_iff_pairwise.mp hc
    have hnd : (l ++ [D]).Nodup := by
      refine hp.imp ?_
      intro x y h e
      subst e
      exact irrefl x h
    have hsub : (l ++ [D]).toFinset ⊆ S.toFinset := by
      intro x hx
      rcases List.mem_append.mp (List.mem_toFinset.mp hx) with h | h
      · exact hS' x h
      · rw [List.mem_singleton.mp h]; exact List.mem_toFinset.mpr hD
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hS] at this
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hiff : ∀ ℓ, 1 ≤ ℓ → (ℓ ∈ Rset ↔ ∃ B ∈ S, pathCheck r S B D ℓ = true) := by
    intro ℓ hℓ
    constructor
    · rintro ⟨l', hl', hS', hc'⟩
      cases l' with
      | nil =>
        simp only [List.length_nil] at hl'
        omega
      | cons B l =>
        refine ⟨B, List.mem_toFinset.mp (hS' B (List.mem_cons.mpr (Or.inl rfl))),
          (pathCheck_iff r S ℓ hℓ B D).mpr ⟨l, ?_, fun x hx =>
            List.mem_toFinset.mp (hS' x (List.mem_cons_of_mem B hx)), hc'⟩⟩
        simp only [List.length_cons] at hl'
        omega
    · rintro ⟨B, hB, h⟩
      obtain ⟨l, hl, hS', hc⟩ := (pathCheck_iff r S ℓ hℓ B D).mp h
      refine ⟨B :: l, by simp only [List.length_cons]; omega, ?_, hc⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_toFinset.mpr hB
      · exact List.mem_toFinset.mpr (hS' x hx)
  have hbdd : BddAbove Rset := rank_set_bddAbove r S.toFinset D
  have h0 : 0 ∈ Rset := ⟨[], rfl, by simp, by simp⟩
  have hzero : ∀ B, pathCheck r S B D 0 = false := by
    intro B
    rw [pathCheck]
    simp
  apply le_antisymm
  · rcases foldr_max_mem F with h | h
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨-, B, hB, hp⟩ := (hmemF _).mp h
      have hpos : 1 ≤ F.foldr max 0 := by
        by_contra hc
        push_neg at hc
        have h00 : F.foldr max 0 = 0 := by omega
        rw [h00, hzero] at hp
        cases hp
      exact le_csSup hbdd ((hiff _ hpos).mpr ⟨B, hB, hp⟩)
  · apply csSup_le ⟨0, h0⟩
    intro ℓ hℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
    · exact Nat.zero_le _
    · apply foldr_max_ge
      rw [hmemF]
      obtain ⟨l, hl, hS', hc⟩ := hℓ
      exact ⟨hl ▸ hlen l hS' hc, (hiff ℓ hpos).mp ⟨l, hl, hS', hc⟩⟩

/-- R6. Proposition 6, correctness of `rankIteration`. -/
theorem proposition_6_rankListing (r : β → β → Prop) [DecidableRel r] [IsStrictOrder β r]
    (S : List β) (hS : S.Nodup) :
    (rankListing r S).Perm S ∧
      ∀ i j : Fin (rankListing r S).length,
        r ((rankListing r S).get i) ((rankListing r S).get j) → i < j := by
  classical
  have hmem : ∀ x, x ∈ rankListing r S ↔ x ∈ S ∧ computeRank r S x < S.length := by
    intro x
    simp only [rankListing, List.mem_flatMap, List.mem_range, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨ρ, hρ, hx, he⟩
      exact ⟨hx, he ▸ hρ⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨_, hlt, hx, rfl⟩
  have hlt : ∀ x ∈ S, computeRank r S x < S.length := by
    intro x hx
    rcases foldr_max_mem ((List.range S.length).filter fun ℓ =>
        S.any fun B => pathCheck r S B x ℓ) with h | h
    · unfold computeRank
      rw [h]
      exact List.length_pos_of_mem hx
    · unfold computeRank
      exact List.mem_range.mp (List.mem_filter.mp h).1
  have hmem' : ∀ x, x ∈ rankListing r S ↔ x ∈ S := fun x => by
    rw [hmem]
    exact ⟨fun h => h.1, fun h => ⟨h, hlt x h⟩⟩
  have hnd : (rankListing r S).Nodup := by
    rw [rankListing, List.nodup_flatMap]
    refine ⟨fun ρ _ => hS.filter _, ?_⟩
    refine List.nodup_range.imp ?_
    intro a b hab x hxa hxb
    simp only [List.mem_filter, decide_eq_true_eq] at hxa hxb
    exact hab (hxa.2.symm.trans hxb.2)
  refine ⟨(List.perm_ext_iff_of_nodup hnd hS).mpr hmem', ?_⟩
  have hsorted : List.Pairwise (fun a b => computeRank r S a ≤ computeRank r S b)
      (rankListing r S) := by
    rw [rankListing, List.pairwise_flatMap]
    refine ⟨fun ρ _ => ?_, ?_⟩
    · refine (hS.filter _).imp_of_mem ?_
      intro a b ha hb _
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      rw [ha.2, hb.2]
    · refine List.pairwise_lt_range.imp ?_
      intro a b hab x hx y hy
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      rw [hx.2, hy.2]
      exact hab.le
  intro i j hij
  by_contra hji
  push_neg at hji
  have hi : (rankListing r S).get i ∈ S := (hmem' _).mp (List.get_mem _ _)
  have hj : (rankListing r S).get j ∈ S := (hmem' _).mp (List.get_mem _ _)
  have h5 := observation_5 r S.toFinset (List.mem_toFinset.mpr hi) hij
  rw [← proposition_6_computeRank r S hS hi, ← proposition_6_computeRank r S hS hj] at h5
  rcases lt_or_eq_of_le hji with hlt' | heq
  · have := (List.pairwise_iff_get.mp hsorted) j i hlt'
    omega
  · subst heq
    omega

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
