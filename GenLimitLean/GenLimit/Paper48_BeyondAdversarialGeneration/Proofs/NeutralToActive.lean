import GenLimit.Paper48_BeyondAdversarialGeneration.Results.Supporting
import GenLimit.Paper48_BeyondAdversarialGeneration.Proofs.Dedup

/-!
# Beyond adversarial generation: Theorem 3.4 (neutral ⇒ active `1`-generation without repetition)

Work in rank space `ord : α ↪ ℕ`. Bounding the outputs of a neutral generator
on all increasing inputs of rank at most `n` gives cut points
`0 = a 0 < a 1 < ⋯` such that every target has a string of rank in
`(a j, a (j + 1)]` for all large `j` (equation (5)). Each interval is labelled
by a pair of codes, every pair labelling infinitely many intervals. On odd
rounds the active adversary presents a string from a far interval whose label
codes the two strings it wants generated next; on even rounds it presents the
least unseen string of the target.
-/

namespace GenLimit.BeyondAdversarialGeneration.Proofs

open GenLimit.BeyondAdversarialGeneration GenLimit.BeyondAdversarialGeneration.Results

universe u

variable {α : Type u}

/-! ### Ranks and the bound `F` -/

open Classical in
/-- The string of rank `k`, or `d` if there is none. -/
noncomputable def decodeRank (ord : GlobalOrder α) (d : α) (k : ℕ) : α :=
  if h : ∃ y, ord y = k then h.choose else d

theorem decodeRank_ord (ord : GlobalOrder α) (d y : α) : decodeRank ord d (ord y) = y := by
  have h : ∃ y', ord y' = ord y := ⟨y, rfl⟩
  simp only [decodeRank, dif_pos h]
  exact ord.injective h.choose_spec

open Classical in
/-- The elements of `A` that are at most `n`, in increasing order. -/
noncomputable def rankList (n : ℕ) (A : Finset ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun k => decide (k ∈ A)

/-- The generator's input listing the strings with ranks in `A`. -/
noncomputable def rankInput (ord : GlobalOrder α) (d : α) (n : ℕ) (A : Finset ℕ) : List α :=
  (rankList n A).map (decodeRank ord d)

/-- The paper's `F (n)`: above `n` and above every output on increasing
inputs of ranks at most `n`. -/
noncomputable def rankBound (ord : GlobalOrder α) (G : Generic.Generator α) (d : α) (n : ℕ) : ℕ :=
  max (n + 1) ((Finset.range (n + 1)).powerset.sup fun A =>
    ord (G (rankInput ord d n A).length (rankInput ord d n A).get))

theorem lt_rankBound (ord : GlobalOrder α) (G : Generic.Generator α) (d : α) (n : ℕ) :
    n < rankBound ord G d n :=
  lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)

theorem le_rankBound (ord : GlobalOrder α) (G : Generic.Generator α) (d : α) {n : ℕ}
    {A : Finset ℕ} (hA : A ⊆ Finset.range (n + 1)) :
    ord (G (rankInput ord d n A).length (rankInput ord d n A).get) ≤ rankBound ord G d n :=
  le_trans (Finset.le_sup (f := fun A => ord (G (rankInput ord d n A).length
    (rankInput ord d n A).get)) (Finset.mem_powerset.mpr hA)) (le_max_right _ _)

theorem rankList_eq {f : ℕ → ℕ} (hf : StrictMono f) {n m : ℕ} (hle : ∀ s < m, f s ≤ n) :
    rankList n ((Finset.range m).image f) = (List.range m).map f := by
  classical
  have hs1 : List.Sorted (· < ·) (rankList n ((Finset.range m).image f)) :=
    (List.pairwise_lt_range).filter _
  have hs2 : List.Sorted (· < ·) ((List.range m).map f) := by
    rw [List.Sorted, List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun h => hf h
  apply List.eq_of_perm_of_sorted _ (hs1.imp le_of_lt) (hs2.imp le_of_lt)
  rw [List.perm_ext_iff_of_nodup hs1.nodup hs2.nodup]
  intro k
  simp only [rankList, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_image,
    Finset.mem_range, List.mem_map]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by have := hle s hs; omega, s, hs, rfl⟩

/-- Equation (5): on the ordered enumeration, the outputs land in `(n, F n]`. -/
theorem eq5 (ord : GlobalOrder α) {G : Generic.Generator α} (d : α) {L : Generic.Language α}
    {x : Generic.Stream α} (hx : IsOrderedEnumeration ord x L) {T : ℕ}
    (hT : ∀ t, T ≤ t → CorrectIn .R G L x t) {n : ℕ} (hn : ord (x T) ≤ n) :
    ∃ y ∈ L, n < ord y ∧ ord y ≤ rankBound ord G d n := by
  classical
  have hmono : StrictMono fun s => ord (x s) := hx.2
  have hex : ∃ s, n < ord (x s) := ⟨n + 1, by have := hmono.id_le (n + 1); simp at this; omega⟩
  set m := Nat.find hex with hmdef
  have hlt : ∀ s < m, ord (x s) ≤ n := fun s hs => by
    have := Nat.find_min hex hs
    omega
  have hTm : T ≤ m := by
    by_contra h
    have h1 : n < ord (x m) := Nat.find_spec hex
    have h2 : ord (x m) ≤ ord (x T) := hmono.monotone (by omega)
    omega
  have hA : (Finset.range m).image (fun s => ord (x s)) ⊆ Finset.range (n + 1) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨s, hs, rfl⟩ := hk
    have := hlt s hs
    omega
  have hinput : rankInput ord d n ((Finset.range m).image fun s => ord (x s)) =
      (List.range m).map x := by
    rw [rankInput, rankList_eq hmono hlt, List.map_map]
    exact List.map_congr_left fun s _ => decodeRank_ord ord d (x s)
  have hle := le_rankBound ord G d hA
  rw [apply_map_range G x m _ hinput] at hle
  obtain ⟨hL, hns⟩ := hT m hTm
  refine ⟨_, hL, ?_, hle⟩
  rw [← hx.1.2] at hL
  obtain ⟨s, hs⟩ := hL
  have hms : m ≤ s := by
    by_contra h
    exact hns (Generic.mem_sample_iff.mpr ⟨s, by omega, hs⟩)
  rw [← hs]
  exact lt_of_lt_of_le (Nat.find_spec hex) (hmono.monotone hms)

/-- NA1: equation (5) of Theorem 3.4 turned into cut points: a neutral
generator with repetition yields a strictly increasing sequence `a` such that
every target has a string of rank in `(a j, a (j + 1)]` for all large `j`. -/
theorem neutral_cutPoints (ord : GlobalOrder α) {C : Generic.LanguageClass α}
    (hU : Generic.UUS C) {G : Generic.Generator α} (hG : NeutrallyGenerates .R ord G C) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ L ∈ C, ∃ J, ∀ j, J ≤ j →
      ∃ y ∈ L, a j < ord y ∧ ord y ≤ a (j + 1) := by
  let d : α := G 0 Fin.elim0
  let a : ℕ → ℕ := fun j => (rankBound ord G d)^[j] 0
  have ha : ∀ j, a (j + 1) = rankBound ord G d (a j) := fun j =>
    Function.iterate_succ_apply' _ _ _
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun j => by
    rw [ha]
    exact lt_rankBound ord G d _
  refine ⟨a, hmono, fun L hL => ?_⟩
  obtain ⟨x, hx, -⟩ := orderedEnumeration_existsUnique ord (hU L hL)
  obtain ⟨T, hT⟩ := hG L hL x hx
  refine ⟨ord (x T), fun j hj => ?_⟩
  rw [ha]
  exact eq5 ord d hx hT (le_trans hj (hmono.id_le j))

/-- NA2: Theorem 3.4 (statement of `Results.theorem_3_4`). -/
theorem theorem_3_4_proof (ord : GlobalOrder α) (C : Generic.LanguageClass α)
    (hU : Generic.UUS C) (h : NeutrallyGeneratable .R ord C) : ActivelyKGeneratable .NR 1 C := by
  sorry

end GenLimit.BeyondAdversarialGeneration.Proofs
