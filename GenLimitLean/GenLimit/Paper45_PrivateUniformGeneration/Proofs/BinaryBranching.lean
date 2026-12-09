import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Trees
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.PrivacyTools
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.LogStar

/-!
# Binary branching (Lemmas 6.6, 6.7, 6.10 and the pruning step of Corollary 6.8)

Wang and Ye (arXiv:2611.00797v1), Section 6.2, pp. 23–25.

* `nodeWithin_of_krank_le` is Lemma 6.6: restricting the top `s + 1` levels
  of a tree to `H` would give a tree rooted at `H` of depth `s + 1`.
* `krank_le_two_pow` is Lemma 6.7, by the paper's induction on `ρ₂(K)`.
* `IsNBTree.prune` keeps at most `h` children per node when `C∞∩` has the
  Helly property at `h` (proof of Corollary 6.8).
* `symbolLabels` regroups a binary tree of depth `4s + 1` into a `16`-ary
  tree of depth `s + 1`, and `interior_mechanism_of_binary_tree` is the
  reduction of Lemma 6.10 to private interior point.
-/

namespace GenLimit.PrivateUniformGeneration

open MeasureTheory GenLimit.Generic

universe u

variable {X : Type u}

/-- If no node within `s` edges of the root meets `H` finitely, intersecting
labels with `H` gives a tree of depth `s + 1` rooted at `T.label ∩ H`. -/
theorem interTree_exists {C : Set (Set X)} {k : ℕ∞} {H : Set X} (hH : H ∈ infClosure C) :
    ∀ (s d : ℕ) (T : LTree X), IsNBTree C k d T → s + 1 ≤ d →
      ¬ NodeWithin (fun L => (L ∩ H).Finite) s T →
      ∃ T' : LTree X, T'.label = T.label ∩ H ∧ IsNBTree C k (s + 1) T' := by
  have hmem : ∀ L ∈ infClosure C, (L ∩ H).Infinite → L ∩ H ∈ infClosure C := by
    intro L hL hinf
    rw [← Set.sInter_pair]
    refine sInter_mem_infClosure' ?_ ⟨_, Set.mem_insert _ _⟩ (by rwa [Set.sInter_pair])
    intro L' hL'
    rcases hL' with rfl | rfl
    · exact hL
    · exact hH
  intro s
  induction s with
  | zero =>
    intro d T hT _ hN
    exact ⟨LTree.leaf (T.label ∩ H), rfl, isNBTree_leaf (hmem _ hT.label_mem hN)⟩
  | succ s ih =>
    intro d T hT hd hN
    simp only [NodeWithin, not_or, not_exists] at hN
    obtain ⟨hinf, hch⟩ := hN
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    obtain ⟨hl, hne, hk', hsub, hfin, hchT⟩ := hT
    choose T' hT'l hT' using fun i => ih (d' + 1) (T.child i) (hchT i) (by omega) (hch i)
    refine ⟨LTree.mk (T.label ∩ H) T.Idx T', rfl, hmem _ hl hinf, hne, hk', fun i => ?_, ?_,
      hT'⟩
    · change (T' i).label ⊆ T.label ∩ H
      rw [hT'l]
      exact Set.inter_subset_inter_left _ (hsub i)
    · change (⋂ i, (T' i).label).Finite
      simp only [hT'l]
      exact hfin.subset (Set.iInter_mono fun i => Set.inter_subset_left)

/-- BB1 (Lemma 6.6). -/
theorem nodeWithin_of_krank_le {C : Set (Set X)} {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    {H K : Set X} (hH : H ∈ infClosure C) (hK : K ∈ infClosure C) (hHK : H ⊆ K)
    (hrank : krank C k H ≤ s) {d : ℕ} (hd : s + 1 ≤ d) {T : LTree X}
    (hT : IsNBTree C k d T) (hroot : T.label = K) :
    NodeWithin (fun L => (L ∩ H).Finite) s T := by
  by_contra hN
  obtain ⟨T', hT'l, hT'⟩ := interTree_exists hH s d T hT hd hN
  rw [hroot, Set.inter_eq_right.2 hHK] at hT'l
  have h1 := le_krank_of_isNBTree hT'
  rw [hT'l] at h1
  have h2 := h1.trans hrank
  have : s + 1 ≤ s := by exact_mod_cast h2
  omega

/-- BB2 (Lemma 6.7, the induction): for `q ≥ 1`, `ρ₂(K) ≤ q` implies
`ρ_k(K) ≤ 2^q - 1`. -/
theorem krank_le_two_pow {C : Set (Set X)} {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : 1 ≤ q)
    {K : Set X} (hK : K ∈ infClosure C) (h2 : krank C 2 K ≤ q) :
    krank C k K ≤ ((2 ^ q - 1 : ℕ) : ℕ∞) := by
  sorry

/-- BB3 (proof of Corollary 6.8). With the Helly property at `h ≥ 1` on
`C∞∩`, every nested branching tree can be pruned to an `h`-ary one with the
same root label and depth. -/
theorem IsNBTree.prune {C : Set (Set X)} {h : ℕ} (h1 : 1 ≤ h)
    (hH : HellyAtMost (infClosure C) h) {k : ℕ∞} {d : ℕ} {T : LTree X}
    (hT : IsNBTree C k d T) : ∃ T' : LTree X, T'.label = T.label ∧ IsNBTree C h d T' := by
  induction d generalizing T with
  | zero => exact hT.elim
  | succ d ih =>
    rcases d with _ | d
    · exact ⟨T, rfl, hT⟩
    · obtain ⟨hl, ⟨i0⟩, -, hsub, hfin, hch⟩ := hT
      obtain ⟨G, hGF, hGne, hGc, hGfin⟩ := hH (Set.range fun i => (T.child i).label)
        (Set.range_subset_iff.2 fun i => (hch i).label_mem) ⟨_, Set.mem_range_self i0⟩
        (by rwa [Set.sInter_range])
      have hpick : ∀ L : G, ∃ i, (T.child i).label = L := fun L => hGF L.2
      choose idx hidx using hpick
      have hpr : ∀ L : G, ∃ T' : LTree X,
          T'.label = (T.child (idx L)).label ∧ IsNBTree C h (d + 1) T' :=
        fun L => ih (hch (idx L))
      choose T' hT'l hT' using hpr
      refine ⟨LTree.mk T.label G T', rfl, hl, ?_, ?_, fun L => ?_, ?_, hT'⟩
      · obtain ⟨L, hL⟩ := hGne
        exact ⟨⟨L, hL⟩⟩
      · change ENat.card G ≤ h
        rw [ENat.card_coe_set_eq]
        exact hGc
      · change (T' L).label ⊆ T.label
        rw [hT'l]
        exact hsub _
      · change (⋂ L : G, (T' L).label).Finite
        have : (⋂ L : G, (T' L).label) = ⋂₀ G := by
          rw [Set.sInter_eq_iInter]
          exact Set.iInter_congr fun L => by rw [hT'l, hidx]
        rw [this]
        exact hGfin

/-- BB4 (proof of Lemma 6.10, first paragraph). A binary nested branching tree
of depth `4s + 1` gives labels `K_y`, `y ∈ B^{≤ s}` with `B = {0,1}^4` (coded
as `Fin 16`), all in `C∞∩`, nested along prefixes, with siblings of finite
intersection. -/
theorem exists_symbolLabels {C : Set (Set X)} {s : ℕ} {T : LTree X}
    (hT : IsNBTree C 2 (4 * s + 1) T) :
    ∃ K : List (Fin 16) → Set X, K [] = T.label ∧
      (∀ y : List (Fin 16), y.length ≤ s → K y ∈ infClosure C) ∧
      (∀ (y : List (Fin 16)) (a : Fin 16), y.length < s → K (y ++ [a]) ⊆ K y) ∧
      (∀ (y : List (Fin 16)) (a a' : Fin 16), y.length < s → a ≠ a' →
        (K (y ++ [a]) ∩ K (y ++ [a'])).Finite) := by
  sorry

/-- BB5 (Lemma 6.10, the reduction). From an `(ε, δ)`-private uniform
generator with `n ≥ 2`, `0 ≤ ε ≤ 1`, `0 ≤ δ ≤ 1/(12n)` and a binary tree of
depth `4s + 1`, `s ≥ 2`, build an `(ε, δ)`-private interior-point mechanism
on `[s]^{n-1}` with accuracy at least `2/3` on every input. -/
theorem interior_mechanism_of_binary_tree [Countable X] {C : LanguageClass X} {n : ℕ}
    (hn : 2 ≤ n) {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / (12 * (n : ℝ))) {A : SetMechanism X n} (hp : IsPrivate ε δ A)
    (hA : IsUniformGenerator C n A) {s : ℕ} (hs : 2 ≤ s) {T : LTree X}
    (hT : IsNBTree C 2 (4 * s + 1) T) :
    ∃ M : FinMechanism (n - 1) s, M.IsPrivate ε δ ∧ ∀ y, 2 / 3 ≤ interiorProb M y := by
  sorry

end GenLimit.PrivateUniformGeneration
