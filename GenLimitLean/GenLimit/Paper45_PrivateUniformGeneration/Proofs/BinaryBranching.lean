import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Trees
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.PrivacyTools
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.LogStar
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.HellyObstruction
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Finite.List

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
open scoped ENNReal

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

/-- A node satisfying `P` within `s` edges of the root of a tree of depth
`d + s` roots a subtree of depth `d`. -/
theorem exists_subtree_of_nodeWithin {C : Set (Set X)} {k : ℕ∞} {P : Set X → Prop} :
    ∀ (s d : ℕ) (T : LTree X), IsNBTree C k (d + s) T → NodeWithin P s T → 1 ≤ d →
      ∃ T' : LTree X, P T'.label ∧ T'.label ⊆ T.label ∧ IsNBTree C k d T' := by
  intro s
  induction s with
  | zero => intro d T hT hP _; exact ⟨T, hP, subset_rfl, hT⟩
  | succ s ih =>
    intro d T hT hP hd
    rcases hP with hP | ⟨i, hP⟩
    · obtain ⟨T', hT'l, hT'⟩ := hT.truncate hd (by omega)
      exact ⟨T', hT'l ▸ hP, hT'l.le, hT'⟩
    · obtain ⟨d', hd'⟩ : ∃ d', d + (s + 1) = d' + 2 := ⟨d + s - 1, by omega⟩
      rw [hd'] at hT
      obtain ⟨-, -, -, hsub, -, hch⟩ := hT
      obtain ⟨T', hP', hsub', hT'⟩ := ih d (T.child i)
        (by rw [show d + s = d' + 1 by omega]; exact hch i) hP hd
      exact ⟨T', hP', hsub'.trans (hsub i), hT'⟩

/-- Two binary trees of depth `q + 1` with nested roots `B, Q ⊆ K` and
`B ∩ Q` finite glue under `K` into a binary tree of depth `q + 2`. -/
theorem two_le_krank_glue {C : Set (Set X)} {K B Q : Set X} (hK : K ∈ infClosure C)
    (hB : B ⊆ K) (hQ : Q ⊆ K) (hfin : (B ∩ Q).Finite) {q : ℕ}
    (hrB : ((q + 1 : ℕ) : ℕ∞) ≤ krank C 2 B) (hrQ : ((q + 1 : ℕ) : ℕ∞) ≤ krank C 2 Q) :
    ((q + 2 : ℕ) : ℕ∞) ≤ krank C 2 K := by
  obtain ⟨T1, hT1l, hT1⟩ := exists_isNBTree_of_le_krank (by omega) hrB
  obtain ⟨T2, hT2l, hT2⟩ := exists_isNBTree_of_le_krank (by omega) hrQ
  let T : LTree X := LTree.mk K (ULift.{u} Bool) fun b => if b.down then T1 else T2
  have hT : IsNBTree C 2 (q + 2) T := by
    refine ⟨hK, ⟨⟨true⟩⟩, show ENat.card (ULift.{u} Bool) ≤ 2 by simp, fun b => ?_, ?_, fun b => ?_⟩
    · change (if b.down then T1 else T2).label ⊆ K
      split_ifs
      · rw [hT1l]; exact hB
      · rw [hT2l]; exact hQ
    · refine hfin.subset fun x hx => ?_
      rw [Set.mem_iInter] at hx
      have h1 := hx ⟨true⟩
      have h2 := hx ⟨false⟩
      change x ∈ (if true then T1 else T2).label at h1
      change x ∈ (if false then T1 else T2).label at h2
      simp only [if_true, Bool.false_eq_true, if_false, hT1l, hT2l] at h1 h2
      exact ⟨h1, h2⟩
    · change IsNBTree C 2 (q + 1) (if b.down then T1 else T2)
      split_ifs
      · exact hT1
      · exact hT2
  exact le_krank_of_isNBTree hT

/-- Lemma 6.7 for every `q ≥ 0` (the case `q = 0` is vacuous). The descent
over the children runs over a finset of indices, so the paper's minimal
family is not needed: when the partial intersection `Q` is finite, the next
child label takes the role of `B`. -/
theorem krank_le_two_pow_aux {C : Set (Set X)} {k : ℕ} (q : ℕ) :
    ∀ K ∈ infClosure C, krank C 2 K ≤ q → krank C k K ≤ ((2 ^ q - 1 : ℕ) : ℕ∞) := by
  classical
  induction q with
  | zero =>
    intro K hK h
    have := (one_le_krank (k := 2) hK).trans h
    norm_num at this
  | succ q ih =>
    intro K hK h2
    set s := 2 ^ q - 1 with hs
    have hpow : 2 ^ (q + 1) - 1 = 2 * s + 1 := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [hpow]
    -- IH, contrapositive form
    have hlift : ∀ B ∈ infClosure C, ((s + 1 : ℕ) : ℕ∞) ≤ krank C k B →
        ((q + 1 : ℕ) : ℕ∞) ≤ krank C 2 B := by
      intro B hB hBk
      by_contra hlt
      rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_coe_add_one_iff] at hlt
      have := (hBk.trans (ih B hB hlt))
      have : s + 1 ≤ s := by exact_mod_cast this
      omega
    -- the binary rank of `K` forbids gluing
    have hglue : ∀ B Q, B ∈ infClosure C → Q ∈ infClosure C → B ⊆ K → Q ⊆ K →
        (B ∩ Q).Finite → ((q + 1 : ℕ) : ℕ∞) ≤ krank C 2 B → krank C k Q ≤ s := by
      intro B Q hB hQ hBK hQK hfin hrB
      rw [hs]
      refine ih Q hQ ?_
      by_contra hlt
      rw [not_le, ← ENat.add_one_le_iff (ENat.coe_ne_top _)] at hlt
      have := (two_le_krank_glue hK hBK hQK hfin hrB (by exact_mod_cast hlt)).trans h2
      have : q + 2 ≤ q + 1 := by exact_mod_cast this
      omega
    by_contra hcon
    rw [not_le, ← ENat.add_one_le_iff (ENat.coe_ne_top _)] at hcon
    obtain ⟨T, hTl, hT⟩ := exists_isNBTree_of_le_krank (d := 2 * s + 2) (by omega)
      (by exact_mod_cast hcon)
    obtain ⟨-, ⟨i0⟩, hcard, hsub, hfinT, hch⟩ := hT
    haveI : Finite T.Idx := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      rw [ENat.card_eq_top_of_infinite] at hcard
      exact ENat.coe_ne_top _ (top_le_iff.1 hcard)
    haveI := Fintype.ofFinite T.Idx
    let A : T.Idx → Set X := fun i => (T.child i).label
    have hAmem : ∀ i, A i ∈ infClosure C := fun i => (hch i).label_mem
    have hAK : ∀ i, A i ⊆ K := fun i => hTl ▸ hsub i
    have hA2 : ∀ i, ((q + 1 : ℕ) : ℕ∞) ≤ krank C 2 (A i) := fun i =>
      hlift _ (hAmem i) ((Nat.cast_le.2 (by omega)).trans (le_krank_of_isNBTree (hch i)))
    -- Lemma 6.6 inside a child
    have hnode : ∀ i H, H ∈ infClosure C → H ⊆ A i → krank C k H ≤ s →
        ∃ B, B ∈ infClosure C ∧ B ⊆ A i ∧ (B ∩ H).Finite ∧
          ((q + 1 : ℕ) : ℕ∞) ≤ krank C 2 B := by
      intro i H hH hHA hHk
      have hN : NodeWithin (fun L => (L ∩ H).Finite) s (T.child i) := by
        by_contra hN
        obtain ⟨T', hT'l, hT'⟩ := interTree_exists hH s (2 * s + 1) (T.child i) (hch i)
          (by omega) hN
        have h1 := le_krank_of_isNBTree hT'
        rw [hT'l, Set.inter_eq_right.2 hHA] at h1
        have : s + 1 ≤ s := by exact_mod_cast h1.trans hHk
        omega
      obtain ⟨T', hP, hsub', hT'⟩ := exists_subtree_of_nodeWithin s (s + 1) (T.child i)
        (by rw [show s + 1 + s = 2 * s + 1 by omega]; exact hch i) hN (by omega)
      exact ⟨T'.label, hT'.label_mem, hsub', hP, hlift _ hT'.label_mem (le_krank_of_isNBTree hT')⟩
    -- the descent along the children (no minimal family needed)
    have hclaim : ∀ F : Finset T.Idx, ∀ B, B ∈ infClosure C → B ⊆ K →
        ((q + 1 : ℕ) : ℕ∞) ≤ krank C 2 B → (B ∩ ⋂ i ∈ F, A i).Finite → False := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro B hB _ _ hfin
        simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ,
          Set.inter_univ] at hfin
        exact infinite_of_mem_infClosure hB hfin
      | insert a F haF ihF =>
        intro B hB hBK hB2 hfin
        set Q := A a ∩ ⋂ i ∈ F, A i with hQ
        have hQe : (⋂ i ∈ insert a F, A i) = Q := by
          rw [hQ, Finset.set_biInter_insert]
        rw [hQe] at hfin
        by_cases hQf : Q.Finite
        · exact ihF (A a) (hAmem a) (hAK a) (hA2 a) hQf
        · have hQmem : Q ∈ infClosure C := by
            have e : Q = ⋂₀ (A '' ↑(insert a F)) := by
              rw [Set.sInter_image, ← hQe]; simp
            rw [e] at hQf ⊢
            exact sInter_mem_infClosure' (by rintro _ ⟨i, -, rfl⟩; exact hAmem i)
              ⟨A a, a, by simp, rfl⟩ hQf
          have hQk := hglue B Q hB hQmem hBK (Set.inter_subset_left.trans (hAK a)) hfin hB2
          obtain ⟨B', hB', hB'A, hB'fin, hB'2⟩ := hnode a Q hQmem Set.inter_subset_left hQk
          refine ihF B' hB' (hB'A.trans (hAK a)) hB'2 ?_
          refine hB'fin.subset fun x hx => ⟨hx.1, hB'A hx.1, hx.2⟩
    refine hclaim Finset.univ (A i0) (hAmem i0) (hAK i0) (hA2 i0) (hfinT.subset ?_)
    intro x hx
    rw [Set.mem_iInter]
    intro i
    have := hx.2
    simp only [Set.mem_iInter] at this
    exact this i (Finset.mem_univ i)

/-- BB2 (Lemma 6.7, the induction): for `q ≥ 1`, `ρ₂(K) ≤ q` implies
`ρ_k(K) ≤ 2^q - 1`. -/
theorem krank_le_two_pow {C : Set (Set X)} {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : 1 ≤ q)
    {K : Set X} (hK : K ∈ infClosure C) (h2 : krank C 2 K ≤ q) :
    krank C k K ≤ ((2 ^ q - 1 : ℕ) : ℕ∞) :=
  krank_le_two_pow_aux q K hK h2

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

open Classical in
/-- Descend a binary tree along a bit word; each bit picks one of two children
whose labels have finite intersection (when such a pair exists). -/
noncomputable def bitWalk : LTree X → List Bool → LTree X
  | T, [] => T
  | T, b :: w =>
    if h : ∃ p : T.Idx × T.Idx, ((T.child p.1).label ∩ (T.child p.2).label).Finite then
      bitWalk (T.child (if b then h.choose.2 else h.choose.1)) w
    else bitWalk T w

/-- Walking along a concatenation. -/
theorem bitWalk_append (w w' : List Bool) (T : LTree X) :
    bitWalk T (w ++ w') = bitWalk (bitWalk T w) w' := by
  induction w generalizing T with
  | nil => rfl
  | cons b w ih =>
    simp only [List.cons_append, bitWalk]
    split_ifs <;> exact ih _

/-- An internal node of a binary tree has two children with finite label
intersection. -/
theorem IsNBTree.exists_finite_pair {C : Set (Set X)} {d : ℕ} {T : LTree X}
    (hT : IsNBTree C 2 (d + 2) T) :
    ∃ p : T.Idx × T.Idx, ((T.child p.1).label ∩ (T.child p.2).label).Finite := by
  obtain ⟨-, ⟨i⟩, hk, -, hfin, hch⟩ := hT
  by_cases hall : ∀ j, j = i
  · exfalso
    apply infinite_of_mem_infClosure (hch i).label_mem
    refine hfin.subset fun x hx => Set.mem_iInter.2 fun j => ?_
    rw [hall j]
    exact hx
  push_neg at hall
  obtain ⟨j, hji⟩ := hall
  have hcover : ∀ k, k = i ∨ k = j := by
    intro k
    by_contra hk'
    push_neg at hk'
    have h3 : ({k, i, j} : Set T.Idx).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by simp [hk'.1, hk'.2]), Set.encard_pair hji.symm]
      rfl
    have := (Set.encard_le_encard (Set.subset_univ ({k, i, j} : Set T.Idx))).trans
      (le_of_eq (Set.encard_univ T.Idx))
    rw [h3] at this
    have := this.trans hk
    norm_num at this
  refine ⟨(i, j), hfin.subset fun x hx => Set.mem_iInter.2 fun k => ?_⟩
  rcases hcover k with rfl | rfl
  · exact hx.1
  · exact hx.2

/-- Walking `|w|` steps down a deep enough binary tree stays inside it. -/
theorem isNBTree_bitWalk {C : Set (Set X)} :
    ∀ (w : List Bool) (d : ℕ) (T : LTree X), IsNBTree C 2 (d + 1 + w.length) T →
      IsNBTree C 2 (d + 1) (bitWalk T w) := by
  intro w
  induction w with
  | nil => intro d T hT; exact hT
  | cons b w ih =>
    intro d T hT
    have e : d + 1 + (b :: w).length = (d + w.length) + 2 := by simp; omega
    rw [e] at hT
    have hp := hT.exists_finite_pair
    simp only [bitWalk, dif_pos hp]
    apply ih
    have := hT.2.2.2.2.2 (if b then hp.choose.2 else hp.choose.1)
    rwa [show d + w.length + 1 = d + 1 + w.length by omega] at this

/-- One step of the walk: nesting and finite sibling intersection. -/
theorem bitWalk_child {C : Set (Set X)} {d : ℕ} {T : LTree X} (hT : IsNBTree C 2 (d + 2) T)
    (b : Bool) :
    (bitWalk T [b]).label ⊆ T.label ∧
      ((bitWalk T [true]).label ∩ (bitWalk T [false]).label).Finite := by
  have hp := hT.exists_finite_pair
  simp only [bitWalk, dif_pos hp]
  refine ⟨hT.2.2.2.1 _, ?_⟩
  simp only [if_true, if_false, Bool.false_eq_true]
  rw [Set.inter_comm]
  exact hp.choose_spec

/-- Nesting along word extensions. -/
theorem ext_nest {α : Type*} {L : List α → Set X} {D : ℕ}
    (hnest : ∀ w b, w.length < D → L (w ++ [b]) ⊆ L w) :
    ∀ (r q : List α), (q ++ r).length ≤ D → L (q ++ r) ⊆ L q := by
  intro r
  induction r with
  | nil => intro q _; simp
  | cons c r ih =>
    intro q hq
    have e : q ++ c :: r = (q ++ [c]) ++ r := by simp
    rw [e] at hq ⊢
    refine (ih _ hq).trans (hnest q c ?_)
    simp at hq ⊢
    omega

/-- Labels of two distinct words of equal length have finite intersection. -/
theorem diverge_finite {L : List Bool → Set X} {D : ℕ}
    (hnest : ∀ w b, w.length < D → L (w ++ [b]) ⊆ L w)
    (hsib : ∀ w, w.length < D → (L (w ++ [true]) ∩ L (w ++ [false])).Finite) :
    ∀ (u v q : List Bool), u.length = v.length → u ≠ v → (q ++ u).length ≤ D →
      (L (q ++ u) ∩ L (q ++ v)).Finite := by
  intro u
  induction u with
  | nil => intro v q hl hne _; exact absurd (List.eq_nil_of_length_eq_zero hl.symm).symm hne
  | cons b u ih =>
    intro v q hl hne hq
    obtain ⟨b', v, rfl⟩ : ∃ b' v', v = b' :: v' := by
      cases v with
      | nil => simp at hl
      | cons b' v' => exact ⟨b', v', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hqb : ∀ c : Bool, ∀ r : List Bool, q ++ c :: r = (q ++ [c]) ++ r := fun c r => by simp
    by_cases hbb : b = b'
    · subst hbb
      have hne' : u ≠ v := fun h => hne (by rw [h])
      rw [hqb b u, hqb b v]
      exact ih v (q ++ [b]) hl hne' (by rw [← hqb]; exact hq)
    · have hlen : (q ++ [b]).length ≤ D := by simp at hq ⊢; omega
      have h1 : L (q ++ b :: u) ⊆ L (q ++ [b]) := by
        rw [hqb]; exact ext_nest hnest u _ (by rw [← hqb]; exact hq)
      have h2 : L (q ++ b' :: v) ⊆ L (q ++ [b']) := by
        rw [hqb]; exact ext_nest hnest v _ (by rw [← hqb]; simp at hq ⊢; omega)
      have hs := hsib q (by simp at hlen; omega)
      refine Set.Finite.subset ?_ (Set.inter_subset_inter h1 h2)
      cases b <;> cases b'
      · exact absurd rfl hbb
      · rw [Set.inter_comm]; exact hs
      · exact hs
      · exact absurd rfl hbb

/-- A symbol of `B = {0,1}^4`, coded as `Fin 16`, written as four bits. -/
def symbolBits (a : Fin 16) : List Bool :=
  [a.val % 2 == 1, a.val / 2 % 2 == 1, a.val / 4 % 2 == 1, a.val / 8 % 2 == 1]

/-- Distinct symbols have distinct bit strings. -/
theorem symbolBits_injective : Function.Injective symbolBits := by
  intro a a' h
  revert a a'
  decide

/-- Length of a coded word. -/
theorem length_flatMap_symbolBits (y : List (Fin 16)) :
    (y.flatMap symbolBits).length = 4 * y.length := by
  induction y with
  | nil => rfl
  | cons a y ih => simp [List.flatMap_cons, ih, symbolBits]; ring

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
  let L : List Bool → Set X := fun w => (bitWalk T w).label
  have hwalk : ∀ w : List Bool, w.length ≤ 4 * s →
      IsNBTree C 2 (4 * s - w.length + 1) (bitWalk T w) := fun w hw =>
    isNBTree_bitWalk w _ T (by rwa [show 4 * s - w.length + 1 + w.length = 4 * s + 1 by omega])
  have hnest : ∀ w b, w.length < 4 * s → L (w ++ [b]) ⊆ L w := by
    intro w b hw
    have h := hwalk w hw.le
    rw [show 4 * s - w.length + 1 = (4 * s - w.length - 1) + 2 by omega] at h
    simp only [L, bitWalk_append]
    exact (bitWalk_child h b).1
  have hsib : ∀ w, w.length < 4 * s → (L (w ++ [true]) ∩ L (w ++ [false])).Finite := by
    intro w hw
    have h := hwalk w hw.le
    rw [show 4 * s - w.length + 1 = (4 * s - w.length - 1) + 2 by omega] at h
    simp only [L, bitWalk_append]
    exact (bitWalk_child h true).2
  refine ⟨fun y => L (y.flatMap symbolBits), rfl, fun y hy => ?_, fun y a hy => ?_,
    fun y a a' hy hne => ?_⟩
  · have hl := length_flatMap_symbolBits y
    exact (hwalk _ (by omega)).label_mem
  · simp only [List.flatMap_append, List.flatMap_singleton]
    refine ext_nest hnest _ _ ?_
    rw [List.length_append, length_flatMap_symbolBits]
    simp [symbolBits]
    omega
  · simp only [List.flatMap_append, List.flatMap_singleton]
    refine diverge_finite hnest hsib _ _ _ (by simp [symbolBits])
      (fun h => hne (symbolBits_injective h)) ?_
    rw [List.length_append, length_flatMap_symbolBits]
    simp [symbolBits]
    omega

/-- Distinct representatives in finitely many infinite sets (Hall's theorem). -/
theorem exists_injective_mem {ι : Type*} [Fintype ι] {K : ι → Set X}
    (hK : ∀ i, (K i).Infinite) : ∃ f : ι → X, Function.Injective f ∧ ∀ i, f i ∈ K i := by
  classical
  choose t ht htc using fun i => (hK i).exists_subset_card_eq (Fintype.card ι)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 (fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc s.card ≤ Fintype.card ι := Finset.card_le_univ s
        _ = (t i).card := (htc i).symm
        _ ≤ (s.biUnion t).card := Finset.card_le_card (Finset.subset_biUnion_of_mem t hi))
  exact ⟨f, hf, fun i => ht i (hft i)⟩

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
  classical
  obtain ⟨K, -, hKmem, hKnest, hKsib⟩ := exists_symbolLabels hT
  let word : ℕ → (Fin s → Fin 16) → List (Fin 16) := fun r Y => (List.ofFn Y).take r
  have hword_len : ∀ r Y, (word r Y).length ≤ s := fun r Y => by simp [word]
  have hKw : ∀ r Y, K (word r Y) ∈ infClosure C := fun r Y => hKmem _ (hword_len r Y)
  have hKanti : ∀ Y r r', r ≤ r' → K (word r' Y) ⊆ K (word r Y) := by
    intro Y r r' hrr'
    have e : word r Y = (word r' Y).take r := by simp [word, List.take_take, min_eq_left hrr']
    rw [e]
    conv_lhs => rw [← List.take_append_drop r (word r' Y)]
    exact ext_nest hKnest _ _ (by rw [List.take_append_drop]; exact hword_len _ _)
  -- points
  obtain ⟨u, hu_inj, hu_mem⟩ := exists_injective_mem (ι := Fin n × (Fin s → Fin 16))
    (K := fun p => K (word s p.2)) (fun p => infinite_of_mem_infClosure (hKw s p.2))
  -- seeds and encodings
  let pred' : Fin n → Fin (n - 1) := fun t => ⟨t.val - 1, by have := t.isLt; omega⟩
  let Yrow : (Fin (n - 1) → Fin s) → (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) →
      Fin (n - 1) → Fin s → Fin 16 :=
    fun x θ i j => if j.val < (x i).val then θ.1 j else θ.2 i j
  let Ysel : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) → (Fin (n - 1) → Fin s) →
      Fin n → Fin s → Fin 16 :=
    fun θ x t => if t.val = 0 then θ.1 else Yrow x θ (pred' t)
  let S : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) → (Fin (n - 1) → Fin s) →
      Fin n → X := fun θ x t => u (t, Ysel θ x t)
  have hSinj : ∀ θ x, Function.Injective (S θ x) := fun θ x t t' h =>
    (Prod.ext_iff.1 (hu_inj h)).1
  have hSnb : ∀ θ, ∀ x x' : Fin (n - 1) → Fin s, Privacy.Neighbors x x' →
      Privacy.Neighbors (S θ x) (S θ x') := by
    rintro θ x x' ⟨j, hj⟩
    have hrow : ∀ i, i ≠ j → Yrow x θ i = Yrow x' θ i := fun i hi => by
      funext j'
      simp only [Yrow, hj i hi]
    refine ⟨⟨j.val + 1, by have := j.isLt; omega⟩, fun t ht => ?_⟩
    simp only [S, Ysel]
    split_ifs with h0
    · rfl
    · have hne : pred' t ≠ j := by
        intro h
        apply ht
        apply Fin.ext
        have := congrArg Fin.val h
        simp only [pred'] at this
        simp only
        omega
      rw [hrow _ hne]
  -- the decoder
  let P : (Fin s → Fin 16) → Set X → ℕ → Prop := fun Y Z j =>
    s ≤ j + 1 ∨ Z ⊆ K (word (s - 1 - j) Y)
  have hPex : ∀ Y Z, ∃ j, P Y Z j := fun Y Z => ⟨s, Or.inl (by omega)⟩
  have hfind_le : ∀ Y Z, Nat.find (hPex Y Z) ≤ s - 1 := fun Y Z =>
    Nat.find_min' _ (Or.inl (by omega))
  let dec : (Fin s → Fin 16) → Set X → Fin s := fun Y Z =>
    ⟨s - 1 - Nat.find (hPex Y Z), by omega⟩
  have hPmeas : ∀ Y j, MeasurableSet {Z : Set X | P Y Z j} := fun Y j =>
    (MeasurableSet.const _).union (measurableSet_setOf_subset _)
  have hdec : ∀ Y, Measurable (dec Y) := by
    intro Y
    apply measurable_to_countable'
    intro i
    have : dec Y ⁻¹' {i} = {Z | P Y Z (s - 1 - i.val)} ∩
        ⋂ j ∈ Finset.range (s - 1 - i.val), {Z | ¬ P Y Z j} := by
      ext Z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_iInter, Finset.mem_range, dec, Fin.ext_iff]
      rw [← Nat.find_eq_iff (hPex Y Z)]
      have := hfind_le Y Z
      have := i.isLt
      omega
    rw [this]
    exact (hPmeas _ _).inter (Finset.measurableSet_biInter _ fun j _ => (hPmeas _ _).compl)
  have hdec_ge : ∀ Y Z (m : ℕ), m < s → Z ⊆ K (word m Y) → m ≤ (dec Y Z).val := by
    intro Y Z m hm hZ
    have := Nat.find_min' (hPex Y Z) (show P Y Z (s - 1 - m) from
      Or.inr (by rwa [show s - 1 - (s - 1 - m) = m by omega]))
    simp only [dec]
    omega
  have hdec_gt : ∀ Y Z (w : ℕ), w < (dec Y Z).val → Z ⊆ K (word (w + 1) Y) := by
    intro Y Z w hw
    simp only [dec] at hw
    rcases Nat.find_spec (hPex Y Z) with h | h
    · omega
    · exact h.trans (hKanti Y _ _ (by omega))
  -- the mixture
  let lawθ : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) → (Fin (n - 1) → Fin s) →
      Measure (Fin s) := fun θ x => (A.law (S θ x)).map (dec θ.1)
  have hprob : ∀ θ x, IsProbabilityMeasure (lawθ θ x) := fun θ x => by
    haveI := A.prob (S θ x)
    exact Measure.isProbabilityMeasure_map (hdec θ.1).aemeasurable
  let card := Fintype.card ((Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16))
  have hcard0 : card ≠ 0 := Fintype.card_ne_zero
  let wt : ℝ≥0∞ := (card : ℝ≥0∞)⁻¹
  have hwt : ∑ _θ : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16), wt = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hcard0) (ENNReal.natCast_ne_top _)
  let M : FinMechanism (n - 1) s := ⟨fun x => ∑ θ, wt • lawθ θ x, fun x => by
    constructor
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun θ _ => by rw [(hprob θ x).measure_univ, mul_one]]
    exact hwt⟩
  refine ⟨M, ?_, ?_⟩
  · exact dp_mixture (law := lawθ) (w := fun _ => wt)
      (fun θ => dp_map (dp_comp hp (S θ) (hSnb θ)) (hdec θ.1)) hwt
  intro x
  have hn1 : 0 < n - 1 := by omega
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ x
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn1⟩⟩)
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ x
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn1⟩⟩)
  set mn := (x i0).val with hmn
  set w := (x i1).val with hwdef
  have hw : w < s := (x i1).isLt
  have hmn_le : ∀ i, mn ≤ (x i).val := fun i => hi0 i (Finset.mem_univ _)
  have hle_w : ∀ i, (x i).val ≤ w := fun i => hi1 i (Finset.mem_univ _)
  let wf : Fin s := ⟨w, hw⟩
  -- words
  have hN2 : ∀ θ i, word (x i).val (Yrow x θ i) = word (x i).val θ.1 := by
    intro θ i
    apply List.ext_getElem (by simp [word])
    intro j h1 h2
    simp only [word, List.getElem_take, List.getElem_ofFn, Yrow]
    rw [if_pos]
    simp [word] at h1
    omega
  have hK1 : ∀ (Y : Fin s → Fin 16) v, word w (Function.update Y wf v) = word w Y := by
    intro Y v
    apply List.ext_getElem (by simp [word])
    intro j h1 h2
    simp only [word, List.getElem_take, List.getElem_ofFn]
    rw [Function.update_of_ne]
    intro h
    have := congrArg Fin.val h
    simp [word] at h1
    simp [wf] at this
    omega
  have hK2 : ∀ Y : Fin s → Fin 16, word (w + 1) Y = word w Y ++ [Y wf] := by
    intro Y
    simp only [word, List.take_succ, List.getElem?_ofFn, wf]
    simp [hw]
  -- ranges
  have hrange : ∀ θ, Set.range (S θ x) ⊆ K (word mn θ.1) := by
    rintro θ _ ⟨t, rfl⟩
    have hm := hu_mem (t, Ysel θ x t)
    simp only at hm
    simp only [S]
    by_cases h0 : t.val = 0
    · have e : Ysel θ x t = θ.1 := by simp only [Ysel, if_pos h0]
      rw [e] at hm ⊢
      exact hKanti _ _ _ (by omega) hm
    · have e : Ysel θ x t = Yrow x θ (pred' t) := by simp only [Ysel, if_neg h0]
      rw [e] at hm ⊢
      have h1 := hKanti (Yrow x θ (pred' t)) (x (pred' t)).val s (by omega) hm
      rw [hN2] at h1
      exact hKanti _ _ _ (hmn_le _) h1
  have hnull : ∀ θ, A.law (S θ x) {Z | ¬ (Z.Infinite ∧ Z ⊆ K (word mn θ.1))} = 0 := by
    intro θ
    haveI := A.prob (S θ x)
    have h := law_infinite_subset_eq_one hA (hKw mn θ.1) (hSinj θ x) (hrange θ)
    exact (prob_compl_eq_zero_iff (measurableSet_infinite_subset _)).2 h
  let E : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) → Set (Set X) :=
    fun θ => {Z | Z.Infinite ∧ Z ⊆ K (word (w + 1) θ.1)}
  let Ev : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) → Fin 16 → Set (Set X) :=
    fun θ v => {Z | Z.Infinite ∧ Z ⊆ K (word w θ.1 ++ [v])}
  have hEvm : ∀ θ v, MeasurableSet (Ev θ v) := fun θ v => measurableSet_infinite_subset _
  have hEeq : ∀ θ, E θ = Ev θ (θ.1 wf) := fun θ => by simp only [E, Ev, hK2]
  have hbad : ∀ θ, dec θ.1 ⁻¹' {r | InteriorAt x r}ᶜ ⊆
      {Z | ¬ (Z.Infinite ∧ Z ⊆ K (word mn θ.1))} ∪ E θ := by
    intro θ Z hZ
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [Set.mem_setOf_eq, not_not] at h1
    apply hZ
    have hge := hdec_ge θ.1 Z mn (x i0).isLt h1.2
    refine ⟨⟨i0, Fin.le_def.2 hge⟩, ⟨i1, ?_⟩⟩
    rw [Fin.le_def]
    by_contra hlt
    push_neg at hlt
    exact h2 ⟨h1.1, hdec_gt θ.1 Z w hlt⟩
  -- privacy in real form
  have hreal_dp : ∀ S1 S2 : Fin n → X, Privacy.Neighbors S1 S2 → ∀ F : Set (Set X),
      MeasurableSet F → (A.law S1).real F ≤ Real.exp ε * (A.law S2).real F + δ := by
    intro S1 S2 hnb F hF
    haveI := A.prob S1
    haveI := A.prob S2
    have h := hp S1 S2 hnb F hF
    have h' := ENNReal.toReal_mono (by finiteness) h
    rwa [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hδ0] at h'
  let upd : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) → Fin 16 →
      (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) :=
    fun θ v => (Function.update θ.1 wf v, θ.2)
  have hupd_nb : ∀ θ v, Privacy.Neighbors (S θ x) (S (upd θ v) x) := by
    intro θ v
    have hrow : ∀ i, Yrow x (upd θ v) i = Yrow x θ i := by
      intro i
      funext j
      simp only [Yrow, upd]
      split_ifs with h
      · rw [Function.update_of_ne]
        intro hj
        have := congrArg Fin.val hj
        simp [wf] at this
        have := hle_w i
        omega
      · rfl
    refine ⟨⟨0, by omega⟩, fun t ht => ?_⟩
    have h0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
    simp only [S, Ysel, if_neg h0, hrow]
  have hEv_upd : ∀ θ v a, Ev (upd θ v) a = Ev θ a := fun θ v a => by
    simp only [Ev, upd, hK1]
  let G : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16) → Fin 16 → ℝ :=
    fun θ v => (A.law (S θ x)).real (Ev θ v)
  have hone : ∀ θ v, (A.law (S θ x)).real (E θ) ≤ Real.exp ε * G (upd θ v) (θ.1 wf) + δ := by
    intro θ v
    rw [hEeq]
    have := hreal_dp _ _ (hupd_nb θ v) _ (hEvm θ (θ.1 wf))
    simp only [G, hEv_upd]
    exact this
  have hdisj : ∀ θ, ∑ v : Fin 16, G θ v ≤ 1 := by
    intro θ
    haveI := A.prob (S θ x)
    have hpd : Pairwise (Function.onFun Disjoint (Ev θ)) := by
      intro v v' hvv'
      rw [Function.onFun, Set.disjoint_left]
      intro Z hZ hZ'
      apply hZ.1
      exact (hKsib (word w θ.1) v v' (by simp [word]; omega) hvv').subset
        (Set.subset_inter hZ.2 hZ'.2)
    simp only [G]
    rw [← measureReal_iUnion_fintype hpd (hEvm θ)]
    exact measureReal_le_one
  let σ : ((Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16)) × Fin 16 →
      ((Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16)) × Fin 16 :=
    fun p => (upd p.1 p.2, p.1.1 wf)
  have hσ : Function.Involutive σ := by
    rintro ⟨θ, v⟩
    simp only [σ, upd, Function.update_self, Function.update_idem, Function.update_eq_self]
  have hswap : ∑ θ, ∑ v : Fin 16, G (upd θ v) (θ.1 wf) = ∑ θ, ∑ v : Fin 16, G θ v := by
    rw [← Fintype.sum_prod_type' (fun θ v => G (upd θ v) (θ.1 wf)),
      ← Fintype.sum_prod_type' G]
    exact Equiv.sum_comp (hσ.toPerm σ) (fun p => G p.1 p.2)
  have hstep : ∀ θ, 16 * (A.law (S θ x)).real (E θ) ≤
      Real.exp ε * ∑ v : Fin 16, G (upd θ v) (θ.1 wf) + 16 * δ := by
    intro θ
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 16))) fun v _ => hone θ v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h
    push_cast at h
    linarith
  have htot : 16 * ∑ θ, (A.law (S θ x)).real (E θ) ≤
      Real.exp ε * card + 16 * card * δ := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun θ _ => hstep θ
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hswap, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : ∑ θ, ∑ v : Fin 16, G θ v ≤ card := by
      calc ∑ θ, ∑ v : Fin 16, G θ v ≤ ∑ _θ : (Fin s → Fin 16) × (Fin (n - 1) → Fin s → Fin 16),
            (1 : ℝ) := Finset.sum_le_sum fun θ _ => hdisj θ
        _ = card := by simp [card]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ε).le
    linarith
  -- the bad event under the mixture
  haveI := M.prob x
  have hGm : MeasurableSet {r : Fin s | InteriorAt x r} := MeasurableSet.of_discrete
  have hMbad : M.law x {r | InteriorAt x r}ᶜ ≤
      ∑ θ, wt * A.law (S θ x) (E θ) := by
    show (∑ θ, wt • lawθ θ x) {r | InteriorAt x r}ᶜ ≤ _
    rw [Measure.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    refine mul_le_mul_left' ?_ _
    rw [Measure.map_apply (hdec θ.1) hGm.compl]
    calc A.law (S θ x) (dec θ.1 ⁻¹' {r | InteriorAt x r}ᶜ)
        ≤ A.law (S θ x) ({Z | ¬ (Z.Infinite ∧ Z ⊆ K (word mn θ.1))} ∪ E θ) :=
          measure_mono (hbad θ)
      _ ≤ A.law (S θ x) {Z | ¬ (Z.Infinite ∧ Z ⊆ K (word mn θ.1))} + A.law (S θ x) (E θ) :=
          measure_union_le _ _
      _ = A.law (S θ x) (E θ) := by rw [hnull, zero_add]
  have hcardR : (0 : ℝ) < card := by exact_mod_cast Nat.pos_of_ne_zero hcard0
  have hMbadR : (M.law x).real {r | InteriorAt x r}ᶜ ≤ Real.exp ε / 16 + δ := by
    have h1 : (M.law x).real {r | InteriorAt x r}ᶜ ≤
        (∑ θ, wt * A.law (S θ x) (E θ)).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun θ _ => ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.2 (by exact_mod_cast hcard0)) (by haveI := A.prob (S θ x); finiteness))
        hMbad
    rw [ENNReal.toReal_sum (fun θ _ => ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.2 (by exact_mod_cast hcard0)) (by haveI := A.prob (S θ x); finiteness))]
      at h1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h1
    rw [← Finset.mul_sum] at h1
    refine h1.trans ?_
    rw [inv_mul_le_iff₀ hcardR]
    have : ∑ θ, (A.law (S θ x) (E θ)).toReal = ∑ θ, (A.law (S θ x)).real (E θ) := rfl
    rw [this]
    linarith
  have hsum := measureReal_add_measureReal_compl (μ := M.law x) hGm
  rw [measureReal_univ_eq_one] at hsum
  have he : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.2 hε1
  have he1 := Real.exp_one_lt_d9
  have hn2 : (24 : ℝ) ≤ 12 * n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hδ24 : δ ≤ 1 / 24 := hδ.trans (one_div_le_one_div_of_le (by norm_num) hn2)
  show 2 / 3 ≤ (M.law x).real {r | InteriorAt x r}
  linarith

end GenLimit.PrivateUniformGeneration
