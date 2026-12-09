import GenLimit.Paper45_PrivateUniformGeneration.NestedBranching
import GenLimit.Paper45_PrivateUniformGeneration.Proofs.Closure

/-!
# Nested branching trees, ranks and the Helly number: basic facts

Wang and Ye (arXiv:2611.00797v1), Section 4 (pp. 9–11): leaves, arity and
root relabelling (Fact 4.3), truncation, the supremum defining ranks, and
Lemmas 4.7 and 4.8. The `Results.Supporting` statements `fact_4_3`,
`lemma_4_7` and `lemma_4_8` are wrappers around these.
-/

namespace GenLimit.PrivateUniformGeneration

open GenLimit.Generic

universe u

variable {X : Type u}

/-- A leaf: a node without children. -/
def LTree.leaf (K : Set X) : LTree X := .mk K PEmpty PEmpty.elim

/-- TR1. Trees have depth at least one. -/
theorem IsNBTree.one_le {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) : 1 ≤ d := by
  rcases d with _ | d
  · exact h.elim
  · omega

/-- TR2. The root label of a tree lies in `C∞∩`. -/
theorem IsNBTree.label_mem {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) : T.label ∈ infClosure C := by
  rcases d with _ | _ | d
  · exact h.elim
  · exact h.1
  · exact h.1

/-- TR3. Every member of `C∞∩` labels a leaf, a tree of depth one. -/
theorem isNBTree_leaf {C : Set (Set X)} {k : ℕ∞} {K : Set X} (hK : K ∈ infClosure C) :
    IsNBTree C k 1 (LTree.leaf K) :=
  ⟨hK, show IsEmpty PEmpty from inferInstance⟩

/-- TR4. A `k`-ary tree is `k'`-ary for `k ≤ k'`. -/
private theorem mono_arity_aux {C : Set (Set X)} {k k' : ℕ∞} (hk : k ≤ k') :
    ∀ (d : ℕ) (T : LTree X), IsNBTree C k d T → IsNBTree C k' d T
  | 0, _, h => h
  | 1, _, h => h
  | d + 2, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨h1, h2, h3.trans hk, h4, h5, fun i => mono_arity_aux hk (d + 1) _ (h6 i)⟩

theorem IsNBTree.mono_arity {C : Set (Set X)} {k k' : ℕ∞} (hk : k ≤ k') {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) : IsNBTree C k' d T :=
  mono_arity_aux hk d T h

/-- TR5 (proof of Fact 4.3). Replacing the root label by a larger member of
`C∞∩` keeps a nested branching tree. -/
theorem IsNBTree.relabel {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) {K : Set X} (hK : K ∈ infClosure C) (hsub : T.label ⊆ K) :
    IsNBTree C k d (LTree.mk K T.Idx T.child) := by
  rcases d with _ | _ | d
  · exact h.elim
  · exact ⟨hK, h.2⟩
  · obtain ⟨_, h2, h3, h4, h5, h6⟩ := h
    exact ⟨hK, h2, h3, fun i => (h4 i).trans hsub, h5, h6⟩

/-- TR6. Truncation: a tree of depth `d` contains one of every depth
`1 ≤ e ≤ d` with the same root label. -/
theorem IsNBTree.truncate {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) {e : ℕ} (he : 1 ≤ e) (hed : e ≤ d) :
    ∃ T' : LTree X, T'.label = T.label ∧ IsNBTree C k e T' := by
  induction d using Nat.strong_induction_on generalizing T e with
  | _ d ih =>
    rcases e with _ | _ | e
    · omega
    · exact ⟨LTree.leaf T.label, rfl, isNBTree_leaf h.label_mem⟩
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      choose T' hT'l hT' using fun i =>
        ih (d' + 1) (by omega) (h6 i) (e := e + 1) (by omega) (by omega)
      refine ⟨LTree.mk T.label T.Idx T', rfl, h1, h2, h3, fun i => ?_, ?_, hT'⟩
      · change (T' i).label ⊆ T.label
        rw [hT'l]
        exact h4 i
      · change (⋂ i, (T' i).label).Finite
        simp only [hT'l]
        exact h5

/-- TR7. A tree bounds the rank of its root label from below. -/
theorem le_krank_of_isNBTree {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) : (d : ℕ∞) ≤ krank C k T.label :=
  le_iSup₂ (f := fun (d : ℕ) (_ : ∃ T' : LTree X, T'.label = T.label ∧ IsNBTree C k d T') =>
    (d : ℕ∞)) d ⟨T, rfl, h⟩

/-- TR8. Upper bounds on a rank. -/
theorem krank_le_iff {C : Set (Set X)} {k : ℕ∞} {K : Set X} {s : ℕ∞} :
    krank C k K ≤ s ↔ ∀ (d : ℕ) (T : LTree X), T.label = K → IsNBTree C k d T → (d : ℕ∞) ≤ s := by
  simp only [krank, iSup₂_le_iff]
  exact ⟨fun h d T hT hd => h d ⟨T, hT, hd⟩, fun h d ⟨T, hT, hd⟩ => h d T hT hd⟩

/-- TR9. The supremum defining a rank is attained at every finite level. -/
theorem exists_isNBTree_of_le_krank {C : Set (Set X)} {k : ℕ∞} {K : Set X} {d : ℕ}
    (hd : 1 ≤ d) (h : (d : ℕ∞) ≤ krank C k K) :
    ∃ T : LTree X, T.label = K ∧ IsNBTree C k d T := by
  by_contra hno
  push_neg at hno
  have hle : krank C k K ≤ ((d - 1 : ℕ) : ℕ∞) := by
    rw [krank_le_iff]
    intro d' T hT hd'
    by_contra hlt
    have hdd : d ≤ d' := by
      have : ¬ (d' ≤ d - 1) := fun h' => hlt (by exact_mod_cast h')
      omega
    obtain ⟨T', hT'l, hT'⟩ := hd'.truncate hd hdd
    exact hno T' (hT'l.trans hT) hT'
  have := h.trans hle
  have : d ≤ d - 1 := by exact_mod_cast this
  omega

/-- TR10. Members of `C∞∩` have rank at least one. -/
theorem one_le_krank {C : Set (Set X)} {k : ℕ∞} {K : Set X} (hK : K ∈ infClosure C) :
    1 ≤ krank C k K := by
  have := le_krank_of_isNBTree (isNBTree_leaf (k := k) hK)
  simpa [LTree.leaf, LTree.label] using this

/-- TR11. Ranks grow with the arity bound. -/
theorem krank_mono_arity {C : Set (Set X)} {k k' : ℕ∞} (hk : k ≤ k') (K : Set X) :
    krank C k K ≤ krank C k' K := by
  rw [krank_le_iff]
  intro d T hT hd
  rw [← hT]
  exact le_krank_of_isNBTree (hd.mono_arity hk)

/-- TR12. Ranks are bounded by the dimension. -/
theorem krank_le_NBDimK {C : Set (Set X)} {k : ℕ∞} {K : Set X} (hK : K ∈ infClosure C) :
    krank C k K ≤ NBDimK C k :=
  le_iSup₂ (f := fun K (_ : K ∈ infClosure C) => krank C k K) K hK

/-- TR13. Upper bounds on a dimension. -/
theorem NBDimK_le_iff {C : Set (Set X)} {k : ℕ∞} {s : ℕ∞} :
    NBDimK C k ≤ s ↔ ∀ (d : ℕ) (T : LTree X), IsNBTree C k d T → (d : ℕ∞) ≤ s := by
  simp only [NBDimK, iSup₂_le_iff, krank_le_iff]
  constructor
  · intro h d T hT
    exact h T.label hT.label_mem d T rfl hT
  · intro h K _ d T _ hT
    exact h d T hT

/-- TR14. A finite dimension is attained by some tree. -/
theorem exists_isNBTree_of_NBDimK_eq {C : Set (Set X)} {k : ℕ∞} {D : ℕ} (hD : NBDimK C k = D)
    (hD1 : 1 ≤ D) : ∃ T : LTree X, IsNBTree C k D T := by
  by_contra hno
  push_neg at hno
  have hle : NBDimK C k ≤ ((D - 1 : ℕ) : ℕ∞) := by
    rw [NBDimK_le_iff]
    intro d T hT
    by_contra hlt
    have hdd : D ≤ d := by
      have : ¬ (d ≤ D - 1) := fun h' => hlt (by exact_mod_cast h')
      omega
    obtain ⟨T', -, hT'⟩ := hT.truncate hD1 hdd
    exact hno T' hT'
  rw [hD] at hle
  have : D ≤ D - 1 := by exact_mod_cast hle
  omega

/-- TR15. A nonempty class of infinite languages has `NBDim_k(C) ≥ 1`. -/
theorem one_le_NBDimK {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) (k : ℕ∞) :
    1 ≤ NBDimK C k := by
  obtain ⟨L, hL⟩ := hne
  have hL' := subset_infClosure' hU hL
  exact (one_le_krank hL').trans (krank_le_NBDimK hL')

/-- TR16 (Fact 4.3). Ranks are monotone in the root label on `C∞∩` (and `0`
off it). -/
theorem krank_mono_label {C : Set (Set X)} {k : ℕ∞} {H K : Set X} (hK : K ∈ infClosure C)
    (hHK : H ⊆ K) : krank C k H ≤ krank C k K := by
  rw [krank_le_iff]
  intro d T hT hd
  exact le_krank_of_isNBTree (hd.relabel hK (hT ▸ hHK))

/-! ## The Helly number -/

/-- TR17. A finite Helly number is attained. -/
theorem hellyAtMost_of_hfin_eq {C : Set (Set X)} {h : ℕ} (hh : hfin C = h) :
    1 ≤ h ∧ HellyAtMost C h := by
  classical
  have hex : ∃ h', 1 ≤ h' ∧ HellyAtMost C h' := by
    by_contra hno
    push_neg at hno
    have : hfin C = ⊤ := by
      simp only [hfin]
      exact iInf₂_eq_top.2 fun h' hP => (hno h' hP.1 hP.2).elim
    rw [hh] at this
    exact ENat.coe_ne_top _ this
  have hmin : hfin C = (Nat.find hex : ℕ∞) := by
    apply le_antisymm
    · exact iInf₂_le (f := fun (h : ℕ) (_ : 1 ≤ h ∧ HellyAtMost C h) => (h : ℕ∞))
        _ (Nat.find_spec hex)
    · exact le_iInf₂ fun h' hP => by exact_mod_cast Nat.find_min' hex hP
  rw [hh] at hmin
  have : h = Nat.find hex := by exact_mod_cast hmin
  rw [this]
  exact Nat.find_spec hex

/-- TR18. -/
theorem hfin_le_of_hellyAtMost {C : Set (Set X)} {h : ℕ} (h1 : 1 ≤ h) (hH : HellyAtMost C h) :
    hfin C ≤ h :=
  iInf₂_le (f := fun (h : ℕ) (_ : 1 ≤ h ∧ HellyAtMost C h) => (h : ℕ∞)) h ⟨h1, hH⟩

/-- The tree of Lemma 4.7: children indexed by `F`, child `G ↦ G ∩ K`. -/
def hellyTree (F : Set (Set X)) : ℕ → Set X → LTree X
  | 0, K => LTree.leaf K
  | r + 1, K => LTree.mk K F (fun G => hellyTree F r ((G : Set X) ∩ K))

theorem hellyTree_label (F : Set (Set X)) (r : ℕ) (K : Set X) :
    (hellyTree F r K).label = K := by
  cases r <;> rfl

/-- If every subfamily of `F` with at most `D + 1` members has infinite
intersection, intersections of `G₀ ⊆ F` root trees of depth `D + 2 - |G₀|`. -/
theorem isNBTree_hellyTree {C F : Set (Set X)} (hF : F ⊆ infClosure C) (hFne : F.Nonempty)
    (hFfin : (⋂₀ F).Finite) {D : ℕ}
    (hinf : ∀ G ⊆ F, G.Nonempty → G.encard ≤ D + 1 → (⋂₀ G).Infinite) :
    ∀ (r : ℕ) (G₀ : Set (Set X)), G₀ ⊆ F → G₀.Nonempty → G₀.encard + r ≤ D + 1 →
      IsNBTree C ⊤ (r + 1) (hellyTree F r (⋂₀ G₀)) := by
  intro r
  induction r with
  | zero =>
    intro G₀ hG hne hc
    exact isNBTree_leaf
      (sInter_mem_infClosure' (hG.trans hF) hne (hinf G₀ hG hne (by simpa using hc)))
  | succ r ih =>
    intro G₀ hG hne hc
    have hc' : G₀.encard ≤ D + 1 := le_self_add.trans hc
    refine ⟨sInter_mem_infClosure' (hG.trans hF) hne (hinf G₀ hG hne hc'), ?_, le_top,
      fun (G : F) => ?_, ?_, fun (G : F) => ?_⟩
    · obtain ⟨G, hG⟩ := hFne
      exact ⟨⟨G, hG⟩⟩
    · change (hellyTree F r ((G : Set X) ∩ ⋂₀ G₀)).label ⊆ ⋂₀ G₀
      rw [hellyTree_label]
      exact Set.inter_subset_right
    · change (⋂ G : F, (hellyTree F r ((G : Set X) ∩ ⋂₀ G₀)).label).Finite
      simp only [hellyTree_label]
      refine hFfin.subset fun x hx => Set.mem_sInter.2 fun G hGF => ?_
      exact (Set.mem_iInter.1 hx ⟨G, hGF⟩).1
    · change IsNBTree C ⊤ (r + 1) (hellyTree F r ((G : Set X) ∩ ⋂₀ G₀))
      rw [← Set.sInter_insert]
      refine ih (insert (G : Set X) G₀) (Set.insert_subset G.2 hG) (Set.insert_nonempty _ _) ?_
      calc (insert (G : Set X) G₀).encard + r ≤ G₀.encard + 1 + r :=
            add_le_add_right (Set.encard_insert_le _ _) _
        _ = G₀.encard + ((r + 1 : ℕ) : ℕ∞) := by push_cast; ring
        _ ≤ D + 1 := hc

/-- TR19 (Lemma 4.7). -/
theorem hfin_infClosure_le (C : Set (Set X)) : hfin (infClosure C) ≤ NBDim C + 1 := by
  by_cases htop : NBDim C = ⊤
  · simp [htop]
  obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.1 htop
  have hH : HellyAtMost (infClosure C) (D + 1) := by
    intro F hF hne hfinF
    by_contra hno
    push_neg at hno
    obtain ⟨G1, hG1⟩ := hne
    have hT := isNBTree_hellyTree hF ⟨G1, hG1⟩ hfinF (D := D)
      (fun G hG hGne hGc => hno G hG hGne (by exact_mod_cast hGc)) D {G1}
      (Set.singleton_subset_iff.2 hG1) (Set.singleton_nonempty _)
      (by rw [Set.encard_singleton, add_comm])
    have h1 := (le_krank_of_isNBTree hT).trans (krank_le_NBDimK hT.label_mem)
    change _ ≤ NBDim C at h1
    rw [← hD] at h1
    have : D + 1 ≤ D := by exact_mod_cast h1
    omega
  rw [← hD]
  calc hfin (infClosure C) ≤ ((D + 1 : ℕ) : ℕ∞) := hfin_le_of_hellyAtMost (by omega) hH
    _ = (D : ℕ∞) + 1 := by push_cast; rfl

/-- The Helly property passes to subclasses. -/
theorem hellyAtMost_mono {C C' : Set (Set X)} (hCC : C ⊆ C') {h : ℕ}
    (hH : HellyAtMost C' h) : HellyAtMost C h :=
  fun F hF => hH F (hF.trans hCC)

/-- The Helly property passes from `C` to `C∞∩` (proof of Lemma 4.8). -/
theorem hellyAtMost_infClosure {C : Set (Set X)} {h : ℕ} (hH : HellyAtMost C h) :
    HellyAtMost (infClosure C) h := by
  intro F hF hne hfinF
  set C' : Set (Set X) := {L | L ∈ C ∧ ∃ K ∈ F, K ⊆ L} with hC'
  have hsub : ⋂₀ C' ⊆ ⋂₀ F := by
    refine Set.subset_sInter fun K hK => ?_
    obtain ⟨-, hKeq⟩ := infClosure_eq_sInter_supersets (hF hK)
    calc ⋂₀ C' ⊆ ⋂₀ {L | L ∈ C ∧ K ⊆ L} :=
          Set.sInter_subset_sInter fun L hL => ⟨hL.1, K, hK, hL.2⟩
      _ = K := hKeq
  have hC'ne : C'.Nonempty := by
    obtain ⟨K, hK⟩ := hne
    obtain ⟨⟨L, hL⟩, -⟩ := infClosure_eq_sInter_supersets (hF hK)
    exact ⟨L, hL.1, K, hK, hL.2⟩
  obtain ⟨G, hGC', hGne, hGc, hGfin⟩ := hH C' (fun L hL => hL.1) hC'ne (hfinF.subset hsub)
  have hpick : ∀ L : G, ∃ K ∈ F, K ⊆ (L : Set X) := fun L => (hGC' L.2).2
  choose k hkF hkL using hpick
  refine ⟨Set.range k, Set.range_subset_iff.2 hkF, ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hGne
    exact ⟨k ⟨L, hL⟩, Set.mem_range_self _⟩
  · calc (Set.range k).encard ≤ (Set.univ : Set G).encard := by
          rw [← Set.image_univ]
          exact Set.encard_image_le _ _
      _ = G.encard := by simp
      _ ≤ h := hGc
  · refine hGfin.subset (Set.subset_sInter fun L hL => ?_)
    exact (Set.sInter_subset_of_mem (Set.mem_range_self ⟨L, hL⟩)).trans (hkL ⟨L, hL⟩)

/-- TR20 (Lemma 4.8). -/
theorem hfin_eq_hfin_infClosure {C : LanguageClass X} (hU : UUS C) :
    hfin C = hfin (infClosure C) := by
  apply le_antisymm
  · exact le_iInf₂ fun h hP =>
      hfin_le_of_hellyAtMost hP.1 (hellyAtMost_mono (subset_infClosure' hU) hP.2)
  · exact le_iInf₂ fun h hP => hfin_le_of_hellyAtMost hP.1 (hellyAtMost_infClosure hP.2)

end GenLimit.PrivateUniformGeneration
