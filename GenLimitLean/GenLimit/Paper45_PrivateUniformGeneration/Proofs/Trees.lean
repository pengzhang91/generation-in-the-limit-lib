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
  sorry

/-- TR2. The root label of a tree lies in `C∞∩`. -/
theorem IsNBTree.label_mem {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) : T.label ∈ infClosure C := by
  sorry

/-- TR3. Every member of `C∞∩` labels a leaf, a tree of depth one. -/
theorem isNBTree_leaf {C : Set (Set X)} {k : ℕ∞} {K : Set X} (hK : K ∈ infClosure C) :
    IsNBTree C k 1 (LTree.leaf K) := by
  sorry

/-- TR4. A `k`-ary tree is `k'`-ary for `k ≤ k'`. -/
theorem IsNBTree.mono_arity {C : Set (Set X)} {k k' : ℕ∞} (hk : k ≤ k') {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) : IsNBTree C k' d T := by
  sorry

/-- TR5 (proof of Fact 4.3). Replacing the root label by a larger member of
`C∞∩` keeps a nested branching tree. -/
theorem IsNBTree.relabel {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) {K : Set X} (hK : K ∈ infClosure C) (hsub : T.label ⊆ K) :
    IsNBTree C k d (LTree.mk K T.Idx T.child) := by
  sorry

/-- TR6. Truncation: a tree of depth `d` contains one of every depth
`1 ≤ e ≤ d` with the same root label. -/
theorem IsNBTree.truncate {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) {e : ℕ} (he : 1 ≤ e) (hed : e ≤ d) :
    ∃ T' : LTree X, T'.label = T.label ∧ IsNBTree C k e T' := by
  sorry

/-- TR7. A tree bounds the rank of its root label from below. -/
theorem le_krank_of_isNBTree {C : Set (Set X)} {k : ℕ∞} {d : ℕ} {T : LTree X}
    (h : IsNBTree C k d T) : (d : ℕ∞) ≤ krank C k T.label := by
  sorry

/-- TR8. Upper bounds on a rank. -/
theorem krank_le_iff {C : Set (Set X)} {k : ℕ∞} {K : Set X} {s : ℕ∞} :
    krank C k K ≤ s ↔ ∀ (d : ℕ) (T : LTree X), T.label = K → IsNBTree C k d T → (d : ℕ∞) ≤ s := by
  sorry

/-- TR9. The supremum defining a rank is attained at every finite level. -/
theorem exists_isNBTree_of_le_krank {C : Set (Set X)} {k : ℕ∞} {K : Set X} {d : ℕ}
    (hd : 1 ≤ d) (h : (d : ℕ∞) ≤ krank C k K) :
    ∃ T : LTree X, T.label = K ∧ IsNBTree C k d T := by
  sorry

/-- TR10. Members of `C∞∩` have rank at least one. -/
theorem one_le_krank {C : Set (Set X)} {k : ℕ∞} {K : Set X} (hK : K ∈ infClosure C) :
    1 ≤ krank C k K := by
  sorry

/-- TR11. Ranks grow with the arity bound. -/
theorem krank_mono_arity {C : Set (Set X)} {k k' : ℕ∞} (hk : k ≤ k') (K : Set X) :
    krank C k K ≤ krank C k' K := by
  sorry

/-- TR12. Ranks are bounded by the dimension. -/
theorem krank_le_NBDimK {C : Set (Set X)} {k : ℕ∞} {K : Set X} (hK : K ∈ infClosure C) :
    krank C k K ≤ NBDimK C k := by
  sorry

/-- TR13. Upper bounds on a dimension. -/
theorem NBDimK_le_iff {C : Set (Set X)} {k : ℕ∞} {s : ℕ∞} :
    NBDimK C k ≤ s ↔ ∀ (d : ℕ) (T : LTree X), IsNBTree C k d T → (d : ℕ∞) ≤ s := by
  sorry

/-- TR14. A finite dimension is attained by some tree. -/
theorem exists_isNBTree_of_NBDimK_eq {C : Set (Set X)} {k : ℕ∞} {D : ℕ} (hD : NBDimK C k = D)
    (hD1 : 1 ≤ D) : ∃ T : LTree X, IsNBTree C k D T := by
  sorry

/-- TR15. A nonempty class of infinite languages has `NBDim_k(C) ≥ 1`. -/
theorem one_le_NBDimK {C : LanguageClass X} (hne : C.Nonempty) (hU : UUS C) (k : ℕ∞) :
    1 ≤ NBDimK C k := by
  sorry

/-- TR16 (Fact 4.3). Ranks are monotone in the root label on `C∞∩` (and `0`
off it). -/
theorem krank_mono_label {C : Set (Set X)} {k : ℕ∞} {H K : Set X} (hK : K ∈ infClosure C)
    (hHK : H ⊆ K) : krank C k H ≤ krank C k K := by
  sorry

/-! ## The Helly number -/

/-- TR17. A finite Helly number is attained. -/
theorem hellyAtMost_of_hfin_eq {C : Set (Set X)} {h : ℕ} (hh : hfin C = h) :
    1 ≤ h ∧ HellyAtMost C h := by
  sorry

/-- TR18. -/
theorem hfin_le_of_hellyAtMost {C : Set (Set X)} {h : ℕ} (h1 : 1 ≤ h) (hH : HellyAtMost C h) :
    hfin C ≤ h := by
  sorry

/-- TR19 (Lemma 4.7). -/
theorem hfin_infClosure_le (C : Set (Set X)) : hfin (infClosure C) ≤ NBDim C + 1 := by
  sorry

/-- TR20 (Lemma 4.8). -/
theorem hfin_eq_hfin_infClosure {C : LanguageClass X} (hU : UUS C) :
    hfin C = hfin (infClosure C) := by
  sorry

end GenLimit.PrivateUniformGeneration
