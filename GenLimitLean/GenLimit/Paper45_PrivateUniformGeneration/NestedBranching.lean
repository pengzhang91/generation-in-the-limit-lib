import GenLimit.Paper45_PrivateUniformGeneration.Definitions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ENat.Lattice

/-!
# Nested branching trees, ranks and the finite-intersection Helly number

Section 4 of Wang and Ye (arXiv:2611.00797v1), pp. 9–10.

A labeled rooted tree is `LTree X`: a label `K : Set X` and a family of
children indexed by an arbitrary type, so a node may have infinitely (even
uncountably) many children, as in Definition 4.1. The type lives one universe
up, like Mathlib's `PSet`.

`IsNBTree C k d T` says that `T` is a nested branching tree for `C` of depth
`d` (every root-to-leaf path has exactly `d` nodes) whose internal nodes have
at most `k` children; `k = ⊤` is Definition 4.1 without an arity bound.
-/

namespace GenLimit.PrivateUniformGeneration

open GenLimit.Generic

universe u

variable {X : Type u}

/-- A rooted tree with `Set X` labels and arbitrarily indexed children. -/
inductive LTree (X : Type u) : Type (u + 1)
  | mk (label : Set X) (Idx : Type u) (child : Idx → LTree X)

namespace LTree

/-- The root label. -/
def label : LTree X → Set X
  | .mk K _ _ => K

/-- The index type of the root's children. -/
def Idx : LTree X → Type u
  | .mk _ ι _ => ι

/-- The children of the root. -/
def child : (T : LTree X) → T.Idx → LTree X
  | .mk _ _ ch => ch

end LTree

/-- Definition 4.1. `T` is a nested branching tree for `C` of depth `d` with
at most `k` children at each internal node:
1. every label lies in `C∞∩`;
2. every root-to-leaf path has exactly `d` nodes (leaves have no children,
   internal nodes have at least one);
3. each child label is contained in its parent label;
4. at each internal node the child labels have finite intersection. -/
def IsNBTree (C : Set (Set X)) (k : ℕ∞) : ℕ → LTree X → Prop
  | 0, _ => False
  | 1, T => T.label ∈ infClosure C ∧ IsEmpty T.Idx
  | d + 2, T => T.label ∈ infClosure C ∧ Nonempty T.Idx ∧ ENat.card T.Idx ≤ k ∧
      (∀ i, (T.child i).label ⊆ T.label) ∧ (⋂ i, (T.child i).label).Finite ∧
      ∀ i, IsNBTree C k (d + 1) (T.child i)

/-- Definition 4.2: the `k`-rank `ρ_k(C, K)`, the supremum of the depths of
`k`-ary nested branching trees with root label `K` (`k = ⊤`: the rank). It is
`0` when no tree exists, which happens exactly when `K ∉ C∞∩`. -/
noncomputable def krank (C : Set (Set X)) (k : ℕ∞) (K : Set X) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ T : LTree X, T.label = K ∧ IsNBTree C k d T), (d : ℕ∞)

/-- Definition 4.2: the rank `ρ(C, K)`. -/
noncomputable def rank (C : Set (Set X)) (K : Set X) : ℕ∞ := krank C ⊤ K

/-- Definition 4.4: the `k`-ary nested branching dimension `NBDim_k(C)`. -/
noncomputable def NBDimK (C : Set (Set X)) (k : ℕ∞) : ℕ∞ :=
  ⨆ K ∈ infClosure C, krank C k K

/-- Definition 4.4: the nested branching dimension `NBDim(C)`. -/
noncomputable def NBDim (C : Set (Set X)) : ℕ∞ := NBDimK C ⊤

/-- Some node at most `s` edges below the root has a label satisfying `P`
(used in Lemma 6.6). -/
def NodeWithin (P : Set X → Prop) : ℕ → LTree X → Prop
  | 0, T => P T.label
  | s + 1, T => P T.label ∨ ∃ i, NodeWithin P s (T.child i)

/-! ## The finite-intersection Helly number (Definition 4.6) -/

/-- Every nonempty subfamily with finite intersection has a nonempty
subfamily of at most `h` members with finite intersection. -/
def HellyAtMost (C : Set (Set X)) (h : ℕ) : Prop :=
  ∀ F ⊆ C, F.Nonempty → (⋂₀ F).Finite →
    ∃ G ⊆ F, G.Nonempty ∧ G.encard ≤ h ∧ (⋂₀ G).Finite

/-- Definition 4.6: `h_fin(C)`, the least `h ≥ 1` with `HellyAtMost C h`,
and `⊤` if there is none. -/
noncomputable def hfin (C : Set (Set X)) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : 1 ≤ h ∧ HellyAtMost C h), (h : ℕ∞)

end GenLimit.PrivateUniformGeneration
