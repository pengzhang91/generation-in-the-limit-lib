import GenLimit.Paper34_PolynomialTimeMistakeBounded.Examples
import Mathlib.Order.SupClosed

/-!
# Paper 34 proofs: maxterms, decision trees and disjunctions of variables

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, p. 4 and the proof of
Corollary 24 b (p. 15).

* A decision tree has at most as many maximal zeros inside a sup-closed set as it
  has 0-leaves (the remark behind Corollary 2; monotonicity is not needed).
* The maxterms of a disjunction of variables, and the converse of p. 4: a
  monotone function with exactly one maxterm is a disjunction of variables.
* An intersection of `q` disjunctions of variables has at most `q` maxterms.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

variable {n : ℕ}

/-- DT1. Inside a sup-closed set `C`, the words where `T` is 0 and that are
maximal among such words of `C` number at most the 0-leaves of `T`. -/
theorem zeroMaximal_ncard_le (T : DecisionTree n) (C : Set (Word n)) (hC : SupClosed C) :
    {z | z ∈ C ∧ T.eval z = false ∧ ∀ y ∈ C, T.eval y = false → z ≤ y → y = z}.ncard ≤
      T.zeroLeaves := by
  induction T generalizing C with
  | leaf b =>
    cases b
    · show _ ≤ (if false = true then 0 else 1)
      rw [if_neg (by decide), Set.ncard_le_one_iff]
      rintro a b ⟨ha, -, hamax⟩ ⟨hb, -, hbmax⟩
      have h1 : a ⊔ b = a := hamax _ (hC ha hb) (by simp [DecisionTree.eval]) le_sup_left
      have h2 : a ⊔ b = b := hbmax _ (hC ha hb) (by simp [DecisionTree.eval]) le_sup_right
      rw [← h1, h2]
    · have : {z | z ∈ C ∧ (DecisionTree.leaf (n := n) true).eval z = false ∧
          ∀ y ∈ C, (DecisionTree.leaf (n := n) true).eval y = false → z ≤ y → y = z} = ∅ := by
        ext z; simp [DecisionTree.eval]
      rw [this]; simp
  | node j t0 t1 ih0 ih1 =>
    have hC0 : SupClosed (C ∩ {x | x j = false}) := by
      refine hC.inter ?_
      intro a ha b hb
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      simp [ha, hb]
    have hC1 : SupClosed (C ∩ {x | x j = true}) := by
      refine hC.inter ?_
      intro a ha b hb
      simp only [Set.mem_setOf_eq] at ha hb ⊢
      simp [ha, hb]
    have hsub : {z | z ∈ C ∧ (DecisionTree.node j t0 t1).eval z = false ∧
        ∀ y ∈ C, (DecisionTree.node j t0 t1).eval y = false → z ≤ y → y = z} ⊆
        {z | z ∈ C ∩ {x | x j = false} ∧ t0.eval z = false ∧
          ∀ y ∈ C ∩ {x | x j = false}, t0.eval y = false → z ≤ y → y = z} ∪
        {z | z ∈ C ∩ {x | x j = true} ∧ t1.eval z = false ∧
          ∀ y ∈ C ∩ {x | x j = true}, t1.eval y = false → z ≤ y → y = z} := by
      rintro z ⟨hz, hze, hzm⟩
      cases hzj : z j
      · left
        refine ⟨⟨hz, hzj⟩, by simpa [DecisionTree.eval, hzj] using hze, ?_⟩
        rintro y ⟨hy, hyj⟩ hye hzy
        have hyj' : y j = false := hyj
        exact hzm y hy (by simpa [DecisionTree.eval, hyj'] using hye) hzy
      · right
        refine ⟨⟨hz, hzj⟩, by simpa [DecisionTree.eval, hzj] using hze, ?_⟩
        rintro y ⟨hy, hyj⟩ hye hzy
        have hyj' : y j = true := hyj
        exact hzm y hy (by simpa [DecisionTree.eval, hyj'] using hye) hzy
    calc _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ _ := Nat.add_le_add (ih0 _ hC0) (ih1 _ hC1)

/-- MT1. A disjunction of variables is an upper set. -/
theorem isUpperSet_variableDisjunction (T : Finset (Fin n)) :
    IsUpperSet (variableDisjunction T) := by
  intro a b hab ha
  obtain ⟨j, hj, haj⟩ := ha
  refine ⟨j, hj, ?_⟩
  have := hab j
  rw [haj] at this
  exact top_le_iff.mp this

/-- MT2. The disjunction of the variables in `T` has the single maxterm that is 0
on `T` and 1 elsewhere (for `T = ∅` this is the constant 0 with maxterm `1ⁿ`). -/
theorem maxterms_variableDisjunction (T : Finset (Fin n)) :
    maxterms (variableDisjunction T) = {fun j => decide (j ∉ T)} := by
  have hu : (fun j => decide (j ∉ T) : Word n) ∉ variableDisjunction T := by
    rintro ⟨j, hj, h⟩
    simp [hj] at h
  ext z
  simp only [maxterms, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hzle : z ≤ (fun j => decide (j ∉ T) : Word n) := by
      intro j
      by_cases hj : j ∈ T
      · have : z j = false := by
          by_contra h
          exact hz.1 ⟨j, hj, by simpa using h⟩
        simp [this]
      · simp [hj]
    have := hz.2 hu hzle
    exact le_antisymm hzle this
  · rintro rfl
    refine ⟨hu, ?_⟩
    intro y hy hle j
    by_cases hj : j ∈ T
    · have : y j = false := by
        by_contra h
        exact hy ⟨j, hj, by simpa using h⟩
      simp [this]
    · simp [hj]

/-- MT3. A monotone function with a single maxterm `u` is the disjunction of the
variables where `u` is 0. -/
theorem eq_variableDisjunction_of_maxterms {L : Generic.Language (Word n)} (hL : IsUpperSet L)
    {u : Word n} (hu : maxterms L = {u}) :
    L = variableDisjunction (Finset.univ.filter fun j => u j = false) := by
  have hmem : u ∈ maxterms L := by rw [hu]; rfl
  have huL : u ∉ L := hmem.1
  ext x
  constructor
  · intro hx
    by_contra hne
    apply huL
    refine hL ?_ hx
    intro j
    by_cases hj : u j = false
    · by_contra h
      apply hne
      refine ⟨j, by simp [hj], ?_⟩
      rw [hj] at h
      cases hxj : x j
      · simp [hxj] at h
      · rfl
    · have : u j = true := by simpa using hj
      simp [this]
  · intro hx
    by_contra hxL
    obtain ⟨b, hxb, hb⟩ := (Set.toFinite {y : Word n | y ∉ L}).exists_le_maximal (a := x) hxL
    have hbm : b ∈ maxterms L := hb
    rw [hu] at hbm
    have hbu : b = u := hbm
    subst hbu
    obtain ⟨j, hj, hxj⟩ := hx
    have := hxb j
    simp at hj
    rw [hxj, hj] at this
    exact absurd this (by simp)

/-- MT4. An intersection of `q` disjunctions of variables has at most `q`
maxterms: every maxterm is the top word of one of the down-sets
`{x : x = 0 on T}`. -/
theorem maxterms_biInter_variableDisjunction_ncard_le (Ts : Finset (Finset (Fin n))) :
    (maxterms (⋂ T ∈ Ts, variableDisjunction T)).ncard ≤ Ts.card := by
  classical
  have hsub : maxterms (⋂ T ∈ Ts, variableDisjunction T) ⊆
      ↑(Ts.image fun T => (fun j => decide (j ∉ T) : Word n)) := by
    intro z hz
    have hz' : z ∉ ⋂ T ∈ Ts, variableDisjunction T := hz.1
    simp only [Set.mem_iInter, not_forall] at hz'
    obtain ⟨T, hT, hzT⟩ := hz'
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨T, hT, ?_⟩
    have hu : (fun j => decide (j ∉ T) : Word n) ∉ variableDisjunction T := by
      rintro ⟨j, hj, h⟩
      simp [hj] at h
    have huI : (fun j => decide (j ∉ T) : Word n) ∉ ⋂ T ∈ Ts, variableDisjunction T := by
      intro h
      exact hu (Set.mem_iInter₂.1 h T hT)
    have hzle : z ≤ (fun j => decide (j ∉ T) : Word n) := by
      intro j
      by_cases hj : j ∈ T
      · have : z j = false := by
          by_contra h
          exact hzT ⟨j, hj, by simpa using h⟩
        simp [this]
      · simp [hj]
    have := hz.2 huI hzle
    exact (le_antisymm hzle this).symm
  calc _ ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Ts.image fun T => (fun j => decide (j ∉ T) : Word n)).card := Set.ncard_coe_finset _
    _ ≤ _ := Finset.card_image_le

end GenLimit.PolynomialTimeMistakeBounded.Proofs
