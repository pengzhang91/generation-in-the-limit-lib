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
  sorry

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
  sorry

/-- MT3. A monotone function with a single maxterm `u` is the disjunction of the
variables where `u` is 0. -/
theorem eq_variableDisjunction_of_maxterms {L : Generic.Language (Word n)} (hL : IsUpperSet L)
    {u : Word n} (hu : maxterms L = {u}) :
    L = variableDisjunction (Finset.univ.filter fun j => u j = false) := by
  sorry

/-- MT4. An intersection of `q` disjunctions of variables has at most `q`
maxterms: every maxterm is the top word of one of the down-sets
`{x : x = 0 on T}`. -/
theorem maxterms_biInter_variableDisjunction_ncard_le (Ts : Finset (Finset (Fin n))) :
    (maxterms (⋂ T ∈ Ts, variableDisjunction T)).ncard ≤ Ts.card := by
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
