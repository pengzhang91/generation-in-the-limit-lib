import GenLimit.Paper34_PolynomialTimeMistakeBounded.Proofs.Staged
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic

/-!
# Paper 34 proofs: the random-permutation adversary of Proposition 23

Source: Jimenez, Kozachinskiy, Opazo, arXiv:2606.16077v3, pp. 14–15.

The paper averages over a uniformly random permutation `π` of the `Q` pierceable
sets. Here the average is a count over `Equiv.Perm (Fin Q)` (`π` sends a
position to an index):

* RA1 (conditional uniformity as counting). If an index `f π` depends only on
  the first `i` positions of `π` and is not among them, its position is
  uniform on the remaining `Q - i` positions; so it lies in the last `p`
  positions for exactly a `p / (Q - i)` fraction of the permutations. Proof:
  composing `π` with a transposition of two positions `≥ i` keeps `f π` and
  moves its position.
* RA2 (the staged play). For each `π` the adversary lists
  `A_k = ⋂_{l ≥ k} B_{π l}` stage by stage up to `k = Q - p`; at the end of
  stage `i < Q - p` the output misses some unpierced `B_{f i π}`, and it is a
  mistake whenever that index survives to the last `p` positions.
-/

namespace GenLimit.PolynomialTimeMistakeBounded.Proofs

open GenLimit.Generic GenLimit.PolynomialTimeMistakeBounded

universe u

variable {α : Type u}

/-- RA1. Counting form of the paper's conditional-uniformity step. -/
theorem card_perm_late_mul {Q i p : ℕ} (hip : i + p ≤ Q) (f : Equiv.Perm (Fin Q) → Fin Q)
    (hdep : ∀ π π' : Equiv.Perm (Fin Q), (∀ l : Fin Q, (l : ℕ) < i → π l = π' l) → f π = f π')
    (hfree : ∀ (π : Equiv.Perm (Fin Q)) (l : Fin Q), (l : ℕ) < i → π l ≠ f π) :
    (Q - i) * (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ)).card =
      p * Q.factorial := by
  sorry

/-- RA2. The staged adversary for one permutation. Against a fixed generator, the
index functions `f i` depend only on the first `i` positions and avoid them,
and for every `π` some language of `F` (the intersection of the sets at the
last `p` positions) has a listing on which every stage `i < Q - p` whose index
lies in the last `p` positions is a mistake. `0 < Q` is needed for `f` to exist
(`Fin 0` is empty); the case `Q = 0` of Proposition 23 is trivial. -/
theorem rich_stage_play [Fintype α] [Nonempty α] (F : Generic.LanguageClass α) {p Q : ℕ}
    (hQ : 0 < Q) (hpQ : p ≤ Q) {B : Fin Q → Set α} (hB : Pierceable B)
    (hF : ∀ T : Finset (Fin Q), T.card = p → (⋂ j ∈ T, B j) ∈ F) (G : Generic.Generator α) :
    ∃ f : ℕ → Equiv.Perm (Fin Q) → Fin Q,
      (∀ i (π π' : Equiv.Perm (Fin Q)), (∀ l : Fin Q, (l : ℕ) < i → π l = π' l) →
        f i π = f i π') ∧
      (∀ i, i < Q → ∀ (π : Equiv.Perm (Fin Q)) (l : Fin Q), (l : ℕ) < i → π l ≠ f i π) ∧
      ∀ π : Equiv.Perm (Fin Q), ∃ L ∈ F, ∃ x m, ListsExactly x L m ∧
        ((Finset.range (Q - p)).filter fun i => Q - p ≤ (π.symm (f i π) : ℕ)).card ≤
          mistakes G L x m := by
  sorry

/-- RA3. The paper's sum `p/Q + p/(Q-1) + ⋯ + p/(p+1)` as a sum over stages. -/
theorem sum_stages_eq_harmonic_tail {p Q : ℕ} (hpQ : p ≤ Q) :
    ∑ i ∈ Finset.range (Q - p), (1 : ℝ) / ((Q - i : ℕ) : ℝ) = ∑ j ∈ Finset.Ioc p Q, (1 : ℝ) / j := by
  sorry

end GenLimit.PolynomialTimeMistakeBounded.Proofs
