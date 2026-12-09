import GenLimit.Paper35_SpaceEfficientGeneration.Definitions
import Mathlib.Order.Extension.Linear

/-!
# P35 proofs: the orders `≺₁`, `≺₂` and the traversal

Blueprint ids `O1`–`O7`: Proposition 7, the topological relabeling of any
finite family for any strict order, the convergence of P31's last-guess run,
Proposition 8 and the two remarks on `≺₁`.
-/

namespace GenLimit.SpaceEfficientGeneration.Proofs

open GenLimit.SpaceEfficientGeneration GenLimit.BoundedMemory
open scoped symmDiff

universe u

/-- O1. Proposition 7: `≺₂` is a strict partial order on arbitrary sets. -/
theorem prec2_isStrictOrder (α : Type u) : IsStrictOrder (Set α) Prec2 := by
  sorry

/-- O2. Every finite family can be relisted in a topological order of a
strict order. -/
theorem exists_topological_relabeling {α : Type u} {N : ℕ} (r : Set α → Set α → Prop)
    [IsStrictOrder (Set α) r] (raw : Fin (N + 1) → Set α) :
    ∃ e : Equiv.Perm (Fin (N + 1)), IsTopologicallySorted r (raw ∘ e) := by
  sorry

variable {α : Type u} {N : ℕ}

/-- O3. P31's last-guess run from index `0` on a presentation of
`langs target` stabilizes at some `f ≤ target`; unless `f` is the last index,
every later example lies in `langs f`. -/
theorem orderedRun_converges (langs : Fin (N + 1) → Set α) (target : Fin (N + 1))
    (stream : ℕ → α) (hP : Generic.Presents stream (langs target)) :
    ∃ T f, (∀ t, T ≤ t → incrementalRun (orderedIncrementalLearner langs) 0 stream t = f) ∧
      f ≤ target ∧ (f = Fin.last N → f = target) ∧
        (f ≠ Fin.last N → ∀ t, T ≤ t → stream t ∈ langs f) := by
  sorry

/-- O4. In the situation of O3, `langs target \ langs f` is finite, and empty
when every string of the target recurs. -/
theorem orderedRun_limit_almost_contains (langs : Fin (N + 1) → Set α) (target : Fin (N + 1))
    (stream : ℕ → α) (hP : Generic.Presents stream (langs target)) :
    ∃ T f, (∀ t, T ≤ t → incrementalRun (orderedIncrementalLearner langs) 0 stream t = f) ∧
      f ≤ target ∧ (langs target \ langs f).Finite ∧
        ((∀ x ∈ langs target, {t | stream t = x}.Infinite) → langs target ⊆ langs f) := by
  sorry

/-- O5. Proposition 8 (p. 9). -/
theorem proposition_8 (langs : Fin (N + 1) → Set α)
    (hsorted : IsTopologicallySorted Prec2 langs) (target : Fin (N + 1)) (stream : ℕ → α)
    (hP : Generic.Presents stream (langs target)) :
    (∃ T f, ∀ t, T ≤ t →
        incrementalRun (orderedIncrementalLearner langs) 0 stream t = f ∧
          (langs f ∆ langs target).Finite) ∧
      ((∀ x ∈ langs target, {t | stream t = x}.Infinite) →
        ∃ T, ∀ t, T ≤ t →
          langs (incrementalRun (orderedIncrementalLearner langs) 0 stream t) = langs target) := by
  sorry

/-- O6. p. 8: with `≺₁`, recurring strings give identification. -/
theorem prec1_traversal_identifies_of_infinitely_often (langs : Fin (N + 1) → Set α)
    (hsorted : IsTopologicallySorted Prec1 langs) (target : Fin (N + 1)) (stream : ℕ → α)
    (hP : Generic.Presents stream (langs target))
    (hinf : ∀ x ∈ langs target, {t | stream t = x}.Infinite) :
    ∃ T, ∀ t, T ≤ t →
      langs (incrementalRun (orderedIncrementalLearner langs) 0 stream t) = langs target := by
  sorry

/-- O7. p. 8: with `≺₁`, the traversal can converge to a hypothesis with
infinitely many hallucinations (`L₀ = {0}`, `L₁ = ℕ \ {0}`,
`L₂ = {0} ∪ 2ℕ₊`, stream `0, 2, 4, …`). -/
theorem prec1_traversal_can_hallucinate :
    ∃ (langs : Fin 3 → Set ℕ) (target : Fin 3) (stream : ℕ → ℕ),
      IsTopologicallySorted Prec1 langs ∧ Generic.Presents stream (langs target) ∧
        ∃ T f, ∀ t, T ≤ t →
          incrementalRun (orderedIncrementalLearner langs) 0 stream t = f ∧
            (langs f \ langs target).Infinite := by
  sorry

end GenLimit.SpaceEfficientGeneration.Proofs
