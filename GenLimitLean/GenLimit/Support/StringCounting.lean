import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.DFA
import Mathlib.Data.Finite.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting strings by length, and the geometric sums that bound them

Paper-independent facts:

* over an alphabet of size `k` there are exactly `k^i` strings of length `i`
  (`encard_length_eq`);
* `1 + k + ⋯ + kⁿ ≤ 2 kⁿ` for `k ≥ 2` (`geom_sum_le_two_mul`) and
  `1 + k + ⋯ + kⁿ ≤ (k + 1)ⁿ` for every `k` (`geom_sum_le_succ_pow`).
-/

namespace GenLimit.Support.StringCounting

universe u

section Strings

variable (σ : Type u)

/-- There are `k^i` strings of length `i` over an alphabet of size `k`. -/
theorem encard_length_eq [Fintype σ] (i : ℕ) :
    {x : List σ | x.length = i}.encard = ((Fintype.card σ ^ i : ℕ) : ℕ∞) := by
  have h : ({x : List σ | x.length = i} : Set (List σ)).encard =
      ENat.card (List.Vector σ i) := rfl
  rw [h, ENat.card_eq_coe_fintype_card, card_vector]

end Strings

/-- For `k ≥ 2`, `1 + k + ⋯ + kⁿ ≤ 2 kⁿ`. -/
theorem geom_sum_le_two_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ 2 * k ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 * k ^ n ≤ k ^ (n + 1) := by
      rw [pow_succ]; nlinarith [Nat.zero_le (k ^ n)]
    omega

/-- `1 + k + ⋯ + kⁿ ≤ (k + 1)ⁿ`. -/
theorem geom_sum_le_succ_pow (k n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), k ^ i ≤ (k + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hk : k ^ (n + 1) ≤ k * (k + 1) ^ n := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) n)
    have he : (k + 1) ^ (n + 1) = k * (k + 1) ^ n + (k + 1) ^ n := by ring
    omega

end GenLimit.Support.StringCounting
