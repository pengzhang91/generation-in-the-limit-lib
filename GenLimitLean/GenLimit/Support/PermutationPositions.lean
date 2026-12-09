import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Positions in a uniformly random permutation

A permutation `π : Equiv.Perm (Fin Q)` sends a position to an index. Suppose an
index `f π` is determined by the first `i` positions of `π` (`π 0, …, π (i-1)`)
and is never one of them. Then, as `π` ranges over all `Q!` permutations, the
position `π⁻¹ (f π)` of that index is uniform on the remaining `Q - i`
positions. `card_perm_late_mul` states the consequence used for random
adversaries (first in the lower bound of Proposition 23 of P34, Jimenez,
Kozachinskiy and Opazo): the index lies in the last `p` positions for exactly
`p · Q! / (Q - i)` permutations.

Proof: composing `π` with the transposition of two positions `≥ i` keeps the
first `i` positions, hence `f π`, and moves the position of `f π`; so all
`Q - i` fibres have the same size.
-/

namespace GenLimit.Support.PermutationPositions

/-- If an index `f π` depends only on the first `i` positions of `π` and is never
among them, then it sits in the last `p` positions (`i + p ≤ Q`) for exactly a
`p / (Q - i)` fraction of the `Q!` permutations. -/
theorem card_perm_late_mul {Q i p : ℕ} (hip : i + p ≤ Q) (f : Equiv.Perm (Fin Q) → Fin Q)
    (hdep : ∀ π π' : Equiv.Perm (Fin Q), (∀ l : Fin Q, (l : ℕ) < i → π l = π' l) → f π = f π')
    (hfree : ∀ (π : Equiv.Perm (Fin Q)) (l : Fin Q), (l : ℕ) < i → π l ≠ f π) :
    (Q - i) * (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ)).card =
      p * Q.factorial := by
  classical
  have hcardge : ∀ a : ℕ, (Finset.univ.filter fun q : Fin Q => a ≤ (q : ℕ)).card = Q - a := by
    intro a
    rw [← Nat.card_Ico a Q]
    apply Finset.card_bij (fun (q : Fin Q) _ => (q : ℕ))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [hq, q.2]
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  let c : Fin Q → ℕ := fun q => (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => π.symm (f π) = q).card
  have hzero : ∀ q : Fin Q, (q : ℕ) < i → c q = 0 := by
    intro q hq
    simp only [c, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
    intro π hπ
    apply hfree π q hq
    rw [← hπ]; simp
  have hfib : ∀ q q' : Fin Q, i ≤ (q : ℕ) → i ≤ (q' : ℕ) → c q = c q' := by
    intro q q' hq hq'
    apply Finset.card_nbij' (fun π => π * Equiv.swap q q') (fun π => π * Equiv.swap q q')
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      have hf : f (π * Equiv.swap q q') = f π := by
        apply hdep
        intro l hl
        have h1 : l ≠ q := fun h => by rw [h] at hl; omega
        have h2 : l ≠ q' := fun h => by rw [h] at hl; omega
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hf]
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hπ]
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      have hf : f (π * Equiv.swap q q') = f π := by
        apply hdep
        intro l hl
        have h1 : l ≠ q := fun h => by rw [h] at hl; omega
        have h2 : l ≠ q' := fun h => by rw [h] at hl; omega
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hf]
      simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hπ]
    · intro π _; simp [mul_assoc]
    · intro π _; simp [mul_assoc]
  have htot : Q.factorial = ∑ q : Fin Q, c q := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin Q))))
      (t := (Finset.univ : Finset (Fin Q))) (f := fun π => π.symm (f π))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
    exact this
  have hN : (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ)).card =
      ∑ q ∈ Finset.univ.filter (fun q : Fin Q => Q - p ≤ (q : ℕ)), c q := by
    obtain ⟨N, hNdef⟩ : ∃ N : Finset (Equiv.Perm (Fin Q)), N = Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ) := ⟨_, rfl⟩
    obtain ⟨T, hTdef⟩ : ∃ T : Finset (Fin Q), T = Finset.univ.filter (fun q : Fin Q => Q - p ≤ (q : ℕ)) := ⟨_, rfl⟩
    have hH : ∀ π ∈ N, (fun π : Equiv.Perm (Fin Q) => π.symm (f π)) π ∈ T := by
      intro π hπ
      rw [hNdef, Finset.mem_filter] at hπ
      rw [hTdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hπ.2⟩
    have := Finset.card_eq_sum_card_fiberwise hH
    rw [← hNdef, ← hTdef]
    rw [this]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' : Q - p ≤ (q : ℕ) := by
      rw [hTdef, Finset.mem_filter] at hq; exact hq.2
    show _ = (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => π.symm (f π) = q).card
    congr 1
    ext π
    rw [hNdef]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by rw [h]; exact hq', h⟩
  rcases Nat.lt_or_ge i Q with hiQ | hiQ
  · set c0 := c ⟨i, hiQ⟩ with hc0
    have hc : ∀ q : Fin Q, c q = if i ≤ (q : ℕ) then c0 else 0 := by
      intro q
      split_ifs with h
      · exact hfib q ⟨i, hiQ⟩ h le_rfl
      · exact hzero q (by omega)
    have h1 : Q.factorial = (Q - i) * c0 := by
      rw [htot]
      simp only [hc]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcardge]
    have h2 : (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - p ≤ (π.symm (f π) : ℕ)).card =
        p * c0 := by
      rw [hN]
      have : ∀ q ∈ Finset.univ.filter (fun q : Fin Q => Q - p ≤ (q : ℕ)), c q = c0 := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [hc q, if_pos (by omega)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hcardge]
      congr 1
      omega
    rw [h2, h1]
    ring
  · have hp : p = 0 := by omega
    subst hp
    have : (Finset.univ.filter fun π : Equiv.Perm (Fin Q) => Q - 0 ≤ (π.symm (f π) : ℕ)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _
      have := (π.symm (f π)).2
      omega
    rw [this]
    simp

end GenLimit.Support.PermutationPositions
