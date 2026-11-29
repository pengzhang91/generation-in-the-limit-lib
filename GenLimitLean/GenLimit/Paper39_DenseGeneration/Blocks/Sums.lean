import GenLimit.Paper39_DenseGeneration.Blocks.Ownership
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Finite summation on the target prefix

Each target point has a unique block with trigger. Only finitely many such
blocks meet a finite cut, even when their creation times are arbitrarily late.
Summing a complete-block reward therefore costs at most the total cut mass
of the exceptional blocks.
-/

namespace GenLimit.DenseGeneration.Blocks

open scoped Classical BigOperators

variable {O : OracleFamily} (rule : Rule O) (a : ℕ → ℕ)

theorem prefix_partition (hi : Function.Injective a) (cut : Finset ℕ) (hcut : (cut : Set ℕ) ⊆ Set.range a) :
    ∃ R : Finset ℕ, (∀ t ∈ R, (augmented rule a t ∩ cut).Nonempty) ∧
      ∑ t ∈ R, (augmented rule a t ∩ cut).card = cut.card := by
  classical
  let owner (x : ℕ) := if h : ∃ t, x ∈ augmented rule a t then Nat.find h else 0
  have hxown {x : ℕ} (hx : x ∈ cut) : x ∈ augmented rule a (owner x) := by
    obtain ⟨v,hv⟩ := hcut hx
    obtain ⟨u,_,hu⟩ := covered rule a v
    have hex : ∃ t, x ∈ augmented rule a t := ⟨u,hv ▸ hu⟩
    simpa [owner,hex] using Nat.find_spec hex
  let R := cut.image owner
  refine ⟨R,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨x,Finset.mem_inter.mpr ⟨hxown hx,hx⟩⟩
  · have hdis : (R : Set ℕ).PairwiseDisjoint (fun t => augmented rule a t ∩ cut) := by
      intro t _ u _ htu
      exact (augmented_disjoint rule a hi htu).mono Finset.inter_subset_left Finset.inter_subset_left
    have he : R.biUnion (fun t => augmented rule a t ∩ cut) = cut := by
      apply Finset.Subset.antisymm (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨owner x,Finset.mem_image_of_mem _ hx,Finset.mem_inter.mpr ⟨hxown hx,hx⟩⟩
    rw [← Finset.card_biUnion hdis,he]

theorem total_credit (hi : Function.Injective a) (cut R bad : Finset ℕ) (D : Language)
    (γ : ℝ) (hγ : γ ≤ 1)
    (htotal : ∑ t ∈ R, (augmented rule a t ∩ cut).card = cut.card)
    (hgood : ∀ t ∈ R, t ∉ bad → γ * (augmented rule a t ∩ cut).card ≤
      ((blockSet rule a t ∩ cut.filter (· ∈ D)).card : ℝ)) :
    γ * (cut.card : ℝ) ≤ (cut.filter (· ∈ D)).card +
      (∑ t ∈ R.filter (· ∈ bad), (augmented rule a t ∩ cut).card : ℕ) := by
  classical
  let win (t : ℕ) := blockSet rule a t ∩ cut.filter (· ∈ D)
  let mass (t : ℕ) := (augmented rule a t ∩ cut).card
  have hdis : (R : Set ℕ).PairwiseDisjoint win := by
    intro t _ u _ htu
    exact (augmented_disjoint rule a hi htu).mono (Finset.inter_subset_left.trans (block_subset_augmented rule a t))
      (Finset.inter_subset_left.trans (block_subset_augmented rule a u))
  have hw : ∑ t ∈ R,(win t).card ≤ (cut.filter (· ∈ D)).card := by
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hle (t : ℕ) (ht : t ∈ R) : γ * (mass t : ℝ) ≤ (win t).card + (if t ∈ bad then (mass t : ℝ) else 0) := by
    by_cases hb : t ∈ bad
    · simp only [if_pos hb]
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg (mass t) : (0:ℝ) ≤ _) hγ, Nat.cast_nonneg (α := ℝ) (win t).card]
    · simpa only [if_neg hb,add_zero] using hgood t ht hb
  calc
    _ = ∑ t ∈ R, γ * (mass t : ℝ) := by rw [← Finset.mul_sum,← Nat.cast_sum,← htotal]
    _ ≤ _ := Finset.sum_le_sum hle
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Nat.cast_sum,← Nat.cast_sum]
      exact add_le_add_right (Nat.cast_le.mpr hw) _

end GenLimit.DenseGeneration.Blocks
