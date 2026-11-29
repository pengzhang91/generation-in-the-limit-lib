import GenLimit.Paper39_DenseGeneration.Randomized.Foci
import GenLimit.Paper39_DenseGeneration.MultiOrder.SmallBlocks

/-! # Total mass of small one-order blocks (Lemma C.5) -/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MultiOrder
open scoped Classical BigOperators

theorem lemma_C_5 (O : OracleFamily) (π : (r m : ℕ) → Equiv.Perm (Fin m))
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let rule := variableRule O π
    let width := fun t => variableSize (O.language (decision rule a t).focus) (bannedAt rule a t)
    ∃ U, ∀ n T (S : Finset ℕ),
      let cut := headSet (Equiv.refl ℕ) (O.language z) n
      (∀ t ∈ S, U ≤ t ∧ (∃ x ∈ augmented rule a t, x ∈ cut) ∧ width t < T) →
      ∑ t ∈ S, (augmented rule a t ∩ cut).card ≤
        (∑ b ∈ Finset.Ico 1 T, (b+1)*(2*b-1))*(2*Nat.log2 n+1) := by
  intro rule width
  let σ := Equiv.refl ℕ
  let orders (_ : Fin (0+1)) := σ
  have hw (t : ℕ) : width t = variableWidth (rankAt orders rule a t) := by
    obtain ⟨i,he⟩ := leastRank_attained orders (O.language (decision rule a t).focus) (eligibleAt rule a t)
    exact congrArg variableWidth he
  obtain ⟨U,hU⟩ := lemma_C_3 O π hp hi
  refine ⟨U,?_⟩
  intro n T S cut hS
  have htick (t : ℕ) (ht : t ∈ S) : tick rule a t = true := by
    obtain ⟨x,hx,_⟩ := (hS t ht).2.1
    exact creation_of_point rule a hx
  have hshape (t : ℕ) (ht : t ∈ S) :
      blockSet rule a t = headSet σ (eligibleAt rule a t) (width t) := by
    ext x
    exact (single_block_spec O variableSize variableSize_pos (fun r _ _ => π r _) a t (htick t ht) _).trans
      (head_mem_iff σ (eligibleAt_infinite rule a t) _ _).symm
  have h := sqrt_small_sum orders rule a hi S cut T (2*Nat.log2 n+1) (·+1)
    (hU n S (fun t ht => ⟨(hS t ht).1,(hS t ht).2.1⟩)) (fun t ht _ => by
      rw [hshape t ht]
      exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (variableSize_pos _ _),rfl⟩)
    (fun t ht => hw t ▸ (hS t ht).2.2) (fun t ht => by
      have hc := (Finset.card_le_card (augmented_subset rule a t)).trans (Finset.card_insert_le ..)
      rw [hshape t ht,head_card σ (eligibleAt_infinite rule a t),hw t] at hc
      exact (Finset.card_le_card Finset.inter_subset_left).trans hc)
  simpa only [zero_add,mul_one] using h

end GenLimit.DenseGeneration.Randomized
