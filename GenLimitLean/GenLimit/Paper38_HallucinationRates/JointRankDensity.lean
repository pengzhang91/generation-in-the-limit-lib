import GenLimit.Paper38_HallucinationRates.JointOrder
import GenLimit.Paper38_HallucinationRates.BoxRankDensity
import GenLimit.Support.Asymptotics.NthDensity

/-! # The target density in the fixed joint rank order

Pair-token ranks all belong to the target. Half of the high-box ranks do,
asymptotically. All other target ranks lie in the sparse part. The resulting
target density is `(1 + θ) / 2`, even when `θ` is an endpoint.
-/

namespace GenLimit.HallucinationRates

open GenLimit.Support Filter
open PrescribedDensity
open scoped Classical Topology

theorem jointTargetRanks_pair_mem (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) (s : ActivePairPosition) :
    Nat.nth (· ∈ densePart θ) (2 * s.1 + s.2.val) ∈ jointTargetRanks Q F θ K L D := by
  change jointSelect Q F θ D _ ∈ sumLanguage K (sumLanguage L (activeBinnedLanguage D))
  rw [jointSelect_pair]
  have h := activeWord_mem D (activePositionSplit.symm (.inl s))
  rw [activeWord_pair] at h
  exact h

theorem densePart_subset_jointTargetRanks (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) :
    densePart θ ⊆ jointTargetRanks Q F θ K L D := by
  intro n hn
  let j := Nat.count (· ∈ densePart θ) n
  let s : ActivePairPosition := ⟨j / 2, ⟨j % 2, Nat.mod_lt _ (by omega)⟩⟩
  have he : 2 * s.1 + s.2.val = j := by dsimp [s]; omega
  have h := jointTargetRanks_pair_mem Q F θ K L D s
  rw [he, show Nat.nth (· ∈ densePart θ) j = n from Nat.nth_count hn] at h
  exact h

theorem jointTargetRanks_other_iff (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) (n : ℕ) :
    Nat.nth (· ∈ otherPart θ) n ∈ jointTargetRanks Q F θ K L D ↔
      n ∈ renameLanguage (boxWordEquivNat F) L := by
  change jointSelect Q F θ D _ ∈ sumLanguage K (sumLanguage L (activeBinnedLanguage D)) ↔
    n ∈ renameLanguage (boxWordEquivNat F) L
  rw [jointSelect_high]
  change (boxWordEquivNat F).symm n ∈ L ↔ _
  simpa only [Equiv.apply_symm_apply] using
    (mem_renameLanguage_iff (boxWordEquivNat F) L ((boxWordEquivNat F).symm n)).symm

theorem jointTargetRanks_agree_off_sparse (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1)) (n : ℕ) (hn : n ∉ sparsePart) :
    n ∈ jointTargetRanks Q F θ K L D ↔
      n ∈ densePart θ ∪ (Nat.nth (· ∈ otherPart θ) '' renameLanguage (boxWordEquivNat F) L) := by
  by_cases hd : n ∈ densePart θ
  · exact iff_of_true (densePart_subset_jointTargetRanks Q F θ K L D hd) (Or.inl hd)
  · have ho : n ∈ otherPart θ := by
      rintro (h | h)
      · exact hd h
      · exact hn h
    constructor
    · intro h
      refine Or.inr ⟨Nat.count (· ∈ otherPart θ) n, ?_, Nat.nth_count ho⟩
      apply (jointTargetRanks_other_iff Q F θ K L D _).mp
      rwa [Nat.nth_count ho]
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact False.elim (hd h)
      · exact (jointTargetRanks_other_iff Q F θ K L D j).mpr hj

theorem densePart_disjoint_other_image (θ : ℝ) (A : Set ℕ) :
    Disjoint (densePart θ) (Nat.nth (· ∈ otherPart θ) '' A) := by
  apply Set.disjoint_left.mpr
  rintro n hn ⟨j, _, rfl⟩
  exact Nat.nth_mem_of_infinite (otherPart_infinite θ) j (Or.inl hn)

theorem sparsePart_disjoint_other_image (θ : ℝ) (A : Set ℕ) :
    Disjoint sparsePart (Nat.nth (· ∈ otherPart θ) '' A) := by
  apply Set.disjoint_left.mpr
  rintro n hn ⟨j, _, rfl⟩
  exact Nat.nth_mem_of_infinite (otherPart_infinite θ) j (Or.inr hn)

theorem jointTargetRanks_density (Q : BoxBudget) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (K : Set (BoxWord Q)) (L : Set (BoxWord halfBoxBudget))
    (hL : L ∈ boxClass halfBoxBudget) (D : BinnedData (breadthBudget 1)) :
    Tendsto (ratio (jointTargetRanks Q halfBoxBudget θ K L D)) atTop (nhds ((1 + θ) / 2)) := by
  let B := Nat.nth (· ∈ otherPart θ) '' renameLanguage (boxWordEquivNat halfBoxBudget) L
  have hB : Tendsto (ratio B) atTop (nhds ((1 / 2) * (1 - θ))) :=
    NthDensity.ratio_image_tendsto _ _ (otherPart_infinite θ) _ _
      (otherPart_ratio_tendsto θ hθ₀ hθ₁) (halfBox_rank_density L hL)
  have hsum := (densePart_ratio_tendsto θ hθ₀ hθ₁).add hB
  have hu : Tendsto (ratio (densePart θ ∪ B)) atTop (nhds ((1 + θ) / 2)) := by
    have he : θ + (1 / 2 : ℝ) * (1 - θ) = (1 + θ) / 2 := by ring
    rw [he] at hsum
    apply hsum.congr'
    exact Eventually.of_forall (fun n =>
      (NthDensity.ratio_union_disjoint _ _ (densePart_disjoint_other_image θ _) n).symm)
  exact ratio_tendsto_of_agree_off _ _ sparsePart _
    (jointTargetRanks_agree_off_sparse Q halfBoxBudget θ K L D) hu sparsePart_ratio_tendsto

theorem joint_high_correct_ranks_zero (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (A : Set (BoxWord halfBoxBudget)) (hA : ∀ i, ((box halfBoxBudget i).filter (· ∈ A)).card ≤ 1) :
    Tendsto (ratio (Nat.nth (· ∈ otherPart θ) '' renameLanguage (boxWordEquivNat halfBoxBudget) A))
      atTop (nhds 0) := by
  have hAz := boxRanks_one_per_box_zero halfBoxBudget slowBoxSize_tendsto A hA
  simpa using NthDensity.ratio_image_tendsto _ _ (otherPart_infinite θ) _ _
    (otherPart_ratio_tendsto θ hθ₀ hθ₁) hAz

end GenLimit.HallucinationRates
