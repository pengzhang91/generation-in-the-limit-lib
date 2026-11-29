import GenLimit.Paper38_HallucinationRates.JointRankDensity
import GenLimit.Paper38_HallucinationRates.OrderedBreadth
import GenLimit.Support.Asymptotics.RelativeBounds

/-! # Relative breadth in the fixed joint order and its positive pair bound -/

namespace GenLimit.HallucinationRates

open GenLimit.Support GenLimit.Generic GenLimit.KleinbergWei Filter
open PrescribedDensity
open scoped Classical Topology

def jointGeneratedRanks (Q F : BoxBudget) (θ : ℝ) (D : BinnedData (breadthBudget 1))
    (G : FreshGenerator (JointWord Q F)) (x : Stream (JointWord Q F)) : Set ℕ :=
  {n | jointSelect Q F θ D n ∈ outputSet G x}

theorem joint_lowerBreadth_eq (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1))
    (hT : (sumLanguage K (sumLanguage L (activeBinnedLanguage D))).Infinite)
    (G : FreshGenerator (JointWord Q F)) (x : Stream (JointWord Q F)) :
    lowerBreadthInOrder (jointAmbientOrder Q F θ) G
      (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) hT x =
      (OrderedLanguage.increasing (jointTargetRanks Q F θ K L D)
        (jointTargetRanks_infinite Q F θ K L D)).lowerDensity (jointGeneratedRanks Q F θ D G x) := by
  unfold lowerBreadthInOrder lowerBreadth
  simp only [joint_ordered_target_image]
  rw [IncreasingImage.lowerDensity_eq (joint_ordered_select_strictMono Q F θ D)
    _ (jointTargetRanks_infinite Q F θ K L D)]
  congr 1
  ext n
  exact outputSet_rename_mem (jointAmbientOrder Q F θ) G x (jointSelect Q F θ D n)

theorem joint_upperBreadth_eq (Q F : BoxBudget) (θ : ℝ) (K : Set (BoxWord Q))
    (L : Set (BoxWord F)) (D : BinnedData (breadthBudget 1))
    (hT : (sumLanguage K (sumLanguage L (activeBinnedLanguage D))).Infinite)
    (G : FreshGenerator (JointWord Q F)) (x : Stream (JointWord Q F)) :
    upperBreadthInOrder (jointAmbientOrder Q F θ) G
      (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) hT x =
      (OrderedLanguage.increasing (jointTargetRanks Q F θ K L D)
        (jointTargetRanks_infinite Q F θ K L D)).upperDensity (jointGeneratedRanks Q F θ D G x) := by
  unfold upperBreadthInOrder upperBreadth
  simp only [joint_ordered_target_image]
  rw [IncreasingImage.upperDensity_eq (joint_ordered_select_strictMono Q F θ D)
    _ (jointTargetRanks_infinite Q F θ K L D)]
  congr 1
  ext n
  exact outputSet_rename_mem (jointAmbientOrder Q F θ) G x (jointSelect Q F θ D n)

theorem joint_lower_breadth_of_pairs (Q : BoxBudget) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (K : Set (BoxWord Q)) (L : Set (BoxWord halfBoxBudget)) (hL : L ∈ boxClass halfBoxBudget)
    (D : BinnedData (breadthBudget 1))
    (hT : (sumLanguage K (sumLanguage L (activeBinnedLanguage D))).Infinite)
    (G : FreshGenerator (JointWord Q halfBoxBudget)) (x : Stream (JointWord Q halfBoxBudget))
    (hpair : ∀ i,
      Sum.inr (Sum.inr (activeLayer i, D.label (activeLayer i), 0)) ∈ outputSet G x ∨
      Sum.inr (Sum.inr (activeLayer i, D.label (activeLayer i), 1)) ∈ outputSet G x) :
    θ / (1 + θ) ≤ lowerBreadthInOrder (jointAmbientOrder Q halfBoxBudget θ) G
      (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) hT x := by
  let T := jointTargetRanks Q halfBoxBudget θ K L D
  let A := jointGeneratedRanks Q halfBoxBudget θ D G x
  have hp : ∀ i, Nat.nth (· ∈ densePart θ) (2 * i) ∈ A ∩ T ∨
      Nat.nth (· ∈ densePart θ) (2 * i + 1) ∈ A ∩ T := by
    intro i
    have ht0 := jointTargetRanks_pair_mem Q halfBoxBudget θ K L D ⟨i, ⟨0, by omega⟩⟩
    have ht1 := jointTargetRanks_pair_mem Q halfBoxBudget θ K L D ⟨i, ⟨1, by omega⟩⟩
    have hs0 := jointSelect_pair Q halfBoxBudget θ D ⟨i, ⟨0, by omega⟩⟩
    have hs1 := jointSelect_pair Q halfBoxBudget θ D ⟨i, ⟨1, by omega⟩⟩
    simp only [Nat.add_zero] at ht0 hs0
    rcases hpair i with h0 | h1
    · left
      refine ⟨?_, ht0⟩
      change jointSelect Q halfBoxBudget θ D _ ∈ outputSet G x
      rw [hs0]
      exact h0
    · right
      refine ⟨?_, ht1⟩
      change jointSelect Q halfBoxBudget θ D _ ∈ outputSet G x
      rw [hs1]
      exact h1
  have hl := PairDensity.lower_of_pairs _ _ (densePart_infinite θ) θ
    (densePart_ratio_tendsto θ hθ₀ hθ₁) hp
  have hr := RelativeDensity.lowerDensity_ge_of_ambient T (jointTargetRanks_infinite Q halfBoxBudget θ K L D)
    A ((1 + θ) / 2) (θ / 2) (by linarith) (jointTargetRanks_density Q θ hθ₀ hθ₁ K L hL D) hl
  rw [joint_lowerBreadth_eq]
  have he : (θ / 2) / ((1 + θ) / 2) = θ / (1 + θ) := by
    field_simp
  rwa [he] at hr

end GenLimit.HallucinationRates
