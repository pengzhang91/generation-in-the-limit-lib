import GenLimit.Paper38_HallucinationRates.JointOrderedBreadth

/-! # The upper breadth bound from silent pair tokens and sparse box outputs -/

namespace GenLimit.HallucinationRates

open GenLimit.Support GenLimit.Generic GenLimit.KleinbergWei Filter
open PrescribedDensity
open scoped Classical Topology

private theorem filter_classical {α : Type*} (s : Finset α) (p : α → Prop)
    (d : DecidablePred p) :
    @Finset.filter α p d s = @Finset.filter α p (Classical.decPred p) s :=
  congrArg (fun h : DecidablePred p => @Finset.filter α p h s) (Subsingleton.elim _ _)

theorem joint_upper_breadth_of_silent_pairs (Q : BoxBudget) (θ : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (K : Set (BoxWord Q)) (L : Set (BoxWord halfBoxBudget)) (hL : L ∈ boxClass halfBoxBudget)
    (D : BinnedData (breadthBudget 1))
    (hT : (sumLanguage K (sumLanguage L (activeBinnedLanguage D))).Infinite)
    (G : FreshGenerator (JointWord Q halfBoxBudget)) (x : Stream (JointWord Q halfBoxBudget))
    (hzero : ∀ i,
      Sum.inr (Sum.inr (activeLayer i, D.label (activeLayer i), 0)) ∉ outputSet G x)
    (hbox : ∀ i, ((box halfBoxBudget i).filter
      (fun w => w ∈ L ∧ Sum.inr (Sum.inl w) ∈ outputSet G x)).card ≤ 1) :
    upperBreadthInOrder (jointAmbientOrder Q halfBoxBudget θ) G
      (sumLanguage K (sumLanguage L (activeBinnedLanguage D))) hT x ≤ θ / (1 + θ) := by
  let T := jointTargetRanks Q halfBoxBudget θ K L D
  let A := jointGeneratedRanks Q halfBoxBudget θ D G x
  let C : Set (BoxWord halfBoxBudget) :=
    {w | w ∈ L ∧ Sum.inr (Sum.inl w) ∈ outputSet G x}
  let B := Nat.nth (· ∈ otherPart θ) '' renameLanguage (boxWordEquivNat halfBoxBudget) C
  let R := sparsePart ∪ B
  have hB : Tendsto (ratio B) atTop (nhds 0) :=
    joint_high_correct_ranks_zero θ hθ₀ hθ₁ C (by
      intro i
      have h := hbox i
      simp only [C, Set.mem_setOf_eq, filter_classical] at h ⊢
      exact h)
  have hR : Tendsto (ratio R) atTop (nhds 0) := by
    have hsum := sparsePart_ratio_tendsto.add hB
    simp only [add_zero] at hsum
    apply hsum.congr'
    exact Eventually.of_forall (fun n =>
      (NthDensity.ratio_union_disjoint _ _ (sparsePart_disjoint_other_image θ _) n).symm)
  have hsub : A ∩ T ⊆ densePart θ ∪ R := by
    intro n hn
    by_cases hd : n ∈ densePart θ
    · exact Or.inl hd
    by_cases hs : n ∈ sparsePart
    · exact Or.inr (Or.inl hs)
    have ho : n ∈ otherPart θ := by
      rintro (h | h)
      · exact hd h
      · exact hs h
    let j := Nat.count (· ∈ otherPart θ) n
    have hj : Nat.nth (· ∈ otherPart θ) j = n := Nat.nth_count ho
    have he := jointSelect_high Q halfBoxBudget θ D j
    rw [hj] at he
    have hgen := hn.1
    change jointSelect Q halfBoxBudget θ D n ∈ outputSet G x at hgen
    rw [he] at hgen
    have ht := hn.2
    change jointSelect Q halfBoxBudget θ D n ∈
      sumLanguage K (sumLanguage L (activeBinnedLanguage D)) at ht
    rw [he] at ht
    change (boxWordEquivNat halfBoxBudget).symm j ∈ L at ht
    refine Or.inr (Or.inr ⟨j, ?_, hj⟩)
    exact ⟨(boxWordEquivNat halfBoxBudget).symm j, ⟨ht, hgen⟩,
      (boxWordEquivNat halfBoxBudget).apply_symm_apply j⟩
  have hp : ∀ i, Nat.nth (· ∈ densePart θ) (2 * i) ∉ A ∩ T := by
    intro i hi
    have he := jointSelect_pair Q halfBoxBudget θ D ⟨i, ⟨0, by omega⟩⟩
    simp only [Nat.add_zero] at he
    have h := hi.1
    change jointSelect Q halfBoxBudget θ D _ ∈ outputSet G x at h
    rw [he] at h
    exact hzero i h
  have hu := PairDensity.upper_of_pairs _ R (A ∩ T) (densePart_infinite θ) θ
    (densePart_ratio_tendsto θ hθ₀ hθ₁) hR hsub hp
  have hr := RelativeDensity.upperDensity_le_of_ambient T
    (jointTargetRanks_infinite Q halfBoxBudget θ K L D) A ((1 + θ) / 2) (θ / 2)
    (by linarith) (jointTargetRanks_density Q θ hθ₀ hθ₁ K L hL D) hu
  rw [joint_upperBreadth_eq]
  have he : (θ / 2) / ((1 + θ) / 2) = θ / (1 + θ) := by
    field_simp
  rwa [he] at hr

end GenLimit.HallucinationRates
