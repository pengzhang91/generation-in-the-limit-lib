import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupReward
import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupCoverage

/-! # The conditional complete-head estimate of Lemma E.4 -/

namespace GenLimit.DenseGeneration.MultiOrder

open Randomized Blocks MeasureTheory
open scoped Classical BigOperators

variable {k : ℕ} (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)

private theorem cross_le (A : Language) (hA : A.Infinite) (b g : ℕ) (hb : 0 < b) (hg : 0 < g)
    (i : Fin (k+1)) (q : ℕ) :
    let P := partition orders hA hb hg
    1 ≤ groupCross (k+1) b g ∧ (crossingNumber P (orders i).symm q : ℝ) ≤ groupCross (k+1) b g := by
  intro P
  let M := (padded orders A b g).card
  have hM := (padded_size_bounds orders hA (b := b) hg).2
  have hk : 1 ≤ ((k+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have hnn : 0 ≤ 1-1/((k+1 : ℕ):ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hk (by positivity))
  let ratio : ℝ := (((k+1 : ℕ):ℝ)*b+g)/g
  have hratio : 1 ≤ ratio := by
    apply (le_div_iff₀ hg').mpr
    have hn : 0 ≤ ((k+1 : ℕ):ℝ)*b := by positivity
    linarith
  refine ⟨?_,?_⟩
  · exact (show (1:ℝ) ≤ 4 by norm_num).trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hratio hnn))
  · apply ((partition_spec orders hA hb hg).2.2 i q).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow (by positivity) _ hnn
    apply (le_div_iff₀ hg').mpr
    have hz : M/g*g ≤ (k+1)*b+g := (Nat.div_mul_le_self ..).trans hM.le
    exact_mod_cast hz

/-- The pre-creation history, target and target-order cut are fixed before
drawing the next row of priorities. -/
theorem lemma_E_4 (a : ℕ → ℕ) {z : ℕ} (hp : Presents a (O.language z))
    (c : ℕ) (book : Book) (i : Fin (k+1)) (n : ℕ) (hc : Creates a c book) :
    let f := focusOf O a c book
    let ban := banOf a c book
    let F := O.language f
    let A := F \ (ban : Set ℕ)
    let m := leastRank orders F A
    let sz := groupedSizes m
    let S := padded orders A sz.1 sz.2
    let cut := headSet (orders i) (O.language z) n
    let rules := groupedSampledRule O orders
    let μ := PriorityLaw.law (Finset.card (α := ℕ))
    let E := {ω | run (rules ω) a c = book}
    (S : Set ℕ) ⊆ O.language z → CompleteHead (orders i) S sz.1 cut →
      μ.real E * (groupedFactor (k+1) m * (augmentedBody a c book S ∩ cut).card) ≤
        ∫ ω in E, won a (fun t ω => output (rules ω) a t) (S ∩ cut) ω ∂μ := by
  intro f ban F A m sz S cut rules μ E hsub hcomplete
  let P := partAt O orders f ban
  let σ := orders i
  let q := σ.symm (orderedAt σ (O.language z) n)
  let b := sz.1
  let g := sz.2
  let κ := groupCross (k+1) b g
  let full := P.parts.filter (· ⊆ cut)
  let aug := augmentedBody a c book S
  let M := (aug ∩ cut).card
  have hbg := groupedSizes_pos m (leastRank_pos orders F A)
  have hA : A.Infinite := (O.infinite' f).diff ban.finite_toSet
  have hs (G : Finset ℕ) (hG : G ∈ P.parts) : G.card = g := (partition_spec orders hA hbg.1 hbg.2).2.1 G hG
  have hhead : b ≤ M := by
    have hS : headSet σ A b ⊆ S := (head_subset_heads orders A b i).trans (heads_subset_padded orders A b g)
    rw [← head_card σ hA b]
    apply Finset.card_le_card
    intro x hx
    have haug : S ⊆ aug := by dsimp [aug,augmentedBody]; split_ifs <;> simp
    have hh : x ∈ finiteHead σ S b := (finiteHead_padded orders hA b g i).symm ▸ hx
    exact Finset.mem_inter.mpr ⟨haug (hS hx),hcomplete hh⟩
  have hau : M ≤ (S ∩ cut).card+1 := by
    have hh : aug ∩ cut ⊆ insert (a c) (S ∩ cut) := by
      intro x hx
      obtain ⟨hx,hcut⟩ := Finset.mem_inter.mp hx
      by_cases he : x = a c
      · exact Finset.mem_insert.mpr (Or.inl he)
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_inter.mpr ⟨?_,hcut⟩
        change x ∈ (if a c ∈ reserved book.blocks then S else insert (a c) S) at hx
        split_ifs at hx <;> first | exact hx | exact (Finset.mem_insert.mp hx).resolve_left he
    exact (Finset.card_le_card hh).trans (Finset.card_insert_le ..)
  obtain ⟨hκ,hcross⟩ := cross_le orders A hA b g hbg.1 hbg.2 i q
  have hgeom := augmented_group_mass P σ.symm q g b hbg.2 hbg.1 (fun x hx =>
    head_cutoff_iff σ (O.infinite' z) n (hsub hx)) hs hau hhead κ hκ hcross
  have hψ := groupRatio_nonneg g hbg.2
  have hr : groupedFactor (k+1) m * M ≤ groupRatio g * (∑ G ∈ full, G.card : ℕ) := by
    change (groupRatio g * (1-κ*g/b)) * M ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgeom hψ
  let out := fun t ω => output (rules ω) a t
  have ho (t : ℕ) : Measurable (out t) := measurable_output rules (measurable_groupedRule O orders) a t
  have hsum (ω : GroupedSeed) : ∑ G ∈ full, won a out G ω ≤ won a out (S ∩ cut) ω := by
    let D := GeneratorFirst a (fun t => out t ω)
    let W (G : Finset ℕ) := G.filter (· ∈ D)
    have hdis : (full : Set (Finset ℕ)).PairwiseDisjoint W := fun _ hG _ hH hn =>
      (P.disjoint (Finset.mem_filter.mp hG).1 (Finset.mem_filter.mp hH).1 hn).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle : full.biUnion W ⊆ (S ∩ cut).filter (· ∈ D) := by
      intro x hx
      obtain ⟨G,hG,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hpart,hc⟩ := Finset.mem_filter.mp hG
      obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨P.subset hpart hx,hc hx⟩,hd⟩
    change ∑ G ∈ full, ((W G).card : ℝ) ≤ _
    rw [← Nat.cast_sum,← Finset.card_biUnion hdis]
    exact Nat.cast_le.mpr (Finset.card_le_card hle)
  apply (mul_le_mul_of_nonneg_left hr measureReal_nonneg).trans
  rw [Nat.cast_sum,Finset.mul_sum,Finset.mul_sum]
  apply (Finset.sum_le_sum (g := fun G => ∫ ω in E, won a out G ω ∂μ) (fun G hG => ?_)).trans
  · rw [← integral_finset_sum full (fun G _ => (won_integrable μ a out ho G).integrableOn)]
    exact integral_mono (integrable_finset_sum _ (fun G _ => (won_integrable μ a out ho G).integrableOn))
      (won_integrable μ a out ho (S ∩ cut)).integrableOn hsum
  · have hpart := (Finset.mem_filter.mp hG).1
    rw [← hs G hpart]
    exact group_reward O orders a c book G hc (fun x hx => hp.symm ▸ hsub (P.subset hpart hx)) hpart

end GenLimit.DenseGeneration.MultiOrder
