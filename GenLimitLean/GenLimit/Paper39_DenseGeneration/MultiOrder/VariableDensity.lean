import GenLimit.Paper39_DenseGeneration.MultiOrder.SmallBlocks
import GenLimit.Paper39_DenseGeneration.MultiOrder.VariableError

/-! # The simultaneous half-density guarantee of Theorem 5.2

The same variable-width paired machine is used for every accuracy. Small
widths have logarithmic total mass. Incomplete heads meeting the prefix
have at most square-root width there, and their number is logarithmic.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Blocks Filter
open scoped Classical BigOperators Topology

variable {k : ℕ} {O : OracleFamily}

private theorem variable_mass_in_cut (orders : Fin (k+1) → Equiv.Perm ℕ) (a : ℕ → ℕ)
    {z : ℕ} (t : ℕ) (i : Fin (k+1)) (n : ℕ) :
    let rule := variablePairedRule O orders
    let cut := headSet (orders i) (O.language z) n
    O.language (decision rule a t).focus ⊆ O.language z →
    (augmented rule a t ∩ cut).card ≤ (k+1)*variableWidth n+2 := by
  intro rule cut hsub
  by_cases hb : ∃ x ∈ blockSet rule a t, x ∈ cut
  · obtain ⟨x,hx,hc⟩ := hb
    have hr := rankAt_le_prefix orders rule a i hx hc hsub
    have hw : variableWidth (rankAt orders rule a t) ≤ variableWidth n :=
      Nat.ceil_mono (Real.sqrt_le_sqrt (Nat.cast_le.mpr hr))
    have hm := multi_mass (O := O) orders (fun r => (variableWidth r,2))
      (fun r h => ⟨variableWidth_pos r h,Nat.zero_lt_two⟩) (fun _ _ => Equiv.refl _) true a t
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _))
  · have hle : augmented rule a t ∩ cut ⊆ {a t} := by
      intro x hx
      obtain ⟨hm,hc⟩ := Finset.mem_inter.mp hx
      exact (Finset.mem_insert.mp (augmented_subset rule a t hm)).elim (fun h => Finset.mem_singleton.mpr h)
        (fun h => (hb ⟨x,h,hc⟩).elim)
    have h := Finset.card_le_card hle
    rw [Finset.card_singleton] at h
    omega

theorem variable_prefix_bound (orders : Fin (k+1) → Equiv.Perm ℕ) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (hi : Function.Injective a) (γ : ℝ) (hγ : γ < 1/2) :
    let rule := variablePairedRule O orders
    let D := GeneratorFirst a (output rule a)
    ∃ E C : ℕ, ∀ i n, γ*n ≤ ((headSet (orders i) (O.language z) n).filter (· ∈ D)).card +
      ((E+C*(2*Nat.log2 n+1)+(Nat.log2 n+1)*((k+1)*variableWidth n+2) : ℕ) : ℝ) := by
  intro rule D
  have hlim : Tendsto (fun b : ℕ => (1/2 : ℝ)*pairedFactor (k+1) b) atTop (𝓝 (1/2)) := by
    simpa only [mul_one] using (tendsto_pairedFactor (Nat.succ_pos k)).const_mul (1/2 : ℝ)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hγ))
  obtain ⟨V,hV⟩ := eventual_focus_subset O a (tick rule a) hp (cofinal_creation rule a)
  obtain ⟨U,hU⟩ := lemma_D_2 O orders hp hi
  obtain ⟨W,hW⟩ := lemma_D_5 O orders hp hi
  let T := max V (max U W)
  have hV' : V ≤ T := le_max_left ..
  have hU' : U ≤ T := (le_max_left U W).trans (le_max_right ..)
  have hW' : W ≤ T := (le_max_right U W).trans (le_max_right ..)
  let E := ∑ t ∈ Finset.range T, (augmented rule a t).card
  let C := ∑ b ∈ Finset.Ico 1 B, ((k+1)*b+2)*(k+1)*(2*b-1)
  refine ⟨E,C,?_⟩
  intro i n
  let cut := headSet (orders i) (O.language z) n
  let w (t : ℕ) := variableWidth (rankAt orders rule a t)
  have hsub (t : ℕ) (ht : T ≤ t) : O.language (decision rule a t).focus ⊆ O.language z := by
    rw [decision_focus]
    exact hV _ (hV'.trans (by omega))
  have hvisit : (cut : Set ℕ) ⊆ Set.range a := hp.symm ▸ head_subset (orders i) (O.infinite' z) n
  obtain ⟨R,hR,htotal⟩ := prefix_partition rule a hi cut hvisit
  have hmeet (t : ℕ) (ht : t ∈ R) : ∃ x ∈ augmented rule a t, x ∈ cut := by
    obtain ⟨x,hx⟩ := hR t ht
    exact ⟨x,Finset.mem_inter.mp hx⟩
  let small := R.filter (fun t => T ≤ t ∧ w t < B)
  let inc := R.filter (fun t => T ≤ t ∧ ¬ CompleteHead (orders i) (blockSet rule a t) (w t) cut)
  let bad := (Finset.range T ∪ small) ∪ inc
  let mass (t : ℕ) := (augmented rule a t ∩ cut).card
  have hsmall : ∑ t ∈ small, mass t ≤ C*(2*Nat.log2 n+1) := by
    apply hW i n B small
    intro t ht
    obtain ⟨hr,ht,hb⟩ := Finset.mem_filter.mp ht
    exact ⟨hW'.trans ht,hmeet _ hr,hb⟩
  have hic : inc.card ≤ Nat.log2 n+1 := by
    simpa only [Nat.div_one] using hU i n inc (fun t ht => by
      obtain ⟨hr,ht,hn⟩ := Finset.mem_filter.mp ht
      exact ⟨hU'.trans ht,hn,hmeet t hr⟩)
  have hinc : ∑ t ∈ inc, mass t ≤ (Nat.log2 n+1)*((k+1)*variableWidth n+2) := by
    calc
      _ ≤ ∑ _t ∈ inc, ((k+1)*variableWidth n+2) := Finset.sum_le_sum (fun t ht =>
        variable_mass_in_cut orders a t i n (hsub _ (Finset.mem_filter.mp ht).2.1))
      _ = inc.card*((k+1)*variableWidth n+2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hic
  have hearly : ∑ t ∈ Finset.range T, mass t ≤ E :=
    Finset.sum_le_sum (fun _ _ => Finset.card_le_card Finset.inter_subset_left)
  have hw := total_credit rule a hi cut R bad D γ (by linarith) htotal (fun t hr hn => by
    have ht : T ≤ t := by
      by_contra! h
      exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h)))
    have hwidth : B ≤ w t := by
      by_contra! h
      exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,ht,h⟩)))
    have hc : CompleteHead (orders i) (blockSet rule a t) (w t) cut := by
      by_contra h
      exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,ht,h⟩))
    have hbody : (blockSet rule a t : Set ℕ) ⊆ O.language z := fun _ hx => hsub _ ht (block_eligible rule a t hx).1
    exact (mul_le_mul_of_nonneg_right (hB _ hwidth).le (Nat.cast_nonneg _)).trans
      (paired_target_credit orders variableWidth variableWidth_pos hp t i n hbody hc))
  have hunion (P Q : Finset ℕ) : ∑ t ∈ P ∪ Q, mass t ≤ (∑ t ∈ P, mass t) + ∑ t ∈ Q, mass t := by
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right ..
  have hbad : ∑ t ∈ R.filter (· ∈ bad), mass t ≤ E+C*(2*Nat.log2 n+1)+(Nat.log2 n+1)*((k+1)*variableWidth n+2) := by
    calc
      _ ≤ ∑ t ∈ bad, mass t := Finset.sum_le_sum_of_subset (fun _ h => (Finset.mem_filter.mp h).2)
      _ ≤ (∑ t ∈ Finset.range T ∪ small, mass t) + ∑ t ∈ inc, mass t := hunion _ _
      _ ≤ ((∑ t ∈ Finset.range T, mass t)+(∑ t ∈ small, mass t)) + ∑ t ∈ inc, mass t :=
        Nat.add_le_add_right (hunion _ _) _
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hearly hsmall) hinc
  rw [show cut.card = n from head_card _ (O.infinite' z) n] at hw
  exact hw.trans (add_le_add_left (Nat.cast_le.mpr hbad) _)

/-- One variable-width paired machine attains one half in every order,
including against adaptive choices of the next fresh target point. -/
theorem theorem_5_2 (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let g := output (variablePairedRule O orders) a
    ValidRun g a (O.language z) ∧
      (1/2 : ℝ) ≤ lowerDensity orders (GeneratorFirst a g) (O.language z) (O.infinite' z) := by
  intro g
  refine ⟨lemma_D_1 O orders hp, (le_lowerDensity_iff ..).mpr ?_⟩
  intro i
  apply le_of_forall_lt_imp_le_of_dense
  intro γ hγ
  obtain ⟨E,C,h⟩ := variable_prefix_bound orders hp hi γ hγ
  exact densityIn_of_error _ _ _ (O.infinite' z) γ _ (variable_error_limit E C (k+1)) (fun n _ => h i n)

end GenLimit.DenseGeneration.MultiOrder
