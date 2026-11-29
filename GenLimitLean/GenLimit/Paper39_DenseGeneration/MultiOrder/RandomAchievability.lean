import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupedMass
import GenLimit.Paper39_DenseGeneration.MultiOrder.GroupedError
import GenLimit.Paper39_DenseGeneration.MultiOrder.ExpectedPrefix

/-! # Optimal simultaneous randomized density (Theorem 5.9)

One strategy and one tape are used across all orders. The order only
selects the prefix on which we count generator-first points.
-/

namespace GenLimit.DenseGeneration.MultiOrder

open Randomized Blocks Filter MeasureTheory
open scoped Classical Topology BigOperators

variable {k : ℕ} (O : OracleFamily) (orders : Fin (k+1) → Equiv.Perm ℕ)

private theorem grouped_mass_cut (a : ℕ → ℕ) (ω : GroupedSeed) {z : ℕ}
    (i : Fin (k+1)) (n t : ℕ) :
    let rule := groupedSampledRule O orders ω
    let cut := headSet (orders i) (O.language z) n
    O.language (decision rule a t).focus ⊆ O.language z →
      (augmented rule a t ∩ cut).card ≤ (k+1)*(groupedSizes n).1+(groupedSizes n).2+1 := by
  intro rule cut hsub
  by_cases hb : ∃ x ∈ blockSet rule a t, x ∈ cut
  · obtain ⟨x,hx,hc⟩ := hb
    have h := groupedSizes_mono (rankAt_le_prefix orders rule a i hx hc hsub)
    have hm := multi_mass (O := O) orders groupedSizes groupedSizes_pos (groupPriorities ω) false a t
    exact (Finset.card_le_card Finset.inter_subset_left).trans
      (hm.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ h.1) h.2).trans (Nat.le_succ _)))
  · have hh : augmented rule a t ∩ cut ⊆ {a t} := fun x hx =>
      (Finset.mem_insert.mp (augmented_subset rule a t (Finset.mem_inter.mp hx).1)).elim Finset.mem_singleton.mpr
        (fun h => (hb ⟨x,h,(Finset.mem_inter.mp hx).2⟩).elim)
    have h := Finset.card_le_card hh
    rw [Finset.card_singleton] at h
    omega

private theorem grouped_loss {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a)
    (i : Fin (k+1)) (γ : ℝ) (hγ : γ < optimalRatio) (ω : GroupedSeed) :
    ∃ err : ℕ → ℕ, Tendsto (fun n : ℕ => (err n:ℝ)/n) atTop (𝓝 0) ∧
      ∀ n, n ≤ groupedTotal O orders a z i (headSet (orders i) (O.language z) n) γ ω + err n := by
  let π := groupPriorities ω
  let rule := groupedRule O orders π
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((tendsto_groupedFactor (Nat.succ_pos k)).eventually (lt_mem_nhds hγ))
  obtain ⟨V,hV⟩ := eventual_focus_subset O a (tick rule a) hp (cofinal_creation rule a)
  obtain ⟨U,hU⟩ := lemma_E_2 O orders π hp hi
  obtain ⟨W,hW⟩ := lemma_E_5 O orders π hp hi
  let T := max V (max U W)
  have hV' : V ≤ T := le_max_left ..
  have hU' : U ≤ T := (le_max_left U W).trans (le_max_right ..)
  have hW' : W ≤ T := (le_max_right U W).trans (le_max_right ..)
  let E := ∑ t ∈ Finset.range T, (augmented rule a t).card
  let C := (k+1)*(B-1)*((k+1)*(groupedSizes B).1+(groupedSizes B).2+1)
  let err (n : ℕ) := E+C*(2*Nat.log2 n+1)+(Nat.log2 n+1)*((k+1)*(groupedSizes n).1+(groupedSizes n).2+1)
  refine ⟨err,grouped_error_limit E C (k+1),?_⟩
  intro n
  let cut := headSet (orders i) (O.language z) n
  have hv : (cut : Set ℕ) ⊆ Set.range a := hp.symm ▸ head_subset _ (O.infinite' z) n
  let m := rankAt orders rule a
  let g (t : ℕ) := groupedGain O orders a z i cut γ t (run rule a t)
  let comp (t : ℕ) := CompleteHead (orders i) (blockSet rule a t) (groupedSizes (m t)).1 cut
  have sub (t : ℕ) (ht : T ≤ t) : O.language (decision rule a t).focus ⊆ O.language z := by
    rw [decision_focus]
    exact hV _ (hV'.trans (ht.trans (Nat.le_succ _)))
  have h := loss_budget rule a hi cut hv T B (C*(2*Nat.log2 n+1))
    ((Nat.log2 n+1)*((k+1)*(groupedSizes n).1+(groupedSizes n).2+1)) m g comp
    (fun t ht hm hc => by
      change groupedGain O orders a z i cut γ t (run (groupedSampledRule O orders ω) a t) = _
      rw [realized_groupedGain]
      exact if_pos ⟨sub t ht,hc,(hB (m t) hm).le⟩)
    (fun S hS => hW i n B S (fun t ht => ⟨hW'.trans (hS t ht).1,(hS t ht).2⟩))
    (fun S hS => by
      have hh := hU i n S (fun t ht => ⟨hU'.trans (hS t ht).1,(hS t ht).2⟩)
      rw [Nat.div_one] at hh
      calc
        _ ≤ ∑ _t ∈ S, ((k+1)*(groupedSizes n).1+(groupedSizes n).2+1) := Finset.sum_le_sum (fun t ht =>
          grouped_mass_cut O orders a ω i n t (sub t (hS t ht).1))
        _ = S.card*((k+1)*(groupedSizes n).1+(groupedSizes n).2+1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hh)
  rw [show cut.card = n from head_card _ (O.infinite' z) n] at h
  exact h

theorem theorem_5_9 {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    let G := groupedStrategy O orders
    (∀ ω, ValidRun (fun t => G.output a t ω) a (O.language z)) ∧
      optimalRatio ≤ expectedLowerDensity orders a (G.output a) (PriorityLaw.law (Finset.card (α := ℕ))) (O.language z) := by
  intro G
  let μ := PriorityLaw.law (Finset.card (α := ℕ))
  let rules := groupedSampledRule O orders
  have he : G.output a = fun t ω => output (rules ω) a t := by
    funext t ω; exact blockStrategy_output _ _ a t ω
  rw [he]
  refine ⟨fun ω => validity (rules ω) a hp, (le_expectedLowerDensity_iff ..).mpr ?_⟩
  intro i
  apply le_of_forall_lt_imp_le_of_dense
  intro γ hγ
  let cut (n : ℕ) := headSet (orders i) (O.language z) n
  let total (n : ℕ) := groupedTotal O orders a z i (cut n) γ
  apply expectedDensityIn_of_gain μ (orders i) a _ _ (O.infinite' z) γ total
  · exact fun n => groupedTotal_integrable O orders a z i (cut n) γ
  · intro n ω
    have hc : (cut n : Set ℕ) ⊆ Set.range a := hp.symm ▸ head_subset _ (O.infinite' z) n
    exact (groupedTotal_le O orders a hi z i _ hc γ ω).trans_eq (head_card _ (O.infinite' z) n)
  · exact grouped_loss O orders hp hi i γ hγ
  · exact fun n => groupedTotal_expected O orders hp hi i n γ

end GenLimit.DenseGeneration.MultiOrder
