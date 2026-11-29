import GenLimit.Paper39_DenseGeneration.Randomized.LossBudget
import GenLimit.Paper39_DenseGeneration.Randomized.SmallBlocks
import GenLimit.Paper39_DenseGeneration.MultiOrder.VariableError

/-! # Randomized single-order density against an oblivious presentation

The fresh uniform permutation law, the local history-conditional estimate
and the pathwise counts all refer to the same machine. Dominated convergence
handles seed-dependent settling times without any tail assumption.
-/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MultiOrder Filter MeasureTheory
open scoped Classical Topology BigOperators

/-- Theorem 4.3, with the source's exact finite-width coefficient. -/
theorem theorem_4_3 (O : OracleFamily) (m : ℕ) (hm : 0 < m) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    fixedBlockRatio m ≤ lowerDensity a ((singleStrategy O (fun _ _ => m) (fun _ _ => hm)).output a)
      (PriorityLaw.law id) (O.language z) := by
  apply density_of_gain O _ _ hp hi
  intro ω
  let rule := fixedRule O m hm (fun r => (ω r m).perm)
  obtain ⟨T,hT⟩ := lemma_4_11 O m hm (fun r => (ω r m).perm) hp hi
  let E := ∑ t ∈ Finset.range T, (augmented rule a t).card
  let err (n : ℕ) := E+(Nat.log2 n+1)*(m+1)
  refine ⟨err,?_,?_⟩
  · have hc : Tendsto (fun n : ℕ => (E:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hl := (GenLimit.tendsto_countingError_div 1).mul_const ((m+1 : ℕ) : ℝ)
    simpa only [err,Nat.cast_add,Nat.cast_mul,add_div,mul_div_right_comm,Nat.cast_one,zero_mul,add_zero,
      Nat.add_comm (Nat.log2 _) 1] using hc.add hl
  · intro n
    let cut := headSet (Equiv.refl ℕ) (O.language z) n
    have hv : (cut : Set ℕ) ⊆ Set.range a := hp.symm ▸ head_subset _ (O.infinite' z) n
    have h := single_loss_budget O (fun _ _ => m) (fun _ _ => hm) a hi cut hv (fixedBlockRatio m) ω
      T 0 0 ((Nat.log2 n+1)*(m+1)) (fun _ _ => le_rfl) (fun S hS => by
        have hz : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t ht => Nat.not_lt_zero _ (hS t ht).2.2)
        simp [hz]) (fun S hS => by
        have hcard := hT n S hS
        have hc : S.card ≤ Nat.log2 n+1 := hcard.trans (Nat.add_le_add_right (by
          rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]; exact Nat.log_monotone (Nat.div_le_self ..)) 1)
        calc
          _ ≤ ∑ _t ∈ S, (m+1) := Finset.sum_le_sum (fun t _ => (Finset.card_le_card Finset.inter_subset_left).trans
            (single_mass O (fun _ _ => m) (fun _ _ => hm) a ω t))
          _ = S.card*(m+1) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ hc)
    rw [head_card _ (O.infinite' z) n] at h
    simpa only [Nat.add_zero] using h

private theorem variable_mass_cut (O : OracleFamily) (a : ℕ → ℕ) (ω : SingleSeed) {z : ℕ} (n t : ℕ) :
    let rule := singleSampledRule O variableSize variableSize_pos ω
    let cut := headSet (Equiv.refl ℕ) (O.language z) n
    O.language (decision rule a t).focus ⊆ O.language z →
      (augmented rule a t ∩ cut).card ≤ variableWidth n+2 := by
  intro rule cut hsub
  by_cases hb : ∃ x ∈ blockSet rule a t, x ∈ cut
  · obtain ⟨x,hx,hc⟩ := hb
    let orders (_ : Fin (0+1)) := Equiv.refl ℕ
    have hr := rankAt_le_prefix orders rule a (0 : Fin 1) hx hc hsub
    obtain ⟨i,he⟩ := leastRank_attained orders (O.language (decision rule a t).focus) (eligibleAt rule a t)
    have hw : widthOf O variableSize a t (run rule a t) ≤ variableWidth n :=
      Nat.ceil_mono (Real.sqrt_le_sqrt (Nat.cast_le.mpr (he.le.trans hr)))
    exact (Finset.card_le_card Finset.inter_subset_left).trans ((single_mass O variableSize variableSize_pos a ω t).trans
      (Nat.succ_le_succ (hw.trans (Nat.le_succ _))))
  · have hh : augmented rule a t ∩ cut ⊆ {a t} := fun x hx =>
      (Finset.mem_insert.mp (augmented_subset rule a t (Finset.mem_inter.mp hx).1)).elim Finset.mem_singleton.mpr
        (fun h => (hb ⟨x,h,(Finset.mem_inter.mp hx).2⟩).elim)
    have h := Finset.card_le_card hh
    rw [Finset.card_singleton] at h
    omega

/-- On each realization the mass of complete blocks above any rate threshold
strictly below its limiting rate exhausts every large target prefix. -/
theorem variable_loss (O : OracleFamily) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (hi : Function.Injective a)
    (rate : ℕ → ℝ) {limit γ : ℝ} (hlim : Tendsto rate atTop (𝓝 limit)) (hγ : γ < limit) :
    ∀ ω : SingleSeed, ∃ err : ℕ → ℕ, Tendsto (fun n : ℕ => (err n : ℝ)/n) atTop (𝓝 0) ∧
      ∀ n, n ≤ eligibleTotal O variableSize variableSize_pos rate a
        (headSet (Equiv.refl ℕ) (O.language z) n) γ ω + err n := by
  intro ω
  let π (r m : ℕ) := (ω r m).perm
  let rule := variableRule O π
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hγ))
  obtain ⟨V,hV⟩ := eventual_focus_subset O a (tick rule a) hp (cofinal_creation rule a)
  obtain ⟨U,hU⟩ := lemma_C_2 O π hp hi
  obtain ⟨W,hW⟩ := lemma_C_5 O π hp hi
  let T := max V (max U W)
  have hV' : V ≤ T := le_max_left ..
  have hU' : U ≤ T := (le_max_left U W).trans (le_max_right ..)
  have hW' : W ≤ T := (le_max_right U W).trans (le_max_right ..)
  let E := ∑ t ∈ Finset.range T, (augmented rule a t).card
  let C := ∑ b ∈ Finset.Ico 1 B, (b+1)*(2*b-1)
  let err (n : ℕ) := E + C*(2*Nat.log2 n+1) + (Nat.log2 n+1)*(variableWidth n+2)
  refine ⟨err,by simpa only [err,one_mul] using variable_error_limit E C 1,?_⟩
  intro n
  let cut := headSet (Equiv.refl ℕ) (O.language z) n
  have hv : (cut : Set ℕ) ⊆ Set.range a := hp.symm ▸ head_subset _ (O.infinite' z) n
  have h := eligible_loss_budget O variableSize variableSize_pos rate a hi cut hv γ ω T B (C*(2*Nat.log2 n+1))
    ((Nat.log2 n+1)*(variableWidth n+2)) (fun t ht => (hB _ ht).le) (fun S hS =>
      hW n B S (fun t ht => ⟨hW'.trans (hS t ht).1,(hS t ht).2⟩)) (fun S hS => by
        have hh := hU n S (fun t ht => ⟨hU'.trans (hS t ht).1,(hS t ht).2⟩)
        rw [Nat.div_one] at hh
        calc
          _ ≤ ∑ _t ∈ S, (variableWidth n+2) := Finset.sum_le_sum (fun t ht => variable_mass_cut O a ω n t (by
            rw [decision_focus]
            exact hV _ (hV'.trans ((hS t ht).1.trans (Nat.le_succ _)))))
          _ = S.card*(variableWidth n+2) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ hh)
  rw [head_card _ (O.infinite' z) n] at h
  exact h

/-- Theorem 4.2. The same measurable causal strategy reaches 1−1/e for
every infinite target and every fixed repetition-free presentation. -/
theorem theorem_4_2 (O : OracleFamily) {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    optimalRatio ≤ lowerDensity a ((singleStrategy O variableSize variableSize_pos).output a)
      (PriorityLaw.law id) (O.language z) := by
  apply le_of_forall_lt_imp_le_of_dense
  intro γ hγ
  apply density_of_gain O _ _ hp hi
  exact variable_loss O hp hi fixedBlockRatio tendsto_fixedBlockRatio hγ

end GenLimit.DenseGeneration.Randomized

namespace GenLimit.DenseGeneration.Results

/-- A single measurable strategy and its product probability law are fixed
before quantifying over presentations. Validity is pathwise, and the density
is the liminf of the expected target-prefix fractions. -/
def SingleOrderGuarantee (O : OracleFamily) (γ : ℝ) : Prop :=
  ∃ G : Randomized.Strategy Randomized.SingleSeed,
    ∀ (a : ℕ → ℕ) (z : ℕ), Presents a (O.language z) → Function.Injective a →
      (∀ ω, MultiOrder.ValidRun (fun t => G.output a t ω) a (O.language z)) ∧
      γ ≤ Randomized.lowerDensity a (G.output a) (Randomized.PriorityLaw.law id) (O.language z)

private theorem single_guarantee (O : OracleFamily) (width : Language → Finset ℕ → ℕ)
    (hw : ∀ F b, 0 < width F b) (γ : ℝ)
    (hd : ∀ (a : ℕ → ℕ) (z : ℕ), Presents a (O.language z) → Function.Injective a →
      γ ≤ Randomized.lowerDensity a ((Randomized.singleStrategy O width hw).output a)
        (Randomized.PriorityLaw.law id) (O.language z)) : SingleOrderGuarantee O γ := by
  refine ⟨Randomized.singleStrategy O width hw,?_⟩
  intro a z hp hi
  refine ⟨?_,hd a z hp hi⟩
  intro ω
  have he (t : ℕ) := Randomized.blockStrategy_output _ (Randomized.measurable_singleRule O width hw) a t ω
  simp only [Randomized.singleStrategy,he]
  exact Blocks.validity (Randomized.singleSampledRule O width hw ω) a hp

/-- The variable-width strategy achieves the optimal single-order ratio. -/
theorem SingleOrderGuarantee.optimalRatio (O : OracleFamily) : SingleOrderGuarantee O Randomized.optimalRatio :=
  single_guarantee O Randomized.variableSize Randomized.variableSize_pos _
    (fun _ _ hp hi => Randomized.theorem_4_2 O hp hi)

/-- A strategy with fixed positive block width achieves the corresponding finite-width ratio. -/
theorem SingleOrderGuarantee.fixedBlockRatio (O : OracleFamily) (m : ℕ) (hm : 0 < m) :
    SingleOrderGuarantee O (Randomized.fixedBlockRatio m) :=
  single_guarantee O (fun _ _ => m) (fun _ _ => hm) _
    (fun _ _ hp hi => Randomized.theorem_4_3 O m hm hp hi)

end GenLimit.DenseGeneration.Results
