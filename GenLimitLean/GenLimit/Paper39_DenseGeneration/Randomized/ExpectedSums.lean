import GenLimit.Paper39_DenseGeneration.Randomized.HistoryReward
import GenLimit.Paper39_DenseGeneration.Blocks.Ownership

/-! # Summing history-conditional rewards over a finite input prefix -/

namespace GenLimit.DenseGeneration.Randomized

open MeasureTheory Blocks
open scoped Classical BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
private theorem partition_fun (state : Ω → Book) (S : Finset Book) (hS : ∀ ω, state ω ∈ S)
    (F : Book → Ω → ℝ) (ω : Ω) : F (state ω) ω =
      ∑ b ∈ S, ({x | state x = b} : Set Ω).indicator (F b) ω := by
  classical
  rw [Finset.sum_eq_single (state ω)]
  · simp
  · intro b _ hn
    simp [Ne.symm hn]
  · exact fun hn => (hn (hS ω)).elim

omit [IsProbabilityMeasure μ] in
theorem integrable_partition (state : Ω → Book) (hs : Measurable state) (S : Finset Book)
    (hS : ∀ ω, state ω ∈ S) (F : Book → Ω → ℝ) (hF : ∀ b, Integrable (F b) μ) :
    Integrable (fun ω => F (state ω) ω) μ := by
  simp_rw [partition_fun state S hS F]
  exact integrable_finset_sum _ (fun b _ => (hF b).indicator (hs (measurableSet_singleton b)))

omit [IsProbabilityMeasure μ] in
theorem integral_partition (state : Ω → Book) (hs : Measurable state) (S : Finset Book)
    (hS : ∀ ω, state ω ∈ S) (F : Book → Ω → ℝ) (hF : ∀ b, Integrable (F b) μ) :
    ∫ ω, F (state ω) ω ∂μ = ∑ b ∈ S, ∫ ω in {x | state x = b}, F b ω ∂μ := by
  simp_rw [partition_fun state S hS F]
  rw [integral_finset_sum S (f := fun b => ({x | state x = b} : Set Ω).indicator (F b)) (fun b _ => (hF b).indicator (hs (measurableSet_singleton b)))]
  exact Finset.sum_congr rfl (fun b _ => integral_indicator (hs (measurableSet_singleton b)))

variable {O : OracleFamily}

theorem credit_sum_for_play (rules : Ω → Rule O) (hr : MeasurableRule rules) (a : ℕ → ℕ)
    (actual : ℕ → ℕ) (out : ℕ → Ω → ℕ) (ho : ∀ t, Measurable (out t))
    (hi : Function.Injective a) (S : Finset ℕ) (cut : Finset ℕ)
    (fin : ∀ t, (Set.range (fun ω => run (rules ω) a t)).Finite)
    (piece : ℕ → Book → Finset ℕ) (gain : ℕ → Book → ℝ) (γ : ℝ)
    (hpiece : ∀ ω t, piece t (run (rules ω) a t) ⊆ blockSet (rules ω) a t ∩ cut)
    (hreward : ∀ t ∈ S, ∀ b, μ.real {ω | run (rules ω) a t = b} * (γ * gain t b) ≤
      ∫ ω in {ω | run (rules ω) a t = b}, won actual out (piece t b) ω ∂μ) :
    γ * (∫ ω, ∑ t ∈ S, gain t (run (rules ω) a t) ∂μ) ≤
      expectedCount actual out μ cut := by
  let state (t : ℕ) (ω : Ω) := run (rules ω) a t
  let books (t : ℕ) := (fin t).toFinset
  have hb (t : ℕ) (ω : Ω) : state t ω ∈ books t := (fin t).mem_toFinset.mpr ⟨ω,rfl⟩
  have hs (t : ℕ) : Measurable (state t) := measurable_run rules hr a t
  let V (t : ℕ) (ω : Ω) := won actual out (piece t (state t ω)) ω
  have hv (t : ℕ) : Integrable (V t) μ := integrable_partition μ _ (hs t) _ (hb t) _
    (fun b => won_integrable μ actual out ho (piece t b))
  have hg (t : ℕ) : Integrable (fun ω => gain t (state t ω)) μ :=
    (integrable_partition μ _ (hs t) _ (hb t) (fun b _ => gain t b) (fun b => integrable_const _))
  have hstep (t : ℕ) (ht : t ∈ S) : γ*(∫ ω, gain t (state t ω) ∂μ) ≤ ∫ ω, V t ω ∂μ := by
    rw [integral_partition μ _ (hs t) _ (hb t) (fun b _ => gain t b) (fun _ => integrable_const _),
      Finset.mul_sum,show (∫ ω, V t ω ∂μ) = _ from integral_partition μ _ (hs t) _ (hb t)
        (fun b => won actual out (piece t b)) (fun b => won_integrable μ actual out ho _)]
    apply Finset.sum_le_sum
    intro b _
    rw [setIntegral_const,smul_eq_mul,mul_left_comm]
    exact hreward t ht b
  have htotal (ω : Ω) : ∑ t ∈ S, V t ω ≤ won actual out cut ω := by
    let D := GeneratorFirst actual (fun t => out t ω)
    let W (t : ℕ) := (piece t (state t ω)).filter (· ∈ D)
    have hdis : (S : Set ℕ).PairwiseDisjoint W := by
      intro t _ u _ htu
      apply (augmented_disjoint (rules ω) a hi htu).mono
      · exact (Finset.filter_subset _ _).trans ((hpiece ω t).trans (Finset.inter_subset_left.trans (block_subset_augmented _ _ _)))
      · exact (Finset.filter_subset _ _).trans ((hpiece ω u).trans (Finset.inter_subset_left.trans (block_subset_augmented _ _ _)))
    have hsub : S.biUnion W ⊆ cut.filter (· ∈ D) := by
      intro x hx
      obtain ⟨t,_,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (hpiece ω t hp)).2,hd⟩
    change ∑ t ∈ S, ((W t).card : ℝ) ≤ ((cut.filter (· ∈ D)).card : ℝ)
    rw [← Nat.cast_sum,← Finset.card_biUnion hdis]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  change γ*(∫ ω, ∑ t ∈ S, gain t (state t ω) ∂μ) ≤ expectedCount actual out μ cut
  rw [integral_finset_sum S (fun t _ => hg t),Finset.mul_sum,expectedCount_eq_integral actual out μ ho]
  exact (Finset.sum_le_sum hstep).trans ((integral_finset_sum S (fun t _ => hv t)).ge.trans
    (integral_mono (integrable_finset_sum _ (fun t _ => hv t)) (won_integrable μ actual out ho cut) htotal))

theorem expected_credit_sum (rules : Ω → Rule O) (hr : MeasurableRule rules) (a : ℕ → ℕ)
    (hi : Function.Injective a) (S : Finset ℕ) (cut : Finset ℕ)
    (fin : ∀ t, (Set.range (fun ω => run (rules ω) a t)).Finite)
    (piece : ℕ → Book → Finset ℕ) (gain : ℕ → Book → ℝ) (γ : ℝ)
    (hpiece : ∀ ω t, piece t (run (rules ω) a t) ⊆ blockSet (rules ω) a t ∩ cut)
    (hreward : ∀ t ∈ S, ∀ b, μ.real {ω | run (rules ω) a t = b} * (γ * gain t b) ≤
      ∫ ω in {ω | run (rules ω) a t = b}, won a (fun u w => output (rules w) a u) (piece t b) ω ∂μ) :
    γ * (∫ ω, ∑ t ∈ S, gain t (run (rules ω) a t) ∂μ) ≤
      expectedCount a (fun u ω => output (rules ω) a u) μ cut :=
  credit_sum_for_play μ rules hr a a _ (measurable_output rules hr a) hi S cut fin piece gain γ hpiece hreward

end GenLimit.DenseGeneration.Randomized
