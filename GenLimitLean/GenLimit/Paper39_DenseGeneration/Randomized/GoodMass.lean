import GenLimit.Paper39_DenseGeneration.Randomized.SingleAggregation
import GenLimit.Paper39_DenseGeneration.MultiOrder.PrefixDensity

/-! # Passing from pathwise negligible prefix losses to expected lower density -/

namespace GenLimit.DenseGeneration.Randomized

open Blocks MultiOrder PatientScope Filter MeasureTheory
open scoped Classical Topology BigOperators

theorem head_refl_prefix {K : Language} (hK : K.Infinite) (n : ℕ) :
    headSet (Equiv.refl ℕ) K (prefixCount K n) = prefixFinset K n := by
  classical
  have hsize := head_card (Equiv.refl ℕ) hK (prefixCount K n)
  apply Finset.eq_of_subset_of_card_le _ hsize.ge
  intro x hx
  obtain ⟨hxK,hxrank⟩ := (head_mem_iff _ hK _ _).mp hx
  apply mem_prefixFinset.mpr ⟨?_,hxK⟩
  change Nat.count (· ∈ K) x < prefixCount K n at hxrank
  have he : Nat.count (· ∈ K) n = prefixCount K n := by
    rw [Nat.count_eq_card_filter_range]
    rfl
  rw [← he] at hxrank
  exact (Nat.count_monotone _).reflect_lt hxrank

theorem fraction_of_error (total err : ℕ → ℕ) (hub : ∀ n, total n ≤ n)
    (hlo : ∀ n, n ≤ total n + err n)
    (hz : Tendsto (fun n : ℕ => (err n : ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (total n : ℝ)/n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => 1-(err n : ℝ)/n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds _ _
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : (0:ℝ) < n := by exact_mod_cast hn
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hpos,one_mul]
    exact_mod_cast hlo n
  · exact Eventually.of_forall (fun n => div_le_one_of_le₀ (Nat.cast_le.mpr (hub n)) (Nat.cast_nonneg n))

theorem density_of_eligible (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
    (rate : ℕ → ℝ) (actual : ℕ → ℕ) (out : ℕ → SingleSeed → ℕ) {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) (γ : ℝ)
    (reward : ∀ cut : Finset ℕ, (cut : Set ℕ) ⊆ Set.range a →
      γ * (∫ ω, (eligibleTotal O width hw rate a cut γ ω : ℝ) ∂(PriorityLaw.law id)) ≤
        expectedCount actual out (PriorityLaw.law id) cut)
    (hloss : ∀ ω : SingleSeed, ∃ err : ℕ → ℕ,
      Tendsto (fun n : ℕ => (err n : ℝ)/n) atTop (𝓝 0) ∧
      ∀ n, n ≤ eligibleTotal O width hw rate a (headSet (Equiv.refl ℕ) (O.language z) n) γ ω + err n) :
    γ ≤ lowerDensity actual out (PriorityLaw.law id) (O.language z) := by
  let K := O.language z
  let μ := PriorityLaw.law id
  let val (n : ℕ) (ω : SingleSeed) := eligibleTotal O width hw rate a (prefixFinset K n) γ ω
  let N := prefixCount K
  let good (n : ℕ) (ω : SingleSeed) := ((val n ω : ℝ) / N n)
  have hm (n : ℕ) : Integrable (fun ω => (val n ω : ℝ)) μ := eligibleTotal_integrable O width hw rate a _ γ
  have hvisit (P : Finset ℕ) (hP : (P : Set ℕ) ⊆ K) : (P : Set ℕ) ⊆ Set.range a := hp.symm ▸ hP
  have hc (n : ℕ) : (prefixFinset K n : Set ℕ) ⊆ Set.range a :=
    hvisit _ (fun _ h => (mem_prefixFinset.mp h).2)
  apply lowerDensity_of_good_fraction actual out μ K γ good (fun n => ((hm n).div_const _).aestronglyMeasurable)
  · intro n
    filter_upwards with ω
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.mpr (eligibleTotal_le O width hw rate a hi _ (hc n) γ ω)) (Nat.cast_nonneg _)⟩
  · filter_upwards with ω
    obtain ⟨err,herr,hlo⟩ := hloss ω
    let total (n : ℕ) := eligibleTotal O width hw rate a (headSet (Equiv.refl ℕ) K n) γ ω
    have hub (n : ℕ) : total n ≤ n := by
      exact (eligibleTotal_le O width hw rate a hi _ (hvisit _ (head_subset _ (O.infinite' z) n)) γ ω).trans_eq
        (head_card _ (O.infinite' z) n)
    have hlim := (fraction_of_error total err hub hlo herr).comp (tendsto_prefixCount_atTop (O.infinite' z))
    simpa only [Function.comp_def,total,head_refl_prefix (O.infinite' z),good,val,N,K] using hlim
  · apply Eventually.of_forall
    intro n
    have h := reward (prefixFinset K n) (hc n)
    change γ*(∫ ω, (val n ω : ℝ)/N n ∂μ) ≤ _
    rw [integral_div,mul_div_assoc']
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem density_of_gain (O : OracleFamily) (width : Language → Finset ℕ → ℕ) (hw : ∀ F b, 0 < width F b)
    {a : ℕ → ℕ} {z : ℕ} (hp : Presents a (O.language z)) (hi : Function.Injective a) (γ : ℝ)
    (hloss : ∀ ω : SingleSeed, ∃ err : ℕ → ℕ,
      Tendsto (fun n : ℕ => (err n : ℝ)/n) atTop (𝓝 0) ∧
      ∀ n, n ≤ gainTotal O width hw a (headSet (Equiv.refl ℕ) (O.language z) n) γ ω + err n) :
    γ ≤ lowerDensity a ((singleStrategy O width hw).output a) (PriorityLaw.law id) (O.language z) := by
  apply density_of_eligible O width hw fixedBlockRatio a _ hp hi γ _ hloss
  intro cut hc
  have heq : (singleStrategy O width hw).output a = fun t ω => output (singleSampledRule O width hw ω) a t := by
    funext t ω
    exact blockStrategy_output _ _ a t ω
  rw [heq]
  exact gainTotal_expected O width hw a hi cut hc γ

end GenLimit.DenseGeneration.Randomized
