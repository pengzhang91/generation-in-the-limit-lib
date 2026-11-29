import GenLimit.Paper39_DenseGeneration.Randomized.BatchCredit
import GenLimit.Paper39_DenseGeneration.Randomized.Achievability

/-! # The achievable density in Remark 4.14 -/

namespace GenLimit.DenseGeneration.Randomized.Batch

open Blocks Filter MeasureTheory
open scoped Topology Classical

noncomputable def generator (O : OracleFamily) (q : ℕ) : Strategy q SingleSeed :=
  machine q (singleSampledRule O variableSize variableSize_pos)
    (measurable_singleRule O variableSize variableSize_pos)

theorem generator_output (O : OracleFamily) {q : ℕ} (hq : 0 < q) (a : ℕ → ℕ) (s : ℕ) (ω : SingleSeed) :
    output hq (generator O q) a s ω =
      announce q (singleSampledRule O variableSize variableSize_pos ω) a s :=
  machine_output _ _ _ hq a s ω

theorem generator_valid (O : OracleFamily) {q : ℕ} (hq : 0 < q) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (ω : SingleSeed) :
    MultiOrder.ValidRun (fun s => output hq (generator O q) a s ω) (presentation q a) (O.language z) := by
  let rule := singleSampledRule O variableSize variableSize_pos ω
  simp_rw [generator_output]
  refine ⟨valid q rule a hq hp,fun t => ⟨?_,?_⟩⟩
  · intro s hs he
    apply fresh q rule a t
    exact Finset.mem_union_left _ (mem_sample_iff.mpr
      ⟨s/q,Nat.lt_succ_of_le (Nat.div_le_div_right hs),he⟩)
  · intro s hs he
    exact hs.ne (injective_announce q rule a he)

theorem achievable (O : OracleFamily) {q : ℕ} (hq : 0 < q) {a : ℕ → ℕ} {z : ℕ}
    (hp : Presents a (O.language z)) (hi : Function.Injective a) :
    Matching.Batch.ratio q ≤ lowerDensity (presentation q a) (output hq (generator O q) a)
      (PriorityLaw.law id) (O.language z) := by
  let rules := singleSampledRule O variableSize variableSize_pos
  have hr := measurable_singleRule O variableSize variableSize_pos
  have heq : output hq (generator O q) a = fun s ω => announce q (rules ω) a s := by
    funext s ω
    exact generator_output O hq a s ω
  rw [heq]
  apply le_of_forall_lt_imp_le_of_dense
  intro γ hγ
  refine density_of_eligible O variableSize variableSize_pos (blockRate q) (presentation q a) _ hp hi γ ?_
    (variable_loss O hp hi _ (block_rate_limit q) hγ)
  intro cut hc
  apply eligibleTotal_expected O variableSize variableSize_pos (blockRate q) (presentation q a) _
    (measurable_announce q rules hr a) a hi cut γ
  intro t b hcr hsub
  exact conditional_credit hq O variableSize variableSize_pos a t b cut hc hcr hsub

/-- The asymptotic statement at the end of Remark 4.14. -/
theorem loss_isBigO :
    Asymptotics.IsBigO atTop (fun q : ℕ => 1 - Matching.Batch.ratio q) (fun q : ℕ => 1/(q : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hl,hu⟩ := Matching.Batch.ratio_bounds hq
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg (by positivity : 0 ≤ 1/(q : ℝ)),one_mul]
  exact (by linarith : 1-Matching.Batch.ratio q ≤ 1/((q : ℝ)+1)).trans
    (one_div_le_one_div_of_le hqR (by linarith))

end GenLimit.DenseGeneration.Randomized.Batch
