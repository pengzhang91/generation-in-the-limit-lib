import GenLimit.Paper39_DenseGeneration.Recap.Machine
import GenLimit.Paper39_DenseGeneration.Abstract.TargetDensity

/-!
# Example 3.9: the KM recap has zero lower density

The paper's positive-integer family is kept literally, with language indices
shifted down by one. The adversary enumerates `1, 2, ...`, and the actual
recap machine outputs `2, 4, 8, ...`. A logarithmic prefix bound proves that
the target-relative lower density is zero.
-/

namespace GenLimit.DenseGeneration.Recap.Example39

open PatientMachine
open Filter
open scoped Topology

def family (i : ℕ) : Language := {x | 0 < x ∧ (x ≤ i + 1 ∨ 2 ^ (i + 1) ≤ x)}

def stream (t : ℕ) : ℕ := t + 1

theorem family_infinite (i : ℕ) : (family i).Infinite := by
  apply (Set.infinite_range_of_injective
    (show Function.Injective (fun n : ℕ => 2 ^ (i + 1) + n) by
      intro a b h; exact Nat.add_left_cancel h)).mono
  rintro x ⟨n, rfl⟩
  exact ⟨by positivity, Or.inr (Nat.le_add_right _ _)⟩

noncomputable def oracle : OracleFamily := by
  classical
  exact
    { language := family
      infinite' := family_infinite
      query := fun i x => decide (x ∈ family i)
      query_spec := by simp }

theorem family_zero : family 0 = {x | 0 < x} := by
  ext x
  simp only [family, Set.mem_setOf_eq]
  omega

theorem presents : Presents stream (family 0) := by
  change Set.range stream = family 0
  rw [family_zero]
  ext x
  constructor
  · rintro ⟨t, rfl⟩; exact Nat.succ_pos t
  · intro hx
    exact ⟨x - 1, by simp only [stream]; change 0 < x at hx; omega⟩

theorem linear_lt_pow (i : ℕ) : i + 1 < 2 ^ (i + 1) := by
  induction i with
  | zero => norm_num
  | succ i ih => rw [pow_succ]; omega

theorem gap_lt_pow {i : ℕ} (hi : 0 < i) : i + 2 < 2 ^ (i + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  induction j with
  | zero => norm_num
  | succ j ih =>
    simp only [Nat.succ_eq_add_one, pow_succ] at ih ⊢
    omega

theorem consistent_current (t : ℕ) : Consistent family stream (t + 1) t := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := mem_sample_iff.mp hx
  exact ⟨by simp [stream], Or.inl (by simp only [stream]; omega)⟩

theorem earlier_inconsistent {j t : ℕ} (hj : 0 < j) (hjt : j < t) :
    ¬ Consistent family stream (t + 1) j := by
  intro hcon
  have hm := hcon (value_mem_sample (stream := stream) (s := j + 1) (by omega))
  have hpow := gap_lt_pow hj
  simp only [stream, family, Set.mem_setOf_eq] at hm
  omega

theorem critical_current (t : ℕ) : RecursiveCritical family stream (t + 1) t := by
  cases t with
  | zero => simpa only [RecursiveCritical] using consistent_current 0
  | succ t =>
    rw [RecursiveCritical]
    refine ⟨consistent_current _, fun j hj hcrit => ?_⟩
    by_cases hj0 : j = 0
    · subst j
      intro x hx
      rw [family_zero]
      exact hx.1
    · exact False.elim (earlier_inconsistent (by omega) (by omega)
        (recursiveCritical_consistent hcrit))

theorem focus_eq (t : ℕ) : focus family stream t = t := by
  have hf := focus_isFocus (le_refl t) (critical_current t)
  exact Nat.le_antisymm (Nat.le_of_lt_succ hf.1)
    (hf.2.2 t (Nat.lt_succ_self t) (critical_current t))

/-- The explicit output trace claimed in Example 3.9. -/
theorem output_eq_pow (t : ℕ) : output oracle stream t = 2 ^ (t + 1) := by
  classical
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hpow : t + 1 < 2 ^ (t + 1) := linear_lt_pow t
    have hav : Available family stream (t + 1) (used oracle stream t)
        (focus family stream t) (2 ^ (t + 1)) := by
      rw [focus_eq]
      refine ⟨⟨by positivity, Or.inr le_rfl⟩, ?_, ?_⟩
      · rintro hx
        obtain ⟨s, hs, heq⟩ := mem_sample_iff.mp hx
        simp only [stream] at heq
        omega
      · rw [used_eq_image]
        rintro hx
        obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hx
        have hst := Finset.mem_range.mp hs
        rw [ih s hst] at heq
        have := Nat.pow_lt_pow_right (by omega : 1 < 2)
          (show s + 1 < t + 1 by omega)
        omega
    have hle := output_minimal oracle stream t _ hav
    have hout := output_available oracle stream t
    change Available family stream (t + 1) (used oracle stream t)
      (focus family stream t) (output oracle stream t) at hout
    rw [focus_eq] at hout
    have hge : 2 ^ (t + 1) ≤ output oracle stream t := by
      rcases hout.1.2 with hsmall | hlarge
      · exact False.elim (hout.2.1 (mem_sample_iff.mpr
          ⟨output oracle stream t - 1, by have := hout.1.1; omega,
            by simp only [stream]; have := hout.1.1; omega⟩))
      · exact hlarge
    exact Nat.le_antisymm hle hge

theorem generatorFirst_eq_range :
    GeneratorFirst stream (output oracle stream) = Set.range (fun t : ℕ => 2 ^ (t + 1)) := by
  ext x
  constructor
  · rintro ⟨t, rfl, _⟩
    exact ⟨t, (output_eq_pow t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, output_eq_pow t, fun s hs => by
      change stream s ≠ 2 ^ (t + 1)
      rw [← output_eq_pow t]; exact output_ne_adversary oracle stream hs⟩

theorem output_prefix_le_log (n : ℕ) :
    PatientScope.prefixCount (GeneratorFirst stream (output oracle stream)) n ≤
      Nat.log2 n + 1 := by
  classical
  rw [generatorFirst_eq_range]
  have hsub : PatientScope.prefixFinset (Set.range (fun t : ℕ => 2 ^ (t + 1))) n ⊆
      (Finset.range (Nat.log2 n + 1)).image (fun t => 2 ^ (t + 1)) := by
    intro x hx
    obtain ⟨hxn, t, rfl⟩ := PatientScope.mem_prefixFinset.mp hx
    have hlog : t + 1 ≤ Nat.log2 n := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by omega) (Nat.le_of_lt hxn)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans (by simp))

noncomputable def lowerDensity : ℝ := PatientScope.relativeLowerDensity
  (GeneratorFirst stream (output oracle stream) ∩ family 0) (family 0) (family_infinite 0)

/-- Example 3.9: the actual recap output has zero target-relative density. -/
theorem lowerDensity_eq_zero : lowerDensity = 0 := by
  have hsub : GeneratorFirst stream (output oracle stream) ⊆ family 0 := by
    rintro x ⟨t, rfl, _⟩
    rw [output_eq_pow, family_zero]
    exact Nat.pow_pos (by omega)
  have hcount (n : ℕ) : PatientScope.prefixCount (family 0) (n + 1) = n := by
    rw [family_zero]
    unfold PatientScope.prefixCount
    have heq : PatientScope.prefixFinset {x | 0 < x} (n + 1) = Finset.Icc 1 n := by
      ext x; simp only [PatientScope.mem_prefixFinset, Set.mem_setOf_eq, Finset.mem_Icc]
      omega
    rw [heq, Nat.card_Icc]
    omega
  have hzero : Tendsto (fun n : ℕ =>
      (PatientScope.prefixCount (GeneratorFirst stream (output oracle stream)) n : ℝ) /
        (PatientScope.prefixCount (family 0) n : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    have herr : Tendsto (fun n : ℕ => ((Nat.log2 (n + 1) + 1 : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
      have hlog := (GenLimit.tendsto_natLog2_div.comp (tendsto_add_atTop_nat 1)).mul
        (show Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) by
          simpa only [Nat.cast_add, Nat.cast_one, inv_div, inv_one] using
            (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ (by norm_num))
      have hc : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      convert hlog.add hc using 1
      · funext n
        dsimp
        by_cases hn : n = 0
        · simp [hn]
        · push_cast
          field_simp
      · simp
    apply squeeze_zero (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun n => ?_) herr
    rw [hcount]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast output_prefix_le_log (n + 1)) (Nat.cast_nonneg _)
  unfold lowerDensity
  rw [PatientScope.relativeLowerDensity_eq_liminf _ _ _ Set.inter_subset_right,
    Set.inter_eq_left.mpr hsub]
  exact hzero.liminf_eq

end GenLimit.DenseGeneration.Recap.Example39
